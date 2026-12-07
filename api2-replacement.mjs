// api2-replacement.mjs — drop-in replacement for the StudyOwl api2 server.
//
// What it replaces: api2.studyowl-player.eu.cc (built by a previous AI,
// hosted on Hostinger under a Gmail that was hacked/lost — no panel
// backup is possible). If api2 ever stops, point the license server's
// STUDYOWL_API_URL env var at this service and extraction keeps working
// with no extension change.
//
// Conversion ported faithfully from ~/workspace/clarkkent-server/pw_convert.py
// "Owl" mode (verified byte-identical against a real api2 playlist on
// 2026-11-14): PW's CloudFront folder already holds a ready HLS package
// (hls/enc.key + hls/<quality>/NNN.ts, 4s segments, AES-128). The signed
// master.mpd URL's query string is a wildcard policy over the whole
// folder, so converting = fetching the manifest, probing the real
// segment count, and writing the playlist text that points at those
// files. No media work, no decryption, no relaying.
//
// .m3u8 inputs (PW's newer "auth-new" player serves a signed HLS master
// playlist instead of master.mpd for some lectures) take a second path:
// follow master -> media playlist, rewrite every URI absolute, and sign
// query-less CloudFront URLs with the master's signature query.
//
// Request contract (mirrors what the license server sends, see
// server.mjs signRequest + the /api/extract upstream call):
//   POST / | /extract | /api/extract
//   Headers: X-Device-ID, X-Timestamp,
//            X-Signature = HMAC-SHA256 hex of (secret + deviceId + timestamp)
//                          keyed with the secret
//   Body:    {"payload": "<base64 of JSON {\"url\": \"<signed master.mpd or master.m3u8 URL>\", \"quality\": \"720\"}>"}
//   Success: {"authorized":true,"link":"<PUBLIC_BASE>/files/playlist_<uuid>_<quality>_<expiry>.m3u8"}
//   Failure: HTTP 200 {"authorized":false,"reason":"<short plain reason>"}
//            — NEVER an error string in the `link` field (that was the old
//            api2 bug that caused the extension's "unsafe link" error).
//
// Env: STUDYOWL_SECRET (required — unsigned requests are never accepted),
//      PUBLIC_BASE_URL (optional; else https://<Host header>),
//      PORT (default 3000). Zero dependencies, Node stdlib only.

import http from "node:http";
import crypto from "node:crypto";

const PORT = Number(process.env.PORT || 3000);
const SECRET = process.env.STUDYOWL_SECRET || "";
const PUBLIC_BASE_URL = process.env.PUBLIC_BASE_URL || "";

const UA =
  "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 " +
  "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36";

// In-memory playlist store: filename -> { text, expiresAt }. TTL 1 hour.
const PLAYLISTS = new Map();
const PLAYLIST_TTL_MS = 60 * 60 * 1000;

class OwlError extends Error {}

// ---------------------------------------------------------------------------
// Owl conversion (port of pw_convert.py)
// ---------------------------------------------------------------------------

const ISO_DUR = /^P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:([\d.]+)S)?)?$/;

function mpdDurationSeconds(mpdText) {
  const m = /mediaPresentationDuration="([^"]+)"/.exec(mpdText);
  if (!m) throw new OwlError("no duration in manifest");
  const d = ISO_DUR.exec(m[1].trim());
  if (!d) throw new OwlError(`unparsable duration ${JSON.stringify(m[1])}`);
  const days = d[1] ? Number(d[1]) : 0;
  const hours = d[2] ? Number(d[2]) : 0;
  const mins = d[3] ? Number(d[3]) : 0;
  const secs = d[4] ? Number(d[4]) : 0;
  return days * 86400 + hours * 3600 + mins * 60 + secs;
}

function splitSignedMpd(signedUrl) {
  let parts;
  try {
    parts = new URL(signedUrl);
  } catch {
    throw new OwlError("invalid manifest URL");
  }
  const path = parts.pathname;
  if (!path.endsWith("/master.mpd")) {
    throw new OwlError(`unexpected manifest path: ${path}`);
  }
  const folderPath = path.slice(0, -"/master.mpd".length);
  if (!folderPath.replace(/\//g, "")) {
    throw new OwlError("manifest is not inside a lecture folder");
  }
  const folder = `${parts.protocol}//${parts.host}${folderPath}`;
  return { folder, query: parts.search.slice(1), uuid: folderPath.split("/").pop() };
}

function owlPlaylistText(folder, query, quality, count) {
  const qs = query ? `?${query}` : "";
  const out = [
    "#EXTM3U",
    "#EXT-X-VERSION:3",
    "#EXT-X-TARGETDURATION:4",
    "#EXT-X-MEDIA-SEQUENCE:0",
    "#EXT-X-PLAYLIST-TYPE:VOD",
    `#EXT-X-KEY:METHOD=AES-128,URI="${folder}/hls/enc.key${qs}",IV=0x00000000000000000000000000000000`,
  ];
  for (let i = 0; i < count; i++) {
    out.push("#EXTINF:4.000000,");
    out.push(`${folder}/hls/${quality}/${String(i).padStart(3, "0")}.ts${qs}`);
  }
  out.push("#EXT-X-ENDLIST");
  return out.join("\n") + "\n";
}

async function probe(url) {
  try {
    const resp = await fetch(url, {
      headers: { Range: "bytes=0-0", "User-Agent": UA },
      signal: AbortSignal.timeout(20000),
    });
    return resp.status === 200 || resp.status === 206;
  } catch {
    return false;
  }
}

async function owlSegmentCount(folder, qs, quality, duration) {
  // Real segment count for one quality, or null when the quality is
  // not in the HLS package. duration/4 can overcount badly when real
  // segments are longer than 4s, so binary-search the last segment
  // that actually exists.
  if (!(await probe(`${folder}/hls/${quality}/000.ts${qs}`))) return null;
  const count = Math.max(1, Math.ceil(duration / 4));
  let lo = 0;
  let hi = count - 1; // invariant: lo exists (000.ts probed above)
  while (lo < hi) {
    const mid = Math.floor((lo + hi + 1) / 2);
    if (await probe(`${folder}/hls/${quality}/${String(mid).padStart(3, "0")}.ts${qs}`)) {
      lo = mid;
    } else {
      hi = mid - 1;
    }
  }
  return lo + 1;
}

async function buildOwl(signedUrl, quality) {
  const { folder, query, uuid } = splitSignedMpd(signedUrl);
  const qs = query ? `?${query}` : "";
  let mpdText;
  try {
    const resp = await fetch(signedUrl, {
      headers: { "User-Agent": UA },
      signal: AbortSignal.timeout(30000),
    });
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    mpdText = await resp.text();
  } catch (err) {
    throw new OwlError(`manifest fetch failed: ${err.message}`);
  }
  if (!(await probe(`${folder}/hls/enc.key${qs}`))) {
    throw new OwlError("no hls/enc.key in the lecture folder");
  }
  const duration = mpdDurationSeconds(mpdText);
  // Not every lecture carries every quality — take the requested one
  // if it exists, else the best available.
  const wanted = String(quality);
  let chosen = null;
  let count = null;
  for (const cand of [...new Set([wanted, "720", "480", "360", "240"])]) {
    count = await owlSegmentCount(folder, qs, cand, duration);
    if (count !== null) {
      chosen = cand;
      break;
    }
  }
  if (chosen === null) {
    throw new OwlError("no HLS quality available for this lecture");
  }
  return {
    playlist: owlPlaylistText(folder, query, chosen, count),
    quality: chosen,
    segments: count,
    uuid,
  };
}

// ---------------------------------------------------------------------------
// HLS (.m3u8) input path — PW's newer "auth-new" player serves a signed
// HLS master playlist instead of master.mpd for some lectures:
//   https://<host>/web/sdk/auth-new/prod/master.m3u8?Signature=...&Policy=...
// The old api2's behavior on this input is unknown; this path does the
// honest thing: follow the master -> media playlist, rewrite every URI
// absolute, and sign query-less CloudFront URLs with the master's
// signature query. No media work, no decryption.
// ---------------------------------------------------------------------------

class HlsError extends Error {}

async function fetchText(url, what) {
  let resp;
  try {
    resp = await fetch(url, {
      headers: { "User-Agent": UA },
      signal: AbortSignal.timeout(30000),
    });
  } catch (err) {
    throw new HlsError(`${what} fetch failed: ${err.message}`);
  }
  if (!resp.ok) throw new HlsError(`${what} fetch failed (HTTP ${resp.status})`);
  return resp.text();
}

function parseMasterVariants(text) {
  const lines = text.split(/\r?\n/);
  const variants = [];
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i].trim();
    if (!line.startsWith("#EXT-X-STREAM-INF")) continue;
    const res = /RESOLUTION=(\d+)x(\d+)/.exec(line);
    let j = i + 1;
    while (j < lines.length && lines[j].trim() === "") j++;
    if (j >= lines.length) continue;
    const uri = lines[j].trim();
    if (!uri || uri.startsWith("#")) continue;
    variants.push({ height: res ? Number(res[2]) : null, uri });
  }
  return variants;
}

function pickVariant(variants, quality) {
  const wanted = parseInt(String(quality), 10) || 0;
  const withRes = variants.filter((v) => v.height !== null);
  if (withRes.length) {
    const exact = withRes.find((v) => v.height === wanted);
    if (exact) return exact;
    const below = withRes.filter((v) => v.height < wanted);
    if (below.length) return below.reduce((a, b) => (b.height > a.height ? b : a));
    return withRes.reduce((a, b) => (b.height < a.height ? b : a));
  }
  // No RESOLUTION anywhere: URI containing the requested quality as a
  // standalone number, else the first variant.
  const numRe = new RegExp(`(^|\\D)${wanted}(\\D|$)`);
  return variants.find((v) => numRe.test(v.uri)) || variants[0] || null;
}

function absolutizeUri(uri, base) {
  try {
    return new URL(uri, base).toString();
  } catch {
    return uri;
  }
}

// Append the master playlist's signature query to a query-less
// CloudFront URL; leave URLs that already carry a query untouched.
function signPlaylistUrl(abs, masterQuery, masterHost) {
  let u;
  try {
    u = new URL(abs);
  } catch {
    return abs;
  }
  if (u.search) return abs;
  const isCloudFront =
    u.hostname.endsWith(".cloudfront.net") || u.hostname === masterHost;
  if (!isCloudFront || !masterQuery) return abs;
  u.search = masterQuery;
  return u.toString();
}

function rewriteMediaPlaylist(text, mediaUrl, masterQuery, masterHost) {
  const lines = text.split(/\r?\n/);
  const out = lines.map((line) => {
    if (line.includes('URI="')) {
      return line.replace(/URI="([^"]*)"/g, (_m, uri) => {
        const abs = absolutizeUri(uri, mediaUrl);
        return `URI="${signPlaylistUrl(abs, masterQuery, masterHost)}"`;
      });
    }
    if (line.startsWith("#") || line.trim() === "") return line;
    const abs = absolutizeUri(line.trim(), mediaUrl);
    return signPlaylistUrl(abs, masterQuery, masterHost);
  });
  return out.join("\n");
}

async function buildHls(inputUrl, quality) {
  let master;
  try {
    master = new URL(inputUrl);
  } catch {
    throw new HlsError("invalid playlist URL");
  }
  const masterQuery = master.search.slice(1);
  const masterText = await fetchText(inputUrl, "Playlist");
  let mediaText;
  let mediaUrl;
  let pickedHeight = null;
  if (masterText.includes("#EXT-X-STREAM-INF")) {
    const variants = parseMasterVariants(masterText);
    if (!variants.length) throw new HlsError("no variants in master playlist");
    const picked = pickVariant(variants, quality);
    if (!picked) throw new HlsError("no variant in master playlist");
    pickedHeight = picked.height;
    mediaUrl = new URL(picked.uri, master).toString();
    mediaText = await fetchText(mediaUrl, "Variant playlist");
  } else {
    mediaText = masterText;
    mediaUrl = inputUrl;
  }
  const rewritten = rewriteMediaPlaylist(
    mediaText,
    mediaUrl,
    masterQuery,
    master.hostname,
  );
  const segments = (rewritten.match(/#EXTINF/g) || []).length;
  const id = crypto
    .createHash("sha256")
    .update(inputUrl)
    .digest("hex")
    .slice(0, 16);
  const pickedQuality =
    pickedHeight !== null
      ? String(pickedHeight)
      : String(parseInt(String(quality), 10) || quality);
  return { playlist: rewritten, quality: pickedQuality, segments, uuid: id };
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

function logExtract({ authorized, kind, path, quality, segments, reason }) {
  const line = {
    ts: new Date().toISOString(),
    authorized,
    ...(kind ? { kind } : {}),
    // `path` is the input URL's pathname only — never the query string.
    ...(path ? { path } : {}),
    ...(quality !== undefined ? { quality } : {}),
    ...(segments !== undefined ? { segments } : {}),
    ...(reason ? { reason } : {}),
  };
  console.log(JSON.stringify(line));
}

function sendJson(res, status, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(status, {
    "Content-Type": "application/json",
    "Content-Length": Buffer.byteLength(body),
  });
  res.end(body);
}

function readBody(req) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on("data", (chunk) => {
      size += chunk.length;
      if (size > 1024 * 1024) {
        reject(new Error("body too large"));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on("end", () => resolve(Buffer.concat(chunks).toString("utf8")));
    req.on("error", reject);
  });
}

function verifySignature(deviceId, timestamp, signature) {
  if (!deviceId || !timestamp || !signature) return false;
  const expected = crypto
    .createHmac("sha256", SECRET)
    .update(SECRET + deviceId + timestamp)
    .digest("hex");
  const a = Buffer.from(expected, "utf8");
  const b = Buffer.from(String(signature), "utf8");
  if (a.length !== b.length) return false;
  return crypto.timingSafeEqual(a, b);
}

// CloudFront Policy is base64 (URL-safe: - _ ~) JSON with
// Statement[0].Condition.DateLessThan["AWS:EpochTime"].
function expiryFromQuery(query) {
  try {
    const params = new URLSearchParams(query);
    const policy = params.get("Policy");
    if (!policy) return null;
    const b64 = policy.replace(/-/g, "+").replace(/_/g, "/").replace(/~/g, "=");
    const json = JSON.parse(Buffer.from(b64, "base64").toString("utf8"));
    const epoch = json?.Statement?.[0]?.Condition?.DateLessThan?.["AWS:EpochTime"];
    const n = Number(epoch);
    return Number.isFinite(n) && n > 0 ? Math.floor(n) : null;
  } catch {
    return null;
  }
}

function sweepPlaylists() {
  const now = Date.now();
  for (const [name, entry] of PLAYLISTS) {
    if (entry.expiresAt <= now) PLAYLISTS.delete(name);
  }
}

// ---------------------------------------------------------------------------
// Handlers
// ---------------------------------------------------------------------------

async function handleExtract(req, res) {
  if (!SECRET) {
    sendJson(res, 503, { authorized: false, reason: "Server not configured." });
    logExtract({ authorized: false, reason: "missing STUDYOWL_SECRET" });
    return;
  }

  const deviceId = req.headers["x-device-id"];
  const timestamp = req.headers["x-timestamp"];
  const signature = req.headers["x-signature"];
  if (!verifySignature(deviceId, timestamp, signature)) {
    sendJson(res, 403, { authorized: false, reason: "Invalid signature." });
    logExtract({ authorized: false, reason: "invalid signature" });
    return;
  }

  let body;
  try {
    body = JSON.parse(await readBody(req));
  } catch {
    sendJson(res, 400, { authorized: false, reason: "Invalid JSON body." });
    logExtract({ authorized: false, reason: "invalid JSON body" });
    return;
  }

  let payload;
  try {
    if (!body || typeof body.payload !== "string") throw new Error("missing payload");
    payload = JSON.parse(Buffer.from(body.payload, "base64").toString("utf8"));
  } catch {
    sendJson(res, 400, { authorized: false, reason: "Invalid payload." });
    logExtract({ authorized: false, reason: "invalid payload" });
    return;
  }

  const url = payload?.url;
  const quality = String(payload?.quality || "720");
  if (!url || typeof url !== "string") {
    sendJson(res, 400, { authorized: false, reason: "Missing url in payload." });
    logExtract({ authorized: false, quality, reason: "missing url" });
    return;
  }

  // Branch on the input URL shape. The .mpd (Owl) path is unchanged;
  // .m3u8 inputs (PW's newer "auth-new" player) take the HLS path.
  let inputKind = "other";
  let inputPath = "";
  try {
    inputPath = new URL(url).pathname;
    if (inputPath.endsWith("/master.mpd")) inputKind = "mpd";
    else if (inputPath.endsWith(".m3u8")) inputKind = "m3u8";
  } catch {
    inputPath = "";
  }
  if (inputKind === "other") {
    const reason = inputPath
      ? `unexpected manifest path: ${inputPath}`
      : "invalid manifest URL";
    sendJson(res, 200, { authorized: false, reason });
    logExtract({ authorized: false, kind: inputKind, path: inputPath, quality, reason });
    return;
  }

  try {
    let result;
    let query;
    if (inputKind === "mpd") {
      query = splitSignedMpd(url).query;
      result = await buildOwl(url, quality);
    } else {
      query = new URL(url).search.slice(1);
      result = await buildHls(url, quality);
    }
    const expiry =
      expiryFromQuery(query) || Math.floor(Date.now() / 1000) + 300;
    const filename = `playlist_${result.uuid}_${result.quality}_${expiry}.m3u8`;
    PLAYLISTS.set(filename, {
      text: result.playlist,
      expiresAt: Date.now() + PLAYLIST_TTL_MS,
    });
    const host = req.headers.host || `127.0.0.1:${PORT}`;
    const base = PUBLIC_BASE_URL || `https://${host}`;
    sendJson(res, 200, {
      authorized: true,
      link: `${base.replace(/\/$/, "")}/files/${filename}`,
    });
    logExtract({ authorized: true, kind: inputKind, path: inputPath, quality: result.quality, segments: result.segments });
  } catch (err) {
    // Conversion failure: plain reason, NEVER an error string in `link`.
    const reason =
      err instanceof OwlError || err instanceof HlsError
        ? err.message
        : `conversion failed: ${err.message}`;
    sendJson(res, 200, { authorized: false, reason });
    logExtract({ authorized: false, kind: inputKind, path: inputPath, quality, reason });
  }
}

function handleFiles(req, res, name) {
  sweepPlaylists();
  const entry = PLAYLISTS.get(name);
  if (!entry || entry.expiresAt <= Date.now()) {
    PLAYLISTS.delete(name);
    res.writeHead(404, { "Content-Type": "text/plain" });
    res.end("Playlist not found or expired.");
    return;
  }
  res.writeHead(200, {
    "Content-Type": "application/vnd.apple.mpegurl",
    "Content-Length": Buffer.byteLength(entry.text),
  });
  res.end(entry.text);
}

const server = http.createServer((req, res) => {
  const url = new URL(req.url, "http://localhost");
  const path = url.pathname;

  if (req.method === "GET" && path === "/") {
    sendJson(res, 200, { ok: true, service: "api2-replacement" });
    return;
  }

  if (req.method === "GET" && path.startsWith("/files/")) {
    const name = decodeURIComponent(path.slice("/files/".length));
    if (!/^playlist_[A-Za-z0-9-_]+\.m3u8$/.test(name)) {
      res.writeHead(404, { "Content-Type": "text/plain" });
      res.end("Not found.");
      return;
    }
    handleFiles(req, res, name);
    return;
  }

  if (req.method === "POST" && (path === "/" || path === "/extract" || path === "/api/extract")) {
    handleExtract(req, res).catch((err) => {
      console.error("extract handler error:", err);
      if (!res.headersSent) {
        sendJson(res, 200, { authorized: false, reason: "Internal error." });
      }
    });
    return;
  }

  res.writeHead(404, { "Content-Type": "application/json" });
  res.end(JSON.stringify({ authorized: false, reason: "Not found." }));
});

server.listen(PORT, "0.0.0.0", () => {
  console.log(`api2-replacement listening on 0.0.0.0:${PORT}`);
});
