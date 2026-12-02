"""
Terabox plugin for WZML-X  (self-contained, drop-in: bot/modules/terabox.py)

What it does
  * Detects every Terabox link in a message (all mirror domains, several links per message).
  * Downloads ALL files of a link in parallel, then uploads them to a dump channel one by one.
  * Channel post format:   Post No:- <n> (if given)  /  Link:- <url>  /  Photos:-  ...  /  Videos:-  ...  /  Done✅
  * Live status message (edits every few seconds) with a ❌ Cancel button; cancel deletes local files.
  * Handles HLS (m3u8) videos, including segments hidden behind fake image headers.

Usage
  /tb <link>                 (or /terabox)       - also works as a reply to a message that has links
  /tb 260 <link>             - "260" becomes "Post No:- 260"
  Private chat: just send / forward the message (auto-detect, can be disabled with TERABOX_AUTO=false)
  /tbcancel                  - cancel everything that is running in this chat

Config (Heroku Config Vars / environment)
  TERABOX_DUMP_CHAT_ID   required   e.g. -1001234567890 (the bot must be admin there)
  TERABOX_USERS          optional   extra allowed user ids, space or comma separated
                                    (OWNER_ID and SUDO_USERS are always allowed)
  TERABOX_API_URL        optional   default https://terora-downloader.synaxbots.workers.dev/?url=
  TERABOX_PARALLEL       optional   files downloaded at once (default 3)
  TERABOX_UPDATE_INTERVAL optional  seconds between status edits (default 12)
  TERABOX_SEND_DELAY     optional   seconds between channel posts (default 2)
  TERABOX_AUTO           optional   "false" disables auto-detect in private chat

Needs: requests (already in WZML-X), ffmpeg (already in the WZML-X Docker image).
"""
import asyncio
import html
import json
import logging
import os
import re
import shutil
import tempfile
import threading
import time
import uuid
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote, unquote, urljoin, urlparse

import requests
from pyrogram import filters
from pyrogram.enums import MessageEntityType
from pyrogram.errors import FloodWait
from pyrogram.handlers import CallbackQueryHandler, MessageHandler
from pyrogram.types import InlineKeyboardButton, InlineKeyboardMarkup

LOGGER = logging.getLogger("terabox")

try:  # inside WZML-X
    from ..core.config_manager import Config
except Exception:  # pragma: no cover (standalone testing)
    Config = None


def _env(name, default=""):
    return os.environ.get(name, default).strip()


API_URL = _env("TERABOX_API_URL", "https://terora-downloader.synaxbots.workers.dev/?url=")
MAX_PARALLEL = max(1, int(_env("TERABOX_PARALLEL", "3") or 3))
INTERVAL = max(5, int(_env("TERABOX_UPDATE_INTERVAL", "12") or 12))
SEND_DELAY = max(0.0, float(_env("TERABOX_SEND_DELAY", "2") or 2))
UA = "Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 Chrome/120 Mobile Safari/537.36"
DEBUG_FILE = Path(tempfile.gettempdir()) / "terabox_hls_debug.txt"
SPLIT_BOT = 2093796556    # just under 2 GiB
SPLIT_USER = 4241280205   # just under 4 GiB (premium user session)
PHOTO_MAX = 10 * 1024 * 1024


# ======================================================================
#  helpers: links, names, API parsing
# ======================================================================
# Every Terabox mirror domain (www. is stripped automatically).
DOMAINS = (
    "terabox.com", "terabox.app", "terabox.fun", "teraboxapp.com",
    "terabox1024.com", "1024terabox.com", "1024tera.com", "freeterabox.com",
    "nephobox.com", "mirrobox.com", "momerybox.com", "4funbox.com",
    "tibibox.com", "gibibox.com", "goaibox.com", "terasharelink.com",
    "teraboxlink.com", "teraboxshare.com", "terasharefile.com",
)
VIDEO_EXT = {".mp4", ".mkv", ".mov", ".avi", ".webm", ".m4v", ".ts", ".flv", ".wmv", ".3gp"}
IMAGE_EXT = {".jpg", ".jpeg", ".png", ".webp", ".gif", ".bmp", ".heic"}
PHOTO_SEND_EXT = {".jpg", ".jpeg", ".png", ".webp"}  # sent as real photos


def hs(n):
    n = float(n or 0)
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024:
            return f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} TB"


def hms(seconds):
    seconds = int(seconds or 0)
    h, r = divmod(seconds, 3600)
    m, s = divmod(r, 60)
    if h:
        return f"{h}h {m}m {s}s"
    if m:
        return f"{m}m {s}s"
    return f"{s}s"


def bar(percent, width=12):
    percent = max(0.0, min(100.0, float(percent or 0)))
    filled = int(width * percent / 100)
    return "█" * filled + "░" * (width - filled)


def is_terabox(url):
    try:
        p = urlparse(url)
        host = p.netloc.lower().split(":")[0].removeprefix("www.")
    except Exception:
        return False
    if not host:
        return False
    if any(host == d or host.endswith("." + d) for d in DOMAINS):
        return True
    if "terabox" in host or "1024tera" in host:
        return True
    # any other "tera..." mirror, as long as the URL looks like a share link (/s/<id> or ?surl=)
    if "tera" in host and (re.match(r"^/s/[\w-]+", p.path or "") or "surl=" in (p.query or "")):
        return True
    return False


def extract_urls(text, extra=()):
    """All Terabox links in a message, in order, without duplicates.
    `extra` = hidden links (Telegram text_link entities)."""
    raw = re.findall(r"https?://[^\s<>\"']+", text or "") + [u for u in extra if u]
    seen, out = set(), []
    for u in raw:
        u = u.rstrip(".,;:!?)]}>'\"")
        if u not in seen and is_terabox(u):
            seen.add(u)
            out.append(u)
    return out


def parse_post_no(text):
    """Post number if the message has one: '45 <link>', 'Post 45', 'post no: 45', '#45'."""
    rest = re.sub(r"https?://\S+", " ", text or "")
    m = re.search(r"(?:post\s*(?:no\.?|number)?|no\.?|#)\s*[:\-]?\s*(\d+)", rest, re.I)
    if m:
        return m.group(1)
    m = re.search(r"\b(\d+)\b", rest)
    return m.group(1) if m else None


def classify(name):
    ext = Path(name or "").suffix.lower()
    if ext in VIDEO_EXT:
        return "video"
    if ext in IMAGE_EXT:
        return "photo"
    return "file"


def safe_name(name, limit=120):
    name = re.sub(r'[\\/:*?"<>|\x00-\x1f]', "_", name or "").strip(" .")
    if len(name) > limit:
        p = Path(name)
        name = p.stem[: limit - len(p.suffix)] + p.suffix
    return name


# ------------------------------------------------------------ API parsing
DL_KEYS = ("dlink", "download_link", "downloadLink", "download_url", "downloadUrl",
           "direct_link", "directLink", "direct_url", "fast_download_link", "video_url")
NAME_KEYS = ("file_name", "filename", "fileName", "server_filename", "name", "title")
SIZE_KEYS = ("size", "file_size", "fileSize")


def _first(d, keys):
    for k in keys:
        v = d.get(k)
        if v not in (None, "", [], {}):
            return v
    return None


def _http(v):
    return isinstance(v, str) and v.startswith("http")


def parse_size_str(v):
    """'28.93 MB' -> bytes (0 if it cannot be read)."""
    m = re.match(r"\s*([\d.]+)\s*(B|KB|MB|GB)\b", str(v or ""), re.I)
    if not m:
        return 0
    mult = {"B": 1, "KB": 1024, "MB": 1024 ** 2, "GB": 1024 ** 3}[m.group(2).upper()]
    return int(float(m.group(1)) * mult)


def _with_ext(name, fmt):
    if Path(name).suffix.lower() in VIDEO_EXT | IMAGE_EXT:
        return name
    return f"{name}.{fmt or 'mp4'}"


def _collect(node, out):
    if isinstance(node, dict):
        # HLS entry: {"is_hls": true, "hlsStreamUrl": "...", "title": "IMG07", "format": "mp4", "quality": "28.93 MB"}
        if _http(node.get("hlsStreamUrl")):
            title = str(_first(node, ("title", "name", "file_name")) or "")
            size = int(node.get("size") or 0) if str(node.get("size") or "").isdigit() else 0
            size = size or parse_size_str(node.get("quality"))
            out.append({"url": node["hlsStreamUrl"], "hls": True, "size": size,
                        "name": _with_ext(title, node.get("format")) if title else ""})
            return
        # Plain entry with a direct "url"
        if _http(node.get("url")) and _first(node, NAME_KEYS):
            size = parse_size_str(node.get("quality")) or 0
            out.append({"url": node["url"], "hls": False, "size": size,
                        "name": str(_first(node, NAME_KEYS))})
            return
        dl = next((node[k] for k in DL_KEYS if _http(node.get(k))), None)
        if not dl and _http(node.get("link")) and _first(node, NAME_KEYS):
            dl = node["link"]
        if dl:
            try:
                size = int(float(_first(node, SIZE_KEYS) or 0))
            except (TypeError, ValueError):
                size = 0
            name = _first(node, NAME_KEYS)
            out.append({"url": dl, "hls": False, "name": str(name) if name else "", "size": size})
        else:
            for v in node.values():
                _collect(v, out)
    elif isinstance(node, list):
        for v in node:
            _collect(v, out)


def parse_api(data):
    """Best-effort: find every file (download url + name + size) in an API JSON reply."""
    found, seen, items = [], set(), []
    _collect(data, found)
    for it in found:
        if it["url"] in seen:
            continue
        seen.add(it["url"])
        if not it["name"]:
            it["name"] = unquote(Path(it["url"].split("?")[0]).name)
        it["name"] = safe_name(it["name"]) or f"file_{len(items) + 1}"
        items.append(it)
    return items


def split_file(path, part_size, chunk=8 * 1024 * 1024):
    """Split a file into byte-parts (name.001, name.002 ...). Deletes the original."""
    path = Path(path)
    parts = []
    with open(path, "rb") as src:
        i = 1
        while True:
            part = path.with_name(f"{path.name}.{i:03d}")
            written = 0
            with open(part, "wb") as out:
                while written < part_size:
                    data = src.read(min(chunk, part_size - written))
                    if not data:
                        break
                    out.write(data)
                    written += len(data)
            if written == 0:
                part.unlink()
                break
            parts.append(part)
            i += 1
            if written < part_size:
                break
    path.unlink()
    return parts



# ======================================================================
#  HLS / media fetching
# ======================================================================
URL_KEYS = ("hlsStreamUrl", "hls", "m3u8", "playlist", "stream", "url", "src", "link", "download_url")


def _origin(url):
    p = urlparse(url)
    return f"{p.scheme}://{p.netloc}/"


def rewrite_playlist(text, base):
    """Make every URL in an m3u8 absolute so ffmpeg can read it from a local file."""
    out = []
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("#"):
            s = re.sub(r'URI="([^"]+)"', lambda m: f'URI="{urljoin(base, m.group(1))}"', s)
            out.append(s)
        else:
            out.append(urljoin(base, s))
    return "\n".join(out) + "\n"


def _kind(first, ct):
    t = first.lstrip(b"\xef\xbb\xbf \r\n\t")
    if t.startswith(b"#EXTM3U"):
        return "m3u8"
    if first[4:8] == b"ftyp" or first[:4] == b"\x1aE\xdf\xa3":
        return "media"  # mp4 / mkv
    if len(first) > 188 and first[0:1] == b"\x47" and first[188:189] == b"\x47":
        return "media"  # mpeg-ts
    if ct.startswith(("video/", "audio/")):
        return "media"
    if t[:1] in (b"{", b"["):
        return "json"
    return "other"


def _find_url(node):
    if isinstance(node, dict):
        for k in URL_KEYS:
            v = node.get(k)
            if isinstance(v, str) and v.startswith("http"):
                return v
        for v in node.values():
            r = _find_url(v)
            if r:
                return r
    elif isinstance(node, list):
        for v in node:
            r = _find_url(v)
            if r:
                return r
    elif isinstance(node, str) and node.startswith("http") and ".m3u8" in node:
        return node
    return None


def _open(url, ua):
    r = requests.get(url, headers={"User-Agent": ua, "Referer": _origin(url)},
                     timeout=60, stream=True)
    it = r.iter_content(8192)
    return r, it, next(it, b"")


def _save(first, it, out, stop):
    with open(out, "wb") as f:
        f.write(first)
        for chunk in it:
            if stop.is_set():
                raise RuntimeError("cancelled")
            f.write(chunk)


def _dump(url, status, ct, first):
    try:
        DEBUG_FILE.write_text(
            f"url: {url}\nstatus: {status}\ncontent-type: {ct}\n---\n"
            + first[:3000].decode("utf-8", "replace"))
    except Exception:
        pass


async def _watch(aw, out, expected, interval, on_progress):
    """Wait for `aw` while reporting the size of `out` every `interval` seconds."""
    fut = asyncio.ensure_future(aw)
    last_cb, last_size, last_t, speed = 0.0, 0, time.time(), 0.0
    try:
        while True:
            done, _ = await asyncio.wait({fut}, timeout=2)
            if done:
                return fut.result()
            now = time.time()
            if now - last_cb >= interval:
                size = out.stat().st_size if out.exists() else 0
                if last_cb:
                    speed = max(0, size - last_size) / max(now - last_t, 1)
                last_cb, last_size, last_t = now, size, now
                pct = min(99.0, size * 100 / expected) if expected else 0.0
                await on_progress(size, pct, speed)
    except BaseException:
        fut.cancel()
        raise


async def _noop(*a):
    return None


async def _ffmpeg(src, out, ua, referer, expected, interval, on_progress, net=True):
    cmd = ["ffmpeg", "-y", "-loglevel", "error"]
    if net:
        cmd += ["-protocol_whitelist", "file,http,https,tcp,tls,crypto",
                "-user_agent", ua, "-headers", f"Referer: {referer}\r\n",
                "-allowed_extensions", "ALL"]
    cmd += ["-i", src, "-c", "copy", "-movflags", "+faststart", str(out)]
    try:
        proc = await asyncio.create_subprocess_exec(
            *cmd, stdout=asyncio.subprocess.DEVNULL, stderr=asyncio.subprocess.PIPE)
    except FileNotFoundError:
        raise RuntimeError("ffmpeg is not installed. Run: pkg install ffmpeg")
    try:
        await _watch(proc.wait(), out, expected, interval, on_progress)
    except BaseException:
        if proc.returncode is None:
            proc.kill()
            await proc.wait()
        raise
    err = (await proc.stderr.read()).decode(errors="ignore").strip()
    if proc.returncode != 0 or not out.exists() or out.stat().st_size == 0:
        short = err if len(err) <= 400 else err[:150] + " ... " + err[-250:]
        raise RuntimeError(f"ffmpeg failed: {short or 'no output'}")


# ---------------------------------------------- manual HLS (own segment download)
def _parse_playlist(text, base):
    segs, init, enc, variants, bw = [], None, False, [], None
    for raw in text.splitlines():
        l = raw.strip()
        if not l:
            continue
        if l.startswith("#EXT-X-STREAM-INF"):
            m = re.search(r"BANDWIDTH=(\d+)", l)
            bw = int(m.group(1)) if m else 0
        elif l.startswith("#EXT-X-MAP"):
            m = re.search(r'URI="([^"]+)"', l)
            if m:
                init = urljoin(base, m.group(1))
        elif l.startswith("#EXT-X-KEY"):
            if "METHOD=NONE" not in l:
                enc = True
        elif l.startswith("#"):
            continue
        else:
            u = urljoin(base, l)
            if bw is not None:
                variants.append((bw, u))
                bw = None
            else:
                segs.append(u)
    return segs, init, enc, variants


def _strip_prefix(data):
    """Some sites hide MPEG-TS segments behind a fake header (e.g. a PNG/JPG header). Cut it off."""
    if data[:1] == b"\x47" and data[188:189] in (b"\x47", b""):
        return data
    limit = min(len(data) - 376, 16384)
    for i in range(max(0, limit)):
        if data[i] == 0x47 and data[i + 188] == 0x47 and data[i + 376] == 0x47:
            return data[i:]
    return data


def _download_segments(urls, init, out_ts, ua, referer, stop, workers=6):
    sess = requests.Session()
    sess.headers.update({"User-Agent": ua, "Referer": referer})

    def get(u):
        last = (0, "no response", b"")
        for attempt in range(4):
            if stop.is_set():
                return (0, "cancelled", b"")
            try:
                r = sess.get(u, timeout=60)
                if r.status_code == 200 and r.content:
                    return r.status_code, r.headers.get("content-type", ""), r.content
                last = (r.status_code, r.headers.get("content-type", ""), r.content)
            except requests.RequestException as e:
                last = (0, str(e)[:80], b"")
            time.sleep(1 + attempt)
        return last

    with open(out_ts, "wb") as f, ThreadPoolExecutor(workers) as ex:
        if init:
            st, ct, data = get(init)
            if st != 200:
                raise RuntimeError(f"init segment failed: HTTP {st} {ct}")
            f.write(data)
        for start in range(0, len(urls), workers * 2):
            batch = urls[start:start + workers * 2]
            for k, (st, ct, data) in enumerate(ex.map(get, batch)):
                if stop.is_set():
                    raise RuntimeError("cancelled")
                n = start + k + 1
                if st != 200 or not data:
                    raise RuntimeError(f"segment {n}/{len(urls)} failed: HTTP {st} {ct} {data[:60]!r}")
                if not init:
                    data = _strip_prefix(data)
                if n == 1 and data[:1] in (b"<", b"{"):
                    raise RuntimeError(f"segment is not video: ct={ct} head={data[:80]!r}")
                f.write(data)


async def _manual_hls(text, base, out, ua, referer, expected, interval, on_progress):
    segs, init, enc, variants = _parse_playlist(text, base)
    if not segs and variants:
        best = max(variants)[1]
        r = await asyncio.to_thread(
            lambda: requests.get(best, headers={"User-Agent": ua, "Referer": referer}, timeout=60))
        segs, init, enc, _ = _parse_playlist(r.text, r.url)
    if not segs:
        raise RuntimeError("playlist has no segments")
    if enc:
        raise RuntimeError("playlist is encrypted (AES-128)")
    ts = out.with_name(out.name + ".ts")
    stop = threading.Event()
    try:
        try:
            await _watch(asyncio.to_thread(_download_segments, segs, init, ts, ua, referer, stop),
                         ts, expected, interval, on_progress)
        except BaseException:
            stop.set()  # makes the download thread quit (also on Cancel)
            raise
        try:
            await _ffmpeg(str(ts), out, ua, referer, 0, interval, _noop, net=False)
        except RuntimeError as e:
            head = ts.read_bytes()[:16].hex() if ts.exists() else "?"
            raise RuntimeError(f"{e} [joined file starts with {head}, {len(segs)} segments]")
    finally:
        ts.unlink(missing_ok=True)


async def fetch_video(url, out, ua, expected, interval, on_progress, depth=0):
    """Look at what the URL really returns, then download it the right way:
       m3u8 playlist -> ffmpeg, plain media file -> direct save, JSON -> follow the link inside."""
    out = Path(out)
    r, it, first = await asyncio.to_thread(_open, url, ua)
    try:
        status = r.status_code
        ct = r.headers.get("content-type", "").lower()
        kind = _kind(first, ct) if status < 400 else "error"
        _dump(url, status, ct, first)

        if kind == "m3u8":
            body = first + await asyncio.to_thread(lambda: b"".join(it))
            text = body.decode("utf-8", "ignore").lstrip("\ufeff \r\n\t")
            _dump(url, status, ct, body)
            referer = _origin(url)
            try:
                await _manual_hls(text, r.url, out, ua, referer, expected, interval, on_progress)
                return out
            except RuntimeError as manual_err:
                out.unlink(missing_ok=True)
                pl = out.with_name(out.name + ".m3u8")
                pl.write_text(rewrite_playlist(text, r.url))
                try:
                    await _ffmpeg(str(pl), out, ua, referer, expected, interval, on_progress)
                    return out
                except RuntimeError as ff_err:
                    raise RuntimeError(f"{manual_err} | {ff_err}")
                finally:
                    pl.unlink(missing_ok=True)
        if kind == "media":
            stop = threading.Event()
            try:
                await _watch(asyncio.to_thread(_save, first, it, out, stop), out, expected, interval, on_progress)
            except BaseException:
                stop.set()
                raise
            return out
        if kind == "json" and depth < 2:
            body = first + await asyncio.to_thread(lambda: b"".join(it))
            try:
                nxt = _find_url(json.loads(body.decode("utf-8", "ignore")))
            except ValueError:
                nxt = None
            if nxt and nxt != url:
                return await fetch_video(nxt, out, ua, expected, interval, on_progress, depth + 1)
        snippet = first[:200].decode("utf-8", "replace")
        raise RuntimeError(f"Unexpected reply (HTTP {status}, {ct or 'no content-type'}): {snippet!r}")
    finally:
        r.close()


# ======================================================================
#  API lookup
# ======================================================================
def resolve(share_url):
    """Ask the API about a share link. Returns a list of {url, name, size, hls}."""
    api_call = API_URL + quote(share_url)
    r = requests.get(api_call, headers={"User-Agent": UA}, timeout=90, stream=True)
    ctype = r.headers.get("content-type", "").lower()
    if r.status_code >= 400:
        raise RuntimeError(f"API error {r.status_code}: {r.text[:200]}")
    if "json" not in ctype and "text" not in ctype:
        cd = r.headers.get("content-disposition", "")
        m = re.search(r'filename\*?=(?:UTF-8\'\')?"?([^";]+)', cd)
        size = int(r.headers.get("content-length") or 0)
        r.close()
        return [{"url": api_call, "hls": False, "size": size,
                 "name": safe_name(m.group(1)) if m else ""}]
    text = r.text
    try:
        data = json.loads(text)
    except ValueError:
        raise RuntimeError(f"API did not return JSON: {text[:200]}")
    items = parse_api(data)
    if not items:
        LOGGER.error("Unrecognised Terabox API reply: %s", text[:1500])
        raise RuntimeError(f"No files found in API reply: {text[:200]}")
    return items


# ======================================================================
#  runtime state
# ======================================================================
_BOT = None
_USER = None
_LOCK = None
CANCEL_KB = InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cancel", callback_data="tbx_cancel")]])
TASKS = {}     # (chat_id, status_msg_id) -> asyncio.Task
MARKUPS = {}   # (chat_id, status_msg_id) -> keyboard that stays on the status message


def _dump_id():
    v = _env("TERABOX_DUMP_CHAT_ID")
    if not v:
        raise RuntimeError("TERABOX_DUMP_CHAT_ID is not set (add it to your Heroku Config Vars)")
    return int(v)


def _ids(*values):
    out = set()
    for v in values:
        out |= {int(x) for x in re.findall(r"-?\d+", str(v or ""))}
    return out


def _allowed_ids():
    owner = sudo = ""
    if Config is not None:
        owner = getattr(Config, "OWNER_ID", "")
        sudo = getattr(Config, "SUDO_USERS", "")
    return _ids(owner, sudo, _env("OWNER_ID"), _env("SUDO_USERS"), _env("TERABOX_USERS"))


def _is_allowed(user):
    return bool(user) and user.id in _allowed_ids()


async def edit(msg, text):
    """Edit a status message (keeps the Cancel button while the task is running)."""
    markup = MARKUPS.get((msg.chat.id, msg.id))
    try:
        await msg.edit_text(text, reply_markup=markup)
    except FloodWait as e:
        LOGGER.warning("FloodWait on edit: sleeping %ss", e.value)
        await asyncio.sleep(e.value + 1)
    except Exception as e:  # MessageNotModified etc.
        LOGGER.debug("edit skipped: %s", e)


# ======================================================================
#  download (parallel) + dashboard
# ======================================================================
async def download(item, dest, report):
    """Download one file into `dest`. report(done, total, speed, name=None) is a plain function."""
    dest.mkdir(parents=True, exist_ok=True)
    out = dest / (item["name"] or "video.mp4")
    expected = item.get("size") or 0

    async def on_progress(size, pct, speed):
        report(size, expected, speed)

    return await fetch_video(item["url"], out, UA, expected, 2, on_progress)


def render_downloads(files):
    done = sum(f["state"] == "done" for f in files)
    active = sum(f["state"] == "downloading" for f in files)
    lines = [f"📥 <b>Downloading</b>: {done}/{len(files)} done, {active} active"]
    for f in files[:15]:
        nm = html.escape(f["name"][:26] or "file")
        if f["state"] == "downloading":
            pct = f["done"] * 100 / f["total"] if f["total"] else 0
            lines.append(f"┠ ⬇️ <code>{nm}</code> {pct:.0f}% · {hs(f['speed'])}/s")
        elif f["state"] == "done":
            lines.append(f"┠ ✅ <code>{nm}</code> {hs(f['done'])}")
        elif f["state"] == "failed":
            lines.append(f"┠ ❌ <code>{nm}</code> failed")
        else:
            lines.append(f"┠ ⏳ <code>{nm}</code> waiting")
    if len(files) > 15:
        lines.append(f"┠ … and {len(files) - 15} more")
    got = sum(f["done"] for f in files)
    total = sum(f["total"] for f in files)
    speed = sum(f["speed"] for f in files)
    lines.append(f"┖ <b>Total:</b> {hs(got)} / {hs(total)} · {hs(speed)}/s")
    return "\n".join(lines)


# ======================================================================
#  upload to the dump channel
# ======================================================================
def make_progress(status, label, name):
    start = time.time()
    state = {"last": 0.0}

    async def cb(cur, total):
        now = time.time()
        if cur != total and now - state["last"] < INTERVAL:
            return
        state["last"] = now
        speed = cur / max(now - start, 1)
        pct = cur * 100 / total if total else 0
        eta = (total - cur) / speed if speed else 0
        await edit(
            status,
            f"📤 <b>Uploading to channel</b> {label}\n"
            f"┠ <code>{html.escape(name)}</code>\n"
            f"┠ {bar(pct)} {pct:.1f}%\n"
            f"┠ {hs(cur)} / {hs(total)}\n"
            f"┠ <b>Speed:</b> {hs(speed)}/s\n"
            f"┖ <b>ETA:</b> {hms(eta)}",
        )

    return cb


async def with_retry(fn):
    for _ in range(5):
        try:
            return await fn()
        except FloodWait as e:
            LOGGER.warning("FloodWait: sleeping %ss", e.value)
            await asyncio.sleep(e.value + 1)
    raise RuntimeError("Telegram FloodWait: gave up after 5 retries")


async def send_media(path, kind, progress):
    sender = _USER or _BOT
    chat, path_s = _dump_id(), str(path)
    if kind == "photo" and path.suffix.lower() in PHOTO_SEND_EXT and path.stat().st_size <= PHOTO_MAX:
        return await with_retry(lambda: sender.send_photo(chat, path_s, progress=progress))
    if kind == "video":
        return await with_retry(lambda: sender.send_video(
            chat, path_s, supports_streaming=True, progress=progress))
    return await with_retry(lambda: sender.send_document(chat, path_s, progress=progress))


class Poster:
    """Posts to the dump channel: Post No / Link / Photos:- ... / Videos:- ... / Done✅"""

    TITLES = {"photo": "Photos:-", "video": "Videos:-", "file": "Files:-"}

    def __init__(self, url, post_no):
        self.url, self.post_no = url, post_no
        self.header = None
        self.section = None

    async def _text(self, text):
        sender = _USER or _BOT
        msg = await with_retry(lambda: sender.send_message(_dump_id(), text))
        await asyncio.sleep(SEND_DELAY)
        return msg

    async def post(self, kind, path, status, idx, total):
        if self.header is None:
            lines = []
            if self.post_no:
                lines.append(f"Post No:- {self.post_no}")
            lines.append(f"Link:- {self.url}")
            self.header = await self._text("\n".join(lines))
        if self.section != kind:
            self.section = kind
            await self._text(self.TITLES[kind])

        limit = SPLIT_USER if _USER else SPLIT_BOT
        if path.stat().st_size <= limit:
            await send_media(path, kind, make_progress(status, f"[{idx}/{total}]", path.name))
            await asyncio.sleep(SEND_DELAY)
            return
        await edit(status, f"✂️ <b>Splitting</b> {hs(path.stat().st_size)} file into parts...")
        parts = await asyncio.to_thread(split_file, path, limit)
        for i, part in enumerate(parts, 1):
            label = f"[{idx}/{total}] part {i}/{len(parts)}"
            await send_media(part, "file", make_progress(status, label, part.name))
            part.unlink(missing_ok=True)
            await asyncio.sleep(SEND_DELAY)

    async def done(self):
        await self._text("Done✅")


# ======================================================================
#  one link = one task
# ======================================================================
def _workroot():
    return Path.cwd() / "downloads" / "terabox"


async def process(message, url, post_no, n=1, count=1):
    global _LOCK
    if _LOCK is None:
        _LOCK = asyncio.Semaphore(1)  # one link at a time, the rest wait
    tag = f" [{n}/{count}]" if count > 1 else ""
    status = await message.reply_text(
        f"🔎 <b>Terabox link detected</b>{tag}\n┖ Waiting in queue...",
        quote=True, reply_markup=CANCEL_KB,
    )
    key = (status.chat.id, status.id)
    MARKUPS[key] = CANCEL_KB
    TASKS[key] = asyncio.current_task()
    workdir = _workroot() / uuid.uuid4().hex[:8]
    workdir.mkdir(parents=True, exist_ok=True)
    children, final_text = [], None
    try:
        async with _LOCK:
            await edit(status, "🔎 <b>Fetching file list...</b>")
            items = await asyncio.to_thread(resolve, url)
            for it in items:
                it["kind"] = classify(it["name"])
            order = {"photo": 0, "video": 1, "file": 2}
            items.sort(key=lambda i: order[i["kind"]])  # photos first, then videos

            files = [{"name": it["name"], "state": "queued", "done": 0,
                      "total": it.get("size") or 0, "speed": 0, "path": None, "err": ""}
                     for it in items]
            sem = asyncio.Semaphore(MAX_PARALLEL)

            async def dl_one(i, it):
                async with sem:
                    f = files[i]
                    f["state"] = "downloading"

                    def report(done, total, speed, name=None):
                        f["done"], f["speed"] = done, speed
                        if total:
                            f["total"] = total
                        if name and not f["name"]:
                            f["name"] = name

                    try:
                        path = await download(it, workdir / str(i), report)
                        f.update(state="done", path=path, done=path.stat().st_size, speed=0)
                    except Exception as e:
                        LOGGER.exception("Terabox download %s/%s failed", i + 1, len(items))
                        f.update(state="failed", err=str(e), speed=0)

            async def render_loop():
                while True:
                    await edit(status, render_downloads(files))
                    await asyncio.sleep(INTERVAL)

            # 1) download everything in parallel
            children = [asyncio.create_task(dl_one(i, it)) for i, it in enumerate(items)]
            renderer = asyncio.create_task(render_loop())
            try:
                await asyncio.gather(*children)
            finally:
                renderer.cancel()
                await asyncio.gather(renderer, return_exceptions=True)

            # 2) upload one by one
            poster = Poster(url, post_no)
            failed = sum(f["state"] == "failed" for f in files)
            last_err = next((f["err"] for f in files if f["err"]), "")
            for i, f in enumerate(files):
                if f["state"] != "done":
                    continue
                try:
                    await poster.post(items[i]["kind"], f["path"], status, i + 1, len(items))
                except Exception as e:
                    failed += 1
                    last_err = str(e)
                    LOGGER.exception("Terabox upload %s/%s failed", i + 1, len(items))
                finally:
                    shutil.rmtree(workdir / str(i), ignore_errors=True)  # free disk right away

            link = getattr(poster.header, "link", "") if poster.header else ""
            if failed == 0:
                await poster.done()
                final_text = f"✅ <b>Done</b>: {len(items)} file(s) posted\n┖ {link}"
            else:
                final_text = (
                    f"⚠️ <b>Finished with errors</b>\n┠ {failed} of {len(items)} failed\n"
                    f"┠ \"Done✅\" was not posted. {link}\n"
                    f"┖ <b>Last error:</b> {html.escape(last_err)[:250]}"
                )
    except asyncio.CancelledError:
        final_text = ("🚫 <b>Cancelled</b>\n┖ Local files deleted. "
                      "Anything already posted to the channel stays there.")
    except Exception as e:
        LOGGER.exception("Terabox task failed")
        final_text = f"❌ <b>Failed</b>\n┖ {html.escape(str(e))[:300]}"
    finally:
        for t in children:
            t.cancel()
        if children:
            await asyncio.gather(*children, return_exceptions=True)
        TASKS.pop(key, None)
        MARKUPS.pop(key, None)  # the Cancel button disappears with the next edit
        shutil.rmtree(workdir, ignore_errors=True)
    if final_text:
        await edit(status, final_text)


# ======================================================================
#  Telegram handlers
# ======================================================================
def _collect_links(message):
    """(urls, post_no) from the message itself and, for commands, the message it replies to."""
    msgs = [message]
    if message.reply_to_message:
        msgs.append(message.reply_to_message)
    urls, post_no = [], None
    for m in msgs:
        text = m.text or m.caption or ""
        hidden = [e.url for e in (m.entities or m.caption_entities or [])
                  if e.type == MessageEntityType.TEXT_LINK and e.url]
        for u in extract_urls(text, hidden):
            if u not in urls:
                urls.append(u)
        post_no = post_no or parse_post_no(re.sub(r"^/\w+(@\w+)?", "", text))
    return urls[:10], post_no


async def _start_tasks(message, urls, post_no):
    for n, url in enumerate(urls, 1):
        asyncio.create_task(process(message, url, post_no, n, len(urls)))


async def _tb_command(client, message):
    if not _is_allowed(message.from_user):
        return
    urls, post_no = _collect_links(message)
    if not urls:
        await message.reply_text(
            "Usage: <code>/tb 260 https://terabox.com/s/...</code>\n"
            "(or reply to a message that contains Terabox links)", quote=True)
        return
    await _start_tasks(message, urls, post_no)


async def _tb_auto(client, message):
    text = message.text or message.caption or ""
    if text.startswith("/") or not _is_allowed(message.from_user):
        return
    urls, post_no = _collect_links(message)
    if urls:
        await _start_tasks(message, urls, post_no)


async def _tb_cancel_cmd(client, message):
    if not _is_allowed(message.from_user):
        return
    mine = [t for (chat, _), t in TASKS.items() if chat == message.chat.id and not t.done()]
    for t in mine:
        t.cancel()
    await message.reply_text(f"Cancelling {len(mine)} Terabox task(s)..." if mine else "No Terabox task is running.")


async def _tb_cancel_btn(client, query):
    if not _is_allowed(query.from_user):
        await query.answer("Not allowed.", show_alert=True)
        return
    msg = query.message
    task = TASKS.get((msg.chat.id, msg.id)) if msg else None
    if task and not task.done():
        await query.answer("Cancelling...")
        task.cancel()
    else:
        await query.answer("Nothing to cancel (already finished).", show_alert=True)


def register_terabox(bot_client, user_client=None):
    """Call once at startup with the bot client (and optionally the premium user client)."""
    global _BOT, _USER
    _BOT, _USER = bot_client, user_client
    bot_client.add_handler(MessageHandler(_tb_command, filters.command(["tb", "terabox"])), group=5)
    bot_client.add_handler(MessageHandler(_tb_cancel_cmd, filters.command(["tbcancel"])), group=5)
    bot_client.add_handler(CallbackQueryHandler(_tb_cancel_btn, filters.regex(r"^tbx_cancel$")), group=5)
    if _env("TERABOX_AUTO", "true").lower() != "false":
        bot_client.add_handler(
            MessageHandler(_tb_auto, filters.private & (filters.text | filters.caption)), group=6)
    if not shutil.which("ffmpeg"):
        LOGGER.warning("Terabox: ffmpeg not found, HLS videos will fail")
    if not _env("TERABOX_DUMP_CHAT_ID"):
        LOGGER.warning("Terabox: TERABOX_DUMP_CHAT_ID is not set")
    LOGGER.info("Terabox plugin loaded")
