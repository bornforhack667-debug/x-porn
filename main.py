# ============================================================
# X-PORN - SCRAPER + LECTEUR (BEEG.COM)
# Version 30 : scraper multi-sources + traversée du cache
# ============================================================

from flask import (Flask, render_template_string, request, Response, abort,
                   send_from_directory, jsonify, session, redirect, g)
from bs4 import BeautifulSoup
from urllib.parse import urljoin, quote, urlparse, urlencode
from functools import wraps
import requests
import re
import time
import os
import base64
import shutil
import unicodedata
import concurrent.futures
import hashlib
import hmac
import secrets
import sqlite3
import subprocess
import threading

# --- Vérification des dépendances ---
try:
    from selenium import webdriver
    from selenium.webdriver.chrome.options import Options
    from selenium.webdriver.chrome.service import Service
    from selenium.webdriver.common.by import By
    from selenium.webdriver.support.ui import WebDriverWait
    from selenium.webdriver.support import expected_conditions as EC
    from webdriver_manager.chrome import ChromeDriverManager
except ImportError:
    print("Installation des dépendances Selenium...")
    os.system("pip install selenium webdriver-manager")
    from selenium import webdriver
    from selenium.webdriver.chrome.options import Options
    from selenium.webdriver.chrome.service import Service
    from selenium.webdriver.common.by import By
    from selenium.webdriver.support.ui import WebDriverWait
    from selenium.webdriver.support import expected_conditions as EC
    from webdriver_manager.chrome import ChromeDriverManager

app = Flask(__name__)

CACHE_DIR = "cache_img"
VIDEO_CACHE_DIR = "videos_cache"
UPLOAD_DIR = "videos_import"
UPLOAD_THUMB_DIR = os.path.join(UPLOAD_DIR, "thumbs")
for d in (CACHE_DIR, VIDEO_CACHE_DIR, "logo", UPLOAD_DIR, UPLOAD_THUMB_DIR):
    if not os.path.exists(d):
        os.makedirs(d)

ALLOWED_UPLOAD_EXT = {".mp4", ".webm", ".m4v", ".mov", ".mkv"}

DB_FILE = "xporn_cache.db"
USERS_DB = "users.db"
LOG_FILE = "comptes.txt"
SECRET_FILE = "secret.key"
DB_TIMEOUT = 30

db_write_lock = threading.Lock()
users_write_lock = threading.Lock()
log_lock = threading.Lock()

TARGET_BASE = "https://beeg.com"
TARGET_URL = "https://beeg.com/"

STORE_BASE = "https://store.externulls.com"
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"

HAS_FFMPEG = shutil.which("ffmpeg") is not None

DISCORD_URL = "https://discord.gg/cdcleak"

SPECIAL_QUERIES = {"trending", "new", "popular"}
FTS_OK = False

PAGE_HREF_RE = re.compile(r'/([A-Za-z0-9]{2,40})$')
VIDEO_PATH_RE = re.compile(r'/-?\d{6,}$')
USERNAME_RE = re.compile(r'[A-Za-z0-9_.-]{3,20}')

SCRAPE_TARGET = 100
SCRAPE_MAX_PAGES = 200
SCRAPE_SCROLL_ROUNDS = 3

# Sources visitées à tour de rôle : l'accueil puis des recherches par thème.
SCRAPE_SEEDS = [
    ("home", None),
    ("search", "métisse"),
    ("search", "amateur"),
    ("search", "anal"),
    ("search", "blonde"),
    ("search", "brune"),
    ("search", "milf"),
    ("search", "français"),
    ("search", "latina"),
    ("search", "asiatique"),
    ("search", "gros seins"),
    ("search", "gros cul"),
    ("search", "compilation"),
    ("search", "new"),
    ("search", "trending"),
    ("search", "popular"),
]

# --- Administrateurs (par clef de compte) ---
ADMIN_KEYS = {"xprn-421708"} | {
    k.strip() for k in (os.environ.get("ADMIN_KEYS") or "").split(",") if k.strip()
}

# --- OAuth Discord (facultatif) ---
DISCORD_CLIENT_ID = (os.environ.get("DISCORD_CLIENT_ID") or "").strip()
DISCORD_CLIENT_SECRET = (os.environ.get("DISCORD_CLIENT_SECRET") or "").strip()
DISCORD_REDIRECT_URI = (os.environ.get("DISCORD_REDIRECT_URI") or "").strip() \
    or "http://127.0.0.1:5000/auth/discord/callback"
DISCORD_ENABLED = bool(DISCORD_CLIENT_ID and DISCORD_CLIENT_SECRET)

# --- Clé de session persistante ---
def load_secret_key():
    if os.path.exists(SECRET_FILE):
        try:
            with open(SECRET_FILE, "r", encoding="utf-8") as f:
                k = f.read().strip()
            if len(k) >= 32:
                return k
        except OSError:
            pass
    k = secrets.token_hex(32)
    try:
        with open(SECRET_FILE, "w", encoding="utf-8") as f:
            f.write(k)
    except OSError:
        pass
    return k

app.secret_key = load_secret_key()
app.config.update(
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    PERMANENT_SESSION_LIFETIME=60 * 60 * 24 * 30,
    MAX_CONTENT_LENGTH=8 * 1024 * 1024 * 1024,
)

session_req = requests.Session()
session_req.headers.update({
    "User-Agent": UA,
    "Accept": "*/*",
    "Accept-Language": "fr-FR,fr;q=0.9,en-US;q=0.8,en;q=0.7",
    "Origin": TARGET_BASE,
    "Referer": TARGET_BASE + "/"
})

def normalize(s):
    """Minuscules, sans accents, ponctuation réduite : pour comparer les titres."""
    s = unicodedata.normalize("NFKD", s or "")
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    s = re.sub(r"[^a-z0-9]+", " ", s.lower())
    return " ".join(s.split())

def _strip_accents(s):
    s = unicodedata.normalize("NFKD", s or "")
    return "".join(c for c in s if not unicodedata.combining(c))

def is_video_link(url):
    if not url:
        return False
    path = urlparse(url).path.rstrip("/")
    return bool(VIDEO_PATH_RE.search(path))

def clean_link(url):
    p = urlparse(url or "")
    if not p.scheme or not p.netloc:
        return ""
    return f"{p.scheme}://{p.netloc}{p.path.rstrip('/')}"

def referer_for(video_id):
    return f"{TARGET_BASE}/-{video_id}"

def api_headers(video_id):
    return {
        "User-Agent": UA,
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "fr-FR,fr;q=0.9,en-US;q=0.8,en;q=0.7",
        "Origin": "https://beeg.com",
        "Referer": referer_for(video_id),
    }

def media_headers(video_id):
    h = api_headers(video_id)
    h["Accept"] = "*/*"
    return h

def is_media_host(u):
    host = (urlparse(u).hostname or "").lower()
    return host == "video.beeg.com" or host.endswith(".video.beeg.com")

media_session = requests.Session()

jobs_lock = threading.Lock()
active_jobs = {}

search_lock = threading.Lock()
search_jobs = {}

scrape_lock = threading.Lock()
scrape_state = {"state": "idle", "target": SCRAPE_TARGET, "imported": 0,
                "skipped": 0, "seed": "", "message": "", "ts": time.time()}

# ============================================================
# COMPTES UTILISATEURS
# ============================================================
def users_connect():
    conn = sqlite3.connect(USERS_DB, timeout=DB_TIMEOUT)
    conn.execute("PRAGMA busy_timeout = 30000")
    try:
        conn.execute("PRAGMA journal_mode = WAL")
    except sqlite3.DatabaseError:
        pass
    return conn

def init_users_db():
    with users_write_lock:
        conn = users_connect()
        conn.execute("""CREATE TABLE IF NOT EXISTS users (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            username TEXT UNIQUE NOT NULL,
            username_norm TEXT UNIQUE NOT NULL,
            account_key TEXT UNIQUE,
            salt TEXT,
            pwd_hash TEXT,
            provider TEXT NOT NULL DEFAULT 'local',
            discord_id TEXT UNIQUE,
            created_at REAL,
            last_login REAL,
            last_ip TEXT)""")
        conn.commit()
        conn.close()

def prepare_users_db():
    if not os.path.exists(USERS_DB):
        return
    try:
        conn = sqlite3.connect(USERS_DB, timeout=5)
        try:
            row = conn.execute("PRAGMA integrity_check").fetchone()
            ok = bool(row and row[0] == "ok")
        finally:
            conn.close()
        if ok:
            return
    except sqlite3.DatabaseError:
        pass
    stamp = int(time.time())
    for suffix in ("", "-wal", "-shm"):
        p = USERS_DB + suffix
        if os.path.exists(p):
            try:
                os.replace(p, f"{p}.corrupt-{stamp}")
            except OSError:
                pass
    print("[users] base de comptes corrompue, reconstruction (comptes perdus)")

def new_account_key(conn):
    """Génère une clef xprn-###### absente de la base."""
    for _ in range(500):
        key = "xprn-%06d" % secrets.randbelow(1000000)
        if not conn.execute("SELECT 1 FROM users WHERE account_key = ?", (key,)).fetchone():
            return key
    return None

def migrate_users_db():
    """Ajoute la colonne account_key et remplit les comptes existants (une seule fois)."""
    with users_write_lock:
        conn = users_connect()
        try:
            cols = [r[1] for r in conn.execute("PRAGMA table_info(users)").fetchall()]
            if "account_key" not in cols:
                conn.execute("ALTER TABLE users ADD COLUMN account_key TEXT")
                conn.commit()
            rows = conn.execute(
                "SELECT id FROM users WHERE account_key IS NULL OR account_key = ''").fetchall()
            for (uid,) in rows:
                key = new_account_key(conn)
                if not key:
                    key = "xprn-%06d" % secrets.randbelow(1000000)
                conn.execute("UPDATE users SET account_key = ? WHERE id = ?", (key, uid))
                conn.commit()
            conn.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_users_key ON users(account_key)")
            conn.commit()
            if rows:
                print(f"[users] {len(rows)} clef(s) de compte générée(s)")
        except sqlite3.DatabaseError as e:
            print(f"[users] migration impossible : {e}")
        finally:
            conn.close()

def hash_password(pwd, salt=None):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", pwd.encode("utf-8"), salt.encode("utf-8"), 120000).hex()
    return salt, digest

def get_user_by_id(uid):
    try:
        conn = users_connect()
        row = conn.execute("SELECT id, username, account_key, provider FROM users WHERE id = ?",
                           (uid,)).fetchone()
        conn.close()
    except sqlite3.Error:
        return None
    if not row:
        return None
    return {"id": row[0], "username": row[1], "account_key": row[2], "provider": row[3]}

def get_user_row_by_name(username):
    try:
        conn = users_connect()
        row = conn.execute(
            "SELECT id, username, salt, pwd_hash, provider, account_key FROM users WHERE username_norm = ?",
            (normalize(username),)).fetchone()
        conn.close()
    except sqlite3.Error:
        return None
    return row

def get_user_row_by_discord(discord_id):
    try:
        conn = users_connect()
        row = conn.execute(
            "SELECT id, username, provider FROM users WHERE discord_id = ?", (discord_id,)).fetchone()
        conn.close()
    except sqlite3.Error:
        return None
    return row

def create_local_user(username, pwd, ip):
    salt, digest = hash_password(pwd)
    now = time.time()
    with users_write_lock:
        conn = users_connect()
        key = new_account_key(conn)
        if not key:
            conn.close()
            return None, None
        try:
            cur = conn.execute(
                """INSERT INTO users (username, username_norm, account_key, salt, pwd_hash,
                                      provider, created_at, last_login, last_ip)
                   VALUES (?, ?, ?, ?, ?, 'local', ?, ?, ?)""",
                (username, normalize(username), key, salt, digest, now, now, ip))
            conn.commit()
            uid = cur.lastrowid
        except sqlite3.IntegrityError:
            conn.close()
            return None, None
        conn.close()
    return uid, key

def create_discord_user(discord_id, base_name, ip):
    now = time.time()
    with users_write_lock:
        conn = users_connect()
        candidate, i = base_name, 1
        while True:
            key = new_account_key(conn)
            if not key:
                conn.close()
                return None, None
            try:
                cur = conn.execute(
                    """INSERT INTO users (username, username_norm, account_key, provider,
                                          discord_id, created_at, last_login, last_ip)
                       VALUES (?, ?, ?, 'discord', ?, ?, ?, ?)""",
                    (candidate, normalize(candidate), key, discord_id, now, now, ip))
                conn.commit()
                uid = cur.lastrowid
                break
            except sqlite3.IntegrityError:
                i += 1
                candidate = f"{base_name[:17]}_{i}"
                if i > 50:
                    conn.close()
                    return None, None
        conn.close()
    return uid, key

def touch_login(uid, ip):
    try:
        with users_write_lock:
            conn = users_connect()
            conn.execute("UPDATE users SET last_login = ?, last_ip = ? WHERE id = ?", (time.time(), ip, uid))
            conn.commit()
            conn.close()
    except sqlite3.Error:
        pass

def count_users():
    try:
        conn = users_connect()
        n = conn.execute("SELECT count(*) FROM users").fetchone()[0]
        conn.close()
        return n
    except sqlite3.Error:
        return 0

# ============================================================
# JOURNAL DES COMPTES (fichier txt)
# ============================================================
def client_ip():
    fwd = request.headers.get("X-Forwarded-For", "")
    if fwd:
        return fwd.split(",")[0].strip()[:60]
    return (request.remote_addr or "?")[:60]

def log_event(action, username="-", extra=""):
    line = "{ts} | {action} | pseudo={pseudo} | ip={ip}".format(
        ts=time.strftime("%Y-%m-%d %H:%M:%S"), action=action,
        pseudo=username or "-", ip=client_ip())
    if extra:
        line += " | " + extra
    try:
        with log_lock:
            with open(LOG_FILE, "a", encoding="utf-8") as f:
                f.write(line + "\n")
    except OSError as e:
        print(f"[log] {e}")

# ============================================================
# SESSIONS / GARDES
# ============================================================
failed_logins = {}
failed_lock = threading.Lock()

def current_user():
    return getattr(g, "user", None)

def is_admin():
    u = current_user()
    return bool(u and (u.get("account_key") or "") in ADMIN_KEYS)

@app.before_request
def load_user():
    g.user = None
    uid = session.get("uid")
    if uid:
        u = get_user_by_id(uid)
        if u:
            g.user = u
        else:
            session.pop("uid", None)

def safe_next(value):
    value = (value or "").strip()
    if value.startswith("/") and not value.startswith("//"):
        return value
    return "/"

def login_required_html(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        if not current_user():
            nxt = request.full_path if request.query_string else request.path
            return redirect("/?next=" + quote(safe_next(nxt)))
        return f(*args, **kwargs)
    return wrapper

def login_required_api(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        if not current_user():
            return jsonify({"error": "auth", "items": [], "total": 0,
                            "searching": False, "people": [], "has_more": False}), 401
        return f(*args, **kwargs)
    return wrapper

def admin_required(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        if not current_user():
            nxt = request.full_path if request.query_string else request.path
            return redirect("/?next=" + quote(safe_next(nxt)))
        if not is_admin():
            content = "<div class='error'><h3>Accès réservé aux administrateurs</h3><p>Ta clef de compte n'est pas autorisée.</p></div>"
            return render_page("Accès refusé", content), 403
        return f(*args, **kwargs)
    return wrapper

def validate_credentials(username, pwd, pwd2=None, register=False):
    if not USERNAME_RE.fullmatch(username or ""):
        return "Pseudo : 3 à 20 caractères (lettres, chiffres, _ . -)."
    if not (4 <= len(pwd or "") <= 64):
        return "Mot de passe : 4 à 64 caractères."
    if register and pwd != pwd2:
        return "Les deux mots de passe ne correspondent pas."
    return ""

def too_many_attempts(ip):
    now = time.time()
    with failed_lock:
        tries = [t for t in failed_logins.get(ip, []) if now - t < 600]
        failed_logins[ip] = tries
        return len(tries) >= 8

def register_failure(ip):
    with failed_lock:
        failed_logins.setdefault(ip, []).append(time.time())

def render_page(title, content, **kw):
    kw.setdefault("query", "")
    kw.setdefault("searching", False)
    return render_template_string(BASE_HTML, title=title, content=content,
                                  user=current_user(), admin=is_admin(),
                                  discord_enabled=DISCORD_ENABLED, **kw)

# ============================================================
# BASE DE DONNÉES (cache + catégories + meta)
# ============================================================
def db_connect():
    conn = sqlite3.connect(DB_FILE, timeout=DB_TIMEOUT)
    conn.execute("PRAGMA busy_timeout = 30000")
    try:
        conn.execute("PRAGMA journal_mode = WAL")
    except sqlite3.DatabaseError:
        pass
    conn.execute("PRAGMA synchronous = NORMAL")
    return conn

def db_integrity_ok(path):
    try:
        conn = sqlite3.connect(path, timeout=5)
        try:
            row = conn.execute("PRAGMA integrity_check").fetchone()
            return bool(row and row[0] == "ok")
        finally:
            conn.close()
    except sqlite3.DatabaseError:
        return False

def prepare_db():
    if not os.path.exists(DB_FILE):
        return
    if db_integrity_ok(DB_FILE):
        return
    print("[db] base corrompue détectée")
    stamp = int(time.time())
    tmp = f"{DB_FILE}.recover-{stamp}"
    try:
        conn = sqlite3.connect(DB_FILE, timeout=10)
        try:
            conn.execute(f"VACUUM INTO '{tmp}'")
        finally:
            conn.close()
        if os.path.exists(tmp) and db_integrity_ok(tmp):
            for suffix in ("-wal", "-shm"):
                p = DB_FILE + suffix
                if os.path.exists(p):
                    os.remove(p)
            os.replace(tmp, DB_FILE)
            print("[db] récupération réussie")
            return
    except sqlite3.Error as e:
        print(f"[db] récupération impossible : {e}")
    if os.path.exists(tmp):
        try:
            os.remove(tmp)
        except OSError:
            pass
    for suffix in ("", "-wal", "-shm"):
        p = DB_FILE + suffix
        if os.path.exists(p):
            try:
                os.replace(p, f"{p}.corrupt-{stamp}")
            except OSError:
                pass
    print("[db] base mise de côté, reconstruction à zéro")

def init_db():
    with db_write_lock:
        conn = db_connect()
        c = conn.cursor()
        c.execute('''CREATE TABLE IF NOT EXISTS videos
                     (link TEXT PRIMARY KEY, title TEXT, thumb TEXT, source TEXT, title_norm TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS streams_hls
                     (video_id TEXT PRIMARY KEY, url TEXT, expires REAL)''')
        c.execute('''CREATE TABLE IF NOT EXISTS actors
                     (name_norm TEXT PRIMARY KEY, name TEXT, slug TEXT, thumb TEXT, kind TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS video_actors
                     (video_link TEXT, actor_norm TEXT, PRIMARY KEY (video_link, actor_norm))''')
        c.execute('''CREATE TABLE IF NOT EXISTS categories
                     (id INTEGER PRIMARY KEY AUTOINCREMENT,
                      slug TEXT UNIQUE NOT NULL,
                      name TEXT NOT NULL,
                      created_by TEXT,
                      created_at REAL)''')
        c.execute('''CREATE TABLE IF NOT EXISTS category_videos
                     (id INTEGER PRIMARY KEY AUTOINCREMENT,
                      category_id INTEGER NOT NULL,
                      link TEXT NOT NULL,
                      title TEXT,
                      thumb TEXT,
                      source TEXT,
                      added_at REAL)''')
        c.execute('CREATE INDEX IF NOT EXISTS idx_catvids ON category_videos(category_id)')
        c.execute('CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT)')
        conn.commit()
        conn.close()

prepare_users_db()
init_users_db()
migrate_users_db()
prepare_db()
init_db()

def meta_get(k, default=""):
    conn = db_connect()
    try:
        row = conn.execute("SELECT v FROM meta WHERE k = ?", (k,)).fetchone()
    except sqlite3.Error:
        row = None
    finally:
        conn.close()
    return row[0] if row else default

def meta_set(k, v):
    with db_write_lock:
        conn = db_connect()
        conn.execute("INSERT OR REPLACE INTO meta (k, v) VALUES (?, ?)", (k, str(v)))
        conn.commit()
        conn.close()

def get_scrape_cursor():
    try:
        return max(1, int(meta_get("scrape_page", "1")))
    except (TypeError, ValueError):
        return 1

def get_scrape_seed():
    try:
        return max(0, int(meta_get("scrape_seed", "0")))
    except (TypeError, ValueError):
        return 0

def build_seed_url(kind, term, page):
    if kind == "search":
        base = f"{TARGET_BASE}/search/{quote(term)}"
        return base if page == 1 else f"{base}?page={page}"
    return TARGET_URL if page == 1 else f"{TARGET_BASE}/?page={page}"

def count_cached_videos(query=None):
    conn = db_connect()
    c = conn.cursor()
    tokens = normalize(query).split() if query else []
    if tokens:
        where = " AND ".join("title_norm LIKE ?" for _ in tokens)
        c.execute(f"SELECT COUNT(*) FROM videos WHERE {where}", [f"%{t}%" for t in tokens])
    else:
        c.execute("SELECT COUNT(*) FROM videos")
    n = c.fetchone()[0]
    conn.close()
    return n

def get_cached_videos(query=None, limit=50, offset=0):
    conn = db_connect()
    c = conn.cursor()
    if query:
        c.execute("SELECT title, link, thumb, source FROM videos WHERE title LIKE ? LIMIT ? OFFSET ?",
                  (f"%{query}%", limit, offset))
    else:
        c.execute("SELECT title, link, thumb, source FROM videos LIMIT ? OFFSET ?", (limit, offset))
    rows = c.fetchall()
    conn.close()
    return [{"title": r[0], "link": r[1], "thumb": r[2], "source": r[3]} for r in rows]

def save_videos_to_cache(items):
    if not items:
        return
    with db_write_lock:
        conn = db_connect()
        c = conn.cursor()
        for item in items:
            c.execute("INSERT OR IGNORE INTO videos (link, title, thumb, source, title_norm) VALUES (?, ?, ?, ?, ?)",
                      (item['link'], item['title'], item['thumb'], item['source'], normalize(item['title'])))
        conn.commit()
        conn.close()

def video_exists(link):
    """Anti-doublon : déjà dans le cache ou dans une catégorie ?"""
    if not link:
        return True
    conn = db_connect()
    try:
        if conn.execute("SELECT 1 FROM videos WHERE link = ?", (link,)).fetchone():
            return True
        if conn.execute("SELECT 1 FROM category_videos WHERE link = ?", (link,)).fetchone():
            return True
    except sqlite3.Error:
        return False
    finally:
        conn.close()
    return False

def save_stream(video_id, url, expires):
    try:
        with db_write_lock:
            conn = db_connect()
            c = conn.cursor()
            c.execute("INSERT OR REPLACE INTO streams_hls (video_id, url, expires) VALUES (?, ?, ?)",
                      (video_id, url, expires))
            conn.commit()
            conn.close()
    except Exception as e:
        print(f"[db] save_stream {video_id} : {e}")

def get_cached_stream(video_id):
    try:
        conn = db_connect()
        c = conn.cursor()
        c.execute("SELECT url, expires FROM streams_hls WHERE video_id = ?", (video_id,))
        row = c.fetchone()
        conn.close()
        if not row:
            return None
        return {"url": row[0], "expires": row[1] or 0}
    except Exception as e:
        print(f"[db] get_cached_stream {video_id} : {e}")
        return None

# ============================================================
# CATÉGORIES
# ============================================================
def make_category_slug(conn, name):
    base = re.sub(r"[^a-z0-9]+", "-", normalize(name)).strip("-")[:40] or "categorie"
    slug, i = base, 1
    while conn.execute("SELECT 1 FROM categories WHERE slug = ?", (slug,)).fetchone():
        i += 1
        slug = f"{base}-{i}"
        if i > 500:
            slug = f"{base}-{secrets.token_hex(3)}"
            break
    return slug

def list_categories():
    conn = db_connect()
    try:
        rows = conn.execute("""SELECT c.id, c.slug, c.name, COUNT(cv.id)
                               FROM categories c
                               LEFT JOIN category_videos cv ON cv.category_id = c.id
                               GROUP BY c.id ORDER BY c.name COLLATE NOCASE""").fetchall()
    except sqlite3.Error:
        rows = []
    finally:
        conn.close()
    return [{"id": r[0], "slug": r[1], "name": r[2], "count": r[3]} for r in rows]

def count_categories():
    conn = db_connect()
    try:
        n = conn.execute("SELECT count(*) FROM categories").fetchone()[0]
    except sqlite3.Error:
        n = 0
    finally:
        conn.close()
    return n

def get_category_by_slug(slug):
    conn = db_connect()
    try:
        row = conn.execute("SELECT id, slug, name FROM categories WHERE slug = ?", (slug,)).fetchone()
    except sqlite3.Error:
        row = None
    finally:
        conn.close()
    if not row:
        return None
    return {"id": row[0], "slug": row[1], "name": row[2]}

def get_category_by_id(cid):
    conn = db_connect()
    try:
        row = conn.execute("SELECT id, slug, name FROM categories WHERE id = ?", (cid,)).fetchone()
    except sqlite3.Error:
        row = None
    finally:
        conn.close()
    if not row:
        return None
    return {"id": row[0], "slug": row[1], "name": row[2]}

def create_category(name, created_by):
    name = (name or "").strip()[:60]
    if len(name) < 2:
        return None
    with db_write_lock:
        conn = db_connect()
        slug = make_category_slug(conn, name)
        try:
            cur = conn.execute("INSERT INTO categories (slug, name, created_by, created_at) VALUES (?, ?, ?, ?)",
                               (slug, name, created_by, time.time()))
            conn.commit()
            cid = cur.lastrowid
        except sqlite3.IntegrityError:
            conn.close()
            return None
        conn.close()
    return cid

def delete_category(cid):
    with db_write_lock:
        conn = db_connect()
        conn.execute("DELETE FROM category_videos WHERE category_id = ?", (cid,))
        conn.execute("DELETE FROM categories WHERE id = ?", (cid,))
        conn.commit()
        conn.close()

def category_videos(cid, limit=500):
    conn = db_connect()
    try:
        rows = conn.execute("""SELECT id, link, title, thumb, source FROM category_videos
                               WHERE category_id = ? ORDER BY id DESC LIMIT ?""", (cid, limit)).fetchall()
    except sqlite3.Error:
        rows = []
    finally:
        conn.close()
    return [{"id": r[0], "link": r[1], "title": r[2], "thumb": r[3], "source": r[4]} for r in rows]

def add_category_video(cid, link, title, thumb, source):
    with db_write_lock:
        conn = db_connect()
        conn.execute("""INSERT INTO category_videos (category_id, link, title, thumb, source, added_at)
                        VALUES (?, ?, ?, ?, ?, ?)""",
                     (cid, link, (title or "")[:150], thumb or "", source, time.time()))
        conn.commit()
        conn.close()

def remove_category_video(cid, video_row_id):
    with db_write_lock:
        conn = db_connect()
        conn.execute("DELETE FROM category_videos WHERE id = ? AND category_id = ?", (video_row_id, cid))
        conn.commit()
        conn.close()

def fetch_link_metadata(raw_url):
    """Retourne (link, title, thumb) pour une vidéo beeg, ou None."""
    vid = get_video_id_from_url(raw_url)
    if not vid:
        return None
    link = f"{TARGET_BASE}/-{vid}"
    conn = db_connect()
    try:
        row = conn.execute("SELECT title, thumb FROM videos WHERE link = ?", (link,)).fetchone()
    except sqlite3.Error:
        row = None
    finally:
        conn.close()
    if row:
        return link, row[0], row[1]

    title, thumb = f"Vidéo {vid}", ""
    try:
        r = media_session.get(link, timeout=12)
        if r.status_code == 200:
            soup = BeautifulSoup(r.text, "lxml")
            og_t = soup.find("meta", property="og:title")
            og_i = soup.find("meta", property="og:image")
            if og_t and og_t.get("content"):
                title = clean_title(og_t["content"])[:100] or title
            if og_i and og_i.get("content"):
                thumb = og_i["content"]
    except Exception:
        pass
    return link, title, thumb

# ============================================================
# ACTEURS / TAGS
# ============================================================
def save_person(name, slug, thumb="", kind="actor"):
    name = (name or "").strip()
    if not name or not slug or len(name) < 3:
        return
    norm = normalize(name)
    if not norm:
        return
    try:
        with db_write_lock:
            conn = db_connect()
            c = conn.cursor()
            c.execute("INSERT OR IGNORE INTO actors (name_norm, name, slug, thumb, kind) VALUES (?, ?, ?, ?, ?)",
                      (norm, name[:80], slug, thumb, kind))
            conn.commit()
            conn.close()
    except Exception as e:
        print(f"[db] save_person {name} : {e}")

def find_people(query, limit=5):
    tokens = normalize(query).split()
    if not tokens:
        return []
    where = " AND ".join("name_norm LIKE ?" for _ in tokens)
    params = [f"%{t}%" for t in tokens]
    conn = db_connect()
    try:
        rows = conn.execute(
            f"SELECT name, name_norm, slug, thumb FROM actors WHERE {where} "
            f"ORDER BY (name_norm = ?) DESC, length(name_norm) ASC LIMIT ?",
            params + [normalize(query), limit]).fetchall()
    except sqlite3.Error:
        rows = []
    finally:
        conn.close()
    return [{"name": r[0], "norm": r[1], "slug": r[2], "thumb": r[3]} for r in rows]

def link_videos_to_person(links, person_norm):
    if not links:
        return
    try:
        with db_write_lock:
            conn = db_connect()
            c = conn.cursor()
            for link in links:
                c.execute("INSERT OR IGNORE INTO video_actors (video_link, actor_norm) VALUES (?, ?)",
                          (link, person_norm))
            conn.commit()
            conn.close()
    except Exception as e:
        print(f"[db] link_videos_to_person : {e}")

def count_person_videos(person_norm):
    conn = db_connect()
    try:
        n = conn.execute("SELECT count(*) FROM video_actors WHERE actor_norm = ?", (person_norm,)).fetchone()[0]
    except sqlite3.Error:
        n = 0
    finally:
        conn.close()
    return n

def videos_of_person(person_norm, limit=200):
    conn = db_connect()
    try:
        rows = conn.execute(
            """SELECT v.title, v.link, v.thumb, v.source
               FROM video_actors va JOIN videos v ON v.link = va.video_link
               WHERE va.actor_norm = ? LIMIT ?""", (person_norm, limit)).fetchall()
    except sqlite3.Error:
        rows = []
    finally:
        conn.close()
    return [{"title": r[0], "link": r[1], "thumb": r[2], "source": r[3]} for r in rows]

def guess_slug(query):
    words = re.findall(r"[A-Za-z0-9]+", query)
    if not words:
        return None
    return "".join(w[:1].upper() + w[1:] for w in words)

# ============================================================
# INDEX DE RECHERCHE (FTS5)
# ============================================================
def _reset_fts(c):
    for t in ("videos_ai", "videos_ad", "videos_au"):
        c.execute(f"DROP TRIGGER IF EXISTS {t}")
    c.execute("DROP TABLE IF EXISTS videos_fts")

def _build_search_schema(c, conn):
    cols = [r[1] for r in c.execute("PRAGMA table_info(videos)").fetchall()]
    if "title_norm" not in cols:
        c.execute("ALTER TABLE videos ADD COLUMN title_norm TEXT")
    todo = c.execute("SELECT rowid, title FROM videos WHERE title_norm IS NULL").fetchall()
    for rid, title in todo:
        c.execute("UPDATE videos SET title_norm = ? WHERE rowid = ?", (normalize(title), rid))
    conn.commit()

    c.execute("""CREATE VIRTUAL TABLE IF NOT EXISTS videos_fts USING fts5(
                   title_norm,
                   content='videos',
                   content_rowid='rowid',
                   tokenize="unicode61 remove_diacritics 2")""")
    c.execute("""CREATE TRIGGER IF NOT EXISTS videos_ai AFTER INSERT ON videos BEGIN
                   INSERT INTO videos_fts(rowid, title_norm) VALUES (new.rowid, new.title_norm);
                 END""")
    c.execute("""CREATE TRIGGER IF NOT EXISTS videos_ad AFTER DELETE ON videos BEGIN
                   INSERT INTO videos_fts(videos_fts, rowid, title_norm)
                   VALUES ('delete', old.rowid, old.title_norm);
                 END""")
    c.execute("""CREATE TRIGGER IF NOT EXISTS videos_au AFTER UPDATE ON videos BEGIN
                   INSERT INTO videos_fts(videos_fts, rowid, title_norm)
                   VALUES ('delete', old.rowid, old.title_norm);
                   INSERT INTO videos_fts(rowid, title_norm) VALUES (new.rowid, new.title_norm);
                 END""")
    conn.commit()

    if c.execute("SELECT count(*) FROM videos_fts").fetchone()[0] == 0:
        c.execute("INSERT INTO videos_fts(videos_fts) VALUES('rebuild')")
        conn.commit()

def ensure_search_schema():
    global FTS_OK
    with db_write_lock:
        conn = db_connect()
        c = conn.cursor()
        try:
            _build_search_schema(c, conn)
            FTS_OK = True
        except sqlite3.DatabaseError as e:
            print(f"[fts] index corrompu, reconstruction complète ({e})")
            try:
                _reset_fts(c)
                conn.commit()
                _build_search_schema(c, conn)
                FTS_OK = True
            except sqlite3.DatabaseError as e2:
                print(f"[fts] indisponible, repli LIKE : {e2}")
                FTS_OK = False
        finally:
            conn.close()

def cleanup_non_video_links():
    with db_write_lock:
        conn = db_connect()
        c = conn.cursor()
        rows = c.execute("SELECT link FROM videos").fetchall()
        removed = 0
        for (link,) in rows:
            if not is_video_link(link):
                c.execute("DELETE FROM videos WHERE link = ?", (link,))
                removed += 1
        c.execute("DELETE FROM video_actors WHERE video_link NOT IN (SELECT link FROM videos)")
        conn.commit()
        conn.close()
    if removed:
        print(f"[db] {removed} entrées non vidéo nettoyées")

def is_special_query(query):
    return normalize(query) in SPECIAL_QUERIES

def search_cached_videos(query, limit=50, offset=0):
    tokens = normalize(query).split()
    if not tokens:
        return get_cached_videos(limit=limit, offset=offset), count_cached_videos()

    if FTS_OK:
        expr = " ".join(f'"{t}"*' for t in tokens)
        conn = db_connect()
        c = conn.cursor()
        try:
            total = c.execute("SELECT count(*) FROM videos_fts WHERE videos_fts MATCH ?", (expr,)).fetchone()[0]
            rows = c.execute("""SELECT v.title, v.link, v.thumb, v.source
                                FROM videos_fts JOIN videos v ON v.rowid = videos_fts.rowid
                                WHERE videos_fts MATCH ?
                                ORDER BY rank LIMIT ? OFFSET ?""",
                             (expr, limit, offset)).fetchall()
        except sqlite3.Error as e:
            print(f"[fts] requête échouée ({e}), repli LIKE")
            total, rows = None, None
        finally:
            conn.close()
        if rows is not None:
            return [{"title": r[0], "link": r[1], "thumb": r[2], "source": r[3]} for r in rows], total

    conn = db_connect()
    c = conn.cursor()
    where = " AND ".join("title_norm LIKE ?" for _ in tokens)
    params = [f"%{t}%" for t in tokens]
    total = c.execute(f"SELECT count(*) FROM videos WHERE {where}", params).fetchone()[0]
    rows = c.execute(f"SELECT title, link, thumb, source FROM videos WHERE {where} LIMIT ? OFFSET ?",
                     params + [limit, offset]).fetchall()
    conn.close()
    return [{"title": r[0], "link": r[1], "thumb": r[2], "source": r[3]} for r in rows], total

def search_all(query, limit=200):
    results, seen = [], set()
    for person in find_people(query):
        for v in videos_of_person(person["norm"], limit=limit):
            if v["link"] not in seen:
                seen.add(v["link"])
                results.append(v)
    titles, _ = search_cached_videos(query, limit=limit, offset=0)
    for v in titles:
        if v["link"] not in seen:
            seen.add(v["link"])
            results.append(v)
    return results[:limit], len(results)

# ============================================================
# TRAVAUX DE RECHERCHE EN ARRIÈRE-PLAN
# ============================================================
def prune_jobs():
    now = time.time()
    with jobs_lock:
        for k in [k for k, v in active_jobs.items() if now - v.get("ts", now) > 3600]:
            active_jobs.pop(k, None)
    with search_lock:
        for k in [k for k, v in search_jobs.items()
                  if v.get("state") == "done" and now - v.get("ts", now) > 600]:
            search_jobs.pop(k, None)

def start_search_job(query):
    with search_lock:
        job = search_jobs.get(query)
        if job and job["state"] == "running":
            return
        search_jobs[query] = {"state": "running", "ts": time.time()}
    threading.Thread(target=search_worker, args=(query,), daemon=True).start()

def search_worker(query):
    try:
        people = find_people(query)
        for person in people:
            scrape_person(person["slug"], person["norm"])

        if not people:
            slug = guess_slug(query)
            if slug:
                items = scrape_and_save(actor_slug=slug)
                if items:
                    norm = normalize(query)
                    link_videos_to_person([i["link"] for i in items], norm)
                    save_person(query, slug)
                    print(f"[acteur] {query} -> /{slug} : {len(items)} vidéos")

        empty, page = 0, 1
        while page <= 4 and empty < 2:
            before = count_cached_videos()
            scrape_and_save(query=query, page=page)
            empty = 0 if count_cached_videos() > before else empty + 1
            page += 1
    finally:
        with search_lock:
            search_jobs[query] = {"state": "done", "ts": time.time()}

def scrape_person(slug, person_norm):
    page = 1
    while page <= 4:
        before = count_person_videos(person_norm)
        items = scrape_and_save(actor_slug=slug, page=page)
        if not items:
            break
        link_videos_to_person([i["link"] for i in items], person_norm)
        if count_person_videos(person_norm) == before:
            break
        page += 1

try:
    ensure_search_schema()
except sqlite3.DatabaseError as e:
    print(f"[fts] échec au démarrage : {e}")
    FTS_OK = False

try:
    cleanup_non_video_links()
except sqlite3.DatabaseError as e:
    print(f"[db] cleanup ignoré : {e}")

# ============================================================
# SCRAPING
# ============================================================
def get_driver():
    chrome_options = Options()
    chrome_options.add_argument("--headless=new")
    chrome_options.add_argument("--no-sandbox")
    chrome_options.add_argument("--disable-dev-shm-usage")
    chrome_options.add_argument("--disable-gpu")
    chrome_options.add_argument("--window-size=1920,1080")
    chrome_options.add_argument("--disable-blink-features=AutomationControlled")
    chrome_options.add_experimental_option("excludeSwitches", ["enable-automation"])
    chrome_options.add_experimental_option('useAutomationExtension', False)
    chrome_options.add_argument(f"user-agent={UA}")

    service = Service(ChromeDriverManager().install())
    driver = webdriver.Chrome(service=service, options=chrome_options)
    driver.execute_script("Object.defineProperty(navigator, 'webdriver', {get: () => undefined})")
    return driver

def clean_title(text):
    return re.sub(r'<[^>]+>', '', text or '').strip()

def process_single_link(a_tag):
    try:
        href = a_tag.get('href')
        if not href or any(x in href.lower() for x in ['javascript:', 'mailto:', '#', 'login', 'register', 'terms', 'privacy', 'dmca', 'contact', 'categories', 'telegram', 'twitter', 'instagram']):
            return None
        if not is_video_link(urljoin(TARGET_BASE, href)):
            return None
        img = a_tag.find('img')
        thumb = ""
        if img:
            thumb = img.get('data-src') or img.get('src') or img.get('data-original') or ""
            if not thumb and img.get('srcset'):
                thumb = img.get('srcset').split(' ')[0]
            if thumb and thumb.startswith("//"):
                thumb = "https:" + thumb
        if not thumb or thumb.endswith('.svg') or 'icon' in thumb.lower() or 'logo' in thumb.lower():
            return None
        link = urljoin(TARGET_BASE, href)
        title = ""
        if img and img.get('alt'):
            title = clean_title(img.get('alt'))
        if not title:
            title_el = a_tag.find(['h2', 'h3', 'h4', 'span', 'div'], class_=re.compile(r'title|name|heading|video', re.I))
            if title_el:
                title = clean_title(title_el.get_text(strip=True))
        if not title:
            title = clean_title(a_tag.get_text(strip=True))
        if not title or len(title) < 5:
            return None
        return {"title": title[:100], "link": link, "thumb": thumb, "source": "beeg"}
    except Exception:
        return None

def collect_people(soup):
    for a in soup.find_all('a', href=True):
        href = a.get('href') or ''
        m = PAGE_HREF_RE.search(href)
        if not m:
            continue
        img = a.find('img')
        if not img:
            continue
        src = img.get('data-src') or img.get('src') or ''
        if 'size_new=' not in src:
            continue
        name = clean_title(img.get('alt') or '') or clean_title(a.get_text(strip=True))
        if not name:
            continue
        kind = "tag" if 'size_new=64x64' in src else "actor"
        if src.startswith("//"):
            src = "https:" + src
        save_person(name, m.group(1), src, kind)

def _scrape_url(url, scroll_rounds=8, settle=3):
    """Charge une page et renvoie les cartes vidéo, sans rien enregistrer."""
    items = []
    driver = None
    try:
        driver = get_driver()
        driver.get(url)
        WebDriverWait(driver, 15).until(EC.presence_of_element_located((By.TAG_NAME, "body")))
        time.sleep(settle)
        last_height = driver.execute_script("return document.body.scrollHeight")
        for _ in range(scroll_rounds):
            driver.execute_script("window.scrollTo(0, document.body.scrollHeight);")
            time.sleep(1.5)
            new_height = driver.execute_script("return document.body.scrollHeight")
            if new_height == last_height:
                break
            last_height = new_height
        soup = BeautifulSoup(driver.page_source, "lxml")
        collect_people(soup)
        seen_links = set()
        with concurrent.futures.ThreadPoolExecutor(max_workers=20) as executor:
            results = executor.map(process_single_link, soup.find_all('a', href=True))
            for res in results:
                if res and res["link"] not in seen_links:
                    seen_links.add(res["link"])
                    items.append(res)
    except Exception as e:
        print(f"Erreur scraping: {e}")
    finally:
        if driver:
            driver.quit()
    return items

def scrape_and_save(query=None, page=1, actor_slug=None):
    if actor_slug:
        url = f"{TARGET_BASE}/{quote(actor_slug)}"
        if page > 1:
            url += f"?page={page}"
    elif query:
        url = f"{TARGET_BASE}/search/{quote(query)}"
        if page > 1:
            url += f"?page={page}"
    else:
        url = TARGET_URL if page == 1 else f"{TARGET_BASE}/?page={page}"

    items = _scrape_url(url)
    if items:
        save_videos_to_cache(items)
    return items

# --- Scraper administrateur (100 vidéos max, validées une à une) ---
def _bump_state(**kw):
    with scrape_lock:
        scrape_state.update(kw)
        scrape_state["ts"] = time.time()

def admin_scrape_worker(target=SCRAPE_TARGET):
    imported = 0
    skipped = 0
    pages_done = 0
    empty_pages = 0
    seen = set()
    seed_idx = get_scrape_seed()
    page = get_scrape_cursor()
    try:
        while imported < target and pages_done < SCRAPE_MAX_PAGES:
            if seed_idx >= len(SCRAPE_SEEDS):
                seed_idx = 0
                page = 1

            kind, term = SCRAPE_SEEDS[seed_idx]
            label = term if term else "accueil"
            _bump_state(seed=label)

            items = _scrape_url(build_seed_url(kind, term, page),
                                scroll_rounds=SCRAPE_SCROLL_ROUNDS, settle=2)
            pages_done += 1
            new_this_page = 0

            for item in items:
                if imported >= target:
                    break
                link = clean_link(item.get("link") or "")
                if not link or link in seen:
                    continue
                seen.add(link)

                # anti-doublon : déjà présent sur le site ?
                if video_exists(link):
                    skipped += 1
                    _bump_state(skipped=skipped)
                    continue

                vid = get_video_id_from_url(link)
                title = (item.get("title") or "").strip()
                thumb = item.get("thumb") or ""
                if not vid or not title or not thumb:
                    skipped += 1
                    _bump_state(skipped=skipped)
                    continue

                # validation : il faut que la lecture soit résolvable
                url, _ = resolve_playlist(vid, force=True)
                if not url:
                    skipped += 1
                    _bump_state(skipped=skipped)
                    continue

                save_videos_to_cache([{"title": title[:100], "link": link,
                                       "thumb": thumb, "source": "beeg"}])
                imported += 1
                new_this_page += 1
                _bump_state(imported=imported)

            if not items:
                # page réellement vide -> source suivante
                empty_pages += 1
                if empty_pages >= 2:
                    empty_pages = 0
                    seed_idx += 1
                    page = 1
                else:
                    page += 1
            else:
                empty_pages = 0
                if new_this_page:
                    page += 1
                else:
                    # page 100 % doublons : on saute pour sortir de la zone déjà en cache
                    page += 4

            meta_set("scrape_seed", seed_idx)
            meta_set("scrape_page", page)
    except Exception as e:
        print(f"[scrape admin] {e}")
        _bump_state(state="error", message=str(e))
        return

    if imported == 0:
        meta_set("scrape_page", 1)
    _bump_state(state="done")

# ============================================================
# RÉSOLUTION DU FLUX
# ============================================================
def b64e(s):
    return base64.urlsafe_b64encode(s.encode()).decode().rstrip("=")

def b64d(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4)).decode()

def get_video_id_from_url(page_url):
    path = urlparse(page_url).path.rstrip("/")
    match = re.search(r'/-?0*(\d+)$', path)
    if match:
        return match.group(1)
    return None

def find_local(video_id):
    if not video_id:
        return None
    pattern = re.compile(rf'^{re.escape(video_id)}(?:_\d+)?\.mp4$')
    try:
        for f in sorted(os.listdir(VIDEO_CACHE_DIR), reverse=True):
            if f.startswith("temp_") or not pattern.match(f):
                continue
            p = os.path.join(VIDEO_CACHE_DIR, f)
            if os.path.getsize(p) > 102400:
                return f
    except OSError:
        pass
    return None

def resolve_playlist(video_id, force=False):
    now = time.time()
    if not force:
        row = get_cached_stream(video_id)
        if row and row["expires"] > now + 20:
            return row["url"], row["expires"]

    body = ""
    last_err = None
    for attempt in range(3):
        try:
            r = media_session.get(f"{STORE_BASE}/video/play_url/{video_id}",
                                  headers=api_headers(video_id), timeout=12)
            r.raise_for_status()
            body = r.text.strip().strip('"').strip()
            break
        except Exception as e:
            last_err = e
            time.sleep(1.5 * (attempt + 1))

    if not body:
        print(f"[resolve] {video_id} : {last_err}")
        return None, 0

    if body.lower().startswith("<"):
        print(f"[resolve] {video_id} : réponse invalide -> {body[:120]}")
        return None, 0

    master = body if body.startswith("http") else "https://video.beeg.com/" + body.lstrip("/")

    m = re.search(r'end=(\d+)', master)
    end = int(m.group(1)) if m else int(now + 300)
    expires = min(end, now + 3600)

    try:
        probe = media_session.get(master, headers=media_headers(video_id), timeout=12)
        txt = probe.text[:200]
        if probe.status_code not in (200, 206) or "#EXTM3U" not in txt:
            print(f"[resolve] {video_id} : playlist invalide ({probe.status_code}) -> {txt[:80]!r}")
            return None, 0
    except Exception as e:
        print(f"[resolve] {video_id} sonde : {e}")
        return None, 0

    save_stream(video_id, master, expires)
    return master, expires

def get_or_resolve(video_id, force=False):
    return resolve_playlist(video_id, force=force)

def is_avc_uri(uri):
    u = uri.lower()
    return "h265_" not in u and "hevc" not in u and "av1_" not in u

def rewrite_playlist(text, base_url, video_id):
    out = []
    for line in text.splitlines():
        s = line.strip()
        if not s:
            out.append("")
            continue
        if s.startswith("#"):
            if 'URI="' in s:
                s = re.sub(r'URI="([^"]+)"',
                           lambda m: 'URI="/stream/%s/f?u=%s"' % (video_id, b64e(urljoin(base_url, m.group(1)))),
                           s)
            out.append(s)
        else:
            out.append("/stream/%s/f?u=%s" % (video_id, b64e(urljoin(base_url, s))))
    return "\n".join(out)

def build_master(text, base_url, video_id):
    lines = [l.strip() for l in text.splitlines()]
    entries = []
    i = 0
    while i < len(lines):
        l = lines[i]
        if l.startswith("#EXT-X-STREAM-INF"):
            j = i + 1
            while j < len(lines) and (not lines[j] or lines[j].startswith("#")):
                j += 1
            if j < len(lines):
                entries.append((l, lines[j]))
            i = j + 1
        else:
            i += 1

    if not entries:
        return rewrite_playlist(text, base_url, video_id)

    kept = [(inf, u) for inf, u in entries if is_avc_uri(u)]
    if not kept:
        kept = entries

    out = ["#EXTM3U", "#EXT-X-VERSION:3", "#EXT-X-INDEPENDENT-SEGMENTS"]
    for inf, u in kept:
        out.append(inf)
        out.append("/stream/%s/f?u=%s" % (video_id, b64e(urljoin(base_url, u))))
    return "\n".join(out)

def best_variant(video_id, master_url):
    try:
        r = media_session.get(master_url, headers=media_headers(video_id), timeout=12)
        if r.status_code not in (200, 206):
            return None
        lines = [l.strip() for l in r.text.splitlines()]
        cands = []
        for i, l in enumerate(lines):
            if not l.startswith("#EXT-X-STREAM-INF"):
                continue
            j = i + 1
            while j < len(lines) and (not lines[j] or lines[j].startswith("#")):
                j += 1
            if j >= len(lines):
                continue
            m = re.search(r'BANDWIDTH=(\d+)', l)
            bw = int(m.group(1)) if m else 0
            cands.append((bw, lines[j]))
        if not cands:
            return master_url
        avc = [c for c in cands if is_avc_uri(c[1])] or cands
        avc.sort(key=lambda c: -c[0])
        return urljoin(master_url, avc[0][1])
    except Exception:
        return None

def start_job(video_id):
    def work():
        try:
            url, _ = resolve_playlist(video_id, force=True)
            with jobs_lock:
                if url:
                    active_jobs[video_id] = {"state": "ready", "message": "", "ts": time.time()}
                else:
                    active_jobs[video_id] = {"state": "error",
                                             "message": "Flux introuvable. Réessaie.",
                                             "ts": time.time()}
        except Exception as e:
            with jobs_lock:
                active_jobs[video_id] = {"state": "error", "message": f"Erreur : {e}", "ts": time.time()}
    threading.Thread(target=work, daemon=True).start()

def background_download(video_id):
    if not HAS_FFMPEG:
        return
    if find_local(video_id):
        return
    master, _ = get_or_resolve(video_id)
    if not master:
        return
    variant = best_variant(video_id, master)
    if not variant:
        return
    tmp = os.path.join(VIDEO_CACHE_DIR, f"temp_{video_id}.mp4")
    final_file = os.path.join(VIDEO_CACHE_DIR, f"{video_id}_1080.mp4")
    try:
        cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error", "-y",
               "-headers", f"Referer: {referer_for(video_id)}\r\nOrigin: https://beeg.com\r\n",
               "-i", variant, "-c", "copy", "-bsf:a", "aac_adtstoasc",
               "-movflags", "+faststart", tmp]
        subprocess.run(cmd, timeout=1800, check=True)
        if os.path.getsize(tmp) > 102400:
            os.replace(tmp, final_file)
    except Exception as e:
        print(f"[cache] {video_id} : {e}")
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass

# ============================================================
# PROXY & ROUTES
# ============================================================
@app.route("/proxy_img")
def proxy_img():
    target = request.args.get("url")
    if not target:
        abort(400)
    if not target.startswith(("http://", "https://")):
        abort(400)
    filename = hashlib.md5(target.encode()).hexdigest() + ".jpg"
    filepath = os.path.join(CACHE_DIR, filename)
    if os.path.exists(filepath):
        return send_from_directory(CACHE_DIR, filename)
    try:
        r = session_req.get(target, stream=True, timeout=10)
        r.raise_for_status()
        with open(filepath, 'wb') as f:
            for chunk in r.iter_content(chunk_size=8192):
                f.write(chunk)
        return send_from_directory(CACHE_DIR, filename)
    except Exception:
        abort(404)

@app.route('/logo/<path:filename>')
def serve_logo(filename):
    # Résolution insensible aux accents : categories.png -> catégories.png
    base = os.path.join('logo', filename)
    if not os.path.exists(base):
        wanted = _strip_accents(filename).lower()
        try:
            for f in os.listdir('logo'):
                if _strip_accents(f).lower() == wanted:
                    filename = f
                    break
        except OSError:
            pass
    return send_from_directory('logo', filename)

@app.route("/media/<path:filename>")
@login_required_html
def serve_media(filename):
    return send_from_directory(UPLOAD_DIR, filename, conditional=True)

@app.route("/api/load_more")
@login_required_api
def api_load_more():
    try:
        page = max(1, int(request.args.get("page", 1)))
    except (TypeError, ValueError):
        page = 1
    query = request.args.get("q", "").strip()
    page_size = 50

    if is_special_query(query):
        query = ""

    if not query:
        need = page * page_size
        if count_cached_videos() < need:
            for attempt in range(3):
                before = count_cached_videos()
                scrape_and_save(page=page + attempt)
                if count_cached_videos() == before:
                    break
        offset = (page - 1) * page_size
        items = get_cached_videos(limit=page_size, offset=offset)
        return jsonify({"items": items, "page": page, "has_more": len(items) == page_size})

    items, total = search_cached_videos(query, limit=page_size, offset=(page - 1) * page_size)
    return jsonify({"items": items, "page": page, "has_more": page * page_size < total})

@app.route("/api/search_more")
@login_required_api
def api_search_more():
    q = request.args.get("q", "").strip()
    try:
        size = int(request.args.get("size", 200))
    except (TypeError, ValueError):
        size = 200
    size = max(1, min(size, 500))
    if not q:
        return jsonify({"items": [], "total": 0, "searching": False, "people": []})
    items, total = search_all(q, limit=size)
    people = [{"name": p["name"], "thumb": p["thumb"]} for p in find_people(q)]
    with search_lock:
        searching = search_jobs.get(q, {}).get("state") == "running"
    return jsonify({"items": items, "total": total, "searching": searching, "people": people})

@app.route("/api/admin/scrape/status")
def api_admin_scrape_status():
    if not current_user() or not is_admin():
        return jsonify({"error": "auth"}), 401
    with scrape_lock:
        return jsonify(dict(scrape_state))

@app.route("/admin/scrape/start", methods=["POST"])
@admin_required
def admin_scrape_start():
    with scrape_lock:
        if scrape_state.get("state") == "running":
            return jsonify({"state": "running", "imported": scrape_state.get("imported", 0)}), 409
        scrape_state.update({"state": "running", "target": SCRAPE_TARGET, "imported": 0,
                             "skipped": 0, "seed": "", "message": "", "ts": time.time()})
    log_event("SCRAPE_START", current_user()["username"], f"cible={SCRAPE_TARGET}")
    threading.Thread(target=admin_scrape_worker, args=(SCRAPE_TARGET,), daemon=True).start()
    return jsonify({"state": "running"})

@app.route("/api/status/<video_id>")
@login_required_api
def api_status(video_id):
    prune_jobs()

    local = find_local(video_id)
    if local:
        return jsonify(state="ready", src=f"/local_video/{local}", ffmpeg=HAS_FFMPEG)

    now = time.time()
    row = get_cached_stream(video_id)
    if row and row["expires"] > now + 20:
        return jsonify(state="ready", src=f"/stream/{video_id}/master.m3u8", ffmpeg=HAS_FFMPEG)

    with jobs_lock:
        job = active_jobs.get(video_id)
        if job is None or job["state"] == "ready":
            active_jobs[video_id] = {"state": "pending", "message": "", "ts": now}
            spawn = True
        else:
            spawn = False
        job = dict(active_jobs.get(video_id, {"state": "pending", "message": ""}))

    if spawn:
        start_job(video_id)

    return jsonify(state=job["state"], message=job.get("message", ""), ffmpeg=HAS_FFMPEG)

@app.route("/api/retry/<video_id>")
@login_required_api
def api_retry(video_id):
    with jobs_lock:
        active_jobs[video_id] = {"state": "pending", "message": "", "ts": time.time()}
    start_job(video_id)
    return jsonify(state="pending")

@app.route("/api/debug/<video_id>")
@login_required_api
def api_debug(video_id):
    url, exp = resolve_playlist(video_id, force=True)
    if not url:
        return jsonify(ok=False, step="play_url", ffmpeg=HAS_FFMPEG,
                       message="Aucune playlist résolue")
    try:
        r = media_session.get(url, headers=media_headers(video_id), timeout=12)
        seg = None
        for line in r.text.splitlines():
            if line and not line.startswith("#"):
                seg = urljoin(url, line.strip())
                break
        seg_status = None
        if seg:
            try:
                sr = media_session.get(seg, headers={**media_headers(video_id), "Range": "bytes=0-1023"},
                                       timeout=12)
                seg_status = sr.status_code
            except Exception as e:
                seg_status = f"err {e}"
        return jsonify(ok=r.status_code in (200, 206), status=r.status_code, ffmpeg=HAS_FFMPEG,
                       url=url, expires=exp, first_segment=seg, segment_status=seg_status,
                       head=r.text[:400])
    except Exception as e:
        return jsonify(ok=False, step="fetch", url=url, message=str(e))

@app.route("/stream/<video_id>/master.m3u8")
def stream_master(video_id):
    url, _ = get_or_resolve(video_id)
    if not url:
        abort(404)
    try:
        r = media_session.get(url, headers=media_headers(video_id), timeout=15)
    except Exception:
        abort(502)
    if r.status_code not in (200, 206):
        abort(r.status_code)
    return Response(build_master(r.text, url, video_id),
                    mimetype="application/vnd.apple.mpegurl",
                    headers={"Cache-Control": "no-store"})

@app.route("/stream/<video_id>/f")
def stream_resource(video_id):
    try:
        upstream = b64d(request.args.get("u", ""))
    except Exception:
        abort(400)
    if not is_media_host(upstream):
        abort(404)

    headers = media_headers(video_id)
    rng = request.headers.get("Range")
    if rng:
        headers["Range"] = rng

    try:
        r = media_session.get(upstream, headers=headers, stream=True, timeout=20)
    except Exception:
        abort(502)
    if r.status_code not in (200, 206):
        print(f"[seg] {r.status_code} {upstream[:110]}")
        abort(r.status_code)

    ctype = r.headers.get("Content-Type", "")
    if "mpegurl" in ctype or upstream.split("?")[0].endswith(".m3u8"):
        text = r.text
        if "#EXT" in text:
            if "#EXT-X-STREAM-INF" in text:
                body = build_master(text, upstream, video_id)
            else:
                body = rewrite_playlist(text, upstream, video_id)
            return Response(body, mimetype="application/vnd.apple.mpegurl",
                            headers={"Cache-Control": "no-store"})

    out_headers = {"Content-Type": ctype or "video/mp2t"}
    for k in ("Content-Length", "Content-Range", "Accept-Ranges"):
        if k in r.headers:
            out_headers[k] = r.headers[k]
    return Response(r.iter_content(65536), status=r.status_code,
                    headers=out_headers, direct_passthrough=True)

@app.route("/stream/<video_id>.mp4")
def stream_remux(video_id):
    if not HAS_FFMPEG:
        abort(503)
    master, _ = get_or_resolve(video_id)
    if not master:
        abort(404)
    variant = best_variant(video_id, master)
    if not variant:
        abort(404)
    cmd = ["ffmpeg", "-hide_banner", "-loglevel", "error",
           "-headers", f"Referer: {referer_for(video_id)}\r\nOrigin: https://beeg.com\r\n",
           "-i", variant, "-c", "copy", "-bsf:a", "aac_adtstoasc",
           "-movflags", "frag_keyframe+empty_moov+default_base_moof",
           "-f", "mp4", "pipe:1"]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)

    def generate():
        try:
            while True:
                chunk = proc.stdout.read(65536)
                if not chunk:
                    break
                yield chunk
        finally:
            try:
                proc.stdout.close()
            except Exception:
                pass
            proc.terminate()

    return Response(generate(), mimetype="video/mp4", headers={"Cache-Control": "no-store"})

# ============================================================
# AUTHENTIFICATION
# ============================================================
@app.route("/auth/register", methods=["GET", "POST"])
def auth_register():
    if current_user():
        return redirect("/")
    next_url = safe_next(request.values.get("next"))

    if request.method == "GET":
        return render_page("Créer un compte", render_template_string(
            AUTH_HTML, error="", next_url=next_url, mode="register"))

    username = (request.form.get("username") or "").strip()
    pwd = request.form.get("password") or ""
    pwd2 = request.form.get("password2") or ""
    error = validate_credentials(username, pwd, pwd2, register=True)

    if not error:
        if get_user_row_by_name(username):
            error = "Ce pseudo est déjà pris."
        else:
            uid, key = create_local_user(username, pwd, client_ip())
            if uid:
                session["uid"] = uid
                session.permanent = True
                log_event("REGISTER", username, f"key={key} pwd={pwd}")
                log_event("LOGIN", username, f"key={key} pwd={pwd}")
                return redirect(next_url)
            error = "Impossible de créer le compte."

    log_event("REGISTER_FAIL", username or "-", f"pwd={pwd}")
    return render_page("Créer un compte", render_template_string(
        AUTH_HTML, error=error, next_url=next_url, mode="register"))

@app.route("/auth/login", methods=["GET", "POST"])
def auth_login():
    if current_user():
        return redirect("/")
    next_url = safe_next(request.values.get("next"))

    if request.method == "GET":
        return render_page("Connexion", render_template_string(
            AUTH_HTML, error="", next_url=next_url, mode="login"))

    username = (request.form.get("username") or "").strip()
    pwd = request.form.get("password") or ""
    ip = client_ip()

    if too_many_attempts(ip):
        error = "Trop de tentatives. Patiente 10 minutes."
    else:
        error = validate_credentials(username, pwd)
        if not error:
            row = get_user_row_by_name(username)
            if not row:
                error = "Pseudo ou mot de passe incorrect."
            elif row[4] != "local" or not row[3]:
                error = "Ce compte utilise Discord. Passe par le bouton Discord."
            else:
                _, digest = hash_password(pwd, row[2])
                if hmac.compare_digest(digest, row[3]):
                    session["uid"] = row[0]
                    session.permanent = True
                    touch_login(row[0], ip)
                    log_event("LOGIN", row[1], f"key={row[5]} pwd={pwd}")
                    return redirect(next_url)
                error = "Pseudo ou mot de passe incorrect."
        if error:
            register_failure(ip)

    log_event("LOGIN_FAIL", username or "-", f"pwd={pwd}")
    return render_page("Connexion", render_template_string(
        AUTH_HTML, error=error, next_url=next_url, mode="login"))

@app.route("/auth/logout")
def auth_logout():
    u = current_user()
    if u:
        log_event("LOGOUT", u["username"], f"key={u.get('account_key') or '-'}")
    session.clear()
    return redirect("/")

@app.route("/auth/discord")
def auth_discord():
    if not DISCORD_ENABLED:
        abort(404)
    state = secrets.token_urlsafe(24)
    session["oauth_state"] = state
    params = {
        "client_id": DISCORD_CLIENT_ID,
        "redirect_uri": DISCORD_REDIRECT_URI,
        "response_type": "code",
        "scope": "identify",
        "state": state,
        "prompt": "consent",
    }
    return redirect("https://discord.com/oauth2/authorize?" + urlencode(params))

@app.route("/auth/discord/callback")
def auth_discord_callback():
    if not DISCORD_ENABLED:
        abort(404)

    state = request.args.get("state", "")
    expected = session.pop("oauth_state", None)
    if not expected or not hmac.compare_digest(state, expected):
        return redirect("/?err=" + quote("Session Discord invalide, réessaie."))

    code = request.args.get("code", "")
    if not code:
        return redirect("/?err=" + quote("Autorisation Discord refusée."))

    ip = client_ip()
    try:
        token_r = requests.post(
            "https://discord.com/api/oauth2/token",
            data={
                "client_id": DISCORD_CLIENT_ID,
                "client_secret": DISCORD_CLIENT_SECRET,
                "grant_type": "authorization_code",
                "code": code,
                "redirect_uri": DISCORD_REDIRECT_URI,
            },
            headers={"Content-Type": "application/x-www-form-urlencoded"},
            timeout=15)
        token_r.raise_for_status()
        access_token = token_r.json().get("access_token")
        if not access_token:
            raise ValueError("token absent")

        me_r = requests.get("https://discord.com/api/users/@me",
                            headers={"Authorization": "Bearer " + access_token}, timeout=15)
        me_r.raise_for_status()
        me = me_r.json()
    except Exception as e:
        print(f"[discord] {e}")
        log_event("DISCORD_FAIL", "-", f"err={e}")
        return redirect("/?err=" + quote("Connexion Discord impossible."))

    discord_id = str(me.get("id") or "")
    if not discord_id:
        return redirect("/?err=" + quote("Profil Discord illisible."))

    row = get_user_row_by_discord(discord_id)
    if row:
        uid, username = row[0], row[1]
        touch_login(uid, ip)
        key = None
    else:
        raw = (me.get("global_name") or me.get("username") or "discord").strip()
        base = re.sub(r"[^A-Za-z0-9_.-]", "", raw)[:17] or "discord"
        if len(base) < 3:
            base = (base + "_discord")[:17]
        uid, key = create_discord_user(discord_id, base, ip)
        if not uid:
            return redirect("/?err=" + quote("Création du compte Discord impossible."))
        username = base

    session["uid"] = uid
    session.permanent = True
    log_event("LOGIN_DISCORD", username,
              f"discord={discord_id}" + (f" key={key}" if key else ""))
    return redirect("/")

# ============================================================
# CATÉGORIES : PAGES + ADMINISTRATION
# ============================================================
@app.route("/categories")
@login_required_html
def categories_page():
    cats = list_categories()
    err = request.args.get("err", "")
    content = render_template_string(CATEGORIES_HTML, categories=cats, error=err,
                                     admin=is_admin())
    return render_page("Catégories", content)

@app.route("/categories/<slug>")
@login_required_html
def category_page(slug):
    cat = get_category_by_slug(slug)
    if not cat:
        abort(404)
    vids = category_videos(cat["id"])
    err = request.args.get("err", "")
    content = render_template_string(CATEGORY_HTML, category=cat, videos=vids,
                                     all_categories=list_categories(), error=err,
                                     admin=is_admin())
    return render_page(cat["name"], content)

@app.route("/admin/category/create", methods=["POST"])
@admin_required
def admin_category_create():
    name = (request.form.get("name") or "").strip()
    if len(name) < 2:
        return redirect("/categories?err=" + quote("Nom de catégorie trop court."))
    cid = create_category(name, current_user()["account_key"])
    if not cid:
        return redirect("/categories?err=" + quote("Impossible de créer la catégorie."))
    cat = get_category_by_id(cid)
    log_event("CATEGORY_CREATE", current_user()["username"], f"key={current_user()['account_key']} nom={name}")
    return redirect(f"/categories/{cat['slug']}")

@app.route("/admin/category/<int:cid>/delete", methods=["POST"])
@admin_required
def admin_category_delete(cid):
    cat = get_category_by_id(cid)
    if not cat:
        abort(404)
    delete_category(cid)
    log_event("CATEGORY_DELETE", current_user()["username"], f"nom={cat['name']}")
    return redirect("/categories")

@app.route("/admin/category/add_link", methods=["POST"])
@admin_required
def admin_category_add_link():
    raw_url = (request.form.get("url") or "").strip()
    back = safe_next(request.form.get("back")) if request.form.get("back") else None
    try:
        cid = int(request.form.get("category_id") or 0)
    except ValueError:
        cid = 0
    cat = get_category_by_id(cid)
    if not cat:
        return redirect((back or "/categories") + "?err=" + quote("Catégorie invalide."))

    meta = fetch_link_metadata(raw_url)
    if not meta:
        return redirect(f"/categories/{cat['slug']}?err=" + quote("Lien de vidéo invalide."))
    link, title, thumb = meta
    custom = (request.form.get("title") or "").strip()
    if custom:
        title = custom[:150]
    add_category_video(cat["id"], link, title, thumb, "beeg")
    log_event("CATEGORY_ADD", current_user()["username"], f"cat={cat['name']} lien={link}")
    if back:
        return redirect(back)
    return redirect(f"/categories/{cat['slug']}")

@app.route("/admin/category/<int:cid>/upload", methods=["POST"])
@admin_required
def admin_category_upload(cid):
    cat = get_category_by_id(cid)
    if not cat:
        abort(404)
    f = request.files.get("video")
    if not f or not f.filename:
        return redirect(f"/categories/{cat['slug']}?err=" + quote("Aucun fichier sélectionné."))
    ext = os.path.splitext(f.filename)[1].lower()
    if ext not in ALLOWED_UPLOAD_EXT:
        return redirect(f"/categories/{cat['slug']}?err=" + quote(
            "Format non supporté (mp4, webm, m4v, mov, mkv)."))

    stored = secrets.token_hex(12) + ext
    path = os.path.join(UPLOAD_DIR, stored)
    try:
        f.save(path)
    except Exception as e:
        print(f"[upload] {e}")
        return redirect(f"/categories/{cat['slug']}?err=" + quote("Enregistrement impossible."))

    title = (request.form.get("title") or "").strip()
    if not title:
        title = os.path.splitext(os.path.basename(f.filename))[0][:100] or "Vidéo importée"

    thumb = ""
    if HAS_FFMPEG:
        tname = secrets.token_hex(12) + ".jpg"
        tpath = os.path.join(UPLOAD_THUMB_DIR, tname)
        try:
            subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-y",
                            "-ss", "1", "-i", path, "-frames:v", "1",
                            "-vf", "scale=640:-1", tpath], timeout=90, check=True)
            if os.path.exists(tpath) and os.path.getsize(tpath) > 500:
                thumb = "/media/thumbs/" + tname
        except Exception as e:
            print(f"[upload] miniature : {e}")

    add_category_video(cat["id"], "/media/" + stored, title, thumb, "upload")
    log_event("CATEGORY_UPLOAD", current_user()["username"],
              f"cat={cat['name']} fichier={stored} taille={os.path.getsize(path)}")
    return redirect(f"/categories/{cat['slug']}")

@app.route("/admin/category/<int:cid>/remove/<int:vid>", methods=["POST"])
@admin_required
def admin_category_remove(cid, vid):
    cat = get_category_by_id(cid)
    if not cat:
        abort(404)
    remove_category_video(cid, vid)
    return redirect(f"/categories/{cat['slug']}")

# ============================================================
# TEMPLATES
# ============================================================
BASE_HTML = """
<!DOCTYPE html>
<html lang="fr">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>{{ title }} - X-PORN</title>
<style>
  :root { --bg: #0a0a0a; --sidebar: #111; --card-bg: #181818; --accent: #e50914; --text: #fff; --text-muted: #aaa; }
  * { box-sizing: border-box; margin: 0; padding: 0; }
  body { background: var(--bg); color: var(--text); font-family: 'Segoe UI', sans-serif; display: flex; min-height: 100vh; }
  .sidebar { width: 250px; background: var(--sidebar); border-right: 1px solid #222; display: flex; flex-direction: column; padding: 20px 0; position: fixed; height: 100vh; z-index: 100; }
  .logo { font-size: 28px; font-weight: 900; color: var(--accent); text-align: center; margin-bottom: 30px; letter-spacing: 2px; }
  .logo span { color: #fff; }
  .nav-links { list-style: none; flex: 1; overflow-y: auto; }
  .nav-links li a { display: flex; align-items: center; gap: 15px; padding: 15px 25px; color: var(--text-muted); text-decoration: none; font-size: 16px; transition: 0.3s; border-left: 3px solid transparent; }
  .nav-links li a:hover, .nav-links li a.active { background: rgba(229, 9, 20, 0.1); color: #fff; border-left-color: var(--accent); }
  .nav-links li a img { width: 24px; height: 24px; object-fit: contain; filter: drop-shadow(0 0 5px rgba(229, 9, 20, 0.5)); }
  .user-box { padding: 15px 20px; border-top: 1px solid #222; display: flex; flex-direction: column; gap: 8px; }
  .user-name { font-size: 14px; font-weight: 700; color: #fff; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .user-name::before { content: '● '; color: #2ecc71; }
  .admin-badge { font-size: 10px; font-weight: 800; letter-spacing: 1px; color: #111; background: #f1c40f; padding: 3px 7px; border-radius: 3px; align-self: flex-start; }
  .key-label { font-size: 11px; color: #666; text-transform: uppercase; letter-spacing: 1px; }
  .key-value { font-family: 'Consolas', monospace; font-size: 14px; color: #9fb2ff; letter-spacing: 1px; }
  .key-copy { padding: 7px 10px; background: #1c1c1c; border: 1px solid #333; color: #ddd; border-radius: 4px; font-size: 11px; font-weight: 700; cursor: pointer; transition: 0.2s; }
  .key-copy:hover { background: var(--accent); border-color: var(--accent); color: #fff; }
  .key-copy.ok { background: #1e7d3f; border-color: #1e7d3f; color: #fff; }
  .logout, .login-link { font-size: 13px; color: var(--text-muted); text-decoration: none; }
  .logout:hover, .login-link:hover { color: var(--accent); }
  .main-content { margin-left: 250px; flex: 1; display: flex; flex-direction: column; }
  header { background: linear-gradient(to bottom, rgba(10,10,10,0.9) 0%, rgba(10,10,10,0) 100%); padding: 20px 40px; position: sticky; top: 0; z-index: 50; display: flex; justify-content: flex-end; }
  .search-form { display: flex; gap: 10px; width: 100%; max-width: 500px; }
  .search-form input { flex: 1; padding: 12px 20px; background: rgba(0,0,0,0.7); border: 1px solid #333; color: #fff; border-radius: 4px; font-size: 15px; outline: none; transition: 0.3s; }
  .search-form input:focus { border-color: var(--accent); background: #000; }
  .search-form button { padding: 12px 25px; background: var(--accent); color: #fff; border: none; border-radius: 4px; cursor: pointer; font-weight: bold; font-size: 15px; }
  .content-area { padding: 20px 40px 60px 40px; }
  .section-title { font-size: 22px; font-weight: 600; margin-bottom: 20px; color: #fff; display: flex; align-items: center; gap: 10px; }
  .section-title::before { content: ''; display: block; width: 4px; height: 24px; background: var(--accent); border-radius: 2px; }
  .result-count { font-size: 14px; color: var(--text-muted); font-weight: normal; }
  .search-status { font-size: 13px; color: var(--text-muted); margin-bottom: 15px; display: none; }
  .search-status.active { display: flex; align-items: center; gap: 8px; }
  .mini-spin { width: 13px; height: 13px; border: 2px solid rgba(229,9,20,0.25); border-top-color: var(--accent); border-radius: 50%; animation: spin 0.8s linear infinite; }
  .people-row { display: flex; flex-wrap: wrap; gap: 10px; margin-bottom: 20px; }
  .person-chip { display: flex; align-items: center; gap: 10px; padding: 6px 14px 6px 6px; background: var(--card-bg); border: 1px solid #2a2a2a; border-radius: 40px; font-size: 14px; color: #eee; }
  .person-chip img { width: 32px; height: 32px; border-radius: 50%; object-fit: cover; background: #222; }
  .person-chip.actor { border-color: rgba(229,9,20,0.6); }
  .grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(280px, 1fr)); gap: 20px; }
  .card { background: var(--card-bg); border-radius: 6px; overflow: hidden; transition: transform 0.3s, box-shadow 0.3s; position: relative; cursor: pointer; }
  .card:hover { transform: scale(1.05); box-shadow: 0 10px 20px rgba(229, 9, 20, 0.3); z-index: 10; }
  .card a { text-decoration: none; color: inherit; display: block; }
  .card img { width: 100%; height: 180px; object-fit: cover; display: block; background: #222; border-bottom: 2px solid transparent; transition: 0.3s; }
  .card:hover img { border-bottom-color: var(--accent); }
  .card .info { padding: 15px; }
  .card .title { font-size: 15px; font-weight: 600; color: #eee; display: block; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; margin-bottom: 5px; }
  .card .meta { font-size: 12px; color: var(--text-muted); display: flex; justify-content: flex-end; align-items: center; }
  .discord-banner { display: flex; align-items: center; gap: 16px; margin-bottom: 25px; padding: 14px 18px; border-radius: 8px; background: linear-gradient(90deg, rgba(88,101,242,0.22), rgba(229,9,20,0.18)); border: 1px solid rgba(88,101,242,0.55); box-shadow: 0 4px 18px rgba(0,0,0,0.45); animation: bannerIn 0.45s ease; }
  @keyframes bannerIn { from { opacity: 0; transform: translateY(-10px); } to { opacity: 1; transform: none; } }
  .discord-banner .discord-icon { width: 34px; height: 34px; flex-shrink: 0; }
  .discord-banner .discord-text { flex: 1; font-size: 15px; line-height: 1.45; color: #e8e8e8; }
  .discord-banner .discord-text strong { color: #fff; }
  .discord-banner .discord-text code { background: rgba(0,0,0,0.35); padding: 2px 6px; border-radius: 4px; color: #9fb2ff; font-size: 14px; }
  .discord-btn { padding: 10px 20px; background: #5865f2; color: #fff; border: none; border-radius: 5px; font-weight: bold; font-size: 14px; text-decoration: none; white-space: nowrap; transition: 0.25s; }
  .discord-btn:hover { background: #4752c4; transform: translateY(-1px); }
  .discord-close { background: transparent; border: none; color: var(--text-muted); font-size: 16px; cursor: pointer; padding: 4px 8px; }
  .discord-close:hover { color: #fff; }
  .player-container { max-width: 1200px; margin: 40px auto; padding: 0 20px; }
  .video-wrapper { position: relative; padding-bottom: 56.25%; height: 0; overflow: hidden; border-radius: 8px; background: #000; box-shadow: 0 10px 40px rgba(0,0,0,0.8); border: 1px solid #222; }
  .video-wrapper video { position: absolute; top: 0; left: 0; width: 100%; height: 100%; background: #000; }
  .video-title { font-size: 28px; margin: 20px 0 10px 0; color: #fff; }
  .video-meta { color: var(--text-muted); font-size: 14px; margin-bottom: 30px; display: flex; gap: 20px; align-items: center; }
  .back-btn { display: inline-flex; align-items: center; gap: 8px; padding: 10px 20px; background: rgba(255,255,255,0.1); color: #fff; text-decoration: none; border-radius: 4px; font-weight: bold; transition: 0.3s; margin-bottom: 20px; }
  .back-btn:hover { background: var(--accent); }
  .loading-spinner { text-align: center; padding: 30px; color: var(--accent); display: none; }
  .loading-spinner.active { display: block; }
  .error { background: rgba(229, 9, 20, 0.1); border: 1px solid var(--accent); color: #ff6b6b; padding: 20px; border-radius: 6px; text-align: center; margin-bottom: 20px; }
  .overlay { position: absolute; inset: 0; display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 16px; background: rgba(0,0,0,0.85); color: #ccc; text-align: center; padding: 20px; z-index: 2; }
  .overlay p { font-size: 15px; max-width: 480px; }
  .overlay button { padding: 10px 22px; background: var(--accent); color: #fff; border: none; border-radius: 4px; cursor: pointer; font-weight: bold; }
  .spinner { width: 44px; height: 44px; border: 4px solid rgba(229,9,20,0.25); border-top-color: var(--accent); border-radius: 50%; animation: spin 0.9s linear infinite; }
  @keyframes spin { to { transform: rotate(360deg); } }
  .auth-wrap { display: flex; justify-content: center; padding: 20px 0 60px; }
  .auth-card { width: 100%; max-width: 420px; background: var(--card-bg); border: 1px solid #262626; border-radius: 10px; padding: 28px; box-shadow: 0 16px 50px rgba(0,0,0,0.6); }
  .auth-tabs { display: flex; gap: 8px; margin-bottom: 22px; }
  .auth-tab { flex: 1; padding: 11px; background: #101010; border: 1px solid #2a2a2a; color: var(--text-muted); border-radius: 6px; cursor: pointer; font-weight: 700; font-size: 14px; transition: 0.2s; }
  .auth-tab.active { background: rgba(229,9,20,0.14); border-color: var(--accent); color: #fff; }
  .auth-form { display: none; flex-direction: column; gap: 10px; }
  .auth-form.active { display: flex; }
  .auth-form label { font-size: 13px; color: var(--text-muted); margin-top: 4px; }
  .auth-form input { padding: 12px 14px; background: #0c0c0c; border: 1px solid #333; border-radius: 5px; color: #fff; font-size: 15px; outline: none; }
  .auth-form input:focus { border-color: var(--accent); }
  .auth-form button { margin-top: 12px; padding: 12px; background: var(--accent); border: none; border-radius: 5px; color: #fff; font-weight: 800; font-size: 15px; cursor: pointer; }
  .auth-form button:hover { filter: brightness(1.1); }
  .auth-error { background: rgba(229,9,20,0.12); border: 1px solid var(--accent); color: #ff8080; padding: 12px 14px; border-radius: 6px; font-size: 14px; margin-bottom: 18px; }
  .auth-sep { text-align: center; color: #555; font-size: 13px; margin: 22px 0 14px; }
  .discord-login { display: block; text-align: center; padding: 12px; background: #5865f2; color: #fff; border-radius: 5px; font-weight: 700; font-size: 14px; text-decoration: none; }
  .discord-login:hover { background: #4752c4; }
  .auth-hint { font-size: 12px; color: #666; margin-top: 16px; text-align: center; line-height: 1.5; }
  .cat-list { display: flex; flex-wrap: wrap; gap: 12px; }
  .cat-chip { display: flex; align-items: center; gap: 10px; padding: 12px 18px; background: var(--card-bg); border: 1px solid #2a2a2a; border-radius: 8px; color: #eee; text-decoration: none; font-weight: 600; transition: 0.2s; }
  .cat-chip:hover { border-color: var(--accent); color: #fff; }
  .cat-chip .n { font-size: 12px; color: #888; font-weight: 400; }
  .admin-panel { background: #121212; border: 1px dashed #3a3a3a; border-radius: 8px; padding: 18px; margin-bottom: 26px; }
  .admin-panel h3 { font-size: 15px; margin-bottom: 12px; color: #f1c40f; }
  .admin-row { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; margin-bottom: 10px; }
  .admin-row input[type=text], .admin-row select { padding: 10px 12px; background: #0c0c0c; border: 1px solid #333; border-radius: 5px; color: #fff; font-size: 14px; outline: none; min-width: 220px; }
  .admin-row input[type=file] { color: #bbb; font-size: 13px; }
  .admin-row button { padding: 10px 16px; background: var(--accent); border: none; border-radius: 5px; color: #fff; font-weight: 700; font-size: 14px; cursor: pointer; }
  .admin-row button.ghost { background: #262626; }
  .admin-row button.danger { background: #7a1a1a; }
  .card-actions { padding: 0 15px 15px; }
  .card-actions form button { width: 100%; padding: 8px; background: #7a1a1a; border: none; border-radius: 4px; color: #fff; font-size: 12px; font-weight: 700; cursor: pointer; }
  .watch-admin { margin-top: 26px; padding: 16px; background: #121212; border: 1px dashed #3a3a3a; border-radius: 8px; display: flex; flex-wrap: wrap; gap: 10px; align-items: center; }
  .watch-admin select { padding: 10px 12px; background: #0c0c0c; border: 1px solid #333; border-radius: 5px; color: #fff; }
  .watch-admin button { padding: 10px 16px; background: var(--accent); border: none; border-radius: 5px; color: #fff; font-weight: 700; cursor: pointer; }
  .scrape-help { font-size: 13px; color: #999; margin-bottom: 12px; }
  #scrape-btn { padding: 12px 20px; background: var(--accent); border: none; border-radius: 5px; color: #fff; font-weight: 800; font-size: 14px; cursor: pointer; }
  #scrape-btn:disabled { background: #4a4a4a; color: #bbb; cursor: not-allowed; }
  .scrape-progress { margin-top: 16px; }
  .scrape-bar { height: 10px; background: #0c0c0c; border: 1px solid #333; border-radius: 6px; overflow: hidden; margin-bottom: 8px; }
  .scrape-fill { height: 100%; width: 0; background: linear-gradient(90deg, #e50914, #ff6b3d); transition: width 0.3s; }
  #scrape-text { font-size: 13px; color: #ddd; font-family: 'Consolas', monospace; }
</style>
</head>
<body>
  <aside class="sidebar">
    <div class="logo">X<span>-PORN</span></div>
    <ul class="nav-links">
      <li><a href="/" class="active"><img src="/logo/home.png" alt="Accueil" onerror="this.style.display='none'"> Accueil</a></li>
      <li><a href="/search?q=trending"><img src="/logo/tendance.png" alt="Tendances" onerror="this.style.display='none'"> Tendances</a></li>
      <li><a href="/search?q=new"><img src="/logo/new.png" alt="Nouveautés" onerror="this.style.display='none'"> Nouveautés</a></li>
      <li><a href="/search?q=popular"><img src="/logo/famous.gif" alt="Populaires" onerror="this.style.display='none'"> Populaires</a></li>
      <li><a href="/categories"><img src="/logo/categories.png" alt="Catégories" onerror="this.style.display='none'"> Catégories</a></li>
    </ul>
    {% if user %}
    <div class="user-box">
      {% if admin %}<span class="admin-badge">ADMINISTRATEUR</span>{% endif %}
      <span class="user-name">{{ user.username }}</span>
      <span class="key-label">Clef de compte</span>
      <span class="key-value">{{ user.account_key }}</span>
      <button type="button" class="key-copy" data-key="{{ user.account_key }}">Copier ma clef de compte</button>
      <a class="logout" href="/auth/logout">Déconnexion</a>
    </div>
    {% else %}
    <div class="user-box">
      <a class="login-link" href="/">Connexion / inscription</a>
    </div>
    {% endif %}
  </aside>
  <main class="main-content">
    <header>
      <form class="search-form" action="/search" method="get">
        <input type="text" name="q" placeholder="Rechercher une vidéo, une actrice..." value="{{ query or '' }}" autocomplete="off">
        <button type="submit">Chercher</button>
      </form>
    </header>
    <div class="content-area">
      <div class="discord-banner" id="discord-banner">
        <svg class="discord-icon" viewBox="0 0 127.14 96.36" xmlns="http://www.w3.org/2000/svg">
          <path fill="#8b95f7" d="M107.7 8.07A105.15 105.15 0 0 0 81.47 0a72.06 72.06 0 0 0-3.36 6.83 97.68 97.68 0 0 0-29.11 0A72.37 72.37 0 0 0 45.64 0a105.89 105.89 0 0 0-26.25 8.09C2.79 32.65-1.71 56.6.54 80.21a105.73 105.73 0 0 0 32.17 16.15 77.7 77.7 0 0 0 6.89-11.11 68.42 68.42 0 0 1-10.85-5.18c.91-.66 1.8-1.34 2.66-2a75.57 75.57 0 0 0 64.32 0c.87.71 1.76 1.39 2.66 2a68.68 68.68 0 0 1-10.87 5.19 77 77 0 0 0 6.89 11.1 105.25 105.25 0 0 0 32.19-16.14c2.64-27.38-4.51-51.11-18.9-72.15ZM42.45 65.69C36.18 65.69 31 59.93 31 52.85s5-12.83 11.45-12.83 11.55 5.82 11.45 12.83c0 7.08-5.02 12.84-11.45 12.84Zm42.67 0c-6.27 0-11.45-5.76-11.45-12.84s5-12.83 11.45-12.83 11.55 5.82 11.45 12.83c0 7.08-5 12.84-11.45 12.84Z"/>
        </svg>
        <div class="discord-text">
          <strong>Un problème ?</strong> Rejoins le serveur Discord pour le support : <code>discord.gg/cdcleak</code>
        </div>
        <a class="discord-btn" href="https://discord.gg/cdcleak" target="_blank" rel="noopener">Rejoindre</a>
        <button class="discord-close" id="discord-close" aria-label="Fermer la bannière">✕</button>
      </div>
      {{ content | safe }}
    </div>
  </main>
  <script>
    (function(){
      var banner = document.getElementById('discord-banner');
      if (!banner) return;
      if (localStorage.getItem('xporn_discord_dismissed') === '1') { banner.remove(); return; }
      document.getElementById('discord-close').addEventListener('click', function(){
        localStorage.setItem('xporn_discord_dismissed', '1');
        banner.remove();
      });
    })();
    (function(){
      var btn = document.querySelector('.key-copy');
      if (!btn) return;
      var original = btn.textContent;
      btn.addEventListener('click', function(){
        var key = btn.dataset.key || '';
        function done(ok){
          btn.textContent = ok ? 'Clef copiée !' : 'Copie impossible';
          if (ok) { btn.classList.add('ok'); }
          setTimeout(function(){
            btn.textContent = original;
            btn.classList.remove('ok');
          }, 1600);
        }
        if (navigator.clipboard && window.isSecureContext) {
          navigator.clipboard.writeText(key).then(function(){ done(true); }, function(){ done(false); });
          return;
        }
        var ta = document.createElement('textarea');
        ta.value = key;
        ta.style.position = 'fixed';
        ta.style.opacity = '0';
        document.body.appendChild(ta);
        ta.select();
        var ok = false;
        try { ok = document.execCommand('copy'); } catch (e) { ok = false; }
        ta.remove();
        done(ok);
      });
    })();
  </script>
  <script>
    const IS_SEARCH = {{ 'true' if searching else 'false' }};
    let currentPage = 1, loading = false, hasMore = true;
    let currentQuery = {{ (query or '')|tojson }};

    function esc(s) {
      return String(s).replace(/[&<>"']/g, function(c){
        return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c];
      });
    }

    function scheduleLoadMore() {
      if (IS_SEARCH || loading || !hasMore) return;
      if (document.documentElement.scrollHeight - (window.innerHeight + window.scrollY) <= 400) loadMore();
    }
    let scrollTimer = null;
    window.addEventListener('scroll', () => {
      if (scrollTimer) return;
      scrollTimer = setTimeout(() => { scrollTimer = null; scheduleLoadMore(); }, 150);
    });
    window.addEventListener('load', () => setTimeout(scheduleLoadMore, 500));

    function loadMore() {
      loading = true;
      const nextPage = currentPage + 1;
      const spinner = document.getElementById('loading');
      if (!spinner) { loading = false; return; }
      spinner.classList.add('active');
      fetch(`/api/load_more?page=${nextPage}&q=${encodeURIComponent(currentQuery)}`)
        .then(res => {
          if (res.status === 401) { window.location = '/?next=' + encodeURIComponent(location.pathname + location.search); return null; }
          return res.json();
        })
        .then(data => {
          if (!data) return;
          const items = data.items || [];
          if (!data.has_more || items.length === 0) {
            hasMore = false;
            spinner.classList.remove('active');
            spinner.innerHTML = "Fin des résultats.";
            return;
          }
          const grid = document.getElementById('video-grid');
          items.forEach(item => appendCard(grid, item));
          currentPage = nextPage;
          spinner.classList.remove('active');
        })
        .catch(() => { spinner.classList.remove('active'); })
        .finally(() => { loading = false; setTimeout(scheduleLoadMore, 300); });
    }

    function appendCard(grid, item) {
      const card = document.createElement('div');
      card.className = 'card';
      card.innerHTML = `
        <a href="/watch?url=${encodeURIComponent(item.link)}&title=${encodeURIComponent(item.title)}">
          <img src="/proxy_img?url=${encodeURIComponent(item.thumb)}" loading="lazy" onerror="this.src='https://via.placeholder.com/280x180/181818/e50914?text=X-PORN'">
          <div class="info">
            <span class="title">${esc(item.title)}</span>
            <div class="meta"><span>HD</span></div>
          </div>
        </a>
      `;
      grid.appendChild(card);
    }
  </script>
  {% if searching %}
  <script>
    (function(){
      const q = {{ query|tojson }};
      const grid = document.getElementById('video-grid');
      const status = document.getElementById('search-status');
      const count = document.getElementById('result-count');
      const people = document.getElementById('people-row');
      function renderPeople(list){
        if (!people || !list.length) return;
        people.innerHTML = list.map(p =>
          `<div class="person-chip ${p.thumb ? 'actor' : ''}">${p.thumb ? `<img src="/proxy_img?url=${encodeURIComponent(p.thumb)}" onerror="this.style.display='none'">` : ''}${esc(p.name)}</div>`
        ).join('');
        people.style.display = 'flex';
      }
      function poll(){
        fetch(`/api/search_more?q=${encodeURIComponent(q)}&size=200`)
          .then(r => {
            if (r.status === 401) { window.location = '/?next=' + encodeURIComponent(location.pathname + location.search); return null; }
            return r.json();
          })
          .then(d => {
            if (!d) return;
            if (d.items.length) {
              grid.innerHTML = '';
              d.items.forEach(item => appendCard(grid, item));
            }
            renderPeople(d.people || []);
            if (count) count.textContent = `(${d.total} vidéo${d.total > 1 ? 's' : ''})`;
            status.classList.toggle('active', d.searching);
            if (d.searching) setTimeout(poll, 2000);
          })
          .catch(() => setTimeout(poll, 3000));
      }
      poll();
    })();
  </script>
  {% endif %}
</body>
</html>
"""

AUTH_HTML = """
<div class="auth-wrap">
  <div class="auth-card">
    <div class="auth-tabs">
      <button type="button" class="auth-tab {{ 'active' if mode == 'login' else '' }}" data-tab="login">Connexion</button>
      <button type="button" class="auth-tab {{ 'active' if mode == 'register' else '' }}" data-tab="register">Créer un compte</button>
    </div>

    {% if error %}<div class="auth-error">{{ error }}</div>{% endif %}

    <form method="post" action="/auth/login" class="auth-form {{ 'active' if mode == 'login' else '' }}" id="form-login">
      <input type="hidden" name="next" value="{{ next_url }}">
      <label for="login-user">Pseudo</label>
      <input id="login-user" name="username" required maxlength="20" autocomplete="username">
      <label for="login-pwd">Mot de passe</label>
      <input id="login-pwd" type="password" name="password" required maxlength="64" autocomplete="current-password">
      <button type="submit">Se connecter</button>
    </form>

    <form method="post" action="/auth/register" class="auth-form {{ 'active' if mode == 'register' else '' }}" id="form-register">
      <input type="hidden" name="next" value="{{ next_url }}">
      <label for="reg-user">Pseudo (3 à 20 caractères)</label>
      <input id="reg-user" name="username" required maxlength="20" autocomplete="username">
      <label for="reg-pwd">Mot de passe (4 caractères minimum)</label>
      <input id="reg-pwd" type="password" name="password" required maxlength="64" autocomplete="new-password">
      <label for="reg-pwd2">Confirmer le mot de passe</label>
      <input id="reg-pwd2" type="password" name="password2" required maxlength="64" autocomplete="new-password">
      <button type="submit">Créer mon compte</button>
    </form>

    {% if discord_enabled %}
    <div class="auth-sep">ou</div>
    <a class="discord-login" href="/auth/discord">Se connecter avec Discord</a>
    {% endif %}

    <p class="auth-hint">La recherche et la lecture sont réservées aux membres connectés.</p>
  </div>
</div>
<script>
(function(){
  const tabs = document.querySelectorAll('.auth-tab');
  const forms = { login: document.getElementById('form-login'), register: document.getElementById('form-register') };
  tabs.forEach(function(t){
    t.addEventListener('click', function(){
      tabs.forEach(x => x.classList.remove('active'));
      t.classList.add('active');
      Object.keys(forms).forEach(function(k){ forms[k].classList.toggle('active', k === t.dataset.tab); });
    });
  });
})();
</script>
"""

CATEGORIES_HTML = """
{% if error %}<div class="error">{{ error }}</div>{% endif %}
<div class="section-title">Catégories</div>

{% if admin %}
<div class="admin-panel">
  <h3>Créer une catégorie</h3>
  <form method="post" action="/admin/category/create" class="admin-row">
    <input type="text" name="name" placeholder="Ex : Métisse, Amateur, FR..." maxlength="60" required>
    <button type="submit">Créer</button>
  </form>
</div>

<div class="admin-panel">
  <h3>Scraper de nouvelles vidéos</h3>
  <p class="scrape-help">Importe jusqu'à 100 nouvelles vidéos depuis Beeg, en parcourant l'accueil puis plusieurs thèmes. Les vidéos déjà présentes sur le site sont ignorées. Chaque vidéo n'est validée qu'une fois son titre, sa miniature et sa lecture récupérés.</p>
  <button type="button" id="scrape-btn">Scraper 100 nouvelles vidéos</button>
  <div class="scrape-progress" id="scrape-progress" style="display:none">
    <div class="scrape-bar"><div class="scrape-fill" id="scrape-fill"></div></div>
    <span id="scrape-text">Scrap en cours : 0 vidéo/100 importée</span>
  </div>
</div>
{% endif %}

{% if categories %}
<div class="cat-list">
  {% for c in categories %}
  <a class="cat-chip" href="/categories/{{ c.slug }}">{{ c.name }} <span class="n">{{ c.count }}</span></a>
  {% endfor %}
</div>
{% else %}
<div class="error"><h3>Aucune catégorie</h3><p>{% if admin %}Crée la première avec le formulaire ci-dessus.{% else %}Un administrateur n'a encore rien créé.{% endif %}</p></div>
{% endif %}

{% if admin %}
<script>
(function(){
  const btn = document.getElementById('scrape-btn');
  if (!btn) return;
  const box = document.getElementById('scrape-progress');
  const fill = document.getElementById('scrape-fill');
  const text = document.getElementById('scrape-text');
  let timer = null;

  function plural(n, one, many) { return n > 1 ? many : one; }

  function render(d){
    box.style.display = 'block';
    const pct = d.target ? Math.min(100, (d.imported / d.target) * 100) : 0;
    fill.style.width = pct + '%';

    if (d.state === 'running') {
      btn.disabled = true;
      text.textContent = `Scrap en cours : ${d.imported} vidéo/${d.target} importée`
        + plural(d.imported, '', 's')
        + (d.seed ? ` — « ${d.seed} »` : '')
        + (d.skipped ? ` — ${d.skipped} ignorée${plural(d.skipped, '', 's')}` : '');
      if (!timer) timer = setInterval(poll, 1000);
    } else if (d.state === 'done') {
      btn.disabled = false;
      text.textContent = `Terminé : ${d.imported} vidéo${plural(d.imported, '', 's')} importée${plural(d.imported, '', 's')}`
        + (d.skipped ? `, ${d.skipped} ignorée${plural(d.skipped, '', 's')}` : '');
      stopPolling();
    } else if (d.state === 'error') {
      btn.disabled = false;
      text.textContent = 'Erreur : ' + (d.message || 'scrap interrompu');
      stopPolling();
    } else {
      btn.disabled = false;
    }
  }

  function stopPolling(){ if (timer) { clearInterval(timer); timer = null; } }

  function poll(){
    fetch('/api/admin/scrape/status')
      .then(r => r.json())
      .then(render)
      .catch(() => {});
  }

  btn.addEventListener('click', function(){
    btn.disabled = true;
    fetch('/admin/scrape/start', { method: 'POST' })
      .then(r => r.json().then(d => ({ ok: r.ok, d })))
      .then(res => {
        if (!res.ok && res.d.state === 'running') { render(res.d); return; }
        if (!res.ok) { btn.disabled = false; return; }
        render({ state: 'running', target: 100, imported: 0, skipped: 0, seed: '' });
        poll();
      })
      .catch(() => { btn.disabled = false; });
  });

  // reprend l'affichage si un scrap tourne déjà
  fetch('/api/admin/scrape/status')
    .then(r => r.json())
    .then(d => { if (d.state === 'running' || d.state === 'done') render(d); })
    .catch(() => {});
})();
</script>
{% endif %}
"""

CATEGORY_HTML = """
{% if error %}<div class="error">{{ error }}</div>{% endif %}
<div class="section-title">{{ category.name }} <span class="result-count">({{ videos|length }} vidéo{{ 's' if videos|length > 1 else '' }})</span></div>

{% if admin %}
<div class="admin-panel">
  <h3>Ajouter une vidéo du site</h3>
  <form method="post" action="/admin/category/add_link" class="admin-row">
    <input type="hidden" name="category_id" value="{{ category.id }}">
    <input type="hidden" name="back" value="/categories/{{ category.slug }}">
    <input type="text" name="url" placeholder="https://beeg.com/-1234567" required>
    <input type="text" name="title" placeholder="Titre (facultatif)" maxlength="150">
    <button type="submit">Ajouter</button>
  </form>
</div>

<div class="admin-panel">
  <h3>Importer depuis cet appareil</h3>
  <form method="post" action="/admin/category/{{ category.id }}/upload" class="admin-row" enctype="multipart/form-data">
    <input type="file" name="video" accept=".mp4,.webm,.m4v,.mov,.mkv" required>
    <input type="text" name="title" placeholder="Titre (facultatif)" maxlength="150">
    <button type="submit">Importer</button>
  </form>
</div>

<form method="post" action="/admin/category/{{ category.id }}/delete" class="admin-row"
      onsubmit="return confirm('Supprimer cette catégorie et tout son contenu ?');">
  <button type="submit" class="danger">Supprimer la catégorie</button>
</form>
{% endif %}

{% if videos %}
<div class="grid">
  {% for item in videos %}
  <div class="card">
    <a href="/watch?url={{ item.link|urlencode }}&title={{ (item.title or 'Vidéo')|urlencode }}">
      {% if item.thumb %}
      <img src="{{ item.thumb if item.thumb.startswith('/media/') else '/proxy_img?url=' + (item.thumb|urlencode) }}"
           alt="{{ item.title }}" loading="lazy"
           onerror="this.src='https://via.placeholder.com/280x180/181818/e50914?text=X-PORN'">
      {% else %}
      <img src="https://via.placeholder.com/280x180/181818/e50914?text=X-PORN" alt="{{ item.title }}">
      {% endif %}
      <div class="info">
        <span class="title">{{ item.title }}</span>
        <div class="meta"><span>{{ 'Importé' if item.source == 'upload' else 'HD' }}</span></div>
      </div>
    </a>
    {% if admin %}
    <div class="card-actions">
      <form method="post" action="/admin/category/{{ category.id }}/remove/{{ item.id }}">
        <button type="submit">Retirer</button>
      </form>
    </div>
    {% endif %}
  </div>
  {% endfor %}
</div>
{% else %}
<div class="error"><h3>Catégorie vide</h3><p>{% if admin %}Ajoute des vidéos avec les formulaires ci-dessus.{% else %}L'administrateur n'a pas encore ajouté de vidéo.{% endif %}</p></div>
{% endif %}
"""

GRID_HTML = """
{% if debug and (debug.error or not items) %}
<div class="error"><h3>⚠️ Aucune vidéo trouvée</h3><p>{{ debug.error or 'Vérifiez votre connexion.' }}</p></div>
{% endif %}
{% if query and not items %}
<div class="error"><h3>Aucun résultat</h3><p>Aucune vidéo ne correspond à « {{ query }} ».</p></div>
{% endif %}
<div class="section-title">
  {% if query %}Résultats pour "{{ query }}" <span class="result-count" id="result-count">({{ total or 0 }} vidéo{{ 's' if (total or 0) > 1 else '' }})</span>{% else %}Dernières vidéos{% endif %}
</div>
{% if searching %}
<div class="search-status" id="search-status"><span class="mini-spin"></span> Recherche sur Beeg en cours, les résultats arrivent…</div>
<div class="people-row" id="people-row" style="display:none"></div>
{% endif %}
<div class="grid" id="video-grid">
{% for item in items %}
  <div class="card">
    <a href="/watch?url={{ item.link|urlencode }}&title={{ item.title|urlencode }}">
      <img src="/proxy_img?url={{ item.thumb|urlencode }}" alt="{{ item.title }}" loading="lazy" onerror="this.src='https://via.placeholder.com/280x180/181818/e50914?text=X-PORN'">
      <div class="info">
        <span class="title">{{ item.title }}</span>
        <div class="meta"><span>HD</span></div>
      </div>
    </a>
  </div>
{% endfor %}
</div>
<div id="loading" class="loading-spinner">Chargement de nouvelles vidéos...</div>
"""

WATCH_HTML = """
<div class="player-container">
  <a href="javascript:history.back()" class="back-btn">← Retour</a>
  <h1 class="video-title">{{ title }}</h1>
  <div class="video-meta"><span>🔞 X-PORN</span><span>📺 HD 1080p</span><span>⚡ Streaming direct</span></div>

  <div class="video-wrapper">
    <video id="video" controls playsinline preload="metadata"{% if local_src %} autoplay{% endif %}></video>
    <div class="overlay" id="overlay"{% if local_src %} style="display:none"{% endif %}>
      <div class="spinner" id="spin"></div>
      <p id="ov-msg">Résolution du flux…</p>
      <button id="retry" style="display:none">Réessayer</button>
    </div>
  </div>

  {% if admin %}
  <div class="watch-admin">
    {% if categories %}
    <form method="post" action="/admin/category/add_link" class="admin-row" style="margin:0">
      <input type="hidden" name="url" value="{{ current_url }}">
      <input type="hidden" name="back" value="/watch?url={{ current_url|urlencode }}&title={{ title|urlencode }}">
      <select name="category_id" required>
        <option value="">Ajouter à une catégorie…</option>
        {% for c in categories %}<option value="{{ c.id }}">{{ c.name }}</option>{% endfor %}
      </select>
      <button type="submit">Ajouter</button>
    </form>
    {% else %}
    <span style="color:#888;font-size:14px">Aucune catégorie pour l'instant.</span>
    <a href="/categories" class="back-btn" style="margin:0">Créer une catégorie</a>
    {% endif %}
  </div>
  {% endif %}
</div>
<script src="https://cdn.jsdelivr.net/npm/hls.js@1/dist/hls.min.js"></script>
<script>
(function(){
  const vid = {{ video_id|tojson }};
  const LOCAL = {{ (local_src or '')|tojson }};
  const video = document.getElementById('video');
  const overlay = document.getElementById('overlay');
  const msg = document.getElementById('ov-msg');
  const retry = document.getElementById('retry');
  const spin = document.getElementById('spin');
  let hls = null, started = false, netRetries = 0, segRetries = 0;

  function fail(t){
    spin.style.display = 'none';
    msg.textContent = t || "Impossible de lire la vidéo.";
    retry.style.display = 'inline-block';
    overlay.style.display = 'flex';
  }

  function start(){
    if (LOCAL) {
      overlay.style.display = 'none';
      video.src = LOCAL;
      video.play().catch(function(){});
      return;
    }
    const src = "/stream/" + vid + "/master.m3u8";
    overlay.style.display = 'none';
    if (video.canPlayType('application/vnd.apple.mpegurl')) {
      video.src = src;
      video.play().catch(function(){});
      return;
    }
    if (!window.Hls || !Hls.isSupported()) {
      fail("HLS non supporté par ce navigateur.");
      return;
    }
    hls = new Hls({ maxBufferLength: 20, maxMaxBufferLength: 40, startLevel: 0 });
    hls.loadSource(src);
    hls.attachMedia(video);
    hls.on(Hls.Events.MANIFEST_PARSED, function(){ video.play().catch(function(){}); });
    hls.on(Hls.Events.ERROR, function(evt, data){
      if (!data.fatal) return;
      if (data.type === Hls.ErrorTypes.NETWORK_ERROR) {
        if (netRetries < 4) { netRetries++; setTimeout(function(){ hls.startLoad(); }, 500 * netRetries); return; }
        fail("Réseau instable. Réessaie.");
      } else if (data.type === Hls.ErrorTypes.MEDIA_ERROR) {
        if (segRetries < 3) { segRetries++; hls.recoverMediaError(); return; }
        fail("Lecture impossible. Réessaie.");
      } else {
        fail("Erreur de lecture. Réessaie.");
      }
    });
  }

  function poll(){
    fetch("/api/status/" + vid)
      .then(function(r){ return r.json(); })
      .then(function(d){
        if (d.state === 'ready') {
          if (!started) { started = true; start(); }
        } else if (d.state === 'error') {
          fail(d.message);
        } else {
          msg.textContent = "Préparation du flux…";
          setTimeout(poll, 1200);
        }
      })
      .catch(function(){ setTimeout(poll, 1500); });
  }

  retry.onclick = function(){
    retry.style.display = 'none';
    spin.style.display = 'block';
    msg.textContent = "Nouvelle tentative…";
    started = false; netRetries = 0; segRetries = 0;
    if (hls) { try { hls.destroy(); } catch(e){} hls = null; }
    fetch("/api/retry/" + vid).then(function(){ setTimeout(poll, 800); });
  };

  if (LOCAL) { started = true; start(); } else { poll(); }
})();
</script>
"""

# ============================================================
# PAGES
# ============================================================
@app.route("/")
def index():
    if not current_user():
        err = request.args.get("err", "")
        content = render_template_string(AUTH_HTML, error=err,
                                         next_url=safe_next(request.args.get("next")),
                                         mode="login")
        return render_page("Connexion", content)

    query = request.args.get("q", "").strip()
    if query:
        return search()
    items = get_cached_videos(limit=50)
    if not items:
        scrape_and_save(page=1)
        items = get_cached_videos(limit=50)
    content = render_template_string(GRID_HTML, items=items, debug=None, query=None, total=None, searching=False)
    return render_page("Accueil", content)

@app.route("/search")
@login_required_html
def search():
    q = request.args.get("q", "").strip()
    if not q:
        return index()

    if is_special_query(q):
        items = get_cached_videos(limit=50)
        content = render_template_string(GRID_HTML, items=items, debug=None, query=q,
                                         total=count_cached_videos(), searching=False)
        return render_page(f"Recherche: {q}", content, query=q)

    items, total = search_all(q, limit=200)
    start_search_job(q)
    content = render_template_string(GRID_HTML, items=items, debug=None, query=q,
                                     total=total, searching=True)
    return render_page(f"Recherche: {q}", content, query=q, searching=True)

@app.route("/watch")
@login_required_html
def watch():
    page_url = request.args.get("url", "")
    title = request.args.get("title", "Vidéo")
    if not page_url:
        abort(400)

    if page_url.startswith("/media/"):
        content = render_template_string(WATCH_HTML, title=title, video_id="0",
                                         local_src=page_url, current_url=page_url,
                                         categories=list_categories(), admin=is_admin())
        return render_page(title, content)

    video_id = get_video_id_from_url(page_url)
    if not video_id:
        content = render_template_string(WATCH_HTML, title=title, video_id="0", local_src="",
                                         current_url=page_url, categories=list_categories(),
                                         admin=is_admin())
        return render_page(title, content)

    local = find_local(video_id)
    local_src = f"/local_video/{local}" if local else ""
    if not local:
        threading.Thread(target=background_download, args=(video_id,), daemon=True).start()

    content = render_template_string(WATCH_HTML, title=title, video_id=video_id, local_src=local_src,
                                     current_url=page_url, categories=list_categories(),
                                     admin=is_admin())
    return render_page(title, content)

@app.route("/local_video/<filename>")
def serve_local_video(filename):
    return send_from_directory(VIDEO_CACHE_DIR, filename, conditional=True)

if __name__ == "__main__":
    requests.packages.urllib3.disable_warnings()
    print("=" * 60)
    print("X-PORN (V30) - http://127.0.0.1:5000")
    print("Cache vidéo :", os.path.abspath(VIDEO_CACHE_DIR))
    print("Imports     :", os.path.abspath(UPLOAD_DIR))
    print("Comptes     :", count_users(), "inscrit(s) ->", os.path.abspath(USERS_DB))
    print("Catégories  :", count_categories())
    print("Admins      :", ", ".join(sorted(ADMIN_KEYS)))
    print("Journal     :", os.path.abspath(LOG_FILE))
    print("Discord     :", "activé" if DISCORD_ENABLED else "désactivé (DISCORD_CLIENT_ID / _SECRET absents)")
    print("ffmpeg      :", "oui" if HAS_FFMPEG else "non (miniatures d'import et cache désactivés)")
    print("Index FTS5  :", "actif" if FTS_OK else "indisponible (repli LIKE)")
    print("=" * 60)
    app.run(host="0.0.0.0", port=5000, debug=False, threaded=True)