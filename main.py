# -*- coding: utf-8 -*-
"""
DLS Pak Editor v2 - Flet 0.25.2 (Android)
Đọc / chỉnh sửa / đóng gói lại dữ liệu DLS24/25 (bản mod Droicer):
  * Nạp APK/ZIP, hoặc nạp trực tiếp tệp rời market.dat / bootstrap.dat / playerphotos.pak.
  * Tab 1: bật/tắt cầu thủ trong offer_ids + explicit_allowed_player_ids, sửa giá nhanh.
  * Tab 2: tạo cầu thủ mới (vị trí, chân thuận, quốc tịch, ngoại hình 3D, 10 chỉ số, giá, ảnh).

Mục "GIẢ ĐỊNH" = chưa có file mẫu để kiểm chứng, hãy đối chiếu với dữ liệu thật.
"""
import base64
import copy
import io
import json
import os
import re
import shutil
import struct
import unicodedata
import zipfile
import zlib
from collections import Counter
from datetime import datetime
from pathlib import Path
from statistics import median

import flet as ft
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from PIL import Image, ImageOps

# ============================================================================
# 0. HẰNG SỐ
# ============================================================================
KEY = bytes.fromhex("744eff868a3e94a07b3df16916c82d7e763b6211e61eea88cfba27c0c17e7765")

PREFIXES = ("dls24", "dls25")
DROICER_DIR = "assets/droicer/"
PAK_PATH = "assets/data/playerphotos.pak"

TEAM_ID = 348            # đội tự tạo nhận cầu thủ mới (bảng DBl)
TEMPLATE_PID = 21548     # thẻ mẫu (Lamine Yamal) trong DBp và market.json
COUNTER_KEYS = ("DBv", "PrDBv", "NDBv", "PRv", "TRv", "LRv")
PHOTO_FLAG = 0x400       # DBp offset 172: bit "có ảnh thẻ"

# Hai thứ tự chỉ số KHÁC NHAU - không được nhầm lẫn:
STAT_ORDER_UI = ["STR", "STA", "SPD", "ACC", "CON", "PAS", "SHO", "TAC", "GK1", "GK2"]  # thanh trượt, market
STAT_ORDER_DB = ["ACC", "SPD", "STA", "STR", "TAC", "CON", "SHO", "PAS", "GK1", "GK2"]  # DBp offset 150
IRA_ORDER = ["STR", "STA", "SPD", "ACC", "CON", "PAS", "SHO", "TAC"]                    # công thức IRa
IRA_COEF = [15288, 5415, 15732, 12607, 21109, 10067, 9913, 9869]
STAT_MAX = 100

FOOT_OPTIONS = [("Chân trái", 0), ("Chân phải", 1), ("Thuận hai chân", 2)]
POSITIONS = [("GK", 0), ("LB", 1), ("RB", 2), ("CB", 3), ("DM", 8), ("CM", 11),
             ("RM", 16), ("LM", 17), ("AM", 18), ("ST", 19), ("LW", 20), ("RW", 21)]
# market.json -> position_group: 0 GK, 1 DEF, 2 MID, 3 FWD
POS_GROUP = {0: 0, 1: 1, 2: 1, 3: 1, 8: 2, 11: 2, 16: 2, 17: 2, 18: 2, 19: 3, 20: 3, 21: 3}

# Đường dẫn khóa trong từng mục market.json["players"]["<PID>"] (theo tài liệu hướng dẫn).
# Khóa nào không có trong mục mẫu sẽ tự bị bỏ qua.
MARKET_PATHS = {
    "name": ["name"],
    "display": ["display_name"],
    "foot": ["preferred_foot"],
    "group": ["position_group"],
    "pid": ["profile.PID", "PID", "pid", "player_id"],
    "pgp": ["profile.PGP", "PGP"],
    "ira": ["profile.IRa", "IRa"],
    "pst": ["profile.PSt", "rating", "initial_rating"],
    "photo": ["custom_photo.player_id"],
}
# Dự phòng: khóa ở mức gốc (GIẢ ĐỊNH) cho các trường không có trong tài liệu
FALLBACK_KEYS = {
    "first": ("first_name", "firstName", "FN", "given_name"),
    "last": ("last_name", "lastName", "LN", "surname"),
    "nation": ("nationality", "nat", "NAT"),
    "height": ("height", "Height"),
    "weight": ("weight", "Weight"),
    "pos": ("position", "pos"),
}
PRICE_RAW_KEYS = ("raw_price", "price")

SIG_RE = re.compile(r"^META-INF/[^/]+\.(SF|RSA|DSA|EC|MF)$", re.I)


# ============================================================================
# 1. MÃ HÓA / GIẢI MÃ  (DRJ1 + IV12 + AES-256-GCM, plaintext = zlib(JSON))
# ============================================================================
def dec(blob, name):
    pt = AESGCM(KEY).decrypt(blob[4:16], blob[16:], f"droicer/{name}.json".encode())
    return json.loads(zlib.decompress(pt))


def enc(obj, name):
    pt = zlib.compress(json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode(), 9)
    iv = os.urandom(12)
    return b"DRJ1" + iv + AESGCM(KEY).encrypt(iv, pt, f"droicer/{name}.json".encode())


def dec_auto(blob, candidates):
    """Thử lần lượt các tên AAD; trả về (JSON, tên đúng) để mã hóa lại đúng tên."""
    if blob[:4] != b"DRJ1":
        raise ValueError("Tệp .dat không có tiền tố DRJ1")
    last = None
    for name in candidates:
        try:
            return dec(blob, name), name
        except Exception as ex:
            last = ex
    raise ValueError(f"Không giải mã được (đã thử {candidates[:4]}...): {last!r}")


def enc_names(prefix, kind):
    return [f"{prefix}-local-{kind}", f"local-{kind}", f"{prefix}-{kind}", kind]


# ============================================================================
# 2. TIỆN ÍCH
# ============================================================================
def find_key_holders(obj, key):
    """Mọi dict (lồng nhau ở bất kỳ mức nào) có chứa khóa `key`."""
    out, stack = [], [obj]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            if key in cur:
                out.append(cur)
            stack.extend(cur.values())
        elif isinstance(cur, list):
            stack.extend(cur)
    return out


def deep_get(o, key):
    """Giá trị đầu tiên (duyệt theo tầng) của khóa `key`, bỏ qua dict/list."""
    queue = [o]
    while queue:
        cur = queue.pop(0)
        if isinstance(cur, dict):
            if key in cur and not isinstance(cur[key], (dict, list)):
                return cur[key]
            queue.extend(v for v in cur.values() if isinstance(v, (dict, list)))
        elif isinstance(cur, list):
            queue.extend(v for v in cur if isinstance(v, (dict, list)))
    return None


def deep_set_all(o, key, value):
    """Ghi `value` vào mọi khóa `key` dạng số. Trả về True nếu có ghi."""
    hit, stack = False, [o]
    while stack:
        cur = stack.pop()
        if isinstance(cur, dict):
            for k, v in cur.items():
                if k == key and _is_num(v):
                    cur[k] = value
                    hit = True
                elif isinstance(v, (dict, list)):
                    stack.append(v)
        elif isinstance(cur, list):
            stack.extend(v for v in cur if isinstance(v, (dict, list)))
    return hit


def getp(root, dotted):
    cur = root
    for p in dotted.split("."):
        if not isinstance(cur, dict) or p not in cur:
            return None
        cur = cur[p]
    return None if isinstance(cur, (dict, list)) else cur


def setp(root, dotted, value):
    """Ghi vào khóa lồng nhau 'a.b.c' nếu nó tồn tại và cùng kiểu; trả về True nếu ghi."""
    parts = dotted.split(".")
    cur = root
    for p in parts[:-1]:
        cur = cur.get(p) if isinstance(cur, dict) else None
        if not isinstance(cur, dict):
            return False
    k = parts[-1]
    if k not in cur or isinstance(cur[k], (dict, list)):
        return False
    old = cur[k]
    if isinstance(old, bool):
        if not isinstance(value, bool):
            return False
        cur[k] = value
    elif isinstance(value, bool):
        return False
    elif isinstance(old, str):
        cur[k] = str(value)
    elif _is_num(old) and _is_num(value):
        cur[k] = value
    else:
        return False
    return True


def to_int(x):
    try:
        return int(x)
    except (TypeError, ValueError):
        return None


def _is_num(v):
    return isinstance(v, (int, float)) and not isinstance(v, bool)


def round5(v):
    return int(round(float(v) / 5) * 5)


def b64z_decode(s):
    s = s.strip()
    return zlib.decompress(base64.b64decode(s + "=" * (-len(s) % 4)))


def b64z_encode(b):
    return base64.b64encode(zlib.compress(b, 9)).decode("ascii")


def norm(s):
    s = unicodedata.normalize("NFKD", str(s or "").lower())
    return "".join(c for c in s if not unicodedata.combining(c))


# ============================================================================
# 3. BẢNG NHỊ PHÂN DBp (cầu thủ) VÀ DBl (đội hình)
# ============================================================================
def u16(buf, off):
    return struct.unpack_from("<H", buf, off)[0]


def put_str(buf, off, size, text):
    raw = text.encode("utf-16-le")[: size - 2]       # chừa 2 byte kết thúc chuỗi
    raw = raw[: len(raw) // 2 * 2]
    buf[off:off + size] = raw.ljust(size, b"\x00")


def get_str(buf, off, size):
    return bytes(buf[off:off + size]).decode("utf-16-le", "ignore").split("\x00")[0]


def calc_ira(stats):
    """stats: dict tên -> giá trị ĐÃ NHÂN 10 (đúng như lưu trong DBp). Thứ tự theo IRA_ORDER."""
    total = sum(c * stats[n] for c, n in zip(IRA_COEF, IRA_ORDER))
    return (total + 4165000) // 10000


def stats_from_record(rec):
    """Đọc 10 chỉ số (đã ×10) từ DBp theo thứ tự lưu trữ STAT_ORDER_DB."""
    return {n: u16(rec, 150 + 2 * i) for i, n in enumerate(STAT_ORDER_DB)}


class PlayerTable:
    HDR = 12

    def __init__(self, data):
        if len(data) < self.HDR:
            raise ValueError("Bảng DBp quá ngắn")
        self.header = bytearray(data[:self.HDR])
        count = struct.unpack_from("<I", data, 8)[0]
        body = data[self.HDR:]
        self.rec_len = (len(body) // count) if count else 196
        self.records = [bytearray(body[i * self.rec_len:(i + 1) * self.rec_len]) for i in range(count)]
        self.tail = bytes(body[count * self.rec_len:])

    @staticmethod
    def pid(rec):
        return u16(rec, 112)

    def pids(self):
        return {self.pid(r) for r in self.records}

    def get(self, pid):
        for r in self.records:
            if self.pid(r) == pid:
                return r
        return None

    def add(self, rec):
        self.records.append(rec)

    def serialize(self):
        recs = sorted(self.records, key=self.pid)            # BẮT BUỘC sắp theo PID tăng dần
        hdr = bytearray(self.header)
        struct.pack_into("<I", hdr, 8, len(recs))
        return bytes(hdr) + b"".join(bytes(r) for r in recs) + self.tail


def build_record(template, f):
    if len(template) < 174:
        raise ValueError(f"Bản ghi DBp quá ngắn ({len(template)}B)")
    rec = bytearray(template)                                # giữ nguyên mọi byte không chỉnh
    put_str(rec, 0, 32, f["first"])                          # Tên
    put_str(rec, 32, 48, f["last"])                          # Họ (chữ in trên áo)
    put_str(rec, 80, 32, f["display"])                       # Tên hiển thị
    struct.pack_into("<H", rec, 112, f["pid"])
    struct.pack_into("<H", rec, 114, f["nation"])
    if f.get("look"):                                        # ngoại hình 3D: 24 byte (116-139)
        rec[116:140] = f["look"]
    struct.pack_into("<H", rec, 140, f["height"])            # cm
    struct.pack_into("<H", rec, 142, f["weight"])            # kg
    rec[144] = f["pos"] & 0xFF                               # vị trí chính
    rec[145] = f["pos2"] & 0xFF                              # vị trí phụ
    struct.pack_into("<H", rec, 148, f["foot"])
    for i, name in enumerate(STAT_ORDER_DB):                 # ghi theo thứ tự DBp, ×10
        struct.pack_into("<H", rec, 150 + 2 * i, f["stats"][name] * 10)
    struct.pack_into("<H", rec, 172, f["flag"])
    return rec


class TeamTable:
    """DBl: header 8B + các khối 328B = team_id u32 | count u16 | 2B đệm | 40 x entry 8B.
    GIẢ ĐỊNH: entry đầu nằm ở offset 8 trong khối (4+2+2+40*8 = 328)."""
    HDR, BLK, MAX, ENT_OFF = 8, 328, 40, 8

    def __init__(self, data):
        self.header = bytearray(data[:self.HDR])
        body = data[self.HDR:]
        n = len(body) // self.BLK
        self.blocks = [bytearray(body[i * self.BLK:(i + 1) * self.BLK]) for i in range(n)]
        self.tail = bytes(body[n * self.BLK:])

    def find(self, team_id):
        for b in self.blocks:
            if struct.unpack_from("<I", b, 0)[0] == team_id:
                return b
        return None

    def can_add(self, team_id):
        b = self.find(team_id)
        return b is not None and u16(b, 4) < self.MAX

    def add_player(self, team_id, pid, pos):
        b = self.find(team_id)
        if b is None:
            raise ValueError(f"Không có team_id {team_id} trong bảng đội")
        cnt = u16(b, 4)
        if cnt >= self.MAX:
            raise ValueError(f"Đội {team_id} đã đủ {self.MAX} cầu thủ")
        ents = [self.ENT_OFF + i * 8 for i in range(cnt)]
        used = {b[o] for o in ents}
        shirt = next((n for n in range(1, 100) if n not in used), cnt + 1)
        flag = Counter(u16(b, o + 2) for o in ents).most_common(1)[0][0] if ents else 0
        struct.pack_into("<BBHI", b, self.ENT_OFF + cnt * 8, shirt, pos & 0xFF, flag, pid)
        struct.pack_into("<H", b, 4, cnt + 1)

    def serialize(self):
        return bytes(self.header) + b"".join(bytes(b) for b in self.blocks) + self.tail


# ============================================================================
# 4. GÓI ẢNH KPX (playerphotos.pak)
# ============================================================================
class KpxPak:
    """Header 16B = magic, numDirs, numFiles, namesSize (4 x u32); tiếp theo bảng dir (20B/dir),
    bảng file (24B/file = nameOff u32 | size u32 | offset u32 | flag u32 | time u64).
    GIẢ ĐỊNH: bảng tên nằm ngay sau bảng file (đã có phương án dự phòng dò tự động)."""
    HDR, DIR, ENTRY = 16, 20, 24
    NAME_OK = re.compile(rb"^[\w\-./ ]+$")
    PID_RE = re.compile(rb"(?:^|/)(\d+)\.webp$", re.I)

    def __init__(self, data):
        self.data = data
        self.modified = False
        self.table_off = self.count = self.name_base = 0
        self.index = {}  # pid -> chỉ số entry
        self._parse()

    def _name_at(self, base, name_off):
        pos, n = base + name_off, len(self.data)
        if pos < 0 or pos >= n:
            return None
        end = self.data.find(b"\x00", pos, min(n, pos + 256))
        return bytes(self.data[pos:end]) if end > pos else None

    def _check(self, toff, cnt, base):
        n = len(self.data)
        webp = 0
        for idx in {0, cnt // 2, cnt - 1}:
            name_off, size, off = struct.unpack_from("<III", self.data, toff + idx * self.ENTRY)
            name = self._name_at(base, name_off)
            if not name or not self.NAME_OK.match(name) or off + size > n:
                return False
            webp += name.lower().endswith(b".webp")
        return webp > 0

    def _parse(self):
        d = self.data
        n = len(d)
        if n < 64:
            raise ValueError("pak quá nhỏ")
        _, ndirs, nfiles, nsize = struct.unpack_from("<4I", d, 0)
        found = None
        toff = self.HDR + ndirs * self.DIR
        if 0 < nfiles < 2_000_000 and toff + nfiles * self.ENTRY <= n:      # bố cục theo tài liệu
            after = toff + nfiles * self.ENTRY
            for base in (after, n - nsize, self.HDR, 0):
                if base >= 0 and self._check(toff, nfiles, base):
                    found = (toff, nfiles, base)
                    break
        if not found:                                                         # dự phòng: dò header
            words = struct.unpack_from("<16I", d, 0)
            bases = {0} | {w for w in words[1:] if 0 < w < n}
            for ti in range(1, 16):
                t = words[ti]
                if t < 8 or t >= n:
                    continue
                for ci in range(1, 16):
                    cnt = words[ci]
                    if ci == ti or not (0 < cnt < 1_000_000) or t + cnt * self.ENTRY > n:
                        continue
                    for base in sorted(bases | {t + cnt * self.ENTRY}):
                        if self._check(t, cnt, base):
                            found = (t, cnt, base)
                            break
                    if found:
                        break
                if found:
                    break
        if not found:
            raise ValueError("Không nhận dạng được cấu trúc KPX. 32 byte đầu: " + bytes(d[:32]).hex(" "))
        self.table_off, self.count, self.name_base = found
        for i in range(self.count):
            name_off = struct.unpack_from("<I", d, self.table_off + i * self.ENTRY)[0]
            name = self._name_at(self.name_base, name_off)
            m = self.PID_RE.search(name) if name else None
            if m:
                self.index[int(m.group(1))] = i

    def pids(self):
        return set(self.index)

    def set_image(self, pid, webp):
        d = self.data
        d.extend(b"\x00" * ((-len(d)) % 16))               # căn 16 byte
        off = len(d)
        d.extend(webp)
        d.extend(b"\x00" * ((-len(d)) % 16))
        ent = self.table_off + self.index[pid] * self.ENTRY
        struct.pack_into("<II", d, ent + 4, len(webp), off)  # size, offset
        self.modified = True


def make_webp(path):
    with Image.open(path) as im:
        im = ImageOps.exif_transpose(im).convert("RGBA")
        im = ImageOps.fit(im, (256, 256), Image.LANCZOS)
        buf = io.BytesIO()
        im.save(buf, "WEBP", lossless=True, quality=100, method=6)
        return buf.getvalue()


# ============================================================================
# 5. MARKET.JSON
# ============================================================================
def find_players(market):
    for h in find_key_holders(market, "players"):
        if isinstance(h["players"], dict) and h["players"]:
            return h["players"]
    raise ValueError("Không thấy mục 'players' trong market.json")


def entry_ovr(ent, pid, ovr_by_pid):
    ira = deep_get(ent, "IRa")
    if _is_num(ira):
        return int(ira) // 100
    return ovr_by_pid.get(pid)


def peer_price(players, pgp, ovr, ovr_by_pid, skip):
    """Giá thô của các mục cùng PGP, OVR trùng (hoặc gần nhất nếu không có mục trùng)."""
    best_d, vals = 10 ** 9, []
    for k, e in players.items():
        if k == skip or not isinstance(e, dict) or deep_get(e, "PGP") != pgp:
            continue
        raw = next((v for v in (deep_get(e, x) for x in PRICE_RAW_KEYS) if _is_num(v)), None)
        if raw is None:
            continue
        o = entry_ovr(e, int(k) if k.isdigit() else -1, ovr_by_pid)
        if o is None:
            continue
        dist = abs(o - ovr)
        if dist < best_d:
            best_d, vals = dist, [raw]
        elif dist == best_d:
            vals.append(raw)
    return median(vals) if vals else None


def build_market_entry(d, pid, f, ira, price_override):
    players = d.players
    tpl_key = str(TEMPLATE_PID) if str(TEMPLATE_PID) in players else next(iter(players))
    ent = copy.deepcopy(players[tpl_key])
    ovr = ira // 100
    notes = []
    tpl_ira = deep_get(ent, "IRa")
    if not _is_num(tpl_ira):
        tpl_ira = d.tpl_ira

    # 1) thay mọi giá trị trùng PID mẫu
    if tpl_key.isdigit():
        old = int(tpl_key)

        def replace_pid(o):
            items = o.items() if isinstance(o, dict) else enumerate(o)
            for k, v in list(items):
                if isinstance(v, int) and not isinstance(v, bool) and v == old:
                    o[k] = pid
                elif isinstance(v, str) and v == tpl_key:
                    o[k] = str(pid)
                elif isinstance(v, (dict, list)):
                    replace_pid(v)
        replace_pid(ent)

    # 2) trường định danh theo tài liệu
    full = f"{f['first']} {f['last']}".strip() or f["display"]
    foot_val = f["foot"]
    for path in MARKET_PATHS["foot"]:
        old_foot = getp(ent, path)
        if isinstance(old_foot, str):                      # dạng chữ: left/right/both
            word = {0: "left", 1: "right", 2: "both"}[f["foot"]]
            foot_val = word.upper() if old_foot.isupper() else (word.title() if old_foot[:1].isupper() else word)
    values = {
        "name": full, "display": f["display"], "foot": foot_val,
        "group": POS_GROUP.get(f["pos"], 2), "pid": pid, "pgp": None, "ira": ira,
        "photo": pid,
    }
    pgp = d.pos_pgp.get(f["pos"])
    if pgp is not None:
        values["pgp"] = pgp
    for logical, paths in MARKET_PATHS.items():
        if logical == "pst" or values.get(logical) is None:
            continue
        for p in paths:
            if setp(ent, p, values[logical]):
                notes.append(p)
    for p in MARKET_PATHS["pst"]:                          # PSt / rating / initial_rating
        cur = getp(ent, p)
        if _is_num(cur):
            val = ira if cur == tpl_ira and cur > 1000 else ovr
            setp(ent, p, val)
            notes.append(p)
    for k in ("hidden", "available"):                      # hidden=false, available=true
        if k in ent and isinstance(ent[k], bool):
            ent[k] = (k == "available")
            notes.append(k)
    for logical, keys in FALLBACK_KEYS.items():
        val = {"first": f["first"], "last": f["last"], "nation": f["nation"], "height": f["height"],
               "weight": f["weight"], "pos": f["pos"]}[logical]
        for k in keys:
            if k in ent and not isinstance(ent[k], (dict, list)):
                if setp(ent, k, val):
                    notes.append(k)

    # 3) native_attributes: thứ tự STR,STA,SPD,ACC,CON,PAS,SHO,TAC,GK1,GK2; thang ×10 (giữ thang của mẫu)
    na = ent.get("native_attributes")
    if isinstance(na, list) and len(na) >= 10 and all(_is_num(x) for x in na[:10]):
        scale = 10 if max(abs(x) for x in na[:10]) > 100 else 1
        for i, name in enumerate(STAT_ORDER_UI):
            na[i] = f["stats"][name] * scale
        notes.append("native_attributes")
    elif isinstance(na, dict):
        scale = 10 if max([abs(v) for v in na.values() if _is_num(v)] or [0]) > 100 else 1
        for k, v in list(na.items()):
            if k.upper() in STAT_ORDER_UI and _is_num(v):
                na[k] = f["stats"][k.upper()] * scale
        notes.append("native_attributes")

    # 4) giá: ghi đè nếu người dùng nhập, ngược lại tính theo mục cùng PGP + OVR (tránh lỗi 140E)
    if price_override is not None:
        price, raw = round5(price_override), None
        notes.append(f"price={price} (nhập tay)")
    else:
        peer_pgp = deep_get(ent, "PGP")
        raw = peer_price(players, peer_pgp, ovr, d.ovr_by_pid, tpl_key)
        if raw is None:
            raw = next((v for v in (deep_get(ent, x) for x in PRICE_RAW_KEYS) if _is_num(v)), None)
            notes.append("(không có mục cùng PGP/OVR - dùng giá mẫu)")
        price = round5(raw) if raw is not None else None
    if raw is not None:
        deep_set_all(ent, "raw_price", int(raw) if float(raw).is_integer() else raw)
    if price is not None:
        if not deep_set_all(ent, "price", price) and price_override is not None:
            ent["price"] = price
        notes.append(f"price={price}")
    return ent, notes


def set_price(d, pid, value):
    ent = d.players.get(str(pid))
    if not isinstance(ent, dict):
        raise ValueError(f"PID {pid} không có trong market.json")
    price = round5(value)
    if not deep_set_all(ent, "price", price):
        ent["price"] = price
    return price


# ============================================================================
# 6. NẠP DỮ LIỆU / TẠO CẦU THỦ
# ============================================================================
class Data:
    """Trạng thái làm việc sau khi giải mã dữ liệu."""


def collect_ids(docs, key):
    out = set()
    for doc in docs:
        for h in find_key_holders(doc, key):
            if isinstance(h[key], list):
                out.update(i for i in map(to_int, h[key]) if i is not None)
    return out


def apply_list_changes(doc, key, base, cur):
    added, removed = cur - base, base - cur
    for h in find_key_holders(doc, key):
        lst = h[key]
        if not isinstance(lst, list):
            continue
        as_str = bool(lst) and isinstance(lst[0], str)
        keep = [x for x in lst if to_int(x) not in removed]
        have = {to_int(x) for x in keep}
        for pid in sorted(added):
            if pid not in have:
                keep.append(str(pid) if as_str else pid)
        h[key] = keep


def build_index(d):
    rows = []
    for r in d.dbp.records:
        pid = d.dbp.pid(r)
        first, last, disp = get_str(r, 0, 32), get_str(r, 32, 48), get_str(r, 80, 32)
        rows.append((pid, disp, first, last, norm(f"{pid} {first} {last} {disp}")))
    rows.sort(key=lambda x: (x[1].lower(), x[0]))
    d.index = rows


def search_players(d, text, limit=15):
    q = norm(text or "").strip()
    if len(q) < 2:
        return []
    out = []
    for pid, disp, first, last, key in d.index:
        if q in key:
            out.append((pid, disp or f"{first} {last}"))
            if len(out) >= limit:
                break
    return out


def _finish_load(d, market, mk_enc, boot, bs_enc, pak_bytes, log):
    d.market, d.market_enc, d.boot, d.boot_enc = market, mk_enc, boot, bs_enc
    log(f"AAD market='{mk_enc}', bootstrap='{bs_enc}'")
    d.pak = None
    if pak_bytes is not None:
        try:
            d.pak = KpxPak(pak_bytes)
            log(f"KPX: {d.pak.count} file, bảng @{d.pak.table_off}, {len(d.pak.index)} ảnh PID")
        except Exception as ex:
            log(f"⚠ Không đọc được playerphotos.pak (tắt tính năng ảnh): {ex}")
    else:
        log("⚠ Không có playerphotos.pak - cầu thủ mới sẽ không có ảnh thẻ")

    hp = find_key_holders(d.boot, "DBp")
    d.team_key = next((k for k in ("DBl", "DB1")
                       if find_key_holders(d.boot, k) and isinstance(find_key_holders(d.boot, k)[0][k], str)), None)
    if not hp or not d.team_key:
        raise ValueError("Không thấy DBp / DBl trong bootstrap")
    d.dbp = PlayerTable(b64z_decode(hp[0]["DBp"]))
    d.db1 = TeamTable(b64z_decode(find_key_holders(d.boot, d.team_key)[0][d.team_key]))
    if not d.dbp.records:
        raise ValueError("Bảng DBp trống")
    d.players = find_players(d.market)
    d.template_rec = next((r for r in d.dbp.records if d.dbp.pid(r) == TEMPLATE_PID), d.dbp.records[-1])
    d.tpl_ira = calc_ira(stats_from_record(d.template_rec))

    d.ovr_by_pid = {d.dbp.pid(r): calc_ira(stats_from_record(r)) // 100 for r in d.dbp.records}
    counters = {}
    for r in d.dbp.records:
        ent = d.players.get(str(d.dbp.pid(r)))
        pgp = deep_get(ent, "PGP") if isinstance(ent, dict) else None
        if pgp is not None:
            counters.setdefault(r[144], Counter())[json.dumps(pgp)] += 1
    d.pos_pgp = {pos: json.loads(c.most_common(1)[0][0]) for pos, c in counters.items()}

    docs = (d.market, d.boot)
    d.offer_base = collect_ids(docs, "offer_ids")
    d.expl_base = collect_ids(docs, "explicit_allowed_player_ids")
    d.offer_cur, d.expl_cur = set(d.offer_base), set(d.expl_base)
    for key in ("offer_ids", "explicit_allowed_player_ids"):
        if not any(find_key_holders(doc, key) for doc in docs):
            log(f"⚠ Không thấy '{key}' trong market/bootstrap")
    log(f"{len(d.dbp.records)} cầu thủ | {len(d.offer_base)} offer | {len(d.expl_base)} explicit | "
        f"mẫu PID {d.dbp.pid(d.template_rec)} | khóa đội '{d.team_key}'")
    build_index(d)
    return d


def load_archive(path, log):
    if not zipfile.is_zipfile(path):
        raise ValueError("Đây không phải tệp zip/apk hợp lệ")
    d = Data()
    d.mode, d.path, d.created = "apk", path, []
    with zipfile.ZipFile(path) as zf:
        names = set(zf.namelist())
        d.prefix = next((p for p in PREFIXES
                         if f"{DROICER_DIR}{p}-local-market.dat" in names
                         and f"{DROICER_DIR}{p}-local-bootstrap.dat" in names), None)
        if not d.prefix:
            raise ValueError("Không thấy dls24/dls25-local-market.dat + bootstrap.dat trong assets/droicer/")
        d.market_path = f"{DROICER_DIR}{d.prefix}-local-market.dat"
        d.boot_path = f"{DROICER_DIR}{d.prefix}-local-bootstrap.dat"
        market, mk_enc = dec_auto(zf.read(d.market_path), enc_names(d.prefix, "market"))
        boot, bs_enc = dec_auto(zf.read(d.boot_path), enc_names(d.prefix, "bootstrap"))
        pak_bytes = bytearray(zf.read(PAK_PATH)) if PAK_PATH in names else None
    log(f"APK: tiền tố {d.prefix}")
    return _finish_load(d, market, mk_enc, boot, bs_enc, pak_bytes, log)


def load_loose(paths, log):
    """Nạp 2-3 tệp rời; phân loại theo NỘI DUNG (có DBp -> bootstrap, có players -> market)."""
    d = Data()
    d.mode, d.created, d.paths, d.path = "loose", [], {}, ""
    market = boot = pak_bytes = None
    for p in paths:
        raw = Path(p).read_bytes()
        stem = Path(p).stem
        if Path(p).suffix.lower() == ".pak" or raw[:3] == b"KPX":
            pak_bytes, d.paths["pak"] = bytearray(raw), p
            continue
        if raw[:4] != b"DRJ1":
            log(f"Bỏ qua {Path(p).name}: không phải DRJ1/KPX")
            continue
        cands = [stem] + [n for pf in PREFIXES for k in ("market", "bootstrap") for n in enc_names(pf, k)]
        cands += ["local-market", "local-bootstrap", "market", "bootstrap"]
        obj, aad = dec_auto(raw, list(dict.fromkeys(cands)))
        if find_key_holders(obj, "DBp"):
            boot, d.paths["boot"] = (obj, aad), p
        elif find_key_holders(obj, "players"):
            market, d.paths["market"] = (obj, aad), p
        else:
            log(f"Bỏ qua {Path(p).name}: không có DBp/players")
    if not market or not boot:
        raise ValueError("Cần chọn đủ market.dat và bootstrap.dat (playerphotos.pak là tùy chọn)")
    d.prefix = next((pf for pf in PREFIXES if market[1].startswith(pf)), "tệp rời")
    log("Tệp rời: " + ", ".join(Path(v).name for v in d.paths.values()))
    return _finish_load(d, market[0], market[1], boot[0], boot[1], pak_bytes, log)


def pick_new_pid(d):
    """PID = một ô ảnh trống có sẵn trong pak (chưa dùng trong DBp). Không có pak -> max+1."""
    used = d.dbp.pids()
    market_keys = set(d.players)
    if d.pak:
        free = sorted(p for p in d.pak.pids() if p not in used and str(p) not in market_keys and 0 < p < 65536)
        if free:
            return free[0], True
    pid = max(used) + 1
    while str(pid) in market_keys:
        pid += 1
    if pid > 65535:
        raise ValueError("Hết PID trống (u16)")
    return pid, False


def create_player(d, f, image_path, add_offer, log):
    if not d.db1.can_add(TEAM_ID):
        raise ValueError(f"Đội {TEAM_ID} không tồn tại hoặc đã đủ {TeamTable.MAX} cầu thủ")
    pid, in_pak = pick_new_pid(d)
    tpl_flag = u16(d.template_rec, 172)
    flag = (tpl_flag | PHOTO_FLAG) if in_pak else (tpl_flag & ~PHOTO_FLAG)
    f = dict(f, pid=pid, flag=flag)
    if f.get("look_pid") is not None:
        src = d.dbp.get(f["look_pid"])
        f["look"] = bytes(src[116:140]) if src is not None else None
    ira = calc_ira({n: v * 10 for n, v in f["stats"].items()})
    # dựng mọi thứ trước, chỉ sửa dữ liệu khi chắc chắn không lỗi
    rec = build_record(d.template_rec, f)
    ent, notes = build_market_entry(d, pid, f, ira, f.get("price"))
    webp = None
    if image_path:
        if in_pak:
            webp = make_webp(image_path)
        else:
            log("⚠ Không có ô ảnh trống trong pak - bỏ qua ảnh")
    d.dbp.add(rec)
    d.db1.add_player(TEAM_ID, pid, f["pos"])
    d.players[str(pid)] = ent
    if webp:
        d.pak.set_image(pid, webp)
    d.ovr_by_pid[pid] = ira // 100
    if add_offer:
        d.offer_cur.add(pid)
        d.expl_cur.add(pid)
    d.index.insert(0, (pid, f["display"], f["first"], f["last"],
                       norm(f"{pid} {f['first']} {f['last']} {f['display']}")))
    d.created.append(pid)
    log(f"+ {f['display']} | PID {pid} | OVR {ira // 100} | market: {', '.join(notes) or '(không khóa nào khớp)'}")
    return pid, ira // 100


# ============================================================================
# 7. XUẤT: APK (đóng gói lại) HOẶC TỆP RỜI
# ============================================================================
def build_outputs(d, progress):
    """Áp dụng thay đổi lên bản sao, trả về (market_blob, bootstrap_blob) đã mã hóa."""
    progress(0.03, "Đang áp dụng thay đổi...")
    market, boot = copy.deepcopy(d.market), copy.deepcopy(d.boot)   # không đụng vào trạng thái làm việc
    for doc in (market, boot):
        apply_list_changes(doc, "offer_ids", d.offer_base, d.offer_cur)
        apply_list_changes(doc, "explicit_allowed_player_ids", d.expl_base, d.expl_cur)
    find_key_holders(boot, "DBp")[0]["DBp"] = b64z_encode(d.dbp.serialize())
    find_key_holders(boot, d.team_key)[0][d.team_key] = b64z_encode(d.db1.serialize())
    for k in COUNTER_KEYS:                                          # tăng số phiên bản dữ liệu +1
        for h in find_key_holders(boot, k):
            if isinstance(h[k], int) and not isinstance(h[k], bool):
                h[k] += 1
    progress(0.10, "Đang mã hóa JSON...")
    return enc(market, d.market_enc), enc(boot, d.boot_enc)


def _align(zout, ni, align):
    """Chèn extra-field đệm để dữ liệu file STORED nằm đúng biên `align` (như zipalign)."""
    base = zout.fp.tell() + 30 + len(ni.filename.encode("utf-8")) + len(ni.extra)
    need = (-base) % align
    if need:
        if need < 4:
            need += align
        ni.extra += struct.pack("<HH", 0xD935, need - 4) + b"\x00" * (need - 4)


def repack(src, dst, replace, progress):
    with zipfile.ZipFile(src) as zin, zipfile.ZipFile(dst, "w") as zout:
        infos = zin.infolist()
        total = max(len(infos), 1)
        for i, zi in enumerate(infos):
            name = zi.filename
            if SIG_RE.match(name):                          # bỏ chữ ký cũ
                continue
            ni = zipfile.ZipInfo(name, zi.date_time)
            ni.compress_type = zi.compress_type             # giữ nguyên kiểu nén từng file
            ni.external_attr = zi.external_attr
            ni.create_system = zi.create_system
            if name.endswith("/"):
                zout.writestr(ni, b"")
            else:
                if zi.compress_type == zipfile.ZIP_STORED:
                    _align(zout, ni, 16384 if name.endswith(".so") else 4)
                if name in replace:
                    zout.writestr(ni, replace[name], compress_type=zi.compress_type)
                else:
                    ni.file_size = zi.file_size
                    with zin.open(zi) as s, zout.open(ni, "w", force_zip64=zi.file_size >= (1 << 31) - 1) as t:
                        shutil.copyfileobj(s, t, 1 << 18)
            if i % 20 == 0:
                progress(0.15 + 0.8 * i / total, f"Đóng gói {i}/{total} tệp...")


def export_archive(d, out_path, progress):
    mk, bs = build_outputs(d, progress)
    replace = {d.market_path: mk, d.boot_path: bs}
    if d.pak and d.pak.modified:
        replace[PAK_PATH] = d.pak.data
    tmp = str(out_path) + ".part"
    try:
        repack(d.path, tmp, replace, progress)
        os.replace(tmp, out_path)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    progress(1.0, "Hoàn tất")


def export_loose(d, out_dir, progress):
    """Ghi thẳng các tệp .dat/.pak đã sửa (tên gốc + '_mod') ra thư mục đích."""
    mk, bs = build_outputs(d, progress)
    items = [("market", mk), ("boot", bs)]
    if d.pak and d.pak.modified and "pak" in d.paths:
        items.append(("pak", d.pak.data))
    written = []
    for i, (kind, blob) in enumerate(items):
        src = Path(d.paths[kind])
        out = Path(out_dir) / f"{src.stem}_mod{src.suffix}"
        progress(0.3 + 0.6 * i / len(items), f"Đang ghi {out.name}...")
        out.write_bytes(bytes(blob))
        written.append(out)
    progress(1.0, "Hoàn tất")
    return written


def get_output_dir(is_android):
    cands = (["/storage/emulated/0/Download"] if is_android else []) + [str(Path.home() / "Downloads"), os.getcwd()]
    for c in cands:
        try:
            Path(c).mkdir(parents=True, exist_ok=True)
            t = Path(c) / ".write_test"
            t.write_bytes(b"x")
            t.unlink()
            return c
        except Exception:
            continue
    raise OSError("Không ghi được vào bất kỳ thư mục nào")


# ============================================================================
# 8. GIAO DIỆN FLET (0.25.2)
# ============================================================================
MAX_ROWS = 80
NUM_KW = dict(keyboard_type=ft.KeyboardType.NUMBER, input_filter=ft.NumbersOnlyInputFilter())


class App:
    data = None
    image_path = None
    look_pid = None


def pos_options(with_same=False):
    opts = [ft.dropdown.Option(key="same", text="Giống vị trí chính")] if with_same else []
    return opts + [ft.dropdown.Option(key=str(c), text=f"{n} ({c})") for n, c in POSITIONS]


def main(page: ft.Page):
    page.title = "DLS Pak Editor"
    page.theme = ft.Theme(color_scheme_seed=ft.Colors.INDIGO, use_material3=True)
    page.padding = 8
    page.spacing = 6
    app = App()

    # ---------- tiện ích UI ----------
    log_view = ft.ListView(height=120, spacing=0, auto_scroll=True)

    def log(msg):
        print(msg)
        log_view.controls.append(ft.Text(str(msg), size=11, selectable=True))
        if len(log_view.controls) > 200:
            del log_view.controls[:50]
        try:
            log_view.update()
        except Exception:
            pass

    def toast(msg):
        page.open(ft.SnackBar(ft.Text(msg)))

    status = ft.Text("", size=12)
    bar = ft.ProgressBar(value=0, visible=False)
    ring = ft.ProgressRing(width=20, height=20, visible=False)

    def progress(frac, msg):
        bar.visible = True
        bar.value = frac
        status.value = msg
        page.update()

    def set_busy(on, msg=""):
        ring.visible = on
        status.value = msg
        bar.visible = False
        for b in (btn_pick, btn_loose, btn_export, btn_create):
            b.disabled = on
        page.update()

    def card(*controls):
        return ft.Card(content=ft.Container(padding=12, content=ft.Column(list(controls), spacing=8)))

    # ---------- quyền bộ nhớ ----------
    ph = None
    if hasattr(ft, "PermissionHandler") and page.platform == ft.PagePlatform.ANDROID:
        ph = ft.PermissionHandler()     # Flet 0.25.x: điều khiển có sẵn trong gói flet
        page.overlay.append(ph)

    def request_storage(e=None):
        if ph is None:
            log("Không dùng PermissionHandler (không phải Android).")
            return
        try:
            st = ph.request_permission(ft.PermissionType.MANAGE_EXTERNAL_STORAGE)
            log(f"MANAGE_EXTERNAL_STORAGE: {st}")
            if st != ft.PermissionStatus.GRANTED:
                st2 = ph.request_permission(ft.PermissionType.STORAGE)
                log(f"STORAGE: {st2}")
                if st2 != ft.PermissionStatus.GRANTED:
                    toast("Hãy bật 'Truy cập mọi tệp' để ghi vào thư mục Download")
                    ph.open_app_settings()
        except Exception as ex:
            log(f"Lỗi xin quyền: {ex!r}")

    # ---------- nạp dữ liệu ----------
    file_text = ft.Text("Chưa chọn tệp", size=13)

    def after_load(d, label):
        file_text.value = f"{label}\n{d.prefix} • {len(d.dbp.records)} cầu thủ"
        btn_export.text = "Xuất file APK mới" if d.mode == "apk" else "Xuất tệp .dat / .pak đã sửa"
        tpl = d.template_rec
        tf_nat.value = str(u16(tpl, 114))
        tf_height.value = str(u16(tpl, 140))
        tf_weight.value = str(u16(tpl, 142))
        for dd, code in ((dd_pos, tpl[144]), (dd_foot, u16(tpl, 148))):
            if any(o.key == str(code) for o in dd.options):
                dd.value = str(code)
        app.look_pid = None
        look_status.value = "Ngoại hình: giữ nguyên của thẻ mẫu"
        refresh_list()

    def run_load(fn, arg, label):
        set_busy(True, "Đang giải mã dữ liệu...")
        try:
            app.data = fn(arg, log)
            after_load(app.data, label)
            toast("Đã nạp dữ liệu thành công")
        except Exception as ex:
            app.data = None
            file_text.value = "Chưa chọn tệp"
            log(f"✖ Lỗi nạp: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)

    def on_archive_picked(e: ft.FilePickerResultEvent):
        if not e.files:
            return
        path = e.files[0].path
        if not path:
            toast("Không lấy được đường dẫn tệp (chế độ web không được hỗ trợ)")
            return
        page.run_thread(run_load, load_archive, path, Path(path).name)

    def on_loose_picked(e: ft.FilePickerResultEvent):
        if not e.files:
            return
        paths = [f.path for f in e.files if f.path]
        if len(paths) < 2:
            toast("Hãy chọn cùng lúc 2-3 tệp: market.dat, bootstrap.dat, playerphotos.pak")
            return
        page.run_thread(run_load, load_loose, paths, f"{len(paths)} tệp rời")

    picker_archive = ft.FilePicker(on_result=on_archive_picked)
    picker_loose = ft.FilePicker(on_result=on_loose_picked)
    page.overlay.extend([picker_archive, picker_loose])

    btn_pick = ft.ElevatedButton(
        "Chọn file lưu trữ (.apk/.zip)", icon=ft.Icons.FOLDER_OPEN, height=52, expand=True,
        on_click=lambda e: picker_archive.pick_files(
            dialog_title="Chọn file lưu trữ", allow_multiple=False, file_type=ft.FilePickerFileType.ANY))
    btn_loose = ft.ElevatedButton(
        "Chọn file rời (.dat / .pak)", icon=ft.Icons.DESCRIPTION, height=52, expand=True,
        on_click=lambda e: picker_loose.pick_files(
            dialog_title="Chọn 2-3 tệp rời", allow_multiple=True, file_type=ft.FilePickerFileType.ANY))
    btn_perm = ft.IconButton(ft.Icons.LOCK_OPEN, tooltip="Cấp quyền bộ nhớ", on_click=request_storage)

    # ---------- Tab 1: danh sách Offer ----------
    search = ft.TextField(label="Tìm theo tên / PID", prefix_icon=ft.Icons.SEARCH, dense=True,
                          on_change=lambda e: refresh_list(), expand=True)
    only_on = ft.Checkbox(label="Chỉ hiện cầu thủ đang bật", value=False, on_change=lambda e: refresh_list())
    count_text = ft.Text("Hãy chọn dữ liệu trước.", size=12)
    list_view = ft.ListView(expand=True, spacing=2)

    def toggle(pid, on):
        d = app.data
        if not d:
            return
        for s in (d.offer_cur, d.expl_cur):
            s.add(pid) if on else s.discard(pid)
        count_text.value = count_text.value.split(" • Đang bật")[0] + f" • Đang bật: {len(d.offer_cur)}"
        count_text.update()

    def open_price(pid):
        d = app.data
        ent = d.players.get(str(pid)) if d else None
        if not isinstance(ent, dict):
            toast("Cầu thủ này không có trong market.json")
            return
        cur = deep_get(ent, "price")
        tf = ft.TextField(label="Giá mới (làm tròn bội số của 5)", value="" if cur is None else str(cur), **NUM_KW)

        def save(e):
            try:
                price = set_price(d, pid, int((tf.value or "").strip()))
            except ValueError:
                toast("Giá phải là số nguyên")
                return
            page.close(dlg)
            log(f"Giá PID {pid} = {price}")
            toast(f"Đã đặt giá {price} cho PID {pid}")

        dlg = ft.AlertDialog(
            title=ft.Text(f"Sửa giá - PID {pid}"), content=tf,
            actions=[ft.TextButton("Hủy", on_click=lambda e: page.close(dlg)),
                     ft.TextButton("Lưu", on_click=save)])
        page.open(dlg)

    def build_row(pid, disp, first, last, on):
        sw = ft.Switch(value=on, on_change=lambda e, p=pid: toggle(p, e.control.value))
        edit = ft.IconButton(ft.Icons.PAID, tooltip="Sửa giá", on_click=lambda e, p=pid: open_price(p))
        return ft.Card(content=ft.ListTile(
            title=ft.Text(disp or f"{first} {last}", weight=ft.FontWeight.BOLD),
            subtitle=ft.Text(f"PID {pid} • {first} {last}".strip()),
            trailing=ft.Row([edit, sw], tight=True)))

    def refresh_list(e=None):
        d = app.data
        list_view.controls.clear()
        if not d:
            count_text.value = "Hãy chọn dữ liệu trước."
            page.update()
            return
        q = norm(search.value or "")
        shown = matched = 0
        for pid, disp, first, last, key in d.index:
            if only_on.value and pid not in d.offer_cur:
                continue
            if q and q not in key:
                continue
            matched += 1
            if shown < MAX_ROWS:
                list_view.controls.append(build_row(pid, disp, first, last, pid in d.offer_cur))
                shown += 1
        count_text.value = f"Hiển thị {shown}/{matched} • Đang bật: {len(d.offer_cur)}"
        page.update()

    tab1 = ft.Container(expand=True, padding=6, content=ft.Column(
        [ft.Row([search]), only_on, count_text, list_view], expand=True))

    # ---------- Tab 2: tạo mới ----------
    tf_first = ft.TextField(label="Tên", expand=True)
    tf_last = ft.TextField(label="Họ (chữ in trên áo)", expand=True)
    tf_disp = ft.TextField(label="Tên hiển thị (để trống = Tên + Họ)")
    tf_nat = ft.TextField(label="Mã quốc tịch", value="0", expand=True, **NUM_KW)
    tf_height = ft.TextField(label="Cao (cm)", value="180", expand=True, **NUM_KW)
    tf_weight = ft.TextField(label="Nặng (kg)", value="75", expand=True, **NUM_KW)
    dd_pos = ft.Dropdown(label="Vị trí chính", value="19", options=pos_options(), expand=True)
    dd_pos2 = ft.Dropdown(label="Vị trí phụ", value="same", options=pos_options(True), expand=True)
    dd_foot = ft.Dropdown(label="Chân thuận", value="1", expand=True,
                          options=[ft.dropdown.Option(key=str(v), text=t) for t, v in FOOT_OPTIONS])
    tf_price = ft.TextField(
        label="Giá tiền (để trống = tự tính chuẩn theo OVR để tránh lỗi 140E)", **NUM_KW)

    # -- chọn quốc tịch / ngoại hình từ cầu thủ mẫu --
    def make_finder(label, on_pick):
        dd = ft.Dropdown(label="Kết quả", visible=False, options=[])

        def on_search(e):
            d = app.data
            res = search_players(d, e.control.value) if d else []
            dd.options = [ft.dropdown.Option(key=str(p), text=f"{n} ({p})") for p, n in res]
            dd.value = None
            dd.visible = bool(res)
            page.update()

        dd.on_change = lambda e: on_pick(int(e.control.value)) if e.control.value else None
        return ft.TextField(label=label, prefix_icon=ft.Icons.SEARCH, on_change=on_search), dd

    def pick_nation(pid):
        rec = app.data.dbp.get(pid)
        if rec is not None:
            tf_nat.value = str(u16(rec, 114))
            toast(f"Quốc tịch = {tf_nat.value} (từ PID {pid})")
            page.update()

    look_status = ft.Text("Ngoại hình: giữ nguyên của thẻ mẫu", size=12)

    def pick_look(pid):
        app.look_pid = pid
        look_status.value = f"Ngoại hình: sao chép từ PID {pid}"
        page.update()

    def reset_look(e):
        app.look_pid = None
        look_status.value = "Ngoại hình: giữ nguyên của thẻ mẫu"
        page.update()

    nat_search, nat_dd = make_finder("Lấy Quốc tịch từ cầu thủ mẫu (gõ tên)", pick_nation)
    look_search, look_dd = make_finder("Sao chép ngoại hình 3D (24 byte) từ cầu thủ mẫu", pick_look)

    # -- 10 chỉ số (thứ tự UI) --
    ovr_text = ft.Text("OVR 0", size=30, weight=ft.FontWeight.BOLD, color=ft.Colors.PRIMARY)
    sliders = {}

    def stat_values():
        return {n: int(s.value) for n, s in sliders.items()}

    def update_ovr():
        ira = calc_ira({n: v * 10 for n, v in stat_values().items()})
        ovr_text.value = f"OVR {ira // 100}"

    stat_rows = []
    for name in STAT_ORDER_UI:
        val = ft.Text("60", width=36, text_align=ft.TextAlign.RIGHT, weight=ft.FontWeight.BOLD)

        def on_change(e, val=val):
            val.value = str(int(e.control.value))
            update_ovr()
            page.update()

        sl = ft.Slider(min=0, max=STAT_MAX, divisions=STAT_MAX, value=60, expand=True, on_change=on_change)
        sliders[name] = sl
        stat_rows.append(ft.Row([ft.Text(name, width=44, weight=ft.FontWeight.W_600), sl, val]))
    update_ovr()

    # -- ảnh --
    photo_holder = ft.Container()
    photo_name = ft.Text("Chưa chọn ảnh (giữ ảnh mặc định của ô trống)", size=12)

    def on_image_picked(e: ft.FilePickerResultEvent):
        if not e.files or not e.files[0].path:
            return
        app.image_path = e.files[0].path
        photo_name.value = e.files[0].name
        try:
            with Image.open(app.image_path) as im:
                th = ImageOps.fit(ImageOps.exif_transpose(im).convert("RGBA"), (128, 128), Image.LANCZOS)
                buf = io.BytesIO()
                th.save(buf, "PNG")
            photo_holder.content = ft.Image(src_base64=base64.b64encode(buf.getvalue()).decode(),
                                            width=128, height=128)
        except Exception as ex:
            app.image_path = None
            photo_holder.content = None
            photo_name.value = f"Không đọc được ảnh: {ex}"
        page.update()

    picker_image = ft.FilePicker(on_result=on_image_picked)
    page.overlay.append(picker_image)
    btn_photo = ft.ElevatedButton(
        "Chọn ảnh từ thư viện", icon=ft.Icons.PHOTO_LIBRARY, height=52,
        on_click=lambda e: picker_image.pick_files(
            dialog_title="Chọn ảnh", allow_multiple=False, file_type=ft.FilePickerFileType.IMAGE))
    sw_offer = ft.Switch(label="Thêm vào danh sách Offer", value=True)

    def read_form():
        def number(tf, label, lo, hi):
            try:
                v = int((tf.value or "").strip())
            except ValueError:
                raise ValueError(f"'{label}' phải là số nguyên")
            if not lo <= v <= hi:
                raise ValueError(f"'{label}' phải trong khoảng {lo}-{hi}")
            return v

        first, last = (tf_first.value or "").strip(), (tf_last.value or "").strip()
        disp = (tf_disp.value or "").strip() or f"{first} {last}".strip()
        if not disp:
            raise ValueError("Hãy nhập tên cầu thủ")
        pos = int(dd_pos.value)
        price = None
        if (tf_price.value or "").strip():
            price = number(tf_price, "Giá tiền", 0, 2_000_000_000)
        return dict(first=first, last=last, display=disp,
                    nation=number(tf_nat, "Mã quốc tịch", 0, 65535),
                    height=number(tf_height, "Chiều cao", 100, 250),
                    weight=number(tf_weight, "Cân nặng", 30, 200),
                    pos=pos, pos2=pos if dd_pos2.value in (None, "same") else int(dd_pos2.value),
                    foot=int(dd_foot.value or 1), stats=stat_values(),
                    price=price, look_pid=app.look_pid)

    def on_create(e):
        d = app.data
        if not d:
            toast("Hãy chọn dữ liệu trước")
            return
        set_busy(True, "Đang thêm cầu thủ...")
        try:
            pid, ovr = create_player(d, read_form(), app.image_path, sw_offer.value, log)
            toast(f"Đã thêm PID {pid} (OVR {ovr}). Nhớ bấm nút Xuất ở cuối màn hình.")
            for tf in (tf_first, tf_last, tf_disp, tf_price, nat_search, look_search):
                tf.value = ""
            nat_dd.visible = look_dd.visible = False
            app.image_path = app.look_pid = None
            photo_holder.content = None
            photo_name.value = "Chưa chọn ảnh (giữ ảnh mặc định của ô trống)"
            look_status.value = "Ngoại hình: giữ nguyên của thẻ mẫu"
            refresh_list()
        except Exception as ex:
            log(f"✖ Lỗi tạo cầu thủ: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)

    btn_create = ft.FilledButton("Thêm cầu thủ này", icon=ft.Icons.PERSON_ADD, height=56, on_click=on_create)

    tab2 = ft.Column(scroll=ft.ScrollMode.AUTO, expand=True, spacing=8, controls=[
        card(ft.Text("Thông tin", weight=ft.FontWeight.BOLD),
             ft.Row([tf_first, tf_last]), tf_disp,
             ft.Row([dd_pos, dd_pos2]), dd_foot,
             ft.Row([tf_height, tf_weight]), tf_nat,
             ft.Text("Gợi ý quốc tịch: Tây Ban Nha 0 • Brazil 5 • Argentina 6 • Bồ Đào Nha 8 • Pháp 10 • Anh 13",
                     size=11, italic=True)),
        card(ft.Text("Lấy từ cầu thủ mẫu", weight=ft.FontWeight.BOLD),
             nat_search, nat_dd,
             ft.Divider(),
             look_search, look_dd, look_status,
             ft.TextButton("Dùng ngoại hình thẻ mẫu mặc định", on_click=reset_look)),
        card(ft.Row([ft.Text("Chỉ số (0-100)", weight=ft.FontWeight.BOLD), ovr_text],
                    alignment=ft.MainAxisAlignment.SPACE_BETWEEN), *stat_rows),
        card(ft.Text("Giá", weight=ft.FontWeight.BOLD), tf_price),
        card(ft.Text("Ảnh đại diện (256×256 WebP)", weight=ft.FontWeight.BOLD),
             btn_photo, photo_name, photo_holder),
        card(sw_offer, btn_create),
    ])

    # ---------- xuất ----------
    def on_export(e):
        if not app.data:
            toast("Hãy chọn dữ liệu trước")
            return
        page.run_thread(export_task)

    def export_task():
        d = app.data
        set_busy(True, "Đang chuẩn bị...")
        try:
            is_android = page.platform == ft.PagePlatform.ANDROID
            out_dir = get_output_dir(is_android)
            if is_android and not out_dir.startswith("/storage/emulated/0/Download"):
                log("⚠ Không ghi được vào Download - hãy cấp quyền 'Truy cập mọi tệp'. Dùng thư mục dự phòng.")
            if d.mode == "apk":
                ext = ".zip" if d.path.lower().endswith(".zip") else ".apk"
                out = Path(out_dir) / f"{Path(d.path).stem}_mod_{datetime.now():%Y%m%d_%H%M%S}{ext}"
                export_archive(d, out, progress)
                size = out.stat().st_size / 1048576
                log(f"✔ Đã xuất: {out} ({size:.1f} MB)")
                msg = (f"{out}\n({size:.1f} MB)\n\nLưu ý: file chưa được ký. Hãy zipalign + apksigner "
                       "(v1+v2+v3) bằng đúng keystore trước khi cài đặt.")
            else:
                outs = export_loose(d, out_dir, progress)
                for o in outs:
                    log(f"✔ Đã ghi: {o}")
                msg = "Đã lưu vào " + out_dir + ":\n" + "\n".join(o.name for o in outs)
                msg += "\n\nĐổi tên về tên gốc khi ghép lại vào APK."
                if d.pak and not d.pak.modified:
                    msg += "\n(playerphotos.pak không đổi nên không ghi lại.)"
            dlg = ft.AlertDialog(
                title=ft.Text("Xuất thành công"), content=ft.Text(msg),
                actions=[ft.TextButton("Đóng", on_click=lambda ev: page.close(dlg))])
            page.open(dlg)
        except Exception as ex:
            log(f"✖ Lỗi xuất: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)

    btn_export = ft.FilledButton("Xuất file APK mới", icon=ft.Icons.SAVE_ALT, height=60, expand=True,
                                 on_click=on_export)

    # ---------- bố cục ----------
    top = card(ft.Row([btn_pick, btn_perm]), ft.Row([btn_loose]),
               ft.Row([file_text, ring], alignment=ft.MainAxisAlignment.SPACE_BETWEEN))
    tabs = ft.Tabs(selected_index=0, expand=True, tabs=[
        ft.Tab(text="Danh sách Offer", icon=ft.Icons.LIST_ALT, content=tab1),
        ft.Tab(text="Tạo mới & Tùy chỉnh", icon=ft.Icons.PERSON_ADD, content=tab2),
    ])
    bottom = card(ft.Row([btn_export]), bar, status,
                  ft.ExpansionTile(title=ft.Text("Nhật ký", size=13), controls=[log_view]))
    page.add(top, tabs, bottom)

    if ph is not None:
        page.run_thread(request_storage)


ft.app(target=main)
