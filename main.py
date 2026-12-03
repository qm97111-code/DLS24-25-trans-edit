# -*- coding: utf-8 -*-
"""
DLS Pak Editor v4 - Flet 0.25.2 (Android)
Đọc / chỉnh sửa / đóng gói lại dữ liệu DLS20/24 (bản mod Droicer).

  * Nạp APK/ZIP hoặc tệp rời market.dat / bootstrap.dat / playerphotos.pak.
  * Tab 1: tìm kiếm real-time, lọc, sắp xếp 3 trạng thái, phân trang, xem chi tiết,
           Offer (offer_ids + explicit_allowed_player_ids), Disable/Enable (hidden/available).
  * Tab 2: tạo cầu thủ mới HOẶC sửa cầu thủ gốc; ngoại hình 24B (hex + bộ sửa từng byte).
  * Tự dọn cache (bản sao FilePicker): khi mở app, khi nạp file mới, khi thoát; nút [Dọn Cache].

Mục "GIẢ ĐỊNH" = chưa có file mẫu để kiểm chứng, hãy đối chiếu với dữ liệu thật.
"""
import atexit
import base64
import copy
import gc
import io
import json
import os
import re
import shutil
import struct
import tempfile
import threading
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

PREFIXES = ("dls20", "dls21", "dls22", "dls23", "dls24")
DROICER_DIR = "assets/droicer/"
PAK_PATH = "assets/data/playerphotos.pak"

TEAM_ID = 348            # đội tự tạo nhận cầu thủ mới (bảng DBl)
TEMPLATE_PID = 21548     # thẻ mẫu (Lamine Yamal) trong DBp và market.json
COUNTER_KEYS = ("DBv", "PrDBv", "NDBv", "PRv", "TRv", "LRv")
PHOTO_FLAG = 0x400       # DBp offset 172: bit "có ảnh thẻ"
LOOK_LEN = 24            # DBp offset 116-139

# Hai thứ tự chỉ số KHÁC NHAU - không được nhầm lẫn:
STAT_ORDER_UI = ["STR", "STA", "SPD", "ACC", "CON", "PAS", "SHO", "TAC", "GK1", "GK2"]  # thanh trượt, market
STAT_ORDER_DB = ["ACC", "SPD", "STA", "STR", "TAC", "CON", "SHO", "PAS", "GK1", "GK2"]  # DBp offset 150
IRA_ORDER = ["STR", "STA", "SPD", "ACC", "CON", "PAS", "SHO", "TAC"]                    # công thức IRa
IRA_COEF = [15288, 5415, 15732, 12607, 21109, 10067, 9913, 9869]
STAT_MAX = 100

FOOT_OPTIONS = [("Chân trái", 0), ("Chân phải", 1), ("Thuận hai chân", 2)]
POSITIONS = [("GK", 0), ("LB", 1), ("RB", 2), ("CB", 3), ("DM", 8), ("CM", 11),
             ("RM", 16), ("LM", 17), ("AM", 18), ("ST", 19), ("LW", 20), ("RW", 21)]
POS_NAMES = {c: n for n, c in POSITIONS}
FOOT_NAMES = {v: t for t, v in FOOT_OPTIONS}
# market.json -> position_group: 0 GK, 1 DEF, 2 MID, 3 FWD
POS_GROUP = {0: 0, 1: 1, 2: 1, 3: 1, 8: 2, 11: 2, 16: 2, 17: 2, 18: 2, 19: 3, 20: 3, 21: 3}
# Trọng số sắp xếp theo vị trí: ST cao nhất -> LW/RW -> AM/CM/LM/RM -> DM -> LB/RB -> CB -> GK
POS_WEIGHT = {19: 9, 20: 8, 21: 8, 18: 7, 11: 6, 16: 6, 17: 6, 8: 5, 1: 4, 2: 4, 3: 3, 0: 1}

# Đường dẫn khóa trong từng mục market.json["players"]["<PID>"] (theo tài liệu hướng dẫn).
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
FALLBACK_KEYS = {   # GIẢ ĐỊNH: khóa ở mức gốc cho các trường không có trong tài liệu
    "first": ("first_name", "firstName", "FN", "given_name"),
    "last": ("last_name", "lastName", "LN", "surname"),
    "nation": ("nationality", "nat", "NAT"),
    "height": ("height", "Height"),
    "weight": ("weight", "Weight"),
    "pos": ("position", "pos"),
}
PRICE_RAW_KEYS = ("raw_price", "price")

SIG_RE = re.compile(r"^META-INF/[^/]+\.(SF|RSA|DSA|EC|MF)$", re.I)

# Cache: chỉ xóa thư mục FilePicker của app và thư mục có tiền tố riêng - không đụng dữ liệu khác
WORK_PREFIXES = ("dls_work_", "dls_build_")
PICKER_DIRNAME = "file_picker"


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


def hex_line(b):
    return " ".join(f"{x:02X}" for x in b)


def hex_block(b, per_line=8):
    return "\n".join(hex_line(b[i:i + per_line]) for i in range(0, len(b), per_line))


def parse_hex(text, length=LOOK_LEN):
    """Chuỗi hex (cho phép dấu cách, dấu phẩy, tiền tố 0x) -> bytes đúng `length` byte."""
    s = re.sub(r"0x|[\s,:\-]", "", text or "", flags=re.I)
    if re.search(r"[^0-9a-fA-F]", s):
        raise ValueError("Chuỗi hex chứa ký tự không hợp lệ")
    if len(s) != length * 2:
        raise ValueError(f"Cần đúng {length} byte ({length * 2} ký tự hex), đang có {len(s)} ký tự")
    return bytes.fromhex(s)


def parse_idx(text, limit=LOOK_LEN):
    """'5' hoặc '5, 6' -> [5, 6] (mỗi chỉ số 0..limit-1)."""
    out = []
    for tok in re.split(r"[\s,;]+", (text or "").strip()):
        if not tok:
            continue
        i = to_int(tok)
        if i is None or not 0 <= i < limit:
            raise ValueError(f"Vị trí byte phải từ 0 đến {limit - 1}")
        if i not in out:
            out.append(i)
    return out


# ============================================================================
# 3. DỌN CACHE
# ============================================================================
CURRENT_SOURCES = set()   # tệp nguồn đang nạp (được bảo vệ khỏi dọn dẹp tự động)
EXTRA_ROOTS = set()       # thư mục file_picker phát hiện được từ đường dẫn tệp đã chọn


def _norm_path(p):
    return str(Path(p).resolve())


def register_picked(path):
    """Ghi nhớ thư mục 'file_picker' chứa bản sao tệp vừa chọn (nếu có)."""
    p = Path(path).resolve()
    for parent in p.parents:
        if parent.name == PICKER_DIRNAME:
            EXTRA_ROOTS.add(str(parent))
            break



def _base_dirs():
    out = []
    for p in (os.environ.get("FLET_APP_STORAGE_TEMP"), tempfile.gettempdir()):
        if p and os.path.isdir(p) and p not in out:
            out.append(p)
    return out


def cache_targets():
    out = set(r for r in EXTRA_ROOTS if os.path.exists(r))
    for base in _base_dirs():
        try:
            names = os.listdir(base)
        except OSError:
            continue
        for n in names:
            if n == PICKER_DIRNAME or n.startswith(WORK_PREFIXES):
                out.add(os.path.join(base, n))
    return out


def _path_size(path):
    try:
        if os.path.isfile(path):
            return os.path.getsize(path)
    except OSError:
        return 0
    total = 0
    for root, _, files in os.walk(path):
        for f in files:
            try:
                total += os.path.getsize(os.path.join(root, f))
            except OSError:
                pass
    return total


def cache_size():
    return sum(_path_size(t) for t in cache_targets())


def _clean_path(path, protect):
    freed = 0
    norm_p = _norm_path(path)
    if norm_p in protect:
        return 0
    if os.path.isfile(path) or os.path.islink(path):
        try:
            size = os.path.getsize(path)
            os.remove(path)
            freed += size
        except OSError:
            pass
        return freed
    for root, dirs, files in os.walk(path, topdown=False):
        for f in files:
            fp = os.path.join(root, f)
            if _norm_path(fp) in protect:
                continue
            try:
                size = os.path.getsize(fp)
                os.remove(fp)
                freed += size
            except OSError:
                pass
        for dn in dirs:
            dp = os.path.join(root, dn)
            if _norm_path(dp) in protect:
                continue
            try:
                os.rmdir(dp)
            except OSError:
                pass
    try:
        os.rmdir(path)
    except OSError:
        pass
    return freed


def cleanup_cache(protect=()):
    """Xóa tệp tạm; trả về số byte đã giải phóng. `protect` = tệp/thư mục nguồn cần giữ."""
    prot = set()
    for p in protect:
        if not p:
            continue
        rp = Path(p).resolve()
        prot.add(str(rp))
        prot.add(str(rp.parent))
    freed = sum(_clean_path(t, prot) for t in cache_targets())
    gc.collect()
    return freed



atexit.register(lambda: cleanup_cache(CURRENT_SOURCES))


# ============================================================================
# 4. BẢNG NHỊ PHÂN DBp (cầu thủ) VÀ DBl (đội hình)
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

    def remove(self, pid):
        self.records = [r for r in self.records if self.pid(r) != pid]

    def serialize(self):
        recs = sorted(self.records, key=self.pid)            # BẮT BUỘC sắp theo PID tăng dần
        hdr = bytearray(self.header)
        struct.pack_into("<I", hdr, 8, len(recs))
        return bytes(hdr) + b"".join(bytes(r) for r in recs) + self.tail


def write_fields(rec, f):
    """Ghi các trường chỉnh được vào bản ghi 196B (không đụng PID và cờ trạng thái)."""
    if len(rec) < 174:
        raise ValueError(f"Bản ghi DBp quá ngắn ({len(rec)}B)")
    look = f.get("look")
    if look is not None and len(look) != LOOK_LEN:
        raise ValueError(f"Ngoại hình phải đúng {LOOK_LEN} byte (đang có {len(look)})")
    put_str(rec, 0, 32, f["first"])                          # Tên
    put_str(rec, 32, 48, f["last"])                          # Họ (chữ in trên áo)
    put_str(rec, 80, 32, f["display"])                       # Tên hiển thị
    struct.pack_into("<H", rec, 114, f["nation"])
    if look is not None:                                     # ngoại hình 3D: đúng 24 byte (116-139)
        rec[116:140] = look
    struct.pack_into("<H", rec, 140, f["height"])            # cm
    struct.pack_into("<H", rec, 142, f["weight"])            # kg
    rec[144] = f["pos"] & 0xFF                               # vị trí chính
    rec[145] = f["pos2"] & 0xFF                              # vị trí phụ
    struct.pack_into("<H", rec, 148, f["foot"])
    for i, name in enumerate(STAT_ORDER_DB):                 # ghi theo thứ tự DBp (đã ×10)
        struct.pack_into("<H", rec, 150 + 2 * i, f["stored"][name])


def build_record(template, f):
    rec = bytearray(template)                                # giữ nguyên mọi byte không chỉnh
    write_fields(rec, f)
    struct.pack_into("<H", rec, 112, f["pid"])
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

    def _entry_offset(self, b, pid):
        for i in range(u16(b, 4)):
            o = self.ENT_OFF + i * 8
            if struct.unpack_from("<I", b, o + 4)[0] == pid:
                return o
        return None

    def set_pos(self, team_id, pid, pos):
        b = self.find(team_id)
        o = self._entry_offset(b, pid) if b is not None else None
        if o is not None:
            b[o + 1] = pos & 0xFF

    def remove_player(self, team_id, pid):
        b = self.find(team_id)
        o = self._entry_offset(b, pid) if b is not None else None
        if o is None:
            return False
        cnt = u16(b, 4)
        end = self.ENT_OFF + cnt * 8
        tail = bytes(b[o + 8:end])
        b[o:o + len(tail)] = tail                             # dồn các entry phía sau lên
        b[end - 8:end] = bytes(8)
        struct.pack_into("<H", b, 4, cnt - 1)
        return True

    def serialize(self):
        return bytes(self.header) + b"".join(bytes(b) for b in self.blocks) + self.tail


# ============================================================================
# 5. GÓI ẢNH KPX (playerphotos.pak)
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
        self.orig_len = len(data)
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
        """Ghi ảnh mới vào cuối pak; trả về thông tin để hoàn tác (undo_image)."""
        d = self.data
        ent = self.table_off + self.index[pid] * self.ENTRY
        old_size, old_off = struct.unpack_from("<II", d, ent + 4)
        len_before = len(d)
        d.extend(b"\x00" * ((-len(d)) % 16))               # căn 16 byte
        off = len(d)
        d.extend(webp)
        d.extend(b"\x00" * ((-len(d)) % 16))
        struct.pack_into("<II", d, ent + 4, len(webp), off)  # size, offset
        self.modified = True
        return (old_size, old_off, len_before, len(d))

    def undo_image(self, pid, undo):
        old_size, old_off, len_before, len_after = undo
        ent = self.table_off + self.index[pid] * self.ENTRY
        struct.pack_into("<II", self.data, ent + 4, old_size, old_off)
        if len(self.data) == len_after:                      # ảnh là phần cuối cùng -> cắt bỏ
            del self.data[len_before:]
        self.modified = len(self.data) != self.orig_len


def make_webp(path):
    with Image.open(path) as im:
        im = ImageOps.exif_transpose(im).convert("RGBA")
        im = ImageOps.fit(im, (256, 256), Image.LANCZOS)
        buf = io.BytesIO()
        im.save(buf, "WEBP", lossless=True, quality=100, method=6)
        return buf.getvalue()


# ============================================================================
# 6. MARKET.JSON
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


def price_of(ent):
    v = deep_get(ent, "price") if isinstance(ent, dict) else None
    return int(v) if _is_num(v) else None


def is_disabled(ent):
    """Disable = hidden=true hoặc available=false trong mục market.json."""
    return isinstance(ent, dict) and (ent.get("hidden") is True or ent.get("available") is False)


def set_disabled(d, pid, on):
    ent = d.players.get(str(pid))
    if not isinstance(ent, dict):
        raise ValueError(f"PID {pid} không có trong market.json")
    ent["hidden"] = bool(on)
    ent["available"] = not on


def apply_market_fields(d, ent, pid, f, ira, fresh):
    """Ghi các trường của cầu thủ vào mục market. fresh=True: mục mới (đặt hidden=false, available=true)."""
    ovr = ira // 100
    notes = []
    old_ira = deep_get(ent, "IRa")
    if not _is_num(old_ira):
        old_ira = d.tpl_ira
    full = f"{f['first']} {f['last']}".strip() or f["display"]
    foot_val = f["foot"]
    for path in MARKET_PATHS["foot"]:
        old_foot = getp(ent, path)
        if isinstance(old_foot, str):                      # dạng chữ: left/right/both
            word = {0: "left", 1: "right", 2: "both"}.get(f["foot"], "right")
            foot_val = word.upper() if old_foot.isupper() else (word.title() if old_foot[:1].isupper() else word)
    values = {
        "name": full, "display": f["display"], "foot": foot_val,
        "group": POS_GROUP.get(f["pos"], 2), "pid": pid, "pgp": d.pos_pgp.get(f["pos"]), "ira": ira,
        "photo": pid,
    }
    for logical, paths in MARKET_PATHS.items():
        if logical == "pst" or values.get(logical) is None:
            continue
        for p in paths:
            if setp(ent, p, values[logical]):
                notes.append(p)
    for p in MARKET_PATHS["pst"]:                          # PSt / rating / initial_rating
        cur = getp(ent, p)
        if _is_num(cur):
            setp(ent, p, ira if cur == old_ira and cur > 1000 else ovr)
            notes.append(p)
    if fresh:
        for k in ("hidden", "available"):                  # hidden=false, available=true
            if k in ent and isinstance(ent[k], bool):
                ent[k] = (k == "available")
                notes.append(k)
    for logical, keys in FALLBACK_KEYS.items():
        val = {"first": f["first"], "last": f["last"], "nation": f["nation"], "height": f["height"],
               "weight": f["weight"], "pos": f["pos"]}[logical]
        for k in keys:
            if k in ent and not isinstance(ent[k], (dict, list)) and setp(ent, k, val):
                notes.append(k)

    # native_attributes: thứ tự STR,STA,SPD,ACC,CON,PAS,SHO,TAC,GK1,GK2; giữ thang đo của mục
    stored = f["stored"]
    na = ent.get("native_attributes")
    if isinstance(na, list) and len(na) >= 10 and all(_is_num(x) for x in na[:10]):
        x10 = max(abs(x) for x in na[:10]) > 100
        for i, name in enumerate(STAT_ORDER_UI):
            na[i] = stored[name] if x10 else round(stored[name] / 10)
        notes.append("native_attributes")
    elif isinstance(na, dict):
        x10 = max([abs(v) for v in na.values() if _is_num(v)] or [0]) > 100
        for k, v in list(na.items()):
            if k.upper() in STAT_ORDER_UI and _is_num(v):
                na[k] = stored[k.upper()] if x10 else round(stored[k.upper()] / 10)
        notes.append("native_attributes")
    return notes


def build_market_entry(d, pid, f, ira, price_override):
    players = d.players
    tpl_key = str(TEMPLATE_PID) if str(TEMPLATE_PID) in players else next(iter(players))
    ent = copy.deepcopy(players[tpl_key])
    ovr = ira // 100

    if tpl_key.isdigit():                                  # thay mọi giá trị trùng PID mẫu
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

    notes = apply_market_fields(d, ent, pid, f, ira, fresh=True)

    # giá: ghi đè nếu người dùng nhập, ngược lại tính theo mục cùng PGP + OVR (tránh lỗi 140E)
    if price_override is not None:
        price, raw = round5(price_override), None
        notes.append("(giá nhập tay)")
    else:
        raw = peer_price(players, deep_get(ent, "PGP"), ovr, d.ovr_by_pid, tpl_key)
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
# 7. NẠP DỮ LIỆU / TẠO - SỬA - XÓA CẦU THỦ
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


# ---- danh sách hiển thị (mỗi cầu thủ = 1 dict nhẹ, lọc/sắp xếp hoàn toàn trên RAM) ----
def make_row(d, rec):
    pid = d.dbp.pid(rec)
    first, last, disp = get_str(rec, 0, 32), get_str(rec, 32, 48), get_str(rec, 80, 32)
    ent = d.players.get(str(pid))
    return {"pid": pid, "disp": disp or f"{first} {last}".strip(), "first": first, "last": last,
            "key": norm(f"{pid} {first} {last} {disp}"), "pos": rec[144],
            "ovr": d.ovr_by_pid.get(pid, 0), "price": price_of(ent), "disabled": is_disabled(ent)}


def build_rows(d):
    d.rows = [make_row(d, r) for r in d.dbp.records]
    d.rows.sort(key=lambda x: (x["disp"].lower(), x["pid"]))
    d.row_of = {r["pid"]: r for r in d.rows}


def refresh_row(d, pid):
    rec = d.dbp.get(pid)
    if rec is None:
        return
    new = make_row(d, rec)
    if pid in d.row_of:
        d.row_of[pid].update(new)
    else:
        d.rows.insert(0, new)
        d.row_of[pid] = new


def search_players(d, text, limit=15):
    q = norm(text or "").strip()
    if len(q) < 2:
        return []
    out = []
    for r in d.rows:
        if q in r["key"]:
            out.append((r["pid"], r["disp"]))
            if len(out) >= limit:
                break
    return out


def _finish_load(d, market, mk_enc, boot, bs_enc, pak_bytes, log):
    d.market, d.market_enc, d.boot, d.boot_enc = market, mk_enc, boot, bs_enc
    d.created, d.created_info, d.edited = [], {}, set()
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
    build_rows(d)
    return d


def load_archive(path, log):
    if not os.path.isfile(path):
        raise FileNotFoundError(f"Không tìm thấy tệp lưu trữ: {path}")
    if not zipfile.is_zipfile(path):
        raise ValueError("Đây không phải tệp zip/apk hợp lệ")
    d = Data()
    d.mode, d.path = "apk", path
    with zipfile.ZipFile(path) as zf:
        names = set(zf.namelist())
        d.prefix = next((p for p in PREFIXES
                         if f"{DROICER_DIR}{p}-local-market.dat" in names
                         and f"{DROICER_DIR}{p}-local-bootstrap.dat" in names), None)
        if d.prefix:
            d.market_path = f"{DROICER_DIR}{d.prefix}-local-market.dat"
            d.boot_path = f"{DROICER_DIR}{d.prefix}-local-bootstrap.dat"
            market, mk_enc = dec_auto(zf.read(d.market_path), enc_names(d.prefix, "market"))
            boot, bs_enc = dec_auto(zf.read(d.boot_path), enc_names(d.prefix, "bootstrap"))
            log(f"APK: tiền tố {d.prefix}")
        else:
            dat_candidates = [
                n for n in sorted(names)
                if not n.endswith("/") and n.lower().endswith(".dat")
                and ("droicer" in n.lower() or "bootstrap" in n.lower() or "market" in n.lower())
            ]
            market = boot = None
            mk_enc = bs_enc = ""
            for n in dat_candidates:
                raw = zf.read(n)
                if raw[:4] != b"DRJ1":
                    continue
                stem = Path(n).stem
                cands = [stem] + [f"{pf}-{k}" for pf in PREFIXES
                                  for k in ("local-market", "local-bootstrap", "market", "bootstrap")]
                cands += ["local-market", "local-bootstrap", "market", "bootstrap"]
                try:
                    obj, aad = dec_auto(raw, list(dict.fromkeys(cands)))
                except Exception:
                    continue
                if boot is None and find_key_holders(obj, "DBp"):
                    boot, d.boot_path, bs_enc = obj, n, aad
                elif market is None and find_key_holders(obj, "players"):
                    market, d.market_path, mk_enc = obj, n, aad
                if market is not None and boot is not None:
                    break
            if market is None or boot is None:
                raise ValueError("Không tìm thấy cặp tệp market/bootstrap hợp lệ trong APK/ZIP")
            d.prefix = " ".join(PREFIXES)
            log(f"APK (quét tổng quát): {Path(d.market_path).name} + {Path(d.boot_path).name}")
        pak_bytes = bytearray(zf.read(PAK_PATH)) if PAK_PATH in names else None
    return _finish_load(d, market, mk_enc, boot, bs_enc, pak_bytes, log)


def load_loose(paths, log):
    """Nạp 2-3 tệp rời; phân loại theo NỘI DUNG (có DBp -> bootstrap, có players -> market)."""
    for p in paths:
        if not os.path.isfile(p):
            raise FileNotFoundError(f"Tệp không tồn tại hoặc đã bị dọn khỏi bộ nhớ tạm: {p}")
    d = Data()
    d.mode, d.paths, d.path = "loose", {}, ""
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


def _finish_form(f):
    f = dict(f)
    f.setdefault("stored", {n: v * 10 for n, v in f["stats"].items()})
    return f


def create_player(d, f, image_path, add_offer, log):
    if not d.db1.can_add(TEAM_ID):
        raise ValueError(f"Đội {TEAM_ID} không tồn tại hoặc đã đủ {TeamTable.MAX} cầu thủ")
    pid, in_pak = pick_new_pid(d)
    tpl_flag = u16(d.template_rec, 172)
    flag = (tpl_flag | PHOTO_FLAG) if in_pak else (tpl_flag & ~PHOTO_FLAG)
    f = dict(_finish_form(f), pid=pid, flag=flag)
    ira = calc_ira(f["stored"])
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
    d.created_info[pid] = d.pak.set_image(pid, webp) if webp else None
    d.ovr_by_pid[pid] = ira // 100
    if add_offer:
        d.offer_cur.add(pid)
        d.expl_cur.add(pid)
    d.created.append(pid)
    refresh_row(d, pid)
    log(f"+ {f['display']} | PID {pid} | OVR {ira // 100} | market: {', '.join(notes) or '(không khóa nào khớp)'}")
    return pid, ira // 100


def update_player(d, pid, f, image_path, log):
    """Sửa cầu thủ đã có (gốc hoặc vừa tạo): DBp + market + ảnh. PID không đổi."""
    rec = d.dbp.get(pid)
    if rec is None:
        raise ValueError(f"PID {pid} không có trong DBp")
    f = _finish_form(f)
    ira = calc_ira(f["stored"])
    webp = None
    if image_path:
        if d.pak and pid in d.pak.index:
            webp = make_webp(image_path)
        else:
            log("⚠ Không có ô ảnh cho PID này trong pak - bỏ qua ảnh")
    write_fields(rec, f)
    notes = []
    ent = d.players.get(str(pid))
    if isinstance(ent, dict):
        notes = apply_market_fields(d, ent, pid, f, ira, fresh=False)
        if f.get("price") is not None:
            notes.append(f"price={set_price(d, pid, f['price'])}")
    else:
        log("⚠ Cầu thủ này không có mục trong market.json - chỉ sửa DBp")
    if webp:
        undo = d.pak.set_image(pid, webp)
        if pid in d.created and d.created_info.get(pid) is None:
            d.created_info[pid] = undo
    d.ovr_by_pid[pid] = ira // 100
    d.db1.set_pos(TEAM_ID, pid, f["pos"])
    d.edited.add(pid)
    refresh_row(d, pid)
    log(f"✎ PID {pid} {f['display']} | OVR {ira // 100} | market: {', '.join(notes) or '-'}")
    return ira // 100


def delete_created(d, pid):
    """Hủy cầu thủ do người dùng tạo trong phiên này (không áp dụng cho cầu thủ gốc)."""
    if pid not in d.created:
        raise ValueError("Chỉ được xóa cầu thủ tạo mới trong phiên này (cầu thủ gốc dùng Disable)")
    d.dbp.remove(pid)
    d.db1.remove_player(TEAM_ID, pid)
    d.players.pop(str(pid), None)
    undo = d.created_info.pop(pid, None)
    if undo and d.pak:
        d.pak.undo_image(pid, undo)
    d.offer_cur.discard(pid)
    d.expl_cur.discard(pid)
    d.created.remove(pid)
    d.edited.discard(pid)
    d.ovr_by_pid.pop(pid, None)
    d.row_of.pop(pid, None)
    d.rows = [r for r in d.rows if r["pid"] != pid]


# ============================================================================
# 8. XUẤT: APK (đóng gói lại) HOẶC TỆP RỜI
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
        if os.path.exists(tmp):                             # tệp tạm dở dang luôn bị xóa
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
# 9. GIAO DIỆN FLET (0.25.2)
# ============================================================================
PAGE_SIZES = (50, 100)
NUM_KW = dict(keyboard_type=ft.KeyboardType.NUMBER, input_filter=ft.NumbersOnlyInputFilter())
SORTS = [("pos", "Vị trí", ("↓", "↑")), ("ovr", "OVR", ("↓", "↑")),
         ("name", "Tên", ("A→Z", "Z→A")), ("price", "Giá", ("Đắt", "Rẻ"))]
SORT_KEYS = {
    "pos": lambda r: POS_WEIGHT.get(r["pos"], 0),
    "ovr": lambda r: r["ovr"],
    "name": lambda r: norm(r["disp"]),
    "price": lambda r: -1 if r["price"] is None else r["price"],
}


class App:
    data = None
    image_path = None
    edit_pid = None
    edit_raw = None
    dlg = None
    ph = None
    sort_key = None
    sort_state = 0
    page_no = 0
    page_size = 50
    timer = None


def pos_options(with_same=False):
    opts = [ft.dropdown.Option(key="same", text="Giống vị trí chính")] if with_same else []
    return opts + [ft.dropdown.Option(key=str(c), text=f"{n} ({c})") for n, c in POSITIONS]


def ensure_option(dd, code):
    if not any(o.key == str(code) for o in dd.options):
        dd.options.append(ft.dropdown.Option(key=str(code), text=f"? ({code})"))


def vn_int(n):
    return f"{n:,}".replace(",", ".")


def main(page: ft.Page):
    page.title = "DLS Pak Editor"
    page.theme = ft.Theme(color_scheme_seed=ft.Colors.INDIGO, use_material3=True)
    page.padding = 6
    page.spacing = 4
    app = App()

    # ---------- tiện ích UI ----------
    log_view = ft.ListView(height=220, spacing=0, auto_scroll=True)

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

    status = ft.Text("Sẵn sàng", size=12, max_lines=1, overflow=ft.TextOverflow.ELLIPSIS, expand=True)
    bar = ft.ProgressBar(value=0, visible=False)

    def short_status(msg):
        status.value = msg
        page.update()

    def progress(frac, msg):
        bar.visible = True
        bar.value = frac
        status.value = msg
        page.update()

    def set_busy(on, msg=""):
        status.value = msg or "Sẵn sàng"
        bar.visible = on
        if on:
            bar.value = None
        for b in (btn_pick, btn_loose, btn_export, btn_save):
            b.disabled = on
        page.update()

    def card(*controls):
        return ft.Card(content=ft.Container(padding=10, content=ft.Column(list(controls), spacing=6)))

    def open_dialog(dlg):
        if app.dlg is not None:
            try:
                page.close(app.dlg)
            except Exception:
                pass
        app.dlg = dlg
        page.open(dlg)

    def close_dialog(e=None):
        if app.dlg is not None:
            page.close(app.dlg)
            app.dlg = None

    # ---------- quyền bộ nhớ (chỉ tạo khi bấm nút khóa, lỗi cũng không làm sập app) ----------
    def request_storage(e=None):
        try:
            PH = getattr(ft, "PermissionHandler", None)
            if PH is None:
                toast("Bản Flet này không có PermissionHandler. Hãy bật 'Truy cập mọi tệp' trong Cài đặt.")
                return
            if app.ph is None:
                app.ph = PH()
                page.overlay.append(app.ph)
                page.update()
            st = app.ph.request_permission(ft.PermissionType.MANAGE_EXTERNAL_STORAGE)
            log(f"MANAGE_EXTERNAL_STORAGE: {st}")
            if st != ft.PermissionStatus.GRANTED:
                st2 = app.ph.request_permission(ft.PermissionType.STORAGE)
                log(f"STORAGE: {st2}")
                if st2 != ft.PermissionStatus.GRANTED:
                    toast("Hãy bật 'Truy cập mọi tệp' để ghi vào thư mục Download")
                    app.ph.open_app_settings()
        except Exception as ex:
            log(f"Lỗi xin quyền: {ex!r}")
            toast("Không xin được quyền tự động - hãy bật 'Truy cập mọi tệp' trong Cài đặt > Ứng dụng.")

    # ======================================================================
    # HÀNG 1: HEADER THU GỌN
    # ======================================================================
    header_text = ft.Text("Chưa nạp dữ liệu", size=12, max_lines=1, overflow=ft.TextOverflow.ELLIPSIS, expand=True)

    def update_header():
        d = app.data
        mb = cache_size() / 1048576
        if d:
            header_text.value = (f"Đã nạp: {vn_int(len(d.rows))} cầu thủ | {vn_int(len(d.offer_cur))} Offer"
                                 f" | Cache {mb:.0f} MB")
        else:
            header_text.value = f"Chưa nạp dữ liệu | Cache {mb:.0f} MB"

    btn_pick = ft.ElevatedButton(
        "APK/ZIP", icon=ft.Icons.FOLDER_OPEN, height=40, expand=True,
        on_click=lambda e: picker_archive.pick_files(
            dialog_title="Chọn file lưu trữ (.apk/.zip)", allow_multiple=False,
            file_type=ft.FilePickerFileType.ANY))
    btn_loose = ft.ElevatedButton(
        ".DAT/.PAK", icon=ft.Icons.DESCRIPTION, height=40, expand=True,
        on_click=lambda e: picker_loose.pick_files(
            dialog_title="Chọn 2-3 tệp rời (.dat / .pak)", allow_multiple=True,
            file_type=ft.FilePickerFileType.ANY))
    btn_perm = ft.IconButton(ft.Icons.LOCK_OPEN, tooltip="Cấp quyền bộ nhớ", on_click=request_storage)
    header_btns = ft.Row([btn_pick, btn_loose, btn_perm], spacing=4)
    btn_collapse = ft.IconButton(ft.Icons.EXPAND_LESS, tooltip="Thu gọn / mở rộng", icon_size=20)

    def toggle_header(e=None, force=None):
        show = (not header_btns.visible) if force is None else force
        header_btns.visible = show
        btn_collapse.icon = ft.Icons.EXPAND_LESS if show else ft.Icons.EXPAND_MORE
        page.update()

    btn_collapse.on_click = toggle_header

    # ---------- nạp dữ liệu ----------
    def after_load(d):
        btn_export.text = "Xuất APK" if d.mode == "apk" else "Xuất DAT/PAK"
        tpl = d.template_rec
        tf_nat.value = str(u16(tpl, 114))
        tf_height.value = str(u16(tpl, 140))
        tf_weight.value = str(u16(tpl, 142))
        for dd, code in ((dd_pos, tpl[144]), (dd_foot, u16(tpl, 148))):
            if any(o.key == str(code) for o in dd.options):
                dd.value = str(code)
        exit_edit(clear=True)
        set_look(bytes(tpl[116:140]), "Ngoại hình: thẻ mẫu mặc định")
        app.page_no = 0
        update_header()
        refresh_list()
        toggle_header(force=False)          # nạp xong -> thu gọn header, dồn chiều cao cho vùng giữa

    def run_load(fn, arg, sources):
        set_busy(True, "Đang giải mã dữ liệu...")
        try:
            app.data = None
            CURRENT_SOURCES.clear()
            freed = cleanup_cache(protect=sources)      # Mốc 2: dọn dự án cũ, giữ tệp vừa chọn
            if freed:
                log(f"Đã dọn {freed / 1048576:.1f} MB cache của dự án trước")
            CURRENT_SOURCES.update(_norm_path(s) for s in sources)

            app.data = fn(arg, log)
            after_load(app.data)
            toast("Đã nạp dữ liệu thành công")
        except Exception as ex:
            app.data = None
            CURRENT_SOURCES.clear()
            update_header()
            log(f"✖ Lỗi nạp: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)
            update_header()
            page.update()

    def on_archive_picked(e: ft.FilePickerResultEvent):
        if not e.files:
            return
        path = e.files[0].path
        if not path:
            toast("Không lấy được đường dẫn tệp (chế độ web không được hỗ trợ)")
            return
        register_picked(path)
        page.run_thread(run_load, load_archive, path, [path])

    def on_loose_picked(e: ft.FilePickerResultEvent):
        if not e.files:
            return
        paths = [f.path for f in e.files if f.path]
        if len(paths) < 2:
            toast("Hãy chọn cùng lúc 2-3 tệp: market.dat, bootstrap.dat, playerphotos.pak")
            return
        for p in paths:
            register_picked(p)
        page.run_thread(run_load, load_loose, paths, paths)

    picker_archive = ft.FilePicker(on_result=on_archive_picked)
    picker_loose = ft.FilePicker(on_result=on_loose_picked)
    page.overlay.extend([picker_archive, picker_loose])

    # ======================================================================
    # TAB 1: DANH SÁCH CẦU THỦ & OFFER
    # ======================================================================
    search = ft.TextField(label="Tìm tên / họ / PID (không phân biệt hoa-thường, dấu)", dense=True,
                          prefix_icon=ft.Icons.SEARCH, expand=True)
    btn_filter = ft.IconButton(ft.Icons.FILTER_LIST, tooltip="Bộ lọc")
    only_offer = ft.Checkbox(label="Chỉ đang bật Offer", value=False)
    only_edited = ft.Checkbox(label="Chỉ đã sửa / tạo mới", value=False)
    dd_status = ft.Dropdown(
        label="Trạng thái", value="all", dense=True, expand=True,
        options=[ft.dropdown.Option(key="all", text="Tất cả"),
                 ft.dropdown.Option(key="on", text="Đang bật (Active)"),
                 ft.dropdown.Option(key="off", text="Đã ẩn (Disabled)")])
    dd_psize = ft.Dropdown(
        label="Cầu thủ/trang", value="50", dense=True, width=130,
        options=[ft.dropdown.Option(key=str(n), text=str(n)) for n in PAGE_SIZES])
    filters_box = ft.Container(visible=False, content=ft.Column([
        ft.Row([only_offer, only_edited], wrap=True, spacing=8),
        ft.Row([dd_status, dd_psize], spacing=8)], spacing=4))

    sort_btns = {}

    def sort_text(key):
        base, arrows = next((b, a) for k, b, a in SORTS if k == key)
        st = app.sort_state if app.sort_key == key else 0
        return base if st == 0 else f"{base} {arrows[st - 1]}"

    def sync_sort_buttons():
        for k, btn in sort_btns.items():
            btn.text = sort_text(k)
            btn.bgcolor = ft.Colors.PRIMARY_CONTAINER if app.sort_key == k else None

    def on_sort(key):
        if app.sort_key != key:
            app.sort_key, app.sort_state = key, 1
        else:
            app.sort_state = (app.sort_state + 1) % 3
            if app.sort_state == 0:
                app.sort_key = None
        app.page_no = 0
        sync_sort_buttons()
        refresh_list()

    for k, label, _ in SORTS:
        sort_btns[k] = ft.ElevatedButton(label, height=34, on_click=lambda e, key=k: on_sort(key))
    sort_row = ft.Row(list(sort_btns.values()), scroll=ft.ScrollMode.AUTO, spacing=6)

    count_text = ft.Text("", size=12, expand=True, text_align=ft.TextAlign.CENTER)
    btn_prev = ft.IconButton(ft.Icons.CHEVRON_LEFT, tooltip="Trang trước")
    btn_next = ft.IconButton(ft.Icons.CHEVRON_RIGHT, tooltip="Trang sau")
    list_view = ft.ListView(expand=True, spacing=2)

    def view_rows():
        d = app.data
        q = norm(search.value or "").strip()
        status_f = dd_status.value or "all"
        rows = []
        for r in d.rows:
            if q and q not in r["key"]:
                continue
            pid = r["pid"]
            if only_offer.value and pid not in d.offer_cur:
                continue
            if only_edited.value and pid not in d.edited and pid not in d.created:
                continue
            if status_f == "on" and r["disabled"]:
                continue
            if status_f == "off" and not r["disabled"]:
                continue
            rows.append(r)
        if app.sort_key:
            rows.sort(key=SORT_KEYS[app.sort_key],
                      reverse=(app.sort_state == 2) if app.sort_key == "name" else (app.sort_state == 1))
        return rows

    def toggle_offer(pid, on):
        d = app.data
        if not d:
            return
        for s in (d.offer_cur, d.expl_cur):
            s.add(pid) if on else s.discard(pid)
        update_header()
        page.update()

    def toggle_disable(pid):
        d = app.data
        try:
            r = d.row_of[pid]
            set_disabled(d, pid, not r["disabled"])
            d.edited.add(pid)
            refresh_row(d, pid)
            log(f"{'Disable' if r['disabled'] else 'Enable'} PID {pid}")
        except Exception as ex:
            toast(f"Lỗi: {ex}")
            return
        refresh_list()

    def build_row(r):
        d = app.data
        pid, dis = r["pid"], r["disabled"]
        tags = []
        if pid in d.created:
            tags.append("[Mới]")
        elif pid in d.edited:
            tags.append("[Đã sửa]")
        if dis:
            tags.append("[DISABLED - Ẩn khỏi chợ]")
        price = vn_int(r["price"]) if r["price"] is not None else "—"
        sub = [ft.Text(f"PID {pid} • {POS_NAMES.get(r['pos'], r['pos'])} • OVR {r['ovr']} • Giá {price}", size=11)]
        if tags:
            sub.append(ft.Text(" ".join(tags), size=11,
                               color=ft.Colors.ERROR if dis else ft.Colors.PRIMARY, weight=ft.FontWeight.W_600))
        trailing = ft.Row([
            ft.IconButton(ft.Icons.VISIBILITY if dis else ft.Icons.VISIBILITY_OFF, icon_size=20,
                          tooltip="Enable" if dis else "Disable", on_click=lambda e, p=pid: toggle_disable(p)),
            ft.Switch(value=pid in d.offer_cur, tooltip="Offer",
                      on_change=lambda e, p=pid: toggle_offer(p, e.control.value)),
        ], tight=True, spacing=0)
        tile = ft.ListTile(
            title=ft.Text(r["disp"], weight=ft.FontWeight.BOLD, size=14, max_lines=1,
                          overflow=ft.TextOverflow.ELLIPSIS),
            subtitle=ft.Column(sub, spacing=0, tight=True), trailing=trailing, dense=True,
            on_click=lambda e, p=pid: open_detail(p))
        return ft.Card(content=ft.Container(content=tile, opacity=0.45 if dis else 1.0))

    def refresh_list(e=None):
        d = app.data
        list_view.controls.clear()
        if not d:
            count_text.value = "Hãy nạp dữ liệu trước"
            page.update()
            return
        rows = view_rows()
        size = app.page_size
        pages = max(1, -(-len(rows) // size))
        app.page_no = min(max(app.page_no, 0), pages - 1)
        for r in rows[app.page_no * size:(app.page_no + 1) * size]:
            list_view.controls.append(build_row(r))
        count_text.value = f"Trang {app.page_no + 1}/{pages} • {vn_int(len(rows))} kết quả"
        btn_prev.disabled = app.page_no <= 0
        btn_next.disabled = app.page_no >= pages - 1
        page.update()

    def goto(delta):
        app.page_no += delta
        refresh_list()

    btn_prev.on_click = lambda e: goto(-1)
    btn_next.on_click = lambda e: goto(1)

    def reset_and_refresh(e=None):
        app.page_no = 0
        refresh_list()

    def on_search_change(e):
        """Live search: debounce ~180ms sau phím gõ cuối."""
        if app.timer is not None:
            app.timer.cancel()
        app.timer = threading.Timer(0.18, reset_and_refresh)
        app.timer.daemon = True
        app.timer.start()

    def on_psize(e):
        app.page_size = int(dd_psize.value or 50)
        reset_and_refresh()

    def toggle_filters(e):
        filters_box.visible = not filters_box.visible
        page.update()

    search.on_change = on_search_change
    only_offer.on_change = reset_and_refresh
    only_edited.on_change = reset_and_refresh
    dd_status.on_change = reset_and_refresh
    dd_psize.on_change = on_psize
    btn_filter.on_click = toggle_filters

    tab1 = ft.Container(expand=True, padding=4, content=ft.Column([
        ft.Row([search, btn_filter], spacing=4), sort_row, filters_box,
        list_view,
        ft.Row([btn_prev, count_text, btn_next], alignment=ft.MainAxisAlignment.CENTER),
    ], expand=True, spacing=4))

    # ======================================================================
    # TAB 2: TẠO MỚI / SỬA CẦU THỦ
    # ======================================================================
    mode_text = ft.Text("Đang tạo cầu thủ mới", weight=ft.FontWeight.BOLD, expand=True)
    btn_cancel_edit = ft.TextButton("Hủy sửa", visible=False)
    pid_text = ft.Text("", size=12, visible=False)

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

    # -- tìm cầu thủ mẫu (dùng chung cho quốc tịch / ngoại hình / màu da) --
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

    nat_search, nat_dd = make_finder("Lấy Quốc tịch từ cầu thủ mẫu (gõ tên)", pick_nation)

    # -- ngoại hình 3D: chuỗi hex 24B + bộ sửa từng byte --
    tf_look_hex = ft.TextField(label="Ngoại hình 3D - 24 byte (48 ký tự hex)", text_size=13)
    look_status = ft.Text("Ngoại hình: thẻ mẫu mặc định", size=12)
    cells = []

    def cell_values():
        out = []
        for c in cells:
            v = (c.value or "").strip()
            if len(v) != 2:
                return None
            out.append(int(v, 16))
        return bytes(out)

    def set_look(b, msg=None):
        b = bytes(b)
        if len(b) != LOOK_LEN:
            raise ValueError(f"Ngoại hình phải đúng {LOOK_LEN} byte")
        tf_look_hex.value = hex_line(b)
        for i, c in enumerate(cells):
            c.value = f"{b[i]:02X}"
        if msg:
            look_status.value = msg
        try:
            page.update()
        except Exception:
            pass

    def current_look():
        """24 byte hiện tại trong ô hex; rỗng -> None (dùng ngoại hình mẫu)."""
        t = (tf_look_hex.value or "").strip()
        return parse_hex(t) if t else None

    def on_hex_change(e):
        try:
            b = parse_hex(tf_look_hex.value)
            for i, c in enumerate(cells):
                c.value = f"{b[i]:02X}"
            look_status.value = "Ngoại hình: hợp lệ (24 byte)"
        except ValueError as ex:
            look_status.value = f"Ngoại hình: {ex}"
        page.update()

    def on_cell_change(e):
        b = cell_values()
        if b is not None:
            tf_look_hex.value = hex_line(b)
            look_status.value = "Ngoại hình: sửa từng byte"
            page.update()

    tf_look_hex.on_change = on_hex_change
    for i in range(LOOK_LEN):
        cells.append(ft.TextField(
            label=str(i), width=58, dense=True, text_size=13, text_align=ft.TextAlign.CENTER, max_length=2,
            content_padding=6, input_filter=ft.InputFilter(allow=True, regex_string=r"[0-9a-fA-F]",
                                                           replacement_string=""),
            on_change=on_cell_change))
    byte_editor = ft.ExpansionTile(
        title=ft.Text("Bộ sửa từng byte (dò byte màu da / tóc / mặt)", size=13),
        controls=[ft.Container(padding=6, content=ft.Row(cells, wrap=True, spacing=4, run_spacing=4))])

    def pick_look(pid):
        d = app.data
        rec = d.dbp.get(pid)
        if rec is None:
            return
        try:
            before = current_look() or bytes(d.template_rec[116:140])
        except ValueError:
            before = bytes(d.template_rec[116:140])
        new = bytes(rec[116:140])
        diff = [str(i) for i in range(LOOK_LEN) if before[i] != new[i]]
        set_look(new, f"Ngoại hình: sao chép từ PID {pid}. Khác ở byte: {', '.join(diff) or 'không có'}")

    def use_template_look(e=None):
        if app.data:
            set_look(app.data.template_rec[116:140], "Ngoại hình: thẻ mẫu mặc định")

    look_search, look_dd = make_finder("Cách B - Sao chép 24B ngoại hình từ cầu thủ mẫu", pick_look)

    # -- mã màu da: người dùng khai báo vị trí byte sau khi dò được --
    tf_skin_idx = ft.TextField(label="Vị trí byte màu da (0-23, vd: 5 hoặc 5,6) - để trống nếu chưa dò ra",
                               expand=True)
    tf_skin_val = ft.TextField(label="Mã màu da (hex, vd: 2A hoặc 2A 1F)", expand=True)

    def skin_indexes():
        idx = parse_idx(tf_skin_idx.value)
        if not idx:
            raise ValueError("Hãy nhập vị trí byte màu da trước (dùng bộ sửa từng byte để dò)")
        return idx

    def read_skin(e=None):
        try:
            idx = skin_indexes()
            look = current_look() or bytes(app.data.template_rec[116:140])
            tf_skin_val.value = hex_line([look[i] for i in idx])
            page.update()
        except ValueError as ex:
            toast(str(ex))

    def apply_skin(e=None):
        try:
            idx = skin_indexes()
            vals = parse_hex(tf_skin_val.value, len(idx))
            look = bytearray(current_look() or bytes(app.data.template_rec[116:140]))
            for i, v in zip(idx, vals):
                look[i] = v
            set_look(look, f"Ngoại hình: đã áp mã màu da vào byte {', '.join(map(str, idx))}")
        except ValueError as ex:
            toast(str(ex))

    def pick_skin(pid):
        try:
            idx = skin_indexes()
            rec = app.data.dbp.get(pid)
            look = bytearray(current_look() or bytes(app.data.template_rec[116:140]))
            for i in idx:
                look[i] = rec[116 + i]
            set_look(look, f"Ngoại hình: lấy màu da (byte {', '.join(map(str, idx))}) từ PID {pid}")
        except ValueError as ex:
            toast(str(ex))

    skin_search, skin_dd = make_finder("Cách C - Lấy riêng màu da từ cầu thủ mẫu B", pick_skin)

    # -- 10 chỉ số (thứ tự UI) --
    ovr_text = ft.Text("OVR 0", size=28, weight=ft.FontWeight.BOLD, color=ft.Colors.PRIMARY)
    sliders, stat_labels = {}, {}

    def stat_values():
        return {n: int(s.value) for n, s in sliders.items()}

    def update_ovr():
        ira = calc_ira({n: v * 10 for n, v in stat_values().items()})
        ovr_text.value = f"OVR {ira // 100}  (IRa {ira})"

    stat_rows = []
    for name in STAT_ORDER_UI:
        val = ft.Text("60", width=36, text_align=ft.TextAlign.RIGHT, weight=ft.FontWeight.BOLD)

        def on_change(e, val=val):
            val.value = str(int(e.control.value))
            update_ovr()
            page.update()

        sl = ft.Slider(min=0, max=STAT_MAX, divisions=STAT_MAX, value=60, expand=True, on_change=on_change)
        sliders[name], stat_labels[name] = sl, val
        stat_rows.append(ft.Row([ft.Text(name, width=44, weight=ft.FontWeight.W_600), sl, val]))
    update_ovr()

    # -- ảnh --
    photo_holder = ft.Container()
    photo_name = ft.Text("Chưa chọn ảnh (giữ ảnh mặc định của ô trống)", size=12)

    def on_image_picked(e: ft.FilePickerResultEvent):
        if not e.files or not e.files[0].path:
            return
        register_picked(e.files[0].path)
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
        "Chọn ảnh từ thư viện", icon=ft.Icons.PHOTO_LIBRARY, height=44,
        on_click=lambda e: picker_image.pick_files(
            dialog_title="Chọn ảnh", allow_multiple=False, file_type=ft.FilePickerFileType.IMAGE))
    sw_offer = ft.Switch(label="Thêm vào danh sách Offer", value=True)

    # -- đọc form / chế độ sửa --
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
        price = number(tf_price, "Giá tiền", 0, 2_000_000_000) if (tf_price.value or "").strip() else None
        stats = stat_values()
        stored = {n: v * 10 for n, v in stats.items()}
        if app.edit_pid is not None and app.edit_raw:        # giữ nguyên giá trị gốc nếu thanh trượt không đổi
            for n, v in stats.items():
                orig = app.edit_raw[n]
                if v == min(STAT_MAX, round(orig / 10)):
                    stored[n] = orig
        return dict(first=first, last=last, display=disp,
                    nation=number(tf_nat, "Mã quốc tịch", 0, 65535),
                    height=number(tf_height, "Chiều cao", 100, 250),
                    weight=number(tf_weight, "Cân nặng", 30, 200),
                    pos=pos, pos2=pos if dd_pos2.value in (None, "same") else int(dd_pos2.value),
                    foot=int(dd_foot.value or 1), stats=stats, stored=stored,
                    price=price, look=current_look())

    def reset_form_fields():
        for tf in (tf_first, tf_last, tf_disp, tf_price, nat_search, look_search, skin_search):
            tf.value = ""
        nat_dd.visible = look_dd.visible = skin_dd.visible = False
        app.image_path = None
        photo_holder.content = None
        photo_name.value = "Chưa chọn ảnh (giữ ảnh mặc định của ô trống)"

    def exit_edit(e=None, clear=False):
        app.edit_pid = app.edit_raw = None
        mode_text.value = "Đang tạo cầu thủ mới"
        pid_text.visible = btn_cancel_edit.visible = btn_delete.visible = False
        sw_offer.visible = True
        btn_save.text = "Thêm cầu thủ này"
        btn_save.icon = ft.Icons.PERSON_ADD
        if clear or e is not None:
            reset_form_fields()
        page.update()

    def load_into_editor(pid):
        d = app.data
        rec = d.dbp.get(pid)
        if rec is None:
            toast("Không tìm thấy bản ghi DBp")
            return
        reset_form_fields()
        app.edit_pid, app.edit_raw = pid, stats_from_record(rec)
        disp = get_str(rec, 80, 32)
        tf_first.value, tf_last.value, tf_disp.value = get_str(rec, 0, 32), get_str(rec, 32, 48), disp
        tf_nat.value, tf_height.value, tf_weight.value = str(u16(rec, 114)), str(u16(rec, 140)), str(u16(rec, 142))
        ensure_option(dd_pos, rec[144])
        ensure_option(dd_pos2, rec[145])
        ensure_option(dd_foot, u16(rec, 148))
        dd_pos.value = str(rec[144])
        dd_pos2.value = "same" if rec[145] == rec[144] else str(rec[145])
        dd_foot.value = str(u16(rec, 148))
        for n, sl in sliders.items():
            v = min(STAT_MAX, round(app.edit_raw[n] / 10))
            sl.value = v
            stat_labels[n].value = str(v)
        update_ovr()
        set_look(bytes(rec[116:140]), f"Ngoại hình: của PID {pid}")
        price = price_of(d.players.get(str(pid)))
        tf_price.value = "" if price is None else str(price)
        mode_text.value = f"Đang SỬA: {disp} (PID {pid})"
        pid_text.value = f"PID {pid} (chỉ đọc - đổi PID sẽ làm đứt liên kết đội hình)"
        pid_text.visible = btn_cancel_edit.visible = True
        btn_delete.visible = pid in d.created
        sw_offer.visible = False
        btn_save.text = "Lưu cầu thủ"
        btn_save.icon = ft.Icons.SAVE
        tabs.selected_index = 1
        page.update()

    btn_cancel_edit.on_click = lambda e: exit_edit(e)

    def on_save(e):
        d = app.data
        if not d:
            toast("Hãy nạp dữ liệu trước")
            return
        set_busy(True, "Đang lưu cầu thủ...")
        try:
            f = read_form()
            if app.edit_pid is not None:
                ovr = update_player(d, app.edit_pid, f, app.image_path, log)
                toast(f"Đã lưu PID {app.edit_pid} (OVR {ovr}). Nhớ bấm nút Xuất.")
                exit_edit(clear=True)
            else:
                pid, ovr = create_player(d, f, app.image_path, sw_offer.value, log)
                toast(f"Đã thêm PID {pid} (OVR {ovr}). Nhớ bấm nút Xuất.")
                reset_form_fields()
            update_header()
            refresh_list()
        except Exception as ex:
            log(f"✖ Lỗi lưu cầu thủ: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)

    btn_save = ft.FilledButton("Thêm cầu thủ này", icon=ft.Icons.PERSON_ADD, height=52, expand=True, on_click=on_save)

    def confirm_delete(pid):
        d = app.data

        def do(e):
            close_dialog()
            try:
                delete_created(d, pid)
                log(f"Đã hủy cầu thủ tạo mới PID {pid}")
                exit_edit(clear=True)
                update_header()
                refresh_list()
            except Exception as ex:
                toast(f"Lỗi: {ex}")

        open_dialog(ft.AlertDialog(
            title=ft.Text("Hủy cầu thủ tạo mới?"),
            content=ft.Text(f"PID {pid} sẽ bị gỡ khỏi DBp, đội {TEAM_ID}, market và ảnh. "
                            "(Cầu thủ gốc không xóa được - hãy dùng Disable.)"),
            actions=[ft.TextButton("Không", on_click=close_dialog), ft.TextButton("Hủy cầu thủ", on_click=do)]))

    btn_delete = ft.OutlinedButton("Hủy / Xóa khỏi danh sách tạo mới", icon=ft.Icons.DELETE, visible=False,
                                   on_click=lambda e: confirm_delete(app.edit_pid))

    tab2 = ft.Column(scroll=ft.ScrollMode.AUTO, expand=True, spacing=6, controls=[
        card(ft.Row([mode_text, btn_cancel_edit]), pid_text),
        card(ft.Text("Thông tin", weight=ft.FontWeight.BOLD),
             ft.Row([tf_first, tf_last]), tf_disp,
             ft.Row([dd_pos, dd_pos2]), dd_foot,
             ft.Row([tf_height, tf_weight]), tf_nat,
             ft.Text("Gợi ý quốc tịch: Tây Ban Nha 0 • Brazil 5 • Argentina 6 • Bồ Đào Nha 8 • Pháp 10 • Anh 13",
                     size=11, italic=True),
             nat_search, nat_dd),
        card(ft.Text("Ngoại hình 3D (24 byte) & màu da", weight=ft.FontWeight.BOLD),
             tf_look_hex, look_status,
             ft.Row([ft.OutlinedButton("Cách A: thẻ mẫu mặc định", on_click=use_template_look)], wrap=True),
             look_search, look_dd, byte_editor,
             ft.Divider(),
             ft.Text("Mã màu da (khai báo byte sau khi dò ra)", size=12),
             ft.Row([tf_skin_idx]), ft.Row([tf_skin_val]),
             ft.Row([ft.OutlinedButton("Đọc màu da", on_click=read_skin),
                     ft.OutlinedButton("Áp mã màu da", on_click=apply_skin)], wrap=True),
             skin_search, skin_dd),
        card(ft.Row([ft.Text("Chỉ số (0-100)", weight=ft.FontWeight.BOLD), ovr_text],
                    alignment=ft.MainAxisAlignment.SPACE_BETWEEN), *stat_rows),
        card(ft.Text("Giá", weight=ft.FontWeight.BOLD), tf_price),
        card(ft.Text("Ảnh thẻ (256×256 WebP lossless)", weight=ft.FontWeight.BOLD),
             btn_photo, photo_name, photo_holder),
        card(sw_offer, ft.Row([btn_save]), btn_delete),
    ])

    # ======================================================================
    # CHI TIẾT CẦU THỦ (hộp thoại)
    # ======================================================================
    def open_detail(pid):
        d = app.data
        rec = d.dbp.get(pid) if d else None
        if rec is None:
            return
        ent = d.players.get(str(pid))
        stats = stats_from_record(rec)
        ira = calc_ira(stats)
        look = bytes(rec[116:140])
        nation = u16(rec, 114)
        flag = u16(rec, 172)
        foot = u16(rec, 148)
        price = price_of(ent)
        dis = is_disabled(ent)
        tags = ("[Mới] " if pid in d.created else "") + ("[Đã sửa] " if pid in d.edited else "")
        try:
            sidx = parse_idx(tf_skin_idx.value)
        except ValueError:
            sidx = []
        skin = hex_line([look[i] for i in sidx]) if sidx else "chưa khai báo vị trí byte (xem Tab 2)"

        def kv(label, value):
            return ft.Text(f"{label}: {value}", size=12, selectable=True)

        stat_txt = " • ".join(f"{n} {stats[n] / 10:g}" for n in STAT_ORDER_DB)
        tf_p = ft.TextField(label="Giá (bội số của 5)", value="" if price is None else str(price), dense=True,
                            expand=True, **NUM_KW)

        def save_price(e):
            try:
                p = set_price(d, pid, int((tf_p.value or "").strip()))
            except ValueError as ex:
                toast(str(ex) if "market" in str(ex) else "Giá phải là số nguyên")
                return
            d.edited.add(pid)
            refresh_row(d, pid)
            refresh_list()
            toast(f"Đã đặt giá {vn_int(p)} cho PID {pid}")
            open_detail(pid)

        def use_nation(e):
            tf_nat.value = str(nation)
            close_dialog()
            tabs.selected_index = 1
            toast(f"Đã gán quốc tịch {nation} sang form")
            page.update()

        def use_look(e):
            if app.edit_pid is not None:
                exit_edit(clear=True)
            set_look(look, f"Ngoại hình: sao chép từ PID {pid} (cả màu da)")
            close_dialog()
            tabs.selected_index = 1
            toast("Đã chuyển 24B ngoại hình (kèm màu da) sang form")
            page.update()

        def copy_hex(e):
            page.set_clipboard(hex_line(look))
            toast("Đã copy chuỗi hex 24 byte")

        def do_edit(e):
            close_dialog()
            load_into_editor(pid)

        def do_toggle(e):
            toggle_disable(pid)
            open_detail(pid)

        body = ft.Column(scroll=ft.ScrollMode.AUTO, spacing=4, width=330, height=440, controls=[
            ft.Text(f"{tags}{get_str(rec, 80, 32)}", weight=ft.FontWeight.BOLD, size=15),
            kv("Tên", get_str(rec, 0, 32)), kv("Họ (in trên áo)", get_str(rec, 32, 48)),
            kv("PID", f"{pid} (chỉ đọc)"),
            kv("Vị trí chính / phụ", f"{POS_NAMES.get(rec[144], rec[144])} ({rec[144]}) / "
                                      f"{POS_NAMES.get(rec[145], rec[145])} ({rec[145]})"),
            kv("Chân thuận", f"{FOOT_NAMES.get(foot, '?')} ({foot})"),
            kv("Cao / Nặng", f"{u16(rec, 140)} cm / {u16(rec, 142)} kg"),
            ft.Divider(height=6),
            kv("Giá", "—" if price is None else vn_int(price)),
            kv("Offer", "Bật" if pid in d.offer_cur else "Tắt"),
            kv("Trạng thái chợ", "DISABLED - Ẩn khỏi chợ" if dis else "Active"),
            ft.Row([tf_p, ft.OutlinedButton("Lưu giá", on_click=save_price)]),
            ft.Divider(height=6),
            kv("Chỉ số", stat_txt),
            kv("IRa / OVR", f"{ira} / {ira // 100}"),
            ft.Divider(height=6),
            kv("Quốc tịch (u16 @114)", f"{nation} (0x{nation:04X})"),
            kv("Cờ trạng thái (@172)", f"0x{flag:04X}" + ("  [có ảnh thẻ]" if flag & PHOTO_FLAG else "")),
            kv("Mã màu da", skin),
            ft.Text("Ngoại hình 3D (24 byte, @116-139):", size=12),
            ft.Text(hex_block(look), size=12, selectable=True, font_family="monospace"),
            ft.Row([ft.OutlinedButton("Lấy Quốc tịch làm mẫu", on_click=use_nation),
                    ft.OutlinedButton("Sao chép 24B 3D + màu da", on_click=use_look),
                    ft.OutlinedButton("Copy Hex", on_click=copy_hex)], wrap=True, spacing=6),
        ])
        actions = [
            ft.TextButton("Enable" if dis else "Disable", on_click=do_toggle),
            ft.TextButton("Chỉnh sửa", on_click=do_edit),
            ft.TextButton("Đóng", on_click=close_dialog),
        ]
        open_dialog(ft.AlertDialog(title=ft.Text("Chi tiết cầu thủ"), content=body, actions=actions,
                                   content_padding=12))

    # ======================================================================
    # HÀNG 3: FOOTER MỎNG + NHẬT KÝ + CACHE
    # ======================================================================
    cache_text = ft.Text("Cache tạm: 0 MB", size=13, weight=ft.FontWeight.W_600)

    def refresh_cache_label():
        cache_text.value = f"Cache tạm: {cache_size() / 1048576:.1f} MB"
        update_header()
        try:
            page.update()
        except Exception:
            pass

    def do_clean(e=None):
        freed = cleanup_cache(protect=CURRENT_SOURCES)
        refresh_cache_label()
        short_status(f"Đã giải phóng {freed / 1048576:.1f} MB")
        toast(f"Đã giải phóng {freed / 1048576:.1f} MB (giữ lại bản sao file đang nạp)")

    def do_close_project(e=None):
        app.data = None
        CURRENT_SOURCES.clear()
        exit_edit(clear=True)
        freed = cleanup_cache()
        gc.collect()
        refresh_list()
        update_header()
        refresh_cache_label()
        short_status(f"Đã đóng dự án, giải phóng {freed / 1048576:.1f} MB")
        close_dialog()

    def open_log(e=None):
        cache_text.value = f"Cache tạm: {cache_size() / 1048576:.1f} MB"
        open_dialog(ft.AlertDialog(
            title=ft.Text("Nhật ký & Cache"),
            content=ft.Column([
                cache_text,
                ft.Row([ft.OutlinedButton("Dọn Cache", icon=ft.Icons.CLEANING_SERVICES, on_click=do_clean),
                        ft.OutlinedButton("Đóng dự án + dọn sạch", on_click=do_close_project)],
                       wrap=True, spacing=6),
                ft.Text("Cache tự dọn khi mở app, khi nạp file mới và khi thoát. "
                        "'Dọn Cache' giữ lại bản sao file đang nạp để còn xuất lại được.", size=11),
                ft.Divider(height=6), log_view], tight=True, width=330, scroll=ft.ScrollMode.AUTO),
            actions=[ft.TextButton("Đóng", on_click=close_dialog)]))

    # ---------- xuất ----------
    def on_export(e):
        if not app.data:
            toast("Hãy nạp dữ liệu trước")
            return
        page.run_thread(export_task)

    def export_task():
        d = app.data
        set_busy(True, "Đang chuẩn bị...")
        try:
            is_android = page.platform == ft.PagePlatform.ANDROID
            out_dir = get_output_dir(is_android)
            if is_android and not out_dir.startswith("/storage/emulated/0/Download"):
                log("⚠ Không ghi được vào Download - bấm biểu tượng khóa để cấp quyền 'Truy cập mọi tệp'. "
                    "Đang dùng thư mục dự phòng.")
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
            refresh_cache_label()
            open_dialog(ft.AlertDialog(title=ft.Text("Xuất thành công"), content=ft.Text(msg),
                                       actions=[ft.TextButton("Đóng", on_click=close_dialog)]))
        except Exception as ex:
            log(f"✖ Lỗi xuất: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)

    btn_export = ft.FilledButton("Xuất APK/DAT", icon=ft.Icons.SAVE_ALT, height=44, on_click=on_export)

    footer = ft.Container(
        height=52, padding=ft.padding.symmetric(horizontal=4),
        content=ft.Row([ft.IconButton(ft.Icons.ARTICLE, tooltip="Nhật ký & Cache", on_click=open_log),
                        status, btn_export], spacing=4))

    # ======================================================================
    # BỐ CỤC TỔNG
    # ======================================================================
    tabs = ft.Tabs(selected_index=0, expand=True, tabs=[
        ft.Tab(text="Danh sách & Offer", icon=ft.Icons.LIST_ALT, content=tab1),
        ft.Tab(text="Tạo mới & Tùy chỉnh", icon=ft.Icons.PERSON_ADD, content=tab2),
    ])
    page.add(ft.Row([header_text, btn_collapse], spacing=0), header_btns, tabs, bar, footer)

    # Mốc 1 (khởi động): dọn bản sao tệp tạm còn sót lại từ phiên trước
    # Mốc 4 (thoát): dọn khi phiên ngắt kết nối (tệp nguồn đang nạp được giữ lại)
    page.on_disconnect = lambda e: cleanup_cache(CURRENT_SOURCES)

    def startup_clean():
        freed = cleanup_cache()
        if freed:
            log(f"Khởi động: đã dọn {freed / 1048576:.1f} MB cache còn sót lại")
        update_header()
        page.update()

    page.run_thread(startup_clean)
    update_header()
    sync_sort_buttons()
    page.update()


ft.app(target=main)
