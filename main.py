# -*- coding: utf-8 -*-
"""
DLS Pak Editor - ứng dụng Flet (Android) để đọc / chỉnh sửa / đóng gói lại
tệp lưu trữ .apk/.zip chứa dữ liệu JSON (đã mã hóa), bảng nhị phân và gói ảnh KPX.

Các giả định chưa kiểm chứng được (vì không có file mẫu) đều được đánh dấu
"GIẢ ĐỊNH" trong mã - hãy đối chiếu với dữ liệu thật của bạn:
  * Tên AAD khi giải mã (tự dò nhiều tên).
  * Cấu trúc header của KPX (tự dò bằng heuristic).
  * Tên khóa trong market.json (xem FIELD_KEYS / OVR_KEYS / PRICE_KEYS).
  * Giá trị số của Vị trí / Chân thuận (xem FOOT_OPTIONS).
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

try:  # extension xin quyền (chỉ cần trên Android)
    import flet_permission_handler as fph
except Exception:
    fph = None

# ============================================================================
# 0. HẰNG SỐ
# ============================================================================
KEY = bytes.fromhex("744eff868a3e94a07b3df16916c82d7e763b6211e61eea88cfba27c0c17e7765")

PREFIXES = ("dls24", "dls25")
DROICER_DIR = "assets/droicer/"
PAK_PATH = "assets/data/playerphotos.pak"

TEAM_ID = 348            # đội nhận cầu thủ mới trong bảng DB1
TEMPLATE_PID = 21548     # mục mẫu trong market.json / bản ghi mẫu trong DBp
COUNTER_KEYS = ("DBv", "PrDBv", "NDBv", "PRv", "TRv", "LRv")
STAT_NAMES = ["STR", "STA", "SPD", "ACC", "CON", "PAS", "SHO", "TAC", "GK1", "GK2"]

# GIẢ ĐỊNH: giá trị u16 tại offset 148. Sửa lại nếu game dùng quy ước khác.
FOOT_OPTIONS = [("Chân phải", 0), ("Chân trái", 1)]

# GIẢ ĐỊNH: tên khóa trong từng mục của market.json["players"]. Chỉ khóa nào
# thực sự có trong mục mẫu mới bị ghi đè, nên khai thừa cũng không sao.
FIELD_KEYS = {
    "pid": ("PID", "pid", "id", "player_id", "playerId"),
    "first": ("first_name", "firstName", "FN", "fn", "given_name"),
    "last": ("last_name", "lastName", "LN", "ln", "surname"),
    "display": ("display_name", "displayName", "name", "Name", "DN", "dn"),
    "nation": ("nationality", "nat", "Nat", "NAT", "country"),
    "height": ("height", "Height", "hgt"),
    "pos": ("position", "pos", "Pos"),
    "foot": ("foot", "Foot", "preferred_foot"),
}
OVR_KEYS = ("OVR", "ovr", "IRa", "ira", "rating")          # "IRa" nhận IRa, còn lại nhận OVR
PRICE_RAW_KEYS = ("raw_price", "price", "Price")           # nguồn giá thô của mục cùng PGP/OVR

SIG_RE = re.compile(r"^META-INF/[^/]+\.(SF|RSA|DSA|EC|MF)$", re.I)


# ============================================================================
# 1. MÃ HÓA / GIẢI MÃ
# ============================================================================
def dec(blob, name):
    pt = AESGCM(KEY).decrypt(blob[4:16], blob[16:], f"droicer/{name}.json".encode())
    return json.loads(zlib.decompress(pt))


def enc(obj, name):
    pt = zlib.compress(json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode(), 9)
    iv = os.urandom(12)
    return b"DRJ1" + iv + AESGCM(KEY).encrypt(iv, pt, f"droicer/{name}.json".encode())


def dec_auto(blob, candidates):
    """Thử lần lượt các tên AAD; trả về (đối tượng JSON, tên đúng) để mã hóa lại đúng tên."""
    if blob[:4] != b"DRJ1":
        raise ValueError("Tệp .dat không có tiền tố DRJ1")
    last = None
    for name in candidates:
        try:
            return dec(blob, name), name
        except Exception as ex:  # InvalidTag, zlib.error...
            last = ex
    raise ValueError(f"Không giải mã được (đã thử {candidates}): {last!r}")


def enc_names(prefix, kind):
    return [f"{prefix}-local-{kind}", f"local-{kind}", f"{prefix}-{kind}", kind]


# ============================================================================
# 2. TIỆN ÍCH JSON / BASE64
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


def to_int(x):
    try:
        return int(x)
    except (TypeError, ValueError):
        return None


def _is_num(v):
    return isinstance(v, (int, float)) and not isinstance(v, bool)


def b64z_decode(s):
    s = s.strip()
    return zlib.decompress(base64.b64decode(s + "=" * (-len(s) % 4)))


def b64z_encode(b):
    return base64.b64encode(zlib.compress(b, 9)).decode("ascii")


def norm(s):
    s = unicodedata.normalize("NFKD", str(s or "").lower())
    return "".join(c for c in s if not unicodedata.combining(c))


# ============================================================================
# 3. BẢNG NHỊ PHÂN DBp (cầu thủ) VÀ DB1 (đội hình)
# ============================================================================
def u16(buf, off):
    return struct.unpack_from("<H", buf, off)[0]


def put_str(buf, off, size, text):
    raw = text.encode("utf-16-le")[: size - 2]       # chừa 2 byte kết thúc chuỗi
    raw = raw[: len(raw) // 2 * 2]
    buf[off:off + size] = raw.ljust(size, b"\x00")


def get_str(buf, off, size):
    return bytes(buf[off:off + size]).decode("utf-16-le", "ignore").split("\x00")[0]


def calc_ira(s):
    """s = 10 giá trị ĐÃ NHÂN 10 (đúng như lưu trong bản ghi): STR..TAC; GK1/GK2 không tham gia."""
    return (15288 * s[0] + 5415 * s[1] + 15732 * s[2] + 12607 * s[3] + 21109 * s[4]
            + 10067 * s[5] + 9913 * s[6] + 9869 * s[7] + 4165000) // 10000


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

    def add(self, rec):
        self.records.append(rec)

    def serialize(self):
        recs = sorted(self.records, key=self.pid)            # sắp xếp theo PID tăng dần
        hdr = bytearray(self.header)
        struct.pack_into("<I", hdr, 8, len(recs))
        return bytes(hdr) + b"".join(bytes(r) for r in recs) + self.tail


def build_record(template, f):
    if len(template) < 174:
        raise ValueError(f"Bản ghi DBp quá ngắn ({len(template)}B)")
    rec = bytearray(template)                                # giữ nguyên ngoại hình (116-139) & phần còn lại
    put_str(rec, 0, 32, f["first"])
    put_str(rec, 32, 48, f["last"])
    put_str(rec, 80, 32, f["display"])
    struct.pack_into("<H", rec, 112, f["pid"])
    struct.pack_into("<H", rec, 114, f["nation"])
    struct.pack_into("<H", rec, 140, f["height"])
    struct.pack_into("<H", rec, 142, f["height"])
    rec[144] = f["pos"] & 0xFF
    rec[145] = f["pos"] & 0xFF
    struct.pack_into("<H", rec, 148, f["foot"])
    for i, v in enumerate(f["stats"]):
        struct.pack_into("<H", rec, 150 + 2 * i, v * 10)
    struct.pack_into("<H", rec, 172, f["flag"])
    return rec


class TeamTable:
    """DB1: header 8B + các khối 328B = team_id u32 | count u16 | 2B đệm | 40 x entry 8B.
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
            raise ValueError(f"Không có team_id {team_id} trong DB1")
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
    """Bảng file: 24B/file = nameOff u32 | size u32 | offset u32 | flag u32 | time u64.
    GIẢ ĐỊNH: header chứa (offset bảng, số file) ở một trong 16 u32 đầu; app tự dò
    cặp giá trị + gốc bảng tên hợp lý nhất."""
    ENTRY = 24
    NAME_RE = re.compile(rb"^[\w\-./ ]+\.webp$", re.I)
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
        for idx in {0, cnt // 2, cnt - 1}:
            name_off, size, off = struct.unpack_from("<III", self.data, toff + idx * self.ENTRY)
            name = self._name_at(base, name_off)
            if not name or not self.NAME_RE.match(name) or off + size > n:
                return False
        return True

    def _parse(self):
        d = self.data
        n = len(d)
        if n < 64:
            raise ValueError("pak quá nhỏ")
        words = struct.unpack_from("<16I", d, 0)
        bases = {0} | {w for w in words[1:] if 0 < w < n}
        found = None
        for ti in range(1, 16):
            toff = words[ti]
            if toff < 8 or toff >= n:
                continue
            for ci in range(1, 16):
                cnt = words[ci]
                if ci == ti or not (0 < cnt < 1_000_000) or toff + cnt * self.ENTRY > n:
                    continue
                for base in sorted(bases | {toff + cnt * self.ENTRY}):
                    if self._check(toff, cnt, base):
                        found = (toff, cnt, base)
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


def market_ovr(ent):
    for k in OVR_KEYS:
        v = ent.get(k)
        if _is_num(v):
            return int(v) // 100 if k.lower() == "ira" else int(v)
    return None


def peer_price(players, pgp, ovr, ovr_by_pid, skip):
    """Giá thô của các mục cùng PGP, OVR trùng (hoặc gần nhất nếu không có mục trùng)."""
    best_d, vals = 10 ** 9, []
    for k, e in players.items():
        if k == skip or not isinstance(e, dict) or e.get("PGP") != pgp:
            continue
        raw = next((e[x] for x in PRICE_RAW_KEYS if _is_num(e.get(x))), None)
        if raw is None:
            continue
        o = market_ovr(e)
        if o is None and k.isdigit():
            o = ovr_by_pid.get(int(k))
        if o is None:
            continue
        dist = abs(o - ovr)
        if dist < best_d:
            best_d, vals = dist, [raw]
        elif dist == best_d:
            vals.append(raw)
    return median(vals) if vals else None


def build_market_entry(d, pid, f, ira):
    players = d.players
    tpl_key = str(TEMPLATE_PID) if str(TEMPLATE_PID) in players else next(iter(players))
    ent = copy.deepcopy(players[tpl_key])
    ovr = ira // 100
    notes = []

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

    # 2) trường định danh ở mức gốc
    values = {k: f[k] for k in ("first", "last", "display", "nation", "height", "pos", "foot")}
    values["pid"] = pid
    for logical, keys in FIELD_KEYS.items():
        for k in keys:
            if k in ent and not isinstance(ent[k], (dict, list)):
                if isinstance(ent[k], str):
                    ent[k] = str(values[logical])
                elif _is_num(ent[k]) and not isinstance(values[logical], str):
                    ent[k] = values[logical]
                else:
                    continue
                notes.append(k)

    # 3) OVR / IRa
    for k in OVR_KEYS:
        if k in ent and _is_num(ent[k]):
            ent[k] = ira if k.lower() == "ira" else ovr
            notes.append(k)

    # 4) 10 chỉ số (kể cả khi nằm trong dict lồng nhau); giữ đúng thang đo của mẫu
    def set_stats(o):
        if isinstance(o, dict):
            for k, v in list(o.items()):
                ku = k.upper()
                if ku in STAT_NAMES and _is_num(v):
                    o[k] = f["stats"][STAT_NAMES.index(ku)] * (10 if abs(v) > 100 else 1)
                    notes.append(k)
                elif isinstance(v, (dict, list)):
                    set_stats(v)
        elif isinstance(o, list):
            for v in o:
                if isinstance(v, (dict, list)):
                    set_stats(v)
    set_stats(ent)

    # 5) PGP (học ánh xạ vị trí -> PGP từ dữ liệu có sẵn) và giá
    pgp = d.pos_pgp.get(f["pos"])
    if "PGP" in ent:
        if pgp is not None:
            ent["PGP"] = pgp
        pgp = ent["PGP"]
    raw = peer_price(players, pgp, ovr, d.ovr_by_pid, tpl_key)
    if raw is None:
        raw = next((ent[x] for x in PRICE_RAW_KEYS if _is_num(ent.get(x))), None)
        notes.append("(không có mục cùng PGP/OVR - dùng giá mẫu)")
    if raw is not None:
        price = int(round(raw / 5) * 5)
        for k in list(ent):
            if k.lower() == "raw_price" and _is_num(ent[k]):
                ent[k] = int(raw) if float(raw).is_integer() else raw
                notes.append(k)
            elif k.lower() == "price" and _is_num(ent[k]):
                ent[k] = price
                notes.append(f"{k}={price}")
    return ent, notes


# ============================================================================
# 6. NẠP DỮ LIỆU / TẠO CẦU THỦ
# ============================================================================
class Data:
    """Trạng thái làm việc sau khi giải mã file lưu trữ."""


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


def load_archive(path, log):
    if not zipfile.is_zipfile(path):
        raise ValueError("Đây không phải tệp zip/apk hợp lệ")
    d = Data()
    d.path = path
    d.created = []
    with zipfile.ZipFile(path) as zf:
        names = set(zf.namelist())
        d.prefix = next((p for p in PREFIXES
                         if f"{DROICER_DIR}{p}-local-market.dat" in names
                         and f"{DROICER_DIR}{p}-local-bootstrap.dat" in names), None)
        if not d.prefix:
            raise ValueError("Không thấy dls24/dls25-local-market.dat + bootstrap.dat trong assets/droicer/")
        d.market_path = f"{DROICER_DIR}{d.prefix}-local-market.dat"
        d.boot_path = f"{DROICER_DIR}{d.prefix}-local-bootstrap.dat"
        d.market, d.market_enc = dec_auto(zf.read(d.market_path), enc_names(d.prefix, "market"))
        d.boot, d.boot_enc = dec_auto(zf.read(d.boot_path), enc_names(d.prefix, "bootstrap"))
        log(f"Tiền tố: {d.prefix} | AAD market='{d.market_enc}', bootstrap='{d.boot_enc}'")
        d.pak = None
        if PAK_PATH in names:
            try:
                d.pak = KpxPak(bytearray(zf.read(PAK_PATH)))
                log(f"KPX: {d.pak.count} file, bảng @{d.pak.table_off}, {len(d.pak.index)} ảnh PID")
            except Exception as ex:
                log(f"⚠ Không đọc được playerphotos.pak (tính năng ảnh bị tắt): {ex}")
        else:
            log("⚠ Không có assets/data/playerphotos.pak")

    hp, h1 = find_key_holders(d.boot, "DBp"), find_key_holders(d.boot, "DB1")
    if not hp or not h1:
        raise ValueError("Không thấy DBp / DB1 trong bootstrap.json")
    d.dbp = PlayerTable(b64z_decode(hp[0]["DBp"]))
    d.db1 = TeamTable(b64z_decode(h1[0]["DB1"]))
    if not d.dbp.records:
        raise ValueError("Bảng DBp trống")
    d.players = find_players(d.market)
    d.template_rec = next((r for r in d.dbp.records if d.dbp.pid(r) == TEMPLATE_PID), d.dbp.records[-1])

    d.ovr_by_pid = {d.dbp.pid(r): calc_ira([u16(r, 150 + 2 * i) for i in range(10)]) // 100
                    for r in d.dbp.records}
    counters = {}
    for r in d.dbp.records:
        ent = d.players.get(str(d.dbp.pid(r)))
        if isinstance(ent, dict) and "PGP" in ent:
            counters.setdefault(r[144], Counter())[json.dumps(ent["PGP"])] += 1
    d.pos_pgp = {pos: json.loads(c.most_common(1)[0][0]) for pos, c in counters.items()}

    docs = (d.market, d.boot)
    d.offer_base = collect_ids(docs, "offer_ids")
    d.expl_base = collect_ids(docs, "explicit_allowed_player_ids")
    d.offer_cur, d.expl_cur = set(d.offer_base), set(d.expl_base)
    for key in ("offer_ids", "explicit_allowed_player_ids"):
        if not any(find_key_holders(doc, key) for doc in docs):
            log(f"⚠ Không thấy '{key}' trong market/bootstrap - Tab 1 sẽ không có tác dụng với khóa này")
    log(f"{len(d.dbp.records)} cầu thủ | {len(d.offer_base)} offer | {len(d.expl_base)} explicit | "
        f"mẫu PID {d.dbp.pid(d.template_rec)}")
    build_index(d)
    return d


def pick_new_pid(d):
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
    f = dict(f, pid=pid, flag=u16(d.template_rec, 172))
    ira = calc_ira([v * 10 for v in f["stats"]])
    # dựng mọi thứ trước, chỉ sửa dữ liệu khi chắc chắn không lỗi
    rec = build_record(d.template_rec, f)
    ent, notes = build_market_entry(d, pid, f, ira)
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
    row = (pid, f["display"], f["first"], f["last"], norm(f"{pid} {f['first']} {f['last']} {f['display']}"))
    d.index.insert(0, row)
    d.created.append(pid)
    log(f"+ {f['display']} | PID {pid} | OVR {ira // 100} | market đã ghi: {', '.join(notes) or '(không khóa nào khớp)'}")
    return pid, ira // 100


# ============================================================================
# 7. XUẤT / ĐÓNG GÓI LẠI
# ============================================================================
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
            ni.compress_type = zi.compress_type             # giữ nguyên kiểu nén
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
    progress(0.03, "Đang áp dụng thay đổi...")
    market, boot = copy.deepcopy(d.market), copy.deepcopy(d.boot)   # không đụng vào trạng thái làm việc
    for doc in (market, boot):
        apply_list_changes(doc, "offer_ids", d.offer_base, d.offer_cur)
        apply_list_changes(doc, "explicit_allowed_player_ids", d.expl_base, d.expl_cur)
    find_key_holders(boot, "DBp")[0]["DBp"] = b64z_encode(d.dbp.serialize())
    find_key_holders(boot, "DB1")[0]["DB1"] = b64z_encode(d.db1.serialize())
    for k in COUNTER_KEYS:                                          # tăng số phiên bản dữ liệu
        for h in find_key_holders(boot, k):
            if isinstance(h[k], int) and not isinstance(h[k], bool):
                h[k] += 1
    progress(0.10, "Đang mã hóa JSON...")
    replace = {
        d.market_path: enc(market, d.market_enc),
        d.boot_path: enc(boot, d.boot_enc),
    }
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
# 8. GIAO DIỆN FLET
# ============================================================================
MAX_ROWS = 80


class App:
    data = None
    image_path = None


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
        for b in (btn_pick, btn_export, btn_create):
            b.disabled = on
        page.update()

    def card(*controls):
        return ft.Card(content=ft.Container(padding=12, content=ft.Column(list(controls), spacing=8)))

    # ---------- quyền bộ nhớ ----------
    ph = None
    if fph is not None and page.platform == ft.PagePlatform.ANDROID:
        ph = fph.PermissionHandler()
        page.overlay.append(ph)

    def request_storage(e=None):
        if ph is None:
            log("Không dùng PermissionHandler (không phải Android hoặc thiếu extension).")
            return
        try:
            st = ph.request_permission(fph.PermissionType.MANAGE_EXTERNAL_STORAGE)
            log(f"MANAGE_EXTERNAL_STORAGE: {st}")
            if st != fph.PermissionStatus.GRANTED:
                st2 = ph.request_permission(fph.PermissionType.STORAGE)
                log(f"STORAGE: {st2}")
                if st2 != fph.PermissionStatus.GRANTED:
                    toast("Hãy bật 'Truy cập mọi tệp' để ghi vào thư mục Download")
                    ph.open_app_settings()
        except Exception as ex:
            log(f"Lỗi xin quyền: {ex!r}")

    # ---------- chọn file ----------
    file_text = ft.Text("Chưa chọn tệp", size=13)

    def on_archive_picked(e: ft.FilePickerResultEvent):
        if not e.files:
            return
        path = e.files[0].path
        if not path:
            toast("Không lấy được đường dẫn tệp (chế độ web không được hỗ trợ)")
            return
        page.run_thread(do_load, path)

    def do_load(path):
        set_busy(True, "Đang giải mã dữ liệu...")
        try:
            app.data = load_archive(path, log)
            d = app.data
            file_text.value = f"{Path(path).name}\n{d.prefix} • {len(d.dbp.records)} cầu thủ"
            tpl = d.template_rec
            tf_nat.value = str(u16(tpl, 114))
            tf_height.value = str(u16(tpl, 140))
            tf_pos.value = str(tpl[144])
            foot = str(u16(tpl, 148))
            if any(str(v) == foot for _, v in FOOT_OPTIONS):
                dd_foot.value = foot
            refresh_list()
            toast("Đã nạp tệp thành công")
        except Exception as ex:
            app.data = None
            file_text.value = "Chưa chọn tệp"
            log(f"✖ Lỗi nạp tệp: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)

    picker_archive = ft.FilePicker(on_result=on_archive_picked)
    page.overlay.append(picker_archive)

    btn_pick = ft.ElevatedButton(
        "Chọn file lưu trữ (.apk/.zip)", icon=ft.Icons.FOLDER_OPEN, height=56, expand=True,
        on_click=lambda e: picker_archive.pick_files(
            dialog_title="Chọn file lưu trữ", allow_multiple=False, file_type=ft.FilePickerFileType.ANY),
    )
    btn_perm = ft.IconButton(ft.Icons.LOCK_OPEN, tooltip="Cấp quyền bộ nhớ", on_click=request_storage)

    # ---------- Tab 1: danh sách Offer ----------
    search = ft.TextField(label="Tìm theo tên / PID", prefix_icon=ft.Icons.SEARCH, dense=True,
                          on_change=lambda e: refresh_list(), expand=True)
    only_on = ft.Checkbox(label="Chỉ hiện cầu thủ đang bật", value=False, on_change=lambda e: refresh_list())
    count_text = ft.Text("Hãy chọn file lưu trữ trước.", size=12)
    list_view = ft.ListView(expand=True, spacing=2)

    def toggle(pid, on):
        d = app.data
        if not d:
            return
        for s in (d.offer_cur, d.expl_cur):
            s.add(pid) if on else s.discard(pid)
        count_text.value = count_text.value.split(" • Đang bật")[0] + f" • Đang bật: {len(d.offer_cur)}"
        count_text.update()

    def build_row(pid, disp, first, last, on):
        sw = ft.Switch(value=on, on_change=lambda e, p=pid: toggle(p, e.control.value))
        return ft.Card(content=ft.ListTile(
            title=ft.Text(disp or f"{first} {last}", weight=ft.FontWeight.BOLD),
            subtitle=ft.Text(f"PID {pid} • {first} {last}".strip()),
            trailing=sw))

    def refresh_list(e=None):
        d = app.data
        list_view.controls.clear()
        if not d:
            count_text.value = "Hãy chọn file lưu trữ trước."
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
    tf_last = ft.TextField(label="Họ", expand=True)
    tf_disp = ft.TextField(label="Tên hiển thị (để trống = Tên + Họ)")
    num = dict(keyboard_type=ft.KeyboardType.NUMBER, input_filter=ft.NumbersOnlyInputFilter(), expand=True)
    tf_nat = ft.TextField(label="Mã quốc tịch", value="0", **num)
    tf_height = ft.TextField(label="Chiều cao (cm)", value="180", **num)
    tf_pos = ft.TextField(label="Vị trí (số)", value="0", **num)
    dd_foot = ft.Dropdown(label="Chân thuận", value=str(FOOT_OPTIONS[0][1]), expand=True,
                          options=[ft.dropdown.Option(key=str(v), text=t) for t, v in FOOT_OPTIONS])

    ovr_text = ft.Text("OVR 0", size=30, weight=ft.FontWeight.BOLD, color=ft.Colors.PRIMARY)
    sliders = []

    def update_ovr():
        ira = calc_ira([int(s.value) * 10 for s in sliders])
        ovr_text.value = f"OVR {ira // 100}"

    stat_rows = []
    for name in STAT_NAMES:
        val = ft.Text("60", width=34, text_align=ft.TextAlign.RIGHT, weight=ft.FontWeight.BOLD)

        def on_change(e, val=val):
            val.value = str(int(e.control.value))
            update_ovr()
            page.update()

        sl = ft.Slider(min=0, max=99, divisions=99, value=60, expand=True, on_change=on_change)
        sliders.append(sl)
        stat_rows.append(ft.Row([ft.Text(name, width=44, weight=ft.FontWeight.W_600), sl, val]))
    update_ovr()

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
        return dict(first=first, last=last, display=disp,
                    nation=number(tf_nat, "Mã quốc tịch", 0, 65535),
                    height=number(tf_height, "Chiều cao", 100, 250),
                    pos=number(tf_pos, "Vị trí", 0, 255),
                    foot=int(dd_foot.value or 0),
                    stats=[int(s.value) for s in sliders])

    def on_create(e):
        d = app.data
        if not d:
            toast("Hãy chọn file lưu trữ trước")
            return
        set_busy(True, "Đang thêm cầu thủ...")
        try:
            pid, ovr = create_player(d, read_form(), app.image_path, sw_offer.value, log)
            toast(f"Đã thêm PID {pid} (OVR {ovr}). Nhớ bấm 'Xuất file APK mới'.")
            tf_first.value = tf_last.value = tf_disp.value = ""
            app.image_path = None
            photo_holder.content = None
            photo_name.value = "Chưa chọn ảnh (giữ ảnh mặc định của ô trống)"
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
             ft.Row([tf_nat, tf_height]), ft.Row([tf_pos, dd_foot])),
        card(ft.Row([ft.Text("Chỉ số", weight=ft.FontWeight.BOLD), ovr_text],
                    alignment=ft.MainAxisAlignment.SPACE_BETWEEN), *stat_rows),
        card(ft.Text("Ảnh đại diện (256×256 WebP)", weight=ft.FontWeight.BOLD),
             btn_photo, photo_name, photo_holder),
        card(sw_offer, btn_create),
    ])

    # ---------- xuất file ----------
    def on_export(e):
        if not app.data:
            toast("Hãy chọn file lưu trữ trước")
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
            ext = ".zip" if d.path.lower().endswith(".zip") else ".apk"
            out = Path(out_dir) / f"{Path(d.path).stem}_mod_{datetime.now():%Y%m%d_%H%M%S}{ext}"
            export_archive(d, out, progress)
            size = out.stat().st_size / 1048576
            log(f"✔ Đã xuất: {out} ({size:.1f} MB)")
            dlg = ft.AlertDialog(
                title=ft.Text("Xuất file thành công"),
                content=ft.Text(f"{out}\n({size:.1f} MB)\n\nLưu ý: file chưa được ký. "
                                "Hãy căn chỉnh/ký lại (v1+v2+v3) trước khi cài đặt."),
                actions=[ft.TextButton("Đóng", on_click=lambda ev: page.close(dlg))])
            page.open(dlg)
        except Exception as ex:
            log(f"✖ Lỗi xuất file: {ex}")
            toast(f"Lỗi: {ex}")
        finally:
            set_busy(False)

    btn_export = ft.FilledButton("Xuất file APK mới", icon=ft.Icons.SAVE_ALT, height=60, expand=True,
                                 on_click=on_export)

    # ---------- bố cục ----------
    top = card(ft.Row([btn_pick, btn_perm]), ft.Row([file_text, ring],
                                                     alignment=ft.MainAxisAlignment.SPACE_BETWEEN))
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
