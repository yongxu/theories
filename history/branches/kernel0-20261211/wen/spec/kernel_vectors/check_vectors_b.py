#!/usr/bin/env python3
"""Second, independent calculator for the law v1 byte vectors.

Written from the contract text alone (SPEC-0.zh.md §8.3, §12.2, §12.3 and
wen/spec/kernel_vectors/README.md), without reading check_vectors.py and
without reading any recorded preimage or digest before the first run.
Python standard library only.

What it does, for every vector in law-1r<rev>/ and in
wen/tests/kernel0/closed_cert/:

  * builds the law identifier, the two parts of every item, the face and root
    preimages and digests, every frame, every manifest, every store head, every
    receipt and Lean evidence body, and compares them byte for byte with the
    recorded values;
  * computes the exact posit set (rule 6.4) and the support of every item that
    records them;
  * decodes every item part, every frame and every receipt with its own decoder
    and canonical re-traversal (§8.3.4) and compares the byte-level verdicts
    (malformed.*, the frame step, unsupported.law) with what the runs expect;
  * recomputes the dependency cone of every expected receipt line (§12.2,
    rule 8.23 item 5) and the structural refusals that need no typing
    (unresolved, cycle, posit-set, wen, selector, selection).

Typing, conversion and fuel are not decided here: an outcome that needs the
type checker is only checked for consistency with what the bytes decide.

Exit status 0 when nothing differs. Every difference is printed on one line.

Revision 3 (law 1r3). Extended from the revision-3 contract text (SPEC-0 rules
8.6, 8.20–8.24, §8.3, §12.2, §12.3, the vectors README §2 and §4), again
without opening check_vectors.py, and looking at the law-1r3 vectors only for
their structured fields. What revision 3 adds here:

  * the frame digest (D_FRAME), the frame step of rule 8.24 in its order (frame
    length limit, header, operation, law, operation body; the outer length
    that the byte stream did not fill), its six statuses and frame-level
    reason codes, and the snapshot head of the reply (zero before the law is
    read and found implemented);
  * the byte-only step of rule 8.23 item 3: every item's length limits and
    decoding first, in manifest order, and only then duplicates;
  * the format bounds of rule 8.20: at most 255 universe parameters, at most
    256 level arguments in a Ref, the cone count (2^20, or the marker
    0xFFFFFFFF only for malformed, unsupported.size, unsupported.cone), strings
    of at most 4096 bytes in receipts and Lean evidence;
  * the receipt body with the frame digest, the Lean decoder, the operation
    reply (envelope, receipts, probe answer) and the attempt log fields;
  * the replay and badge annotations (replay_equal, counts_in_badge,
    counts_for_outer_a) recomputed from rules 12.3 and 12.12.

Revision 2 is still verified as it was: `law-1r2` reads the closed certificate
of that revision from closed_cert/law-1r2-history.jsonl.
"""
import hashlib
import json
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
CLOSED_CERT = REPO / "wen" / "tests" / "kernel0" / "closed_cert"

D_LAW = b"WEN-K0/law\x00"
D_FACE = b"WEN-K0/face\x00"
D_ROOT = b"WEN-K0/root\x00"
D_MANIFEST = b"WEN-K0/manifest\x00"
D_RECEIPT = b"WEN-K0/receipt\x00"
D_STORE = b"WEN-K0/store\x00"
D_LEAN = b"WEN-K0/lean\x00"
D_FRAME = b"WEN-K0/frame\x00"  # revision 3
D_DISC = b"WEN-K0/disc\x00"   # not law: the skin and migration convention (rule 8.15)

LABELS = {"验": 0x01, "愿": 0x02, "闻": 0x03}
OUTCOMES = {"accepted": 0, "accept": 0, "malformed": 1, "rejected": 2, "unsupported": 3, "exhausted": 4}
OPS = {"admit": 0, "infer_closed": 1, "conv_closed": 2}
MAX_UNIVERSES = 0xFFFFFFFE
MAX_LEVEL_DEPTH = 256
# revision 3, rule 8.20 and §8.3.7
R3_MAX_UNIVERSES = 255
R3_MAX_REF_LEVELS = 256
R3_MAX_CONE = 1 << 20
R3_MARKER = 0xFFFFFFFF
R3_MAX_STRING = 4096
R3_MIN_LIMITS = {"public": 65536, "hidden": 65536, "probe": 65536, "frame": 1 << 20}
STATUS = {"committed": 0, "item-stop": 1, "frame-malformed": 2, "frame-unsupported": 3,
          "frame-refused": 4, "probe-answered": 5}
ZERO32 = b"\x00" * 32

REV = 2   # set by main from LAW.json

DIFFS = []
COUNT = {"cones": 0, "verdicts": 0, "frame-step": 0, "posit-sets": 0}


def diff(where, what):
    DIFFS.append(f"{where}: {what}")


def sha(b):
    return hashlib.sha256(b).digest()


def u8(n):
    return struct.pack("<B", n)


def u32(n):
    return struct.pack("<I", n)


def u64(n):
    return struct.pack("<Q", n)


def string(s):
    b = s.encode("utf-8")
    return u32(len(b)) + b


def h32(spec):
    """A 32-byte discriminator or identifier written as {"hex"} or {"text"}."""
    if "hex" in spec:
        b = bytes.fromhex(spec["hex"])
        assert len(b) == 32
        return b
    return sha(D_DISC + spec["text"].encode("utf-8"))


# --------------------------------------------------------------------------
# Loading

class Corpus:
    def __init__(self, law_dir):
        self.law_dir = law_dir
        self.vec = {}
        self.where = {}
        law = json.loads((law_dir / "LAW.json").read_text(encoding="utf-8"))

        def add(v, where):
            if v["id"] in self.vec:
                diff(where, f"duplicate id {v['id']} (also in {self.where[v['id']]})")
            self.vec[v["id"]] = v
            self.where[v["id"]] = where

        for f in sorted(law_dir.glob("*.json")):
            if f.name != "LAW.json":
                add(json.loads(f.read_text(encoding="utf-8")), f"{law_dir.name}/{f.name}")
        # The closed certificate of the current revision is closed_cert/*.json;
        # an earlier revision's is kept as law-1r<rev>-history.jsonl beside it.
        hist = CLOSED_CERT / f"law-{law['number']}r{law['revision']}-history.jsonl"
        if hist.exists():
            for n, line in enumerate(hist.read_text(encoding="utf-8").splitlines()):
                if line.strip():
                    add(json.loads(line), f"{hist.name}:{n + 1}")
        else:
            for f in sorted(CLOSED_CERT.glob("*.json")):
                add(json.loads(f.read_text(encoding="utf-8")), f"{CLOSED_CERT.name}/{f.name}")
        self.law_meta = law
        self.law_pre = D_LAW + u32(law["number"]) + u32(law["revision"]) + u8(1 if law["frozen"] else 0)
        self.law = sha(self.law_pre)
        self._parts = {}
        self._building = set()
        self._posits = {}

    # ---------------------------------------------------------------- items
    def parts(self, iid):
        """(public bytes, hidden bytes) of an item, from its description or raw."""
        if iid in self._parts:
            return self._parts[iid]
        if iid in self._building:
            raise ValueError(f"reference cycle among descriptions at {iid}")
        self._building.add(iid)
        v = self.vec[iid]
        if "description" in v:
            pub, hid = encode_item(self, v["description"], v.get("shared", {}))
        else:
            raw = v["raw"]
            if "splices" in raw:
                base_pub, base_hid = self.parts(raw["derived_from"])
                pub = splice(base_pub, raw["splices"].get("public", []))
                hid = splice(base_hid, raw["splices"].get("hidden", []))
            else:
                pub = bytes.fromhex(raw["public_hex"])
                hid = bytes.fromhex(raw["hidden_hex"])
        self._building.discard(iid)
        self._parts[iid] = (pub, hid)
        return pub, hid

    def face(self, iid):
        return sha(D_FACE + self.law + self.parts(iid)[0])

    def root(self, iid):
        return sha(D_ROOT + self.face(iid) + self.parts(iid)[1])

    def item_ids(self):
        return [k for k, v in self.vec.items() if v["kind"] == "item"]


def splice(b, edits):
    """Apply [offset, delete, insert_hex] edits. Every offset is read in the
    original bytes (README §2, `splices`); the edits must not overlap and are
    listed in increasing order."""
    out = bytearray()
    end = 0
    for off, dele, ins in edits:
        if not end <= off <= off + dele <= len(b):
            raise ValueError("splice outside the original bytes or out of order")
        out += b[end:off] + bytes.fromhex(ins)
        end = off + dele
    return bytes(out) + b[end:]


# --------------------------------------------------------------------------
# Encoding (§8.3.2 – §8.3.5)

def enc_level(l):
    if l == "zero":
        return b"\x00"
    (k, a), = l.items()
    if k == "succ":
        return b"\x01" + enc_level(a)
    if k == "max":
        return b"\x02" + enc_level(a[0]) + enc_level(a[1])
    if k == "imax":
        return b"\x03" + enc_level(a[0]) + enc_level(a[1])
    if k == "param":
        return b"\x04" + u32(a)
    raise ValueError(f"level {l}")


def enc_selector(s):
    if s == "item":
        return b"\x00"
    if s == "rec":
        return b"\x02"
    return b"\x01" + u32(s["ctor"])


class Table:
    """The node table and the canonical traversal (§8.3.4)."""

    def __init__(self, corpus, shared):
        self.c = corpus
        self.shared = shared
        self.index = {}
        self.segments = [[], []]
        self.seg = 0

    def ref_face(self, r):
        if "face_hex" in r:
            return bytes.fromhex(r["face_hex"])
        return self.c.face(r["to"])

    def slot(self, t):
        if "use" in t:
            return self.slot(self.shared[t["use"]])
        (k, a), = t.items()
        if k == "sort":
            node = b"\x00" + enc_level(a)
        elif k == "var":
            node = b"\x01" + u32(a)
        elif k == "ref":
            lv = a.get("levels", [])
            node = (b"\x02" + self.ref_face(a) + enc_selector(a["sel"]) + u32(len(lv))
                    + b"".join(enc_level(l) for l in lv))
        else:
            tag = {"pi": 3, "lam": 4, "app": 5, "let": 6}[k]
            kids = [self.slot(x) for x in a]
            node = u8(tag) + b"".join(u32(i) for i in kids)
        if node in self.index:
            return self.index[node]
        i = len(self.segments[0]) + len(self.segments[1])
        self.index[node] = i
        self.segments[self.seg].append(node)
        return i

    def seal(self):
        self.seg = 1

    def segment(self, s):
        nodes = self.segments[s]
        return u32(len(nodes)) + b"".join(nodes)


def enc_description(tab, ctors):
    out = u32(len(ctors))
    for c in ctors:
        out += u32(len(c["fields"]))
        for f in c["fields"]:
            if "ordinary" in f:
                out += b"\x00" + u32(tab.slot(f["ordinary"]))
            else:
                r = f["recursive"]
                out += b"\x01" + u32(len(r["binders"]))
                out += b"".join(u32(tab.slot(x)) for x in r["binders"])
                out += b"".join(u32(tab.slot(x)) for x in r["indices"])
        out += b"".join(u32(tab.slot(x)) for x in c["indices"])
    return out


def encode_item(corpus, d, shared):
    tab = Table(corpus, shared)
    kind = d["kind"]
    head = u8({"definition": 0, "family": 1, "posit": 2}[kind]) + u32(d["universes"])
    if kind == "posit":
        head += u8(LABELS[d["label"]]) + h32(d["identifier"])
    else:
        hidden = d["visibility"] == "hidden"
        head += u8(1 if hidden else 0)
        if d.get("discriminator") is None:
            head += b"\x00"
        else:
            head += b"\x01" + h32(d["discriminator"])
    posits = sorted(corpus.face(p) for p in d.get("posits_declared", []))
    head += u32(len(posits)) + b"".join(posits)
    # Public fields: their slots are walked first, in the order written.
    if kind == "posit":
        pub_fields = u32(tab.slot(d["signature"]))
    elif kind == "definition":
        pub_fields = u32(tab.slot(d["signature"]))
        if not hidden:
            pub_fields += u32(tab.slot(d["body"]))
    else:
        pub_fields = u32(len(d["params"])) + b"".join(u32(tab.slot(x)) for x in d["params"])
        pub_fields += u32(len(d["indices"])) + b"".join(u32(tab.slot(x)) for x in d["indices"])
        pub_fields += enc_level(d["sort"])
        if not hidden:
            pub_fields += enc_description(tab, d["constructors"])
    tab.seal()
    hid_fields = b""
    if kind == "definition" and hidden:
        hid_fields = u32(tab.slot(d["body"]))
    elif kind == "family" and hidden:
        hid_fields = enc_description(tab, d["constructors"])
    public = head + tab.segment(0) + pub_fields
    hidden_part = tab.segment(1) + hid_fields
    return public, hidden_part


# --------------------------------------------------------------------------
# Decoding with the canonical re-traversal (§8.3.4) and the format bounds

class Malformed(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


class Reader:
    def __init__(self, b):
        self.b = b
        self.i = 0

    def take(self, n):
        if self.i + n > len(self.b):
            raise Malformed("malformed.truncated")
        r = self.b[self.i:self.i + n]
        self.i += n
        return r

    def u8(self):
        return self.take(1)[0]

    def u32(self):
        return struct.unpack("<I", self.take(4))[0]

    def u64(self):
        return struct.unpack("<Q", self.take(8))[0]

    def end(self):
        if self.i != len(self.b):
            raise Malformed("malformed.trailing")


def dec_level(r, nuniv, depth=1):
    if depth > MAX_LEVEL_DEPTH:
        raise Malformed("malformed.level-depth")
    t = r.u8()
    if t == 0:
        return ("zero",)
    if t == 1:
        return ("succ", dec_level(r, nuniv, depth + 1))
    if t in (2, 3):
        a = dec_level(r, nuniv, depth + 1)
        b = dec_level(r, nuniv, depth + 1)
        return ("max" if t == 2 else "imax", a, b)
    if t == 4:
        i = r.u32()
        if i >= nuniv:
            raise Malformed("malformed.level-param")
        return ("param", i)
    raise Malformed("malformed.tag")


def dec_node(r, nuniv, self_index):
    """One node: returns (kind, payload, children)."""
    t = r.u8()
    if t == 0:
        return ("sort", dec_level(r, nuniv), [])
    if t == 1:
        return ("var", r.u32(), [])
    if t == 2:
        face = r.take(32)
        s = r.u8()
        if s == 0:
            sel = ("item",)
        elif s == 1:
            sel = ("ctor", r.u32())
        elif s == 2:
            sel = ("rec",)
        else:
            raise Malformed("malformed.tag")
        n = r.u32()
        if REV >= 3 and n > R3_MAX_REF_LEVELS:
            raise Malformed("malformed.bound")
        levels = [dec_level(r, nuniv) for _ in range(n)]
        return ("ref", (face, sel, levels), [])
    if t in (3, 4, 5):
        kids = [r.u32(), r.u32()]
    elif t == 6:
        kids = [r.u32(), r.u32(), r.u32()]
    else:
        raise Malformed("malformed.tag")
    for k in kids:
        if k >= self_index:
            raise Malformed("malformed.noncanonical")
    return ({3: "pi", 4: "lam", 5: "app", 6: "let"}[t], None, kids)


def dec_nodes(r, nuniv, start):
    n = r.u32()
    out = []
    for j in range(n):
        s0 = r.i
        node = dec_node(r, nuniv, start + j)
        out.append((node, bytes(r.b[s0:r.i])))
    return out


def lb_of(nodes):
    """The loose bound of every node, in mathematical integers."""
    lb = []
    for (kind, payload, kids), _ in nodes:
        if kind in ("sort", "ref"):
            lb.append(0)
        elif kind == "var":
            lb.append(payload + 1)
        elif kind == "app":
            lb.append(max(lb[kids[0]], lb[kids[1]]))
        elif kind in ("pi", "lam"):
            lb.append(max(lb[kids[0]], max(lb[kids[1]] - 1, 0)))
        else:
            lb.append(max(lb[kids[0]], lb[kids[1]], max(lb[kids[2]] - 1, 0)))
    return lb


def canonical_check(nodes, pub_count, slots_pub, slots_hid):
    """Redo the traversal from the slots and compare with the table read."""
    raw = [b for _, b in nodes]
    kids = [k for (_, _, k), _ in nodes]
    rebuilt = []
    index = {}
    seg_of = []

    def walk(i, seg):
        new_kids = [walk(k, seg) for k in kids[i]]
        b = raw[i]
        if kids[i]:
            b = b[:1] + b"".join(u32(k) for k in new_kids)
        if b in index:
            return index[b]
        index[b] = len(rebuilt)
        rebuilt.append(b)
        seg_of.append(seg)
        return index[b]

    for s in slots_pub:
        if s >= pub_count:
            raise Malformed("malformed.noncanonical")
        if walk(s, 0) != s:
            raise Malformed("malformed.noncanonical")
    if len(rebuilt) != pub_count:
        raise Malformed("malformed.noncanonical")
    for s in slots_hid:
        if s >= len(raw):
            raise Malformed("malformed.noncanonical")
        if walk(s, 1) != s:
            raise Malformed("malformed.noncanonical")
    if rebuilt != raw:
        raise Malformed("malformed.noncanonical")


def decode_item(pub, hid):
    """Decode the two parts. Returns a dict, or raises Malformed."""
    r = Reader(pub)
    kind = r.u8()
    if kind > 2:
        raise Malformed("malformed.tag")
    nuniv = r.u32()
    if nuniv > (R3_MAX_UNIVERSES if REV >= 3 else MAX_UNIVERSES):
        raise Malformed("malformed.bound")
    item = {"kind": ["definition", "family", "posit"][kind], "universes": nuniv}
    if kind == 2:
        label = r.u8()
        if label not in (1, 2, 3):
            raise Malformed("malformed.tag")
        item["label"] = label
        item["identifier"] = r.take(32)
        item["hidden"] = False
        item["disc"] = None
    else:
        vis = r.u8()
        if vis > 1:
            raise Malformed("malformed.flag")
        flag = r.u8()
        if flag > 1:
            raise Malformed("malformed.flag")
        item["hidden"] = vis == 1
        item["disc"] = r.take(32) if flag else None
        if kind == 0 and not item["hidden"] and flag:
            raise Malformed("malformed.discriminator")
        if kind == 1 and item["hidden"] and not flag:
            raise Malformed("malformed.discriminator")
    s = r.u32()
    posits = [r.take(32) for _ in range(s)]
    for a, b in zip(posits, posits[1:]):
        if not a < b:
            raise Malformed("malformed.posit-order")
    item["posits"] = posits
    nodes = dec_nodes(r, nuniv, 0)
    P = len(nodes)
    pub_slots = []      # (slot, depth)

    def slot(rd, depth, into):
        v = rd.u32()
        into.append((v, depth))
        return v

    def description(rd, p, m, into):
        c = rd.u32()
        ctors = []
        for _ in range(c):
            n = rd.u32()
            fields = []
            for t in range(1, n + 1):
                tag = rd.u8()
                base = p + t - 1
                if tag == 0:
                    fields.append(("ordinary", slot(rd, base, into)))
                elif tag == 1:
                    k = rd.u32()
                    bs = [slot(rd, base + l, into) for l in range(k)]
                    js = [slot(rd, base + k, into) for _ in range(m)]
                    fields.append(("recursive", bs, js))
                else:
                    raise Malformed("malformed.tag")
            es = [slot(rd, p + n, into) for _ in range(m)]
            ctors.append((fields, es))
        return ctors

    if kind in (0, 2):
        slot(r, 0, pub_slots)
        if kind == 0 and not item["hidden"]:
            slot(r, 0, pub_slots)
    else:
        p = r.u32()
        for j in range(p):
            slot(r, j, pub_slots)
        m = r.u32()
        for j in range(m):
            slot(r, p + j, pub_slots)
        item["p"], item["m"] = p, m
        item["sort"] = dec_level(r, nuniv)
        if not item["hidden"]:
            item["ctors"] = description(r, p, m, pub_slots)
    r.end()
    h = Reader(hid)
    hnodes = dec_nodes(h, nuniv, P)
    hid_slots = []
    if kind == 0 and item["hidden"]:
        slot(h, 0, hid_slots)
    elif kind == 1 and item["hidden"]:
        item["ctors"] = description(h, item["p"], item["m"], hid_slots)
    h.end()
    allnodes = nodes + hnodes
    for v, _ in pub_slots:
        if v >= P:
            raise Malformed("malformed.noncanonical")
    for v, _ in hid_slots:
        if v >= len(allnodes):
            raise Malformed("malformed.noncanonical")
    canonical_check(allnodes, P, [v for v, _ in pub_slots], [v for v, _ in hid_slots])
    lb = lb_of(allnodes)
    for v, depth in pub_slots + hid_slots:
        if lb[v] > depth:
            raise Malformed("malformed.scope")
    item["refs"] = [payload for (k, payload, _), _ in allnodes if k == "ref"]
    item["pub_refs"] = [payload for (k, payload, _), _ in nodes if k == "ref"]
    return item


def decode_probe(b, op):
    r = Reader(b)
    nodes = dec_nodes(r, 0, 0)
    q = r.u32()
    slots = [r.u32() for _ in range(q)]
    r.end()
    for s in slots:
        if s >= len(nodes):
            raise Malformed("malformed.noncanonical")
    canonical_check(nodes, len(nodes), slots, [])
    lb = lb_of(nodes)
    for s in slots:
        if lb[s] > 0:
            raise Malformed("malformed.scope")
    if q != {1: 1, 2: 2}[op]:
        raise Malformed("malformed.probe-arity")
    return [payload for (k, payload, _), _ in nodes if k == "ref"]


def decode_frame(b):
    """The byte-only part of a frame: returns (op, law, budget, body) or raises.
    Item-level malformations are reported per item later, not here. A frame
    that is not read exactly is malformed.frame (§8.3.8)."""
    try:
        return _decode_frame(b)
    except Malformed as m:
        if m.reason in ("malformed.truncated", "malformed.trailing"):
            raise Malformed("malformed.frame")
        raise


def _decode_frame(b):
    r = Reader(b)
    op = r.u8()
    if op > 2:
        raise Malformed("malformed.frame")
    law = r.take(32)
    budget = r.u64()
    if op == 0:
        n = r.u32()
        if n == 0:
            raise Malformed("malformed.frame")
        entries = []
        for _ in range(n):
            a = r.u32()
            pub = r.take(a)
            bb = r.u32()
            hid = r.take(bb)
            entries.append((pub, hid))
        k = r.u32()
        sel = [(r.take(32), r.take(32)) for _ in range(k)]
        for x, y in zip(sel, sel[1:]):
            if not x[0] < y[0]:
                raise Malformed("malformed.frame")
        r.end()
        return op, law, budget, (entries, sel)
    a = r.u32()
    probe = r.take(a)
    r.end()
    return op, law, budget, probe


# --------------------------------------------------------------------------
# Frames, manifests, heads

def build_frame(c, v):
    law = c.law
    if "law_override" in v:
        o = v["law_override"]
        law = sha(D_LAW + u32(o["number"]) + u32(o["revision"]) + u8(1 if o["frozen"] else 0))
    budget = b"\xff" * 8 if v.get("budget") is None else u64(v["budget"])
    body = b""
    if v["op"] == "admit":
        body += u32(len(v["items"]))
        for iid in v["items"]:
            pub, hid = c.parts(iid)
            body += u32(len(pub)) + pub + u32(len(hid)) + hid
        sel = sorted((c.face(a), c.root(b)) for a, b in v.get("selection", []))
        body += u32(len(sel)) + b"".join(f + r for f, r in sel)
    else:
        probe = v["probe"]
        if "raw_hex" in probe:
            rec = bytes.fromhex(probe["raw_hex"])
        else:
            tab = Table(c, {})
            slots = [tab.slot(t) for t in probe["terms"]]
            rec = tab.segment(0) + u32(len(slots)) + b"".join(u32(s) for s in slots)
        body += u32(len(rec)) + rec
    frame = u8(OPS[v["op"]]) + law + budget + body
    if "raw" in v:
        if "splices" in v["raw"]:
            frame = splice(frame, v["raw"]["splices"])
        else:
            frame = bytes.fromhex(v["raw"]["frame_hex"])
    return frame, law


def manifest_pre(c, v, law):
    pairs = b"".join(c.face(i) + c.root(i) for i in v["items"])
    return D_MANIFEST + law + u32(len(v["items"])) + pairs


def head_of(c, chain):
    h = sha(D_STORE + c.law)
    for fid in chain:
        fv = c.vec[fid]
        _, law = build_frame(c, fv)
        h = sha(D_STORE + c.law + h + sha(manifest_pre(c, fv, law)))
    return h


# --------------------------------------------------------------------------
# Posit sets (rule 6.4)

def item_refs_desc(c, iid):
    """The faces referenced by an item, read from its decoded bytes."""
    pub, hid = c.parts(iid)
    return decode_item(pub, hid)


def computed_posits(c, iid, face_index):
    """S(X): union of reach(F) over every Ref of X, by face; returns set of faces."""
    if iid in c._posits:
        return c._posits[iid]
    c._posits[iid] = None
    d = item_refs_desc(c, iid)
    out = set()
    for face, _, _ in d["refs"]:
        tid = face_index.get(face)
        if tid is None or face == c.face(iid):
            continue
        s = computed_posits(c, tid, face_index)
        if s is None:
            # a cycle among roots (a refused vector): fall back on what is written
            s = set(item_refs_desc(c, tid)["posits"])
        out |= s
        if c.vec[tid]["description"]["kind"] == "posit" if "description" in c.vec[tid] else False:
            out.add(face)
    out.discard(c.face(iid))
    c._posits[iid] = out
    return out


# --------------------------------------------------------------------------
# Receipts and Lean evidence (§12.2)

def receipt_body(c, f):
    cone = sorted((c.face(a), c.root(b)) for a, b in f["cone"])
    fr = c.vec[f["manifest"]]
    _, law = build_frame(c, fr)
    body = c.law + c.face(f["face"]) + c.root(f["root"])
    body += u32(len(cone)) + b"".join(x + y for x, y in cone)
    body += string(f["checker"]) + string(f["version"])
    body += u8(OUTCOMES[f["outcome"]]) + string(f["reason"] or "")
    body += u64(f["given"]) + u64(f["used"])
    body += head_of(c, f["chain"]) + sha(manifest_pre(c, fr, law))
    body += u32(f["ordinal"]) + u8(1 if f["committed"] else 0)
    return body


def decode_receipt(b):
    r = Reader(b)
    r.take(96)
    d = r.u32()
    r.take(64 * d)
    for _ in range(2):
        n = r.u32()
        try:
            r.take(n).decode("utf-8")
        except UnicodeDecodeError:
            raise Malformed("malformed.utf8")
    out = r.u8()
    if out > 4:
        raise Malformed("malformed.tag")
    n = r.u32()
    try:
        r.take(n).decode("ascii")
    except UnicodeDecodeError:
        raise Malformed("malformed.utf8")
    r.take(8 + 8 + 32 + 32 + 4)
    if r.u8() > 1:
        raise Malformed("malformed.flag")
    r.end()


def lean_body(c, f):
    cone = sorted((c.face(a), c.root(b)) for a, b in f["cone"])
    body = c.law + c.face(f["face"]) + c.root(f["root"])
    body += u32(len(cone)) + b"".join(x + y for x, y in cone)
    body += string(f["exporter"]) + string(f["version"]) + string(f["toolchain"])
    body += sha(f["export_text"].encode("utf-8"))
    body += u8(1 if f["opaque"] else 0) + u8(f["result"])
    return body


# --------------------------------------------------------------------------
# Runs: the byte step, resolution, cycles, posit sets, cones (rule 8.23)

class Store:
    def __init__(self):
        self.roots = {}      # face -> [root, …] in admission order
        self.parts = {}      # (face, root) -> decoded item

    def copy(self):
        s = Store()
        s.roots = {k: list(v) for k, v in self.roots.items()}
        s.parts = dict(self.parts)
        return s


def run_frame(c, fv, store, face_index):
    """Simulate a frame on a store as far as bytes and structure decide.
    Returns (lines, committed_store_or_None). Each line is
    (item id, outcome or '?', reason or None, cone set)."""
    frame, law = build_frame(c, fv)
    try:
        op, flaw, budget, body = decode_frame(frame)
    except Malformed as m:
        return [(None, "malformed", m.reason, set())], None
    if flaw != c.law:
        return [(None, "unsupported", "unsupported.law", set())], None
    if op != 0:
        try:
            refs = decode_probe(body, op)
        except Malformed as m:
            return [(None, "malformed", m.reason, set())], None
        for face, _, _ in refs:
            if face not in store.roots:
                return [(None, "rejected", "refused.unresolved", set())], None
        return [(None, "?", None, set())], None
    entries, sel = body
    decoded = []
    seen = set()
    for idx, (pub, hid) in enumerate(entries):
        iid = fv["items"][idx]
        try:
            d = decode_item(pub, hid)
        except Malformed as m:
            return [(iid, "malformed", m.reason, set())], None
        fr = (sha(D_FACE + c.law + pub), None)
        face = fr[0]
        root = sha(D_ROOT + face + hid)
        if (face, root) in seen:
            return [(iid, "malformed", "malformed.manifest-duplicate", set())], None
        seen.add((face, root))
        decoded.append((iid, face, root, d))
    chosen = {}
    for f, r in sel:
        if r not in store.roots.get(f, []):
            # rule 8.23 item 5: the operation is refused before step 4
            return [(None, "rejected", "refused.selection", set())], None
        chosen[f] = r
    st = store.copy()
    staged = []
    lines = []
    for iid, face, root, d in decoded:
        def pick(f):
            if f in chosen:
                return chosen[f]
            if f in store.roots:
                return store.roots[f][0]
            if f in st.roots:
                return st.roots[f][0]
            return None

        # cone: walk refs through selected roots; stop at own face
        cone = set()
        todo = [x[0] for x in d["refs"]]
        while todo:
            f = todo.pop()
            if f == face:
                continue
            r = pick(f)
            if r is None or (f, r) in cone:
                continue
            cone.add((f, r))
            todo.extend(x[0] for x in st.parts[(f, r)]["refs"])
        outcome, reason = "?", None
        # resolution
        for f, sel_, levels in d["refs"]:
            if f not in st.roots:
                outcome, reason = "rejected", "refused.unresolved"
                break
        # cycle: own face reachable through the union graph
        if outcome == "?":
            graph = {}
            for (f, r), dd in st.parts.items():
                graph.setdefault(f, set()).update(x[0] for x in dd["refs"])
            graph.setdefault(face, set()).update(x[0] for x in d["refs"])
            stack, seen_f = list(graph.get(face, ())), set()
            while stack:
                f = stack.pop()
                if f == face:
                    outcome, reason = "rejected", "refused.cycle"
                    break
                if f in seen_f:
                    continue
                seen_f.add(f)
                stack.extend(graph.get(f, ()))
        if outcome == "?":
            # posit set: union of reach over refs; posits are read from the store
            S = set()
            for f, _, _ in d["refs"]:
                r = pick(f)
                dd = st.parts[(f, r)]
                S |= set(dd["posits"])
                if dd["kind"] == "posit":
                    S.add(f)
            S.discard(face)
            if S != set(d["posits"]):
                outcome, reason = "rejected", "refused.posit-set"
            else:
                for f in S:
                    dd = st.parts[(f, st.roots[f][0])]
                    if dd["kind"] == "posit" and dd["label"] == 3:
                        outcome, reason = "rejected", "refused.wen"
        if outcome == "?":
            for f, s, levels in d["refs"]:
                dd = st.parts[(f, st.roots[f][0])]
                if s[0] == "ctor" and (dd["kind"] != "family" or dd["hidden"] or s[1] >= len(dd["ctors"])):
                    outcome, reason = "rejected", "refused.selector"
                if s[0] == "rec" and (dd["kind"] != "family" or dd["hidden"]):
                    outcome, reason = "rejected", "refused.selector"
                if s[0] == "item" and len(levels) != dd["universes"]:
                    outcome, reason = "rejected", "refused.level-count"
                if s[0] == "ctor" and dd["kind"] == "family" and len(levels) != dd["universes"]:
                    outcome, reason = "rejected", "refused.level-count"
        lines.append((iid, outcome, reason, cone))
        if outcome != "?":
            return lines, None
        st.roots.setdefault(face, [])
        if root not in st.roots[face]:
            st.roots[face].append(root)
        st.parts[(face, root)] = d
        staged.append((face, root))
    return lines, st


# --------------------------------------------------------------------------
# Revision 3: the frame step (rule 8.24), the byte-only step (rule 8.23 item 3),
# the library step with the selection function (rule 8.23 items 4, 5), the
# receipt and Lean bodies and decoders (§12.2), replies and probe answers.

def frame_digest(frame):
    return sha(D_FRAME + frame)


def frame_step3(b, wire_len, law, limits):
    """Rule 8.24, frame-level failures in reading order. Returns
    (None, None, zero_head, parsed) when the frame passes items 1 to 5, else
    (status, reason, zero_head, None). `zero_head` is true when the law
    identifier was not read and found implemented (rule 8.24, snapshot head)."""
    if limits is not None and wire_len > limits["frame"]:
        return "frame-unsupported", "unsupported.size", True, None
    if len(b) < 41:
        return "frame-malformed", "malformed.frame-truncated", True, None
    op = b[0]
    if op > 2:
        return "frame-malformed", "malformed.frame-op", True, None
    if b[1:33] != law:
        return "frame-unsupported", "unsupported.law", True, None
    budget = struct.unpack("<Q", b[33:41])[0]
    r = Reader(b)
    r.i = 41
    try:
        if op == 0:
            n = r.u32()
            if n == 0:
                return "frame-malformed", "malformed.frame-empty", False, None
            entries = []
            for _ in range(n):
                a = r.u32()
                pub = r.take(a)
                bb = r.u32()
                hid = r.take(bb)
                entries.append((pub, hid))
            k = r.u32()
            sel = []
            for _ in range(k):
                f, rt = r.take(32), r.take(32)
                if sel and not sel[-1][0] < f:
                    return "frame-malformed", "malformed.frame-selection", False, None
                sel.append((f, rt))
            body = (entries, sel)
        else:
            a = r.u32()
            body = r.take(a)
    except Malformed:
        return "frame-malformed", "malformed.frame-truncated", False, None
    if wire_len > len(b):
        # the byte stream ended before the outer length L was read: reported
        # after the operation body is read, before the trailing check (rule 8.24 item 5)
        return "frame-malformed", "malformed.frame-truncated", False, None
    if r.i != len(b):
        return "frame-malformed", "malformed.frame-trailing", False, None
    return None, None, False, (op, budget, body)


def run_frame3(c, fv, store, limits):
    """Simulate a frame under revision 3 as far as bytes and structure decide.
    Returns a dict: status, reason, zero_head, manifest (bool), lines
    [(iid, outcome or '?', reason, cone or 'unlisted', ordinal)], store
    (the committed store, or None)."""
    frame, law = build_frame(c, fv)
    wire_len = fv.get("wire_length", len(frame))
    status, reason, zero, parsed = frame_step3(frame, wire_len, c.law, limits)
    out = {"status": status, "reason": reason, "zero_head": zero, "manifest": False,
           "lines": [], "store": None, "frame": frame}
    if status is not None:
        return out
    op, budget, body = parsed
    if op != 0:
        out["status"] = "probe-answered"
        lim = None if limits is None else limits["probe"]
        if lim is not None and len(body) > lim:
            out["probe"] = ("unsupported", "unsupported.size")
            return out
        try:
            refs = decode_probe(body, op)
        except Malformed as m:
            out["probe"] = ("malformed", m.reason)
            return out
        for face, _, _ in refs:
            if face not in store.roots:
                out["probe"] = ("rejected", "refused.unresolved")
                return out
        out["probe"] = ("?", None)
        return out
    out["manifest"] = True
    entries, sel = body
    # rule 8.23 item 3: lengths and decoding of every item first, then duplicates
    decoded = []
    for idx, (pub, hid) in enumerate(entries):
        iid = fv["items"][idx] if idx < len(fv.get("items", [])) else None
        if limits is not None and (len(pub) > limits["public"] or len(hid) > limits["hidden"]):
            out["status"] = "item-stop"
            out["lines"] = [(iid, "unsupported", "unsupported.size", "unlisted", idx)]
            return out
        try:
            d = decode_item(pub, hid)
        except Malformed as m:
            out["status"] = "item-stop"
            out["lines"] = [(iid, "malformed", m.reason, "unlisted", idx)]
            return out
        face = sha(D_FACE + c.law + pub)
        decoded.append((iid, face, sha(D_ROOT + face + hid), d, pub, hid, idx))
    seen = set()
    for iid, face, root, d, pub, hid, idx in decoded:
        if (pub, hid) in seen:
            out["status"] = "item-stop"
            out["lines"] = [(iid, "malformed", "malformed.manifest-duplicate", "unlisted", idx)]
            return out
        seen.add((pub, hid))
    # rule 8.23 item 5 / rule 8.24 item 6: explicit selections, before the library step
    chosen = {}
    for f, r in sel:
        if r not in store.roots.get(f, []):
            out["status"], out["reason"] = "frame-refused", "refused.selection"
            return out
        chosen[f] = r
    st = store.copy()
    for iid, face, root, d, pub, hid, idx in decoded:
        def pick(f):
            # the selection function sel_j: explicit; earliest in the snapshot;
            # earliest staged earlier in this frame
            if f in chosen:
                return chosen[f]
            if f in store.roots:
                return store.roots[f][0]
            if f in st.roots:
                return st.roots[f][0]
            return None

        cone = set()
        todo = [x[0] for x in d["refs"]]
        while todo:
            f = todo.pop()
            if f == face:
                continue
            r = pick(f)
            if r is None or (f, r) in cone:
                continue
            cone.add((f, r))
            todo.extend(x[0] for x in st.parts[(f, r)]["refs"])
        outcome, reason = "?", None
        if len(cone) > R3_MAX_CONE:
            outcome, reason, cone = "unsupported", "unsupported.cone", "unlisted"
        if outcome == "?":
            for f, sel_, levels in d["refs"]:
                if f not in st.roots:
                    outcome, reason = "rejected", "refused.unresolved"
                    break
        if outcome == "?":
            graph = {}
            for (f, r), dd in st.parts.items():
                graph.setdefault(f, set()).update(x[0] for x in dd["refs"])
            graph.setdefault(face, set()).update(x[0] for x in d["refs"])
            stack, seen_f = list(graph.get(face, ())), set()
            while stack:
                f = stack.pop()
                if f == face:
                    outcome, reason = "rejected", "refused.cycle"
                    break
                if f in seen_f:
                    continue
                seen_f.add(f)
                stack.extend(graph.get(f, ()))
        if outcome == "?":
            # rule 8.6: equal digests must have equal bytes (a collision otherwise)
            for (f, r), dd in st.parts.items():
                if f == face and dd["_pub"] != pub:
                    outcome, reason = "rejected", "refused.collision"
                if f == face and r == root and dd["_hid"] != hid:
                    outcome, reason = "rejected", "refused.collision"
        if outcome == "?":
            S = set()
            for f, _, _ in d["refs"]:
                dd = st.parts[(f, pick(f))]
                S |= set(dd["posits"])
                if dd["kind"] == "posit":
                    S.add(f)
            S.discard(face)
            if S != set(d["posits"]):
                outcome, reason = "rejected", "refused.posit-set"
            else:
                for f in S:
                    dd = st.parts[(f, st.roots[f][0])]
                    if dd["kind"] == "posit" and dd["label"] == 3:
                        outcome, reason = "rejected", "refused.wen"
        if outcome == "?":
            for f, s, levels in d["refs"]:
                dd = st.parts[(f, st.roots[f][0])]
                n = dd["universes"]
                if s[0] == "ctor" and (dd["kind"] != "family" or dd["hidden"] or s[1] >= len(dd["ctors"])):
                    outcome, reason = "rejected", "refused.selector"
                elif s[0] == "rec" and (dd["kind"] != "family" or dd["hidden"]):
                    outcome, reason = "rejected", "refused.selector"
                elif s[0] in ("item", "ctor") and len(levels) != n:
                    outcome, reason = "rejected", "refused.level-count"
                elif s[0] == "rec" and len(levels) not in (n, n + 1):
                    outcome, reason = "rejected", "refused.level-count"
        out["lines"].append((iid, outcome, reason, cone, idx))
        if outcome != "?":
            out["status"] = "item-stop"
            return out
        d = dict(d, _pub=pub, _hid=hid)
        st.roots.setdefault(face, [])
        if root not in st.roots[face]:
            st.roots[face].append(root)
        st.parts[(face, root)] = d
    out["status"] = "committed"
    out["store"] = st
    return out


def cone_bytes3(c, cone):
    if cone == "unlisted":
        return u32(R3_MARKER)
    pairs = sorted((c.face(a), c.root(b)) for a, b in cone)
    return u32(len(pairs)) + b"".join(x + y for x, y in pairs)


def receipt_body3(c, f):
    fr = c.vec[f["manifest"]]
    _, law = build_frame(c, fr)
    frame, _ = build_frame(c, c.vec[f["frame"]])
    body = c.law + c.face(f["face"]) + c.root(f["root"])
    body += cone_bytes3(c, f["cone"])
    body += string(f["checker"]) + string(f["version"])
    body += u8(OUTCOMES[f["outcome"]]) + string(f["reason"] or "")
    body += u64(f["given"]) + u64(f["used"])
    body += head_of(c, f["chain"]) + sha(manifest_pre(c, fr, law)) + frame_digest(frame)
    body += u32(f["ordinal"]) + u8(1 if f["committed"] else 0)
    return body


def lean_body3(c, f):
    body = c.law + c.face(f["face"]) + c.root(f["root"])
    body += cone_bytes3(c, f["cone"])
    body += string(f["exporter"]) + string(f["version"]) + string(f["toolchain"])
    body += sha(f["export_text"].encode("utf-8"))
    body += u8(1 if f["opaque"] else 0) + u8(f["result"])
    return body


def dec_string3(r, ascii_only=False):
    n = r.u32()
    if n > R3_MAX_STRING:
        raise Malformed("malformed.bound")
    s = r.take(n)
    try:
        s.decode("ascii" if ascii_only else "utf-8")
    except UnicodeDecodeError:
        raise Malformed("malformed.utf8")
    return s


def dec_cone3(r, marker_ok):
    d = r.u32()
    if d == R3_MARKER and marker_ok:
        return "unlisted"
    if d > R3_MAX_CONE:
        raise Malformed("malformed.bound")
    pairs = [(r.take(32), r.take(32)) for _ in range(d)]
    for a, b in zip(pairs, pairs[1:]):
        if not a[0] < b[0]:
            raise Malformed("malformed.noncanonical")
    return pairs


def decode_receipt3(b):
    r = Reader(b)
    r.take(96)
    cone = dec_cone3(r, True)
    dec_string3(r)
    dec_string3(r)
    out = r.u8()
    if out > 4:
        raise Malformed("malformed.tag")
    reason = dec_string3(r, ascii_only=True)
    r.take(8 + 8 + 32 + 32 + 32 + 4)
    if r.u8() > 1:
        raise Malformed("malformed.flag")
    r.end()
    # the marker exactly for malformed, unsupported.size, unsupported.cone (§12.2):
    # the marker elsewhere, or a listed cone on those three, is malformed.bound
    if (cone == "unlisted") != (out == 1 or reason in (b"unsupported.size", b"unsupported.cone")):
        raise Malformed("malformed.bound")


def decode_lean3(b):
    r = Reader(b)
    r.take(96)
    dec_cone3(r, False)
    for _ in range(3):
        dec_string3(r)
    r.take(32)
    if r.u8() > 1:
        raise Malformed("malformed.flag")
    if r.u8() > 2:
        raise Malformed("malformed.tag")
    r.end()


def probe_record(c, term):
    tab = Table(c, {})
    s = tab.slot(term)
    return tab.segment(0) + u32(1) + u32(s)


def probe_answer3(c, exp, used):
    """§12.3: u8 outcome ‖ reason ‖ u64 used ‖ payload (only when accepted)."""
    out = u8(OUTCOMES[exp["outcome"]]) + string(exp["reason"] or "") + u64(used)
    if OUTCOMES[exp["outcome"]] == 0:
        p = exp["payload"]
        if isinstance(p, dict) and p.get("unrepresentable"):
            out += b"\x01"
        elif isinstance(p, dict):
            out += b"\x00" + probe_record(c, p["type"])
        else:
            out += u8({"not-convertible": 0, "convertible": 1, "types-differ": 2}[p])
    return out


# --------------------------------------------------------------------------
# Main

def get_path(obj, path):
    for k in path.split("."):
        if not isinstance(obj, dict) or k not in obj:
            return None
        obj = obj[k]
    return obj


def check3(c, computed, face_index):
    """Runs, receipts, Lean evidence and replies under revision 3."""
    names = lambda s: sorted(face_index.get(f, f.hex()[:8]) for f, _ in s)
    stores = {}
    sims = {}

    def store_after(chain):
        key = tuple(chain)
        if key not in stores:
            if not chain:
                stores[key] = Store()
            else:
                prev = store_after(chain[:-1])
                sim = run_frame3(c, c.vec[chain[-1]], prev, None)
                if sim["store"] is None:
                    diff("store", f"frame {chain[-1]} in a store chain does not commit by bytes and structure: "
                                  f"{sim['status']} {sim['reason']} {sim['lines'][-1:] if sim['lines'] else ''}")
                    stores[key] = prev
                else:
                    stores[key] = sim["store"]
        return stores[key]

    def roots_count(st):
        return sum(len(v) for v in st.roots.values())

    for rid, v in c.vec.items():
        if v["kind"] != "run":
            continue
        chain = v["head_before"]["chain"]
        if chain != v["store"]:
            diff(rid, f"store {v['store']} and head_before.chain {chain} differ")
        hb = head_of(c, chain)
        computed[rid] = {"head_before": {"digest_hex": hb.hex()}}
        if v["head_before"].get("digest_hex") != hb.hex():
            diff(rid, "head_before.digest_hex differs")
        fv = c.vec[v["frame"]]
        exp = v["expected"]
        limits = v.get("limits")
        if limits is None and "checker" in v:
            diff(rid, "a pinned run names no limits")
        if limits is not None:
            for k, lo in R3_MIN_LIMITS.items():
                if limits[k] < lo:
                    diff(rid, f"limit {k} {limits[k]} below the lower bound {lo} (rule 8.20 item 5)")
        st = store_after(chain)
        sim = run_frame3(c, fv, st, limits)
        sims[rid] = sim
        if limits is None:
            fr = sim["frame"]
            if len(fr) > R3_MIN_LIMITS["frame"]:
                diff(rid, "unpinned run whose frame exceeds the lowest permitted frame limit")
        status = sim["status"]
        if status in ("frame-malformed", "frame-unsupported", "frame-refused"):
            COUNT["frame-step"] += 1
            if (exp.get("status"), exp.get("reason")) != (status, sim["reason"]) or exp.get("items"):
                diff(rid, f"frame step: expected {exp.get('status')}/{exp.get('reason')}, bytes give {status}/{sim['reason']}")
            if exp.get("head_after") is not None:
                diff(rid, "head_after must be null on a frame-level stop")
        elif status == "probe-answered":
            out, reason = sim["probe"]
            if exp.get("status") != "probe-answered":
                diff(rid, f"expected status {exp.get('status')}, bytes give probe-answered")
            if out != "?":
                COUNT["verdicts"] += 1
                if (exp["outcome"], exp["reason"]) != (out, reason):
                    diff(rid, f"probe: expected {exp['outcome']}/{exp['reason']}, bytes give {out}/{reason}")
            elif exp["outcome"] == "malformed" or exp["reason"] in ("refused.unresolved",):
                diff(rid, f"probe: expected {exp['reason']} but bytes and structure pass")
            if out != "accept" and exp["outcome"] != "accept" and exp.get("payload") is not None:
                diff(rid, "probe payload must be null unless accepted")
            p = exp.get("payload")
            if isinstance(p, dict) and "type" in p:
                if p.get("record_hex") != probe_record(c, p["type"]).hex():
                    diff(rid, "probe payload record_hex differs from the canonical record of its type")
        else:
            lines = sim["lines"]
            elines = exp.get("items", [])
            if exp.get("reason") is not None:
                diff(rid, f"frame-level reason {exp.get('reason')} on an item-level status")
            decided = [ln for ln in lines if ln[1] != "?"]
            if decided:
                # bytes and structure stop the operation: the reply is exactly these lines
                if exp.get("status") != "item-stop":
                    diff(rid, f"expected {exp.get('status')}, bytes and structure stop at {decided[0][0]} with {decided[0][2]}")
                if len(elines) != len(lines):
                    diff(rid, f"expected {len(elines)} receipts, bytes and structure give {len(lines)}")
            elif exp.get("status") == "item-stop":
                if not elines or len(elines) > len(lines):
                    diff(rid, "item-stop with no stopping line, or more lines than items")
                else:
                    last = elines[-1]
                    if last["outcome"] == "accept" or last["reason"] in (
                            "refused.unresolved", "refused.cycle", "refused.posit-set", "refused.wen",
                            "refused.selector", "refused.collision") or last["outcome"] == "malformed" \
                            or last["reason"] in ("unsupported.size", "unsupported.cone"):
                        diff(rid, f"{last['item']}: expected {last['outcome']}/{last['reason']} but bytes and structure pass")
                    for el in elines[:-1]:
                        if el["outcome"] != "accept":
                            diff(rid, f"{el['item']}: a line before the stopping one is not accept")
            elif exp.get("status") == "committed":
                if len(elines) != len(lines):
                    diff(rid, f"committed with {len(elines)} lines, frame has {len(lines)} items")
            else:
                diff(rid, f"expected status {exp.get('status')}, bytes and structure pass the frame step")
            for i, el in enumerate(elines):
                if i >= len(lines):
                    break
                iid, out, reason, cone, idx = lines[i]
                if iid is not None and iid != el["item"]:
                    diff(rid, f"line {i}: item {el['item']} expected, simulation at {iid}")
                if "ordinal" in el and el["ordinal"] != idx:
                    diff(rid, f"{el['item']}: ordinal {el['ordinal']} recorded, {idx} computed")
                if el["committed"] != (exp.get("status") == "committed"):
                    diff(rid, f"{el['item']}: committed {el['committed']} under status {exp.get('status')}")
                if out != "?":
                    COUNT["verdicts"] += 1
                    if (out, reason) != (el["outcome"], el["reason"]):
                        diff(rid, f"{el['item']}: expected {el['outcome']}/{el['reason']}, bytes and structure give {out}/{reason}")
                if cone == "unlisted" or el["cone"] == "unlisted":
                    if cone != el["cone"]:
                        diff(rid, f"{el['item']}: cone recorded {el['cone']} computed {cone if cone == 'unlisted' else names(cone)}")
                    else:
                        COUNT["cones"] += 1
                else:
                    want = {(c.face(a), c.root(b)) for a, b in el["cone"]}
                    if want == cone:
                        COUNT["cones"] += 1
                    else:
                        diff(rid, f"{el['item']}: cone recorded {names(want)} computed {names(cone)}")
            sim["ordinals"] = [ln[4] for ln in lines]
        # head after
        if exp.get("status") == "committed":
            ha = head_of(c, chain + [v["frame"]]).hex()
            if exp.get("head_after") != ha:
                diff(rid, "head_after differs")
            if sim["store"] is None:
                diff(rid, "expected commit, simulation does not commit")
        elif "head_after" in exp and exp.get("head_after") is not None:
            diff(rid, "head_after must be null unless committed")
        # item table (rule 8.6: replaying the same items leaves it unchanged)
        if "item_table" in v and sim["store"] is not None:
            got = (roots_count(st), roots_count(sim["store"]))
            want = (v["item_table"]["roots_before"], v["item_table"]["roots_after"])
            if got != want:
                diff(rid, f"item_table recorded {want} computed {got}")
        # attempt log (rule 8.23 item 7)
        if "attempt_log" in v:
            al = v["attempt_log"]
            snap = ZERO32 if sim["zero_head"] else hb
            if al.get("snapshot_head") != snap.hex():
                diff(rid, "attempt_log.snapshot_head differs")
            if al.get("frame_digest") != frame_digest(sim["frame"]).hex():
                diff(rid, "attempt_log.frame_digest differs")
            over = (status, sim["reason"]) == ("frame-unsupported", "unsupported.size")
            wl = fv.get("wire_length", len(sim["frame"]))
            if over:
                if "frame_hex" in al or al.get("wire_length") != wl:
                    diff(rid, "attempt_log of an over-limit frame keeps its digest and length only")
            elif al.get("frame_hex") != sim["frame"].hex():
                diff(rid, "attempt_log.frame_hex differs from the frame bytes")
            elif (wl != len(sim["frame"])) != ("wire_length" in al) or al.get("wire_length", wl) != wl:
                # rule 8.23 item 7: a stream that ended before L keeps L
                diff(rid, "attempt_log.wire_length must be kept exactly when the stream ended before L")
            if sim["manifest"]:
                mp = sha(manifest_pre(c, fv, c.law)).hex()
                if al.get("manifest_digest") != mp:
                    diff(rid, "attempt_log.manifest_digest differs")
            elif "manifest_digest" in al:
                diff(rid, "attempt_log has a manifest digest but no manifest exists")
            if status == "committed":
                diff(rid, "a committed operation has no attempt-log entry")

    # receipts and Lean evidence
    bodies = {}
    for xid, v in c.vec.items():
        if v["kind"] not in ("receipt", "lean"):
            continue
        f = v["fields"]
        if f.get("law_id") not in (None, c.law.hex()):
            diff(xid, "fields.law_id differs from the law identifier")
        if v["kind"] == "receipt":
            if f.get("snapshot_head") not in (None, head_of(c, f["chain"]).hex()):
                diff(xid, "fields.snapshot_head differs")
            fr = c.vec[f["manifest"]]
            _, law = build_frame(c, fr)
            if f.get("manifest_digest") not in (None, sha(manifest_pre(c, fr, law)).hex()):
                diff(xid, "fields.manifest_digest differs")
            if f.get("frame_digest") not in (None, frame_digest(build_frame(c, c.vec[f["frame"]])[0]).hex()):
                diff(xid, "fields.frame_digest differs")
            if f["manifest"] != f["frame"]:
                diff(xid, "fields.manifest and fields.frame name different frames")
            body = receipt_body3(c, f)
            dom = D_RECEIPT
        else:
            body = lean_body3(c, f)
            dom = D_LEAN
            if f.get("export_digest_hex") != sha(f["export_text"].encode("utf-8")).hex():
                diff(xid, "fields.export_digest_hex differs")
        if "raw" in v:
            body = splice(body, v["raw"]["splices"]) if "splices" in v["raw"] else bytes.fromhex(v["raw"]["body_hex"])
            if "body_hex" in v["raw"] and v["raw"]["body_hex"] != body.hex():
                diff(xid, "raw.body_hex differs from the spliced body")
        bodies[xid] = body
        me = {"body_hex": body.hex(), "preimage_hex": (dom + body).hex(), "digest_hex": sha(dom + body).hex()}
        computed[xid] = me
        for k in me:
            if v.get(k) != me[k]:
                diff(xid, f"{k} differs")
        try:
            (decode_receipt3 if v["kind"] == "receipt" else decode_lean3)(body)
            got = None
        except Malformed as m:
            got = m.reason
        want = (v.get("decode_expected") or {}).get("reason")
        if got != want:
            diff(xid, f"decoder gives {got}, expected {want}")
        # the receipt's line must be the one its run expects
        if v["kind"] == "receipt" and "run" in v:
            run = c.vec[v["run"]]
            sim = sims.get(v["run"])
            if run["frame"] != f["frame"] or run["store"] != f["chain"]:
                diff(xid, f"frame or chain differs from run {v['run']}")
            els = run["expected"].get("items", [])
            ords = (sim or {}).get("ordinals", [])
            hit = [el for i, el in enumerate(els) if i < len(ords) and ords[i] == f["ordinal"]]
            if not hit:
                diff(xid, f"no line of run {v['run']} has ordinal {f['ordinal']}")
            else:
                el = hit[0]
                if el["item"] != f["face"] or el["item"] != f["root"]:
                    diff(xid, f"subject differs from run {v['run']} ({el['item']})")
                for k in ("outcome", "reason", "committed"):
                    if el[k] != f[k]:
                        diff(xid, f"{k} differs from run {v['run']}")
                a = el["cone"] if el["cone"] == "unlisted" else {(c.face(x), c.root(y)) for x, y in el["cone"]}
                b = f["cone"] if f["cone"] == "unlisted" else {(c.face(x), c.root(y)) for x, y in f["cone"]}
                if a != b:
                    diff(xid, f"cone differs from run {v['run']}")
        # rules 12.3 and 12.12: what counts, what replay compares
        if "counts_in_badge" in v:
            if v["kind"] == "receipt":
                ok = f["committed"] and OUTCOMES[f["outcome"]] == 0 and f["cone"] != "unlisted"
            else:
                ok = f["result"] == 0
            if v["counts_in_badge"] != ok:
                diff(xid, f"counts_in_badge recorded {v['counts_in_badge']}, rules 12.3/12.12 give {ok}")
    for xid, v in c.vec.items():
        if "replay_equal" in v:
            other = [cl["with_id"] for cl in v.get("compare", [])]
            if not other:
                diff(xid, "replay_equal without a compare partner")
                continue
            o = c.vec[other[0]]
            if v["kind"] == "receipt":
                strip = lambda f: receipt_body3(c, dict(f, given=0, used=0))
                eq = strip(v["fields"]) == strip(o["fields"])
            else:
                eq = bodies[xid] == bodies[other[0]]
            if v["replay_equal"] != eq:
                diff(xid, f"replay_equal recorded {v['replay_equal']}, rule 12.3/12.12 gives {eq}")
        if "counts_for_outer_a" in v:
            outer = c.vec.get("outer-a")
            f = v["fields"]
            if outer is None:
                diff(xid, "counts_for_outer_a but no outer-a")
                continue
            sigma = {(c.face(a), c.root(b)) for a, b in outer["fields"]["cone"]}
            sigma_faces = {x for x, _ in sigma}
            mine = {(c.face(a), c.root(b)) for a, b in f["cone"]}
            ok = (f["committed"] and OUTCOMES[f["outcome"]] == 0
                  and (c.face(f["face"]), c.root(f["root"])) in sigma
                  and all(p in sigma for p in mine if p[0] in sigma_faces) and all(p[0] in sigma_faces for p in mine))
            if v["counts_for_outer_a"] != ok:
                diff(xid, f"counts_for_outer_a recorded {v['counts_for_outer_a']}, rule 12.3 gives {ok}")

    # replies (rule 8.24)
    for yid, v in c.vec.items():
        if v["kind"] != "reply":
            continue
        run = c.vec[v["run"]]
        sim = sims[v["run"]]
        exp = run["expected"]
        if v["frame"] != run["frame"]:
            diff(yid, "frame differs from its run")
        # rule 8.24: status 0x05 has an empty envelope reason; a probe's own
        # outcome and reason are in the probe answer (§12.3)
        env_reason = None if exp["status"] == "probe-answered" else exp.get("reason")
        if (v["status"], v["reason"]) != (exp["status"], env_reason):
            diff(yid, f"status/reason {v['status']}/{v['reason']} differ from run {exp['status']}/{exp.get('reason')}")
        snap = ZERO32 if sim["zero_head"] else head_of(c, run["store"])
        if v.get("snapshot_head") != snap.hex():
            diff(yid, "snapshot_head differs (zero before the law is read and implemented)")
        body = u8(STATUS[v["status"]]) + string(v["reason"] or "") + frame_digest(sim["frame"]) + snap
        if v["status"] in ("committed", "item-stop"):
            rs = v.get("receipts", [])
            if len(rs) != len(exp.get("items", [])):
                diff(yid, f"{len(rs)} receipts, run has {len(exp.get('items', []))} lines")
            for i, r in enumerate(rs):
                rv = c.vec[r]
                if rv.get("run") != v["run"]:
                    diff(yid, f"receipt {r} is not from run {v['run']}")
                ords = sim.get("ordinals", [])
                if i < len(ords) and rv["fields"]["ordinal"] != ords[i]:
                    diff(yid, f"receipt {r} out of order")
            payload = u32(len(rs)) + b"".join(u32(len(bodies[r])) + bodies[r] for r in rs)
            if v["status"] == "committed":
                nh = head_of(c, run["store"] + [run["frame"]])
                if v.get("new_head") != nh.hex():
                    diff(yid, "new_head differs")
                payload = nh + payload
            elif "new_head" in v:
                diff(yid, "new_head only on committed")
            body += payload
        elif v["status"] == "probe-answered":
            ans = probe_answer3(c, exp, v["used"])
            if v.get("probe_answer_hex") != ans.hex():
                diff(yid, "probe_answer_hex differs")
            body += ans
        elif v.get("receipts"):
            diff(yid, "a frame-level status carries no receipts")
        wire = u64(len(body)) + body
        computed[yid] = {"body_hex": body.hex(), "wire_hex": wire.hex()}
        if v.get("body_hex") != body.hex():
            diff(yid, "body_hex differs")
        if v.get("wire_hex") != wire.hex():
            diff(yid, "wire_hex differs")


def main(argv):
    global REV
    law_dir = HERE / argv[1]
    REV = json.loads((law_dir / "LAW.json").read_text(encoding="utf-8"))["revision"]
    c = Corpus(law_dir)
    computed = {}

    # law
    for v in c.vec.values():
        if v["kind"] == "law":
            computed[v["id"]] = {"preimage_hex": c.law_pre.hex(), "digest_hex": c.law.hex()}
            for k in ("preimage_hex", "digest_hex"):
                if v.get(k) != computed[v["id"]][k]:
                    diff(v["id"], f"law {k} recorded {v.get(k)} computed {computed[v['id']][k]}")

    # items
    face_index = {}
    for iid in c.item_ids():
        v = c.vec[iid]
        pub, hid = c.parts(iid)
        face_pre = D_FACE + c.law + pub
        root_pre = D_ROOT + sha(face_pre) + hid
        me = {"public_hex": pub.hex(), "hidden_hex": hid.hex(),
              "face": {"preimage_hex": face_pre.hex(), "digest_hex": sha(face_pre).hex()},
              "root": {"preimage_hex": root_pre.hex(), "digest_hex": sha(root_pre).hex()}}
        computed[iid] = me
        if "description" in v:
            face_index.setdefault(sha(face_pre), iid)
        for k in ("public_hex", "hidden_hex"):
            if v.get(k) != me[k]:
                diff(iid, f"{k} differs (recorded {len(v.get(k) or '') // 2} bytes, computed {len(pub if k[0] == 'p' else hid)})")
        for k in ("face", "root"):
            for kk in ("preimage_hex", "digest_hex"):
                if get_path(v, f"{k}.{kk}") != me[k][kk]:
                    diff(iid, f"{k}.{kk} differs")
        if "raw" in v:
            for k, part in (("public_hex", pub), ("hidden_hex", hid)):
                if k in v["raw"] and v["raw"][k] != part.hex():
                    diff(iid, f"raw.{k} differs from the item bytes")
        if "shared_description" in v:
            alt = encode_item(c, v["shared_description"], v.get("shared", {}))
            if alt != (pub, hid):
                diff(iid, "shared description gives different bytes (C03)")

    for iid in c.item_ids():   # raw items name a face only if no description does
        face_index.setdefault(c.face(iid), iid)

    # posit sets and supports of items that record them
    for iid in c.item_ids():
        v = c.vec[iid]
        if "posit_set" not in v and "computed_posits" not in v:
            continue
        try:
            S = computed_posits(c, iid, face_index)
        except Malformed as m:
            diff(iid, f"records a posit set but decodes as {m.reason}")
            continue
        names = {face_index[f] for f in S}
        is_posit = "description" in v and v["description"]["kind"] == "posit"
        COUNT["posit-sets"] += 1
        if "posit_set" in v and {c.face(x) for x in v["posit_set"]} != S:
            diff(iid, f"posit_set recorded {sorted(v['posit_set'])} computed {sorted(names)}")
        if "computed_posits" in v and {c.face(x) for x in v["computed_posits"]} != S:
            diff(iid, f"computed_posits recorded {sorted(v['computed_posits'])} computed {sorted(names)}")
        if "support" in v:
            sup = S | ({c.face(iid)} if is_posit else set())
            if {c.face(x) for x in v["support"]} != sup:
                diff(iid, f"support recorded {sorted(v['support'])} computed {sorted(face_index[f] for f in sup)}")
        if "edges" in v:
            d = decode_item(*c.parts(iid))
            direct = {face_index.get(f[0], f[0].hex()) for f in d["refs"]}
            if set(v["edges"]) != direct:
                diff(iid, f"edges recorded {sorted(v['edges'])} computed {sorted(direct)}")

    # frames and manifests
    for fid, v in c.vec.items():
        if v["kind"] != "frame":
            continue
        frame, law = build_frame(c, v)
        me = {"frame_hex": frame.hex()}
        # README §2.3: a manifest is recorded when the frame bytes carry the admit
        # operation and the law of this directory (rule 8.23 item 1: another law
        # has no store here, so no manifest under it is ever a key).
        if REV >= 3:
            fd = D_FRAME + frame
            me["frame_digest"] = {"preimage_hex": fd.hex(), "digest_hex": sha(fd).hex()}
            for kk in ("preimage_hex", "digest_hex"):
                if get_path(v, f"frame_digest.{kk}") != me["frame_digest"][kk]:
                    diff(fid, f"frame_digest.{kk} differs")
            # README §2.3: a manifest iff the frame passes rule 8.24 items 1–5
            # (read here with no frame length limit), carries admit and this law
            st3 = frame_step3(frame, v.get("wire_length", len(frame)), c.law, None)
            has_manifest = st3[0] is None and frame[:1] == b"\x00"
            if has_manifest != ("manifest" in v):
                diff(fid, f"manifest recorded: {'manifest' in v}, frame step gives {has_manifest} ({st3[1]})")
        else:
            has_manifest = v["op"] == "admit" and frame[:1] == b"\x00" and law == c.law
        if has_manifest:
            mp = manifest_pre(c, v, law)
            me["manifest"] = {"preimage_hex": mp.hex(), "digest_hex": sha(mp).hex()}
            for kk in ("preimage_hex", "digest_hex"):
                if get_path(v, f"manifest.{kk}") != me["manifest"][kk]:
                    diff(fid, f"manifest.{kk} differs")
        computed[fid] = me
        if v.get("frame_hex") != me["frame_hex"]:
            diff(fid, f"frame_hex differs (recorded {len(v.get('frame_hex') or '') // 2} bytes, computed {len(frame)})")
        if "raw" in v and "frame_hex" in v["raw"] and v["raw"]["frame_hex"] != frame.hex():
            diff(fid, "raw.frame_hex differs")

    # runs, receipts, Lean evidence and replies of revision 3
    old = REV < 3
    if not old:
        check3(c, computed, face_index)

    # runs (revision 2)
    stores = {}

    def store_after(chain):
        key = tuple(chain)
        if key in stores:
            return stores[key]
        st = Store() if not chain else store_after(chain[:-1])
        lines, new = run_frame(c, c.vec[chain[-1]], st, face_index) if chain else ([], st)
        if chain and new is None:
            diff("store", f"frame {chain[-1]} in a store chain does not get past the byte and structure steps: {lines[-1][1:3]}")
            new = st
        stores[key] = new
        return new

    for rid, v in (c.vec.items() if old else []):
        if v["kind"] != "run":
            continue
        chain = v["head_before"]["chain"]
        if chain != v["store"]:
            diff(rid, f"store {v['store']} and head_before.chain {chain} differ")
        hb = head_of(c, chain)
        computed[rid] = {"head_before": hb.hex()}
        if v["head_before"].get("digest_hex") != hb.hex():
            diff(rid, "head_before.digest_hex differs")
        fv = c.vec[v["frame"]]
        exp = v["expected"]
        st = store_after(chain)
        lines, new = run_frame(c, fv, st, face_index)
        if fv["op"] == "admit":
            if exp["operation"] == "commit":
                ha = head_of(c, chain + [v["frame"]]).hex()
                if exp.get("head_after") != ha:
                    diff(rid, "head_after differs")
            elif exp.get("head_after") is not None:
                diff(rid, "head_after must be null on stop")
            elines = exp["items"]
            pinned = "checker" in v
            if lines and lines[0][0] is None:
                COUNT["frame-step"] += 1
                if (lines[0][1], lines[0][2]) != (exp.get("outcome"), exp.get("reason")) or elines:
                    diff(rid, f"frame step: expected {exp.get('outcome')}/{exp.get('reason')} with no item lines, "
                              f"bytes give {lines[0][1]}/{lines[0][2]}")
                continue
            if exp.get("outcome") is not None:
                diff(rid, f"expected a frame-level {exp['reason']} but the frame step passes")
            for i, el in enumerate(elines):
                if i >= len(lines):
                    if lines and lines[-1][1] != "?":
                        diff(rid, f"expected line for {el['item']} but bytes/structure stop at {lines[-1][0]} with {lines[-1][2]}")
                    break
                iid, out, reason, cone = lines[i]
                if iid is not None and iid != el["item"]:
                    diff(rid, f"line {i}: item {el['item']} expected, simulation at {iid}")
                if out != "?":
                    COUNT["verdicts"] += 1
                if out != "?" and (out, reason) != (el["outcome"], el["reason"]) and not pinned:
                    diff(rid, f"{el['item']}: expected {el['outcome']}/{el['reason']}, bytes and structure give {out}/{reason}")
                if out == "?" and el["outcome"] == "malformed":
                    diff(rid, f"{el['item']}: expected {el['reason']} but it decodes canonically")
                if out == "?" and el["reason"] in ("refused.unresolved", "refused.cycle", "refused.posit-set",
                                                   "refused.wen", "refused.selection"):
                    diff(rid, f"{el['item']}: expected {el['reason']} but the structural step passes")
                want = {(c.face(a), c.root(b)) for a, b in el["cone"]}
                if el["outcome"] == "malformed":
                    want_ok = not want
                    if not want_ok:
                        diff(rid, f"{el['item']}: malformed but cone not empty")
                elif want == cone:
                    COUNT["cones"] += 1
                else:
                    names = lambda s: sorted(face_index.get(f, f.hex()[:8]) for f, _ in s)
                    diff(rid, f"{el['item']}: cone recorded {names(want)} computed {names(cone)}")
            if len(lines) > len(elines) and not (lines[-1][1] == "?" and exp["operation"] == "commit"):
                pass
            if exp["operation"] == "commit" and new is None:
                diff(rid, f"expected commit, simulation stops: {lines[-1]}")
        else:
            iid, out, reason, _ = lines[0]
            if out != "?" and (out, reason) != (exp["outcome"], exp["reason"]) and "checker" not in v:
                diff(rid, f"probe: expected {exp['outcome']}/{exp['reason']}, bytes give {out}/{reason}")
            if out == "?" and exp["outcome"] == "malformed":
                diff(rid, f"probe: expected {exp['reason']} but it decodes canonically")

    # receipts and Lean evidence
    for xid, v in (c.vec.items() if old else []):
        if v["kind"] not in ("receipt", "lean"):
            continue
        f = v["fields"]
        if f.get("law_id") not in (None, c.law.hex()):
            diff(xid, "fields.law_id differs from the law identifier")
        if v["kind"] == "receipt":
            if f.get("snapshot_head") not in (None, head_of(c, f["chain"]).hex()):
                diff(xid, "fields.snapshot_head differs")
            fr = c.vec[f["manifest"]]
            _, law = build_frame(c, fr)
            if f.get("manifest_digest") not in (None, sha(manifest_pre(c, fr, law)).hex()):
                diff(xid, "fields.manifest_digest differs")
            body = receipt_body(c, f)
            dom = D_RECEIPT
        else:
            body = lean_body(c, f)
            dom = D_LEAN
            if f.get("export_digest_hex") != sha(f["export_text"].encode("utf-8")).hex():
                diff(xid, "fields.export_digest_hex differs")
        if "raw" in v:
            body = splice(body, v["raw"]["splices"]) if "splices" in v["raw"] else bytes.fromhex(v["raw"]["body_hex"])
        me = {"body_hex": body.hex(), "preimage_hex": (dom + body).hex(), "digest_hex": sha(dom + body).hex()}
        computed[xid] = me
        for k in me:
            if v.get(k) != me[k]:
                diff(xid, f"{k} differs")
        if v["kind"] == "receipt":
            try:
                decode_receipt(body)
                got = None
            except Malformed as m:
                got = m.reason
            want = (v.get("decode_expected") or {}).get("reason")
            if got != want:
                diff(xid, f"receipt decoder gives {got}, expected {want}")
        # a receipt's cone must be the one its run expects
        if v["kind"] == "receipt" and "run" in v:
            run = c.vec[v["run"]]
            for el in run["expected"].get("items", []):
                if el["item"] == f["face"] and fr["items"][f["ordinal"]] == el["item"]:
                    a = {(c.face(x), c.root(y)) for x, y in el["cone"]}
                    b = {(c.face(x), c.root(y)) for x, y in f["cone"]}
                    if a != b:
                        diff(xid, f"cone differs from run {v['run']}")

    # pairwise compare clauses
    for xid, v in c.vec.items():
        for cl in v.get("compare", []):
            other = cl["with_id"]
            if other not in c.vec:
                diff(xid, f"compare with unknown {other}")
                continue
            for want, paths in ((True, cl.get("equal", [])), (False, cl.get("different", []))):
                for p in paths:
                    a = get_path(computed.get(xid, {}), p)
                    if a is None:
                        a = get_path(v, p)
                    b = get_path(computed.get(other, {}), p)
                    if b is None:
                        b = get_path(c.vec[other], p)
                    if (a == b) != want:
                        diff(xid, f"compare {p} with {other}: expected {'equal' if want else 'different'}")

    n = sum(1 for v in c.vec.values())
    for line in DIFFS:
        print(line)
    print(f"check_vectors_b: {n} vectors ({law_dir.name} and {CLOSED_CERT.relative_to(REPO)}), "
          f"law {c.law.hex()}, {len(DIFFS)} differences; "
          f"{COUNT['posit-sets']} posit sets, {COUNT['cones']} cones, "
          f"{COUNT['verdicts']} item verdicts and {COUNT['frame-step']} frame verdicts decided from bytes and structure")
    return 1 if DIFFS else 0


def main_all(argv):
    """With a directory name, check that revision; without, every law-1r* directory."""
    dirs = argv[1:] or sorted(p.name for p in HERE.glob("law-1r*") if (p / "LAW.json").exists())
    status = 0
    for d in dirs:
        DIFFS.clear()
        for k in COUNT:
            COUNT[k] = 0
        status |= main([argv[0], d])
    return status


if __name__ == "__main__":
    sys.exit(main_all(sys.argv))
