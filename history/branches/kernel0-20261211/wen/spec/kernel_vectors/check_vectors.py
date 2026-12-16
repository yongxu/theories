"""Rebuild SPEC-0 byte fixtures. Typing, conversion and fuel judgments are inputs."""
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PINS = {2: "fc52d3ee8e847d1405c537c82a9ff2707a850712",
        3: "b0bffdd7c658c6a81cdc52c3f5600d09c04820b2"}
CERT = REPO / "wen/tests/kernel0/closed_cert"
OUTCOMES = ["accepted", "malformed", "rejected", "unsupported", "exhausted"]


def u32(n):
    return struct.pack("<I", n)


def u64(n):
    return struct.pack("<Q", n)


def tag(n):
    return bytes([n])


def sequence(elements):
    parts = list(elements)
    return u32(len(parts)) + b"".join(parts)


def sized(data):
    return u32(len(data)) + data


def string(s):
    return sized(s.encode("utf-8"))


def domain(name):
    return ("WEN-K0/" + name).encode("ascii") + b"\0"


def sha(data):
    return hashlib.sha256(data).digest()


def hashed(preimage):
    return {"preimage_hex": preimage.hex(), "digest_hex": sha(preimage).hex()}


def digest32(s):
    data = bytes.fromhex(s)
    if len(data) != 32 or data.hex() != s:
        raise ValueError("expected a lower-case 32-byte digest")
    return data


def law_bytes(meta):
    return domain("law") + u32(meta["number"]) + u32(meta["revision"]) + tag(meta["frozen"])


def discriminator(value):
    if "text" in value:
        return sha(domain("disc") + value["text"].encode("utf-8"))
    return digest32(value["hex"])


def level(term):
    if term == "zero":
        return b"\0"
    (op, arg), = term.items()
    if op == "param":
        return b"\x04" + u32(arg)
    if op == "succ":
        return b"\x01" + level(arg)
    left, right = arg
    return tag({"max": 2, "imax": 3}[op]) + level(left) + level(right)


class Table:
    """One intern table across both parts. Node keys are their final wire bytes."""

    def __init__(self, face, shared=None):
        self.face = face
        self.shared = shared or {}
        self.nodes = []
        self.indices = {}
        self.refs = set()

    def slot(self, term):
        (op, arg), = term.items()
        if op == "use":
            return self.slot(self.shared[arg])
        if op == "ref":
            face = self.face(arg["to"]) if "to" in arg else digest32(arg["face_hex"])
            self.refs.add(face)
            sel = arg["sel"]
            selector = b"\x01" + u32(sel["ctor"]) if isinstance(sel, dict) else {"item": b"\0", "rec": b"\x02"}[sel]
            node = b"\x02" + face + selector + sequence(map(level, arg["levels"]))
        elif op == "sort":
            node = b"\0" + level(arg)
        elif op == "var":
            node = b"\x01" + u32(arg)
        else:
            opcode, arity = {"pi": (3, 2), "lam": (4, 2), "app": (5, 2), "let": (6, 3)}[op]
            if len(arg) != arity:
                raise ValueError(f"{op} has {len(arg)} children")
            node = tag(opcode) + b"".join(map(self.slot, arg))
        if node not in self.indices:
            self.indices[node] = len(self.nodes)
            self.nodes.append(node)
        return u32(self.indices[node])

    def constructors(self, desc):
        def indices(terms):
            same(len(terms), len(desc["indices"]), "number of constructor indices")
            return b"".join(map(self.slot, terms))

        def constructor(c):
            fields = []
            for f in c["fields"]:
                if "ordinary" in f:
                    fields.append(b"\0" + self.slot(f["ordinary"]))
                else:
                    rec = f["recursive"]
                    fields.append(b"\1" + sequence(map(self.slot, rec["binders"])) + indices(rec["indices"]))
            return sequence(fields) + indices(c["indices"])
        return sequence(map(constructor, desc["constructors"]))

    def record(self, d):
        kind = d["kind"]
        header = tag(["definition", "family", "posit"].index(kind)) + u32(d["universes"])
        if kind == "posit":
            header += tag({"验": 1, "愿": 2, "闻": 3}[d["label"]]) + discriminator(d["identifier"])
        else:
            disc = d["discriminator"]
            header += tag(["shown", "hidden"].index(d["visibility"])) + tag(disc is not None)
            if disc is not None:
                header += discriminator(disc)
        header += sequence(sorted(map(self.face, d["posits_declared"])))
        if kind == "family":
            public = sequence(map(self.slot, d["params"])) + sequence(map(self.slot, d["indices"])) + level(d["sort"])
        else:
            public = self.slot(d["signature"])
        count = len(self.nodes)
        if kind == "posit":
            return header + sequence(self.nodes) + public, u32(0)
        payload = self.constructors(d) if kind == "family" else self.slot(d["body"])
        if d.get("visibility") == "shown":
            return header + sequence(self.nodes) + public + payload, u32(0)
        return (header + sequence(self.nodes[:count]) + public,
                sequence(self.nodes[count:]) + payload)


def patched(base, edit):
    """Byte offsets in splices refer to the original input, never previous edits."""
    out = bytearray()
    end = 0
    for offset, remove, insert in edit:
        if not end <= offset <= offset + remove <= len(base):
            raise ValueError("splice outside original bytes")
        out += base[end:offset] + bytes.fromhex(insert)
        end = offset + remove
    return bytes(out) + base[end:]


def same(actual, expected, field):
    if actual != expected:
        raise ValueError(f"{field} differs")


def check_outcome(row):
    outcome, reason = row["outcome"], row["reason"]
    if outcome in ("accept", "accepted"):
        same(reason, None, "accepted reason")
    else:
        prefix = {"malformed": "malformed", "rejected": "refused",
                  "unsupported": "unsupported", "exhausted": "exhausted"}[outcome]
        if not isinstance(reason, str) or not reason.startswith(prefix + "."):
            raise ValueError(f"reason {reason!r} for {outcome}")


class Vectors:
    def __init__(self, data, meta):
        self.data = data
        self.meta = meta
        self.law = sha(law_bytes(meta))
        self.records = {}
        self.frames = {}

    def record(self, name):
        if name in self.records:
            return self.records[name]
        v = self.data[name]
        t = Table(self.face)
        if "raw" in v:
            raw = v["raw"]
            public, hidden = (bytes.fromhex(raw[k]) for k in ("public_hex", "hidden_hex"))
            if "splices" in raw:
                base = self.record(raw["derived_from"])
                for k, part, prev in zip(("public", "hidden"), (public, hidden), base[:2]):
                    same(patched(prev, raw["splices"].get(k, [])), part, f"raw.{k} splices")
        else:
            public, hidden = t.record(v["description"])
            if "shared_description" in v:
                shared = Table(self.face, v["shared"])
                same(shared.record(v["shared_description"]), (public, hidden), "shared slots")
        face = sha(domain("face") + self.law + public)
        root = sha(domain("root") + face + hidden)
        self.records[name] = public, hidden, face, root, t.refs
        return self.records[name]

    def face(self, name):
        return self.record(name)[2]

    def root(self, name):
        return self.record(name)[3]

    def evidence_id(self, name, getter):
        return getter(name) if name in self.data else digest32(name)

    def pairs(self, pairs):
        return [self.evidence_id(f, self.face) + self.evidence_id(r, self.root) for f, r in pairs]

    def frame(self, name):
        if name in self.frames:
            return self.frames[name]
        v = self.data[name]
        op = v["op"]
        law = sha(law_bytes(v["law_override"])) if "law_override" in v else self.law
        head = tag(["admit", "infer_closed", "conv_closed"].index(op)) + law
        head += u64(2**64 - 1 if v["budget"] is None else v["budget"])
        manifest = None
        if op == "admit":
            records = [self.record(i) for i in v["items"]]
            body = sequence(sized(p) + sized(h) for p, h, *_ in records)
            pairs = self.pairs(v["selection"])
            same([p[:32] for p in pairs], sorted({p[:32] for p in pairs}), "selection order")
            body += sequence(pairs)
            # An unknown law is rejected at the header. No v1 item IDs under it.
            if law == self.law:
                manifest = domain("manifest") + law + sequence(f + r for _, _, f, r, _ in records)
        else:
            probe = v["probe"]
            if "terms" in probe:
                t = Table(self.face)
                slots = sequence(map(t.slot, probe["terms"]))
                body = sized(sequence(t.nodes) + slots)
            else:
                body = sized(bytes.fromhex(probe["raw_hex"]))
        frame = head + body
        if "raw" in v:
            raw = v["raw"]
            frame = patched(frame, raw["splices"])
            same(frame.hex(), raw["frame_hex"], "raw.frame_hex")
            if frame[:1] != head[:1]:
                manifest = None
        self.frames[name] = frame, manifest
        return frame, manifest

    def head(self, chain):
        prefix = domain("store") + self.law
        head = sha(prefix)
        for f in chain:
            head = sha(prefix + head + sha(self.frame(f)[1]))
        return head

    def store(self, chain):
        selected = {}
        for name in chain:
            for item in self.data[name]["items"]:
                selected.setdefault(self.face(item), item)
        return selected

    def cone(self, item, selected, limit=None):
        seen = {self.face(item)}
        todo = list(self.record(item)[4])
        pairs = []
        while todo:
            f = todo.pop()
            if f in seen or f not in selected:
                continue
            seen.add(f)
            root_item = selected[f]
            pairs.append(f + self.root(root_item))
            if limit is not None and len(pairs) > limit:
                break
            todo.extend(self.record(root_item)[4])
        return sorted(pairs)

    def check_run(self, v):
        frame = self.data[v["frame"]]
        chain = v["store"]
        same(v["head_before"], {"chain": chain, "digest_hex": self.head(chain).hex()}, "head_before")
        e = v["expected"]
        if frame["op"] != "admit":
            check_outcome(e)
            return
        if e["operation"] not in ("commit", "stop"):
            raise ValueError("unknown operation result")
        committed = e["operation"] == "commit"
        same(e["head_after"], self.head(chain + [v["frame"]]).hex() if committed else None, "head_after")
        if committed:
            same([i["item"] for i in e["items"]], frame["items"], "commit order")
            same({i["outcome"] for i in e["items"]}, {"accepted"}, "commit outcomes")
        elif "outcome" in e:
            check_outcome(e)
            same(e["items"], [], "frame-level failure")
        elif e["items"][-1]["outcome"] == "accepted":
            raise ValueError("stop needs a failing outcome")
        if "after_stop" in v:
            previous = self.data[v["after_stop"]]
            same(previous["expected"]["operation"], "stop", "previous operation")
            same(previous["head_before"], v["head_before"], "rollback snapshot")
        selected = self.store(chain)
        for f, r in frame["selection"]:
            selected[self.face(f)] = r
        for row in e["items"]:
            check_outcome(row)
            item = row["item"]
            cone = [] if row["outcome"] == "malformed" else self.cone(item, selected)
            same(self.pairs(row["cone"]), cone, f"{item} cone")
            if row["outcome"] == "accepted":
                if self.record(item)[4] - selected.keys():
                    raise ValueError(f"{item}: missing earlier dependency in fixture")
                selected.setdefault(self.face(item), item)

    def evidence(self, v):
        b = v["fields"]
        same(self.law.hex(), b["law_id"], "evidence law_id")
        unlisted = b["cone"] == "unlisted"
        pairs = [] if unlisted else self.pairs(b["cone"])
        same([p[:32] for p in pairs], sorted({p[:32] for p in pairs}), "evidence cone order")
        r3 = self.meta["revision"] == 3
        if r3:
            marker = (v["kind"] == "receipt" and
                      (b["outcome"] == "malformed" or b["reason"] in ("unsupported.size", "unsupported.cone")))
            same(unlisted, marker, "cone marker")
            if len(pairs) > 2**20:
                raise ValueError("cone exceeds format bound")
        face, root = self.evidence_id(b["face"], self.face), self.evidence_id(b["root"], self.root)
        prefix = self.law + face + root + (u32(0xffffffff) if unlisted else sequence(pairs))
        if v["kind"] == "lean":
            export = sha(b["export_text"].encode("utf-8"))
            same(export.hex(), b["export_digest_hex"], "export_digest_hex")
            return (prefix + string(b["exporter"]) + string(b["version"]) + string(b["toolchain"])
                    + export + tag(b["opaque"]) + tag(b["result"]))
        if "run" in v:
            run = self.data[v["run"]]
            rows = run["expected"]["items"]
            row, = (row for index, row in enumerate(rows) if row.get("ordinal", index) == b["ordinal"])
            same((b["chain"], b["manifest"]), (run["store"], run["frame"]), "receipt provenance")
            same((face, root), (self.face(row["item"]), self.root(row["item"])), "receipt subject")
            committed = row["committed"] if r3 else run["expected"]["operation"] == "commit"
            same((b["cone"], b["outcome"], b["reason"], b["committed"]),
                 (row["cone"], row["outcome"], row["reason"], committed),
                 "receipt fields")
        if b["used"] > b["given"] or (b["outcome"] == "exhausted" and b["used"] != b["given"]):
            raise ValueError("inconsistent receipt budget")
        head = self.head(b["chain"])
        manifest = sha(self.frame(b["manifest"])[1])
        same((head.hex(), manifest.hex()), (b["snapshot_head"], b["manifest_digest"]), "receipt snapshot and manifest")
        frame_digest = b""
        if r3:
            same(b["frame"], b["manifest"], "receipt frame")
            frame_digest = sha(domain("frame") + self.frame(b["frame"])[0])
            same(frame_digest.hex(), b["frame_digest"], "receipt frame digest")
        outcome = 0 if b["outcome"] == "accept" else OUTCOMES.index(b["outcome"])
        return (prefix + string(b["checker"]) + string(b["version"]) + tag(outcome)
                + string(b["reason"] or "") + u64(b["given"]) + u64(b["used"])
                + head + manifest + frame_digest + u32(b["ordinal"]) + tag(b["committed"]))

    def derived(self, name):
        v = self.data[name]
        kind = v["kind"]
        if kind == "law":
            return hashed(law_bytes(self.meta))
        if kind == "item":
            p, h, f, _, _ = self.record(name)
            return {"public_hex": p.hex(), "hidden_hex": h.hex(), "face": hashed(domain("face") + self.law + p),
                    "root": hashed(domain("root") + f + h)}
        if kind == "frame":
            frame, manifest = self.frame(name)
            result = {"frame_hex": frame.hex()}
            if manifest is not None:
                result["manifest"] = hashed(manifest)
            return result
        if kind == "run":
            self.check_run(v)
            return {}
        if kind in ("receipt", "lean"):
            body = self.evidence(v)
            if "raw" in v:
                body = patched(body, v["raw"]["splices"])
                same(body.hex(), v["raw"]["body_hex"], "raw.body_hex")
            return {"body_hex": body.hex(), **hashed(domain(kind) + body)}
        raise ValueError(f"unknown kind {kind}")


class Fault(ValueError):
    """A structural verdict with a portable reason code."""


class Reader:
    def __init__(self, data, truncated="malformed.truncated"):
        self.data = data
        self.pos = 0
        self.truncated = truncated

    def take(self, size):
        start = self.pos
        if size > len(self.data) - start:
            raise Fault(self.truncated)
        self.pos += size
        return self.data[start:self.pos]

    def byte(self):
        return self.take(1)[0]

    def count(self):
        return int.from_bytes(self.take(4), "little")

    def part(self):
        return self.take(self.count())

    def string(self):
        length = self.count()
        if length > 4096:
            raise Fault("malformed.bound")
        try:
            return self.take(length).decode("utf-8")
        except UnicodeDecodeError:
            raise Fault("malformed.utf8") from None

    def end(self, reason="malformed.trailing"):
        if self.pos != len(self.data):
            raise Fault(reason)


def enum(reader, last, reason):
    value = reader.byte()
    if value > last:
        raise Fault(reason)
    return value


def read_level(r, universes, depth=1):
    if depth > 256:
        raise Fault("malformed.level-depth")
    op = enum(r, 4, "malformed.tag")
    if op == 4:
        if r.count() >= universes:
            raise Fault("malformed.level-param")
    elif op:
        read_level(r, universes, depth + 1)
        if op != 1:
            read_level(r, universes, depth + 1)


def item_header(r):
    kind = enum(r, 2, "malformed.tag")
    universes = r.count()
    if universes > 255:
        raise Fault("malformed.bound")
    opaque = False
    if kind == 2:
        if r.byte() not in (1, 2, 3):
            raise Fault("malformed.tag")
        r.take(32)
    else:
        opaque = enum(r, 1, "malformed.flag")
        disc = enum(r, 1, "malformed.flag")
        if (kind == 0 and not opaque and disc) or (kind == 1 and opaque and not disc):
            raise Fault("malformed.discriminator")
        if disc:
            r.take(32)
    previous = b""
    for _ in range(r.count()):
        face = r.take(32)
        if face <= previous:
            raise Fault("malformed.posit-order")
        previous = face

    return kind, universes, opaque


def read_record(public, hidden=None, probe_arity=None):
    """Validate node tables, slot scopes and canonical postorder (§8.3.3–5, §12.3)."""
    r = Reader(public)
    kind, universes, opaque = item_header(r) if probe_arity is None else (None, 0, False)
    children = []
    loose = []
    seen_bytes = set()
    visited = set()
    refs = set()

    def table():
        for _ in range(r.count()):
            start = r.pos
            op = enum(r, 6, "malformed.tag")
            deps = []
            bound = 0
            if op == 0:
                read_level(r, universes)
            elif op == 1:
                bound = r.count() + 1
            elif op == 2:
                refs.add(r.take(32))
                if enum(r, 2, "malformed.tag") == 1:
                    r.count()
                count = r.count()
                if count > 256:
                    raise Fault("malformed.bound")
                for _ in range(count):
                    read_level(r, universes)
            else:
                deps = [r.count() for _ in range(3 if op == 6 else 2)]
                if max(deps) >= len(children):
                    raise Fault("malformed.noncanonical")
                bounds = [loose[i] for i in deps]
                if op != 5:
                    bounds[-1] -= 1
                bound = max(bounds)
            node = r.data[start:r.pos]
            if node in seen_bytes:
                raise Fault("malformed.noncanonical")
            seen_bytes.add(node)
            children.append(deps)
            loose.append(bound)

    def slot(depth):
        index = r.count()
        if index >= len(children):
            raise Fault("malformed.noncanonical")
        if loose[index] > depth:
            raise Fault("malformed.scope")
        stack = [(index, False)]
        while stack:
            i, finish = stack.pop()
            if i in visited:
                continue
            if finish:
                if i != len(visited):
                    raise Fault("malformed.noncanonical")
                visited.add(i)
            else:
                stack.append((i, True))
                stack.extend((child, False) for child in reversed(children[i]))

    def payload():
        if kind == 0:
            slot(0)
        if kind == 1:
            for _ in range(r.count()):
                fields = r.count()
                for i in range(fields):
                    depth = params + i
                    if enum(r, 1, "malformed.tag") == 0:
                        slot(depth)
                    else:
                        binders = r.count()
                        for j in range(binders):
                            slot(depth + j)
                        for _ in range(indices):
                            slot(depth + binders)
                for _ in range(indices):
                    slot(params + fields)

    def end_part():
        r.end()
        if len(visited) != len(children):
            raise Fault("malformed.noncanonical")

    table()
    if probe_arity is not None:
        count = r.count()
        if count != probe_arity:
            raise Fault("malformed.probe-arity")
        for _ in range(count):
            slot(0)
        end_part()
        return refs
    if kind == 1:
        params = r.count()
        for j in range(params):
            slot(j)
        indices = r.count()
        for j in range(indices):
            slot(params + j)
        read_level(r, universes)
    else:
        slot(0)
    if not opaque:
        payload()
    end_part()
    r = Reader(hidden)
    table()
    if opaque:
        payload()
    end_part()
    return refs


def scan_frame(frame, length, limit, law):
    """The first five frame checks consume only framing, never item contents."""
    if not len(frame) <= length <= 0xffffffff:
        raise ValueError("wire_length cannot describe the supplied single frame")
    if length > limit:
        raise Fault("unsupported.size")
    if len(frame) < 41:
        raise Fault("malformed.frame-truncated")
    r = Reader(frame, "malformed.frame-truncated")
    op = enum(r, 2, "malformed.frame-op")
    if r.take(32) != law:
        raise Fault("unsupported.law")
    r.take(8)
    parts, selection = [], []
    if op == 0:
        count = r.count()
        if count == 0:
            raise Fault("malformed.frame-empty")
        for _ in range(count):
            parts.append((r.part(), r.part()))
        for _ in range(r.count()):
            pair = r.take(64)
            if selection and selection[-1][:32] >= pair[:32]:
                raise Fault("malformed.frame-selection")
            selection.append(pair)
    else:
        r.part()
    if len(frame) != length:
        raise Fault("malformed.frame-truncated")
    r.end("malformed.frame-trailing")
    return op, parts, selection


def inspect_evidence(kind, body):
    """Decode the evidence envelope, including the marker and UTF-8 byte bounds."""
    r = Reader(body)
    r.take(96)
    count = r.count()
    marker = count == 0xffffffff
    if not (marker and kind == "receipt"):
        if count > 2**20:
            raise Fault("malformed.bound")
        previous = b""
        for _ in range(count):
            face = r.take(32)
            if face <= previous:
                raise Fault("malformed.noncanonical")
            previous = face
            r.take(32)
    r.string()
    r.string()
    if kind == "lean":
        r.string()
        r.take(32)
        enum(r, 1, "malformed.flag")
        enum(r, 2, "malformed.tag")
    else:
        outcome = enum(r, 4, "malformed.tag")
        reason = r.string()
        if any(ord(ch) > 0x7f for ch in reason):
            raise Fault("malformed.utf8")
        # SPEC §12.2: the marker exactly for malformed, unsupported.size and
        # unsupported.cone; anything else in the cone field is malformed.bound
        if marker != (outcome == 1 or reason in ("unsupported.size", "unsupported.cone")):
            raise Fault("malformed.bound")
        r.take(16 + 96 + 4)
        enum(r, 1, "malformed.flag")
    r.end()


STATUSES = ["committed", "item-stop", "frame-malformed", "frame-unsupported", "frame-refused", "probe-answered"]


class Revision3(Vectors):
    def __init__(self, data, meta):
        super().__init__(data, meta)
        self.scans = {}
        self.limits = {v["frame"]: v["limits"] for v in data.values() if v["kind"] == "run" and "limits" in v}

    def frame(self, name):
        if name in self.scans:
            return self.frames[name]
        frame, _ = super().frame(name)
        v = self.data[name]
        length = v.get("wire_length", len(frame))
        limit = self.limits.get(name, {}).get("frame", 0xffffffff)
        manifest = None
        try:
            op, parts, selection = scan_frame(frame, length, limit, self.law)
            reason = None
            if op == 0:
                pairs = []
                for public, hidden in parts:
                    face = sha(domain("face") + self.law + public)
                    pairs.append(face + sha(domain("root") + face + hidden))
                same(parts, [self.record(i)[:2] for i in v["items"]], "admit item order")
                same(selection, self.pairs(v["selection"]), "admit selection")
                manifest = domain("manifest") + self.law + sequence(pairs)
        except Fault as exc:
            reason = str(exc)
        self.scans[name] = reason
        self.frames[name] = frame, manifest
        return frame, manifest

    def snapshot(self, run):
        self.frame(run["frame"])
        before_law = self.scans[run["frame"]] in ("malformed.frame-op", "unsupported.law", "unsupported.size")
        if before_law or len(self.frames[run["frame"]][0]) < 41:
            return bytes(32)
        return self.head(run["store"])

    def byte_stop(self, items, limits):
        seen = set()
        duplicate = None
        for ordinal, item in enumerate(items):
            public, hidden = self.record(item)[:2]
            if len(public) > limits.get("public", 0xffffffff) or len(hidden) > limits.get("hidden", 0xffffffff):
                return ordinal, "unsupported.size"
            try:
                refs = read_record(public, hidden)
            except Fault as exc:
                return ordinal, str(exc)
            same(refs, self.record(item)[4], "decoded Ref faces")
            pair = (public, hidden)
            if pair in seen and duplicate is None:
                duplicate = ordinal, "malformed.manifest-duplicate"
            seen.add(pair)
        return duplicate

    def check_run(self, run):
        name = run["frame"]
        frame = self.data[name]
        wire, manifest = self.frame(name)
        chain = run["store"]
        same(run["head_before"], {"chain": chain, "digest_hex": self.head(chain).hex()}, "head_before")
        e = run["expected"]
        status = e["status"]
        limits = run.get("limits", {})
        for k, n in limits.items():
            if "checker" not in run or n < (2**20 if k == "frame" else 65536):
                raise ValueError("length limit below rule 8.20 or unpinned")
        reason = self.scans[name]
        if reason:
            frame_status = "frame-unsupported" if reason.startswith("unsupported.") else "frame-malformed"
            same((status, e["reason"], e["items"], e["head_after"]), (frame_status, reason, [], None), "frame failure")
        elif frame["op"] != "admit":
            same(status, "probe-answered", "probe status")
            check_outcome(e)
            record = wire[45:]
            probe_reason = None
            if len(record) > limits.get("probe", 0xffffffff):
                probe_reason = "unsupported.size"
            else:
                try:
                    refs = read_record(record, probe_arity=1 if frame["op"] == "infer_closed" else 2)
                    if refs - self.store(chain).keys():
                        probe_reason = "refused.unresolved"
                except Fault as exc:
                    probe_reason = str(exc)
            if probe_reason or e["outcome"] == "malformed" or e["reason"] in ("refused.unresolved", "unsupported.size"):
                same(e["reason"], probe_reason, "probe record")
            self.probe_answer(run, 0)
        else:
            self.check_admit(run, limits)
        if "item_table" in run:
            before = {(self.face(i), self.root(i)) for f in chain for i in self.data[f]["items"]}
            after = before.copy()
            if status == "committed":
                after.update((self.face(i), self.root(i)) for i in frame["items"])
            same(run["item_table"], {"roots_before": len(before), "roots_after": len(after)}, "item table")
        if "after_stop" in run:
            previous = self.data[run["after_stop"]]
            same(previous["expected"]["status"], "item-stop", "previous status")
            same(previous["head_before"], run["head_before"], "rollback snapshot")
        if "attempt_log" in run:
            log = {"snapshot_head": self.snapshot(run).hex(), "frame_digest": sha(domain("frame") + wire).hex()}
            if reason == "unsupported.size":
                log["wire_length"] = frame.get("wire_length", len(wire))
            else:
                log["frame_hex"] = wire.hex()
                # rule 8.23 item 7: a stream that ended before L keeps L as well
                if frame.get("wire_length", len(wire)) != len(wire):
                    log["wire_length"] = frame["wire_length"]
            if manifest is not None:
                log["manifest_digest"] = sha(manifest).hex()
            same(run["attempt_log"], log, "attempt log")

    def check_admit(self, run, limits):
        name, chain, e = run["frame"], run["store"], run["expected"]
        frame = self.data[name]
        items, rows = frame["items"], e["items"]
        committed = e["status"] == "committed"
        same(e["head_after"], self.head(chain + [name]).hex() if committed else None, "head_after")
        stop = self.byte_stop(items, limits)
        if stop:
            ordinal, reason = stop
            row, = rows
            same((e["status"], e["reason"], row.get("ordinal", 0), row["item"], row["reason"], row["cone"], row["committed"]),
                 ("item-stop", None, ordinal, items[ordinal], reason, "unlisted", False), "byte stop")
            check_outcome(row)
            return
        selected = self.store(chain)
        known = {self.face(i) + self.root(i) for f in chain for i in self.data[f]["items"]}
        if set(self.pairs(frame["selection"])) - known:
            same((e["status"], e["reason"], rows), ("frame-refused", "refused.selection", []), "selection absent")
            return
        same(e["reason"], None, "admit reason")
        for face, root in frame["selection"]:
            selected[self.face(face)] = root
        graph = {}
        for f in chain:
            for i in self.data[f]["items"]:
                graph.setdefault(self.face(i), set()).update(self.record(i)[4])
        same([row["item"] for row in rows], items[:len(rows)], "receipt order")
        for j, row in enumerate(rows):
            item = row["item"]
            face = self.face(item)
            refs = self.record(item)[4]
            cone = self.cone(item, selected, limit=2**20)
            forced = None
            if len(cone) > 2**20:
                forced = "unsupported.cone"
                same(row["cone"], "unlisted", "over-bound cone")
            else:
                same(self.pairs(row["cone"]), cone, "selected cone")
                if refs - selected.keys():
                    forced = "refused.unresolved"
                else:
                    todo = list(refs)
                    seen = set()
                    while todo:
                        dep = todo.pop()
                        if dep == face:
                            forced = "refused.cycle"
                            break
                        if dep not in seen:
                            seen.add(dep)
                            todo.extend(graph[dep])
            if forced or row["reason"] in ("refused.cycle", "refused.unresolved", "unsupported.cone"):
                same(row["reason"], forced, "dependency verdict")
            check_outcome(row)
            same(row.get("ordinal", j), j, "ordinal")
            same(row["committed"], committed, "receipt committed")
            if row["outcome"] == "accept":
                selected.setdefault(face, item)
                graph.setdefault(face, set()).update(refs)
            else:
                same((j, e["status"]), (len(rows) - 1, "item-stop"), "stopping receipt")
                return
        same((len(rows), e["status"]), (len(items), "committed"), "commit")

    def probe_answer(self, run, used):
        e = run["expected"]
        answer = b""
        if e["outcome"] == "accept":
            payload = e["payload"]
            if self.data[run["frame"]]["op"] == "conv_closed":
                answer = tag(["not-convertible", "convertible", "types-differ"].index(payload))
            elif payload == {"unrepresentable": True}:
                answer = b"\x01"
            else:
                table = Table(self.face)
                slots = sequence([table.slot(payload["type"])])
                record = sequence(table.nodes) + slots
                same(payload["record_hex"], record.hex(), "inferred type record")
                read_record(record, probe_arity=1)
                answer = b"\x00" + record
        else:
            same(e["payload"], None, "failed probe payload")
        outcome = 0 if e["outcome"] == "accept" else OUTCOMES.index(e["outcome"])
        return tag(outcome) + string(e["reason"] or "") + u64(used) + answer

    def reply(self, v):
        run = self.data[v["run"]]
        e = run["expected"]
        status = e["status"]
        same((v["status"], v["frame"]), (status, run["frame"]), "reply provenance")
        reason = e.get("reason") if status.startswith("frame-") else None
        same(v["reason"], reason, "envelope reason")
        frame = self.frame(v["frame"])[0]
        head = self.snapshot(run)
        same(v["snapshot_head"], head.hex(), "envelope snapshot")
        body = tag(STATUSES.index(status)) + string(reason or "") + sha(domain("frame") + frame) + head
        if status == "committed":
            same(v["new_head"], e["head_after"], "new_head")
            body += digest32(v["new_head"])
        else:
            same("new_head" in v, False, "unexpected new head")
        if status in ("committed", "item-stop"):
            bodies = []
            same(len(v["receipts"]), len(e["items"]), "reply receipt count")
            remaining = int.from_bytes(frame[33:41], "little")
            for j, (receipt, row) in enumerate(zip(v["receipts"], e["items"])):
                rec = self.data[receipt]
                same((rec["run"], rec["fields"]["ordinal"]), (run["id"], row.get("ordinal", j)), "reply receipt")
                same(rec["fields"]["given"], remaining, "remaining budget")
                remaining -= rec["fields"]["used"]
                receipt_body = self.evidence(rec)
                same(receipt_body.hex(), rec["body_hex"], "embedded receipt body")
                bodies.append(sized(receipt_body))
            body += sequence(bodies)
        elif status == "probe-answered":
            answer = self.probe_answer(run, v["used"])
            same(v["probe_answer_hex"], answer.hex(), "probe answer")
            body += answer
        else:
            same(v["receipts"], [], "frame failure payload")
        return {"body_hex": body.hex(), "wire_hex": (u64(len(body)) + body).hex()}

    def derived(self, name):
        v = self.data[name]
        if v["kind"] == "reply":
            return self.reply(v)
        result = super().derived(name)
        if v["kind"] == "frame":
            wire, manifest = self.frame(name)
            same("manifest" in v, manifest is not None, "manifest presence")
            result["frame_digest"] = hashed(domain("frame") + wire)
        if v["kind"] in ("receipt", "lean"):
            reason = None
            try:
                inspect_evidence(v["kind"], bytes.fromhex(result["body_hex"]))
            except Fault as exc:
                reason = str(exc)
            expected = v.get("decode_expected", {"outcome": "accept", "reason": None})
            same(expected, {"outcome": "malformed" if reason else "accept", "reason": reason}, "evidence decode")
            if "replay_equal" in v:
                b = v["fields"].copy()
                other = self.data[v["compare"][0]["with_id"]]["fields"].copy()
                if v["kind"] == "receipt":
                    for key in ("given", "used"):
                        b.pop(key)
                        other.pop(key)
                same(v["replay_equal"], b == other, "replay equality")
            if "counts_for_outer_a" in v:
                outer = self.data["outer-a"]["fields"]
                inner = v["fields"]
                subject = self.face(inner["face"]) + self.root(inner["root"])
                required = set(self.pairs(inner["cone"])) | {subject}
                same(v["counts_for_outer_a"], required <= set(self.pairs(outer["cone"])), "inner root selection")
            if "counts_in_badge" in v:
                b = v["fields"]
                counts = (b["result"] == 0 if v["kind"] == "lean" else b["committed"] and b["outcome"] == "accept")
                same(v["counts_in_badge"], counts, "badge eligibility")
        return result


def verify(data, meta):
    enc = (Revision3 if meta["revision"] == 3 else Vectors)(data, meta)
    runs = [v for v in data.values() if v["kind"] == "run"]
    frames = {i: v for i, v in data.items() if v["kind"] == "frame"}
    same(set(frames), {r["frame"] for r in runs}, "frames exercised by runs")
    same({i for i, v in data.items() if v["kind"] == "item"},
         {i for f in frames.values() for i in f.get("items", [])}, "items exercised by frames")
    accepted = {}
    admitted = set()
    commits = set()
    for v in runs:
        if v["expected"].get("operation") == "commit" or v["expected"].get("status") == "committed":
            commits.add((tuple(v["store"]), v["frame"]))
            for row in v["expected"]["items"]:
                admitted.add(row["item"])
                accepted[enc.face(row["item"])] = row["item"]

    # Each accepted root is checked separately below. A face commits to the
    # same support in every snapshot, even when alternate roots cannot coexist.
    def support(face):
        item = data[accepted[face]]["description"]
        faces = set(map(enc.face, item["posits_declared"]))
        if item["kind"] == "posit":
            faces.add(face)
        return faces

    for name, v in data.items():
        try:
            for key, actual in enc.derived(name).items():
                same(actual, v[key], key)
            for pair in v.get("compare", []):
                for relation in ("equal", "different"):
                    for field in pair[relation]:
                        left, right = v, data[pair["with_id"]]
                        for key in field.split("."):
                            left, right = left[key], right[key]
                        same(left == right, relation == "equal", f"{pair['with_id']} {field}")
            if v["kind"] == "run":
                for j, frame in enumerate(v["store"]):
                    if (tuple(v["store"][:j]), frame) not in commits:
                        raise ValueError(f"no committed setup run for {frame} at position {j}")
            if v["kind"] != "item":
                continue
            _, _, f, _, refs = enc.record(name)
            if "edges" in v:
                same(sorted(map(enc.face, v["edges"])), sorted(refs), "direct edges")
            if "computed_posits" in v:
                computed = set().union(*(support(dep) for dep in refs))
                same(sorted(map(enc.face, v["computed_posits"])), sorted(computed), "computed_posits")
            if name in admitted:
                stored = set().union(*(support(dep) for dep in refs))
                same(sorted(map(enc.face, v["posit_set"])), sorted(stored), "posit_set")
                same(sorted(map(enc.face, v["description"]["posits_declared"])), sorted(stored), "posits_declared")
                if v["description"]["kind"] == "posit":
                    stored.add(f)
                same(sorted(map(enc.face, v["support"])), sorted(stored), "support")
        except (KeyError, ValueError, TypeError, IndexError) as exc:
            raise ValueError(f"{name}: {exc}") from exc


def main():
    cases = set(re.findall(r"^\| ([CRPD]\d+[a-z]?) \|", (HERE / "README.md").read_text(), re.M))
    for revision, pin in PINS.items():
        directory = HERE / f"law-1r{revision}"
        meta = json.loads((directory / "LAW.json").read_text())
        same(meta, {"number": 1, "revision": revision, "frozen": False,
                    "spec_path": "docs/design/wen-unification/SPEC-0.zh.md", "spec_git_blob": pin}, "LAW.json")
        spec = (REPO / meta["spec_path"]).read_bytes()
        def blob_id(content):
            return hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        if blob_id(spec) != pin:
            spec = subprocess.check_output(["git", "-c", "core.fsmonitor=false", "cat-file", "blob", pin], cwd=REPO)
        same(blob_id(spec), pin, "pinned specification")
        vectors = []
        for path in sorted(directory.glob("*.json")):
            if path.name != "LAW.json":
                v = json.loads(path.read_text())
                same(v["id"], path.stem, str(path))
                vectors.append(v)
        if revision == 2:
            archive = CERT / "law-1r2-history.jsonl"
            vectors.extend(json.loads(line) for line in archive.read_text().splitlines())
        else:
            for path in sorted(CERT.glob("*.json")):
                v = json.loads(path.read_text())
                same(v["id"], path.stem, str(path))
                vectors.append(v)
        data = {v["id"]: v for v in vectors}
        same(len(data), len(vectors), "unique vector IDs")
        required = {c for c in cases if revision == 3 or not c.startswith("D")} - {"C22"}
        same({v["case"] for v in vectors}, required, "README case coverage")
        verify(data, meta)
        print(f"{len(data)} vectors verified against {pin} (law 1r{revision})")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError, struct.error) as error:
        sys.exit(str(error))
