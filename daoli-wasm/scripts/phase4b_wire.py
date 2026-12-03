"""Encode closed, total, clean-S1 judgments using DCERT v1 (dcert.rs).

Constants are resolved in declaration order. Constructor names can be qualified
in the builder; the wire carries the local name used by the kernel exporter.
The second ABI frame describes the verifier's independently supplied type.
"""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

SCRIPTS = Path(__file__).resolve().parent
SYSROOT = Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2"
LEAN = SYSROOT / "bin/lean"


def elaborate(source_path, roots, extra_source=""):
    """Extract proof terms from a fresh pinned environment; no cached object inputs."""
    source_path = Path(source_path)
    with tempfile.TemporaryDirectory(prefix="phase4b-elab-") as tmp:
        work = Path(tmp)
        source = work / source_path.name
        source.write_text(source_path.read_text(encoding="utf-8") + "\n" + extra_source, encoding="utf-8")
        env = dict(os.environ, LEAN_SYSROOT=str(SYSROOT), LEAN_PATH=tmp,
                   PATH=str(SYSROOT / "bin") + os.pathsep + os.environ.get("PATH", ""))
        subprocess.run([LEAN, "-DwarningAsError=true", "-o", source.with_suffix(".olean"), source],
                       cwd=work, env=env, check=True)
        target = work / "terms.json"
        subprocess.run([LEAN, "-DwarningAsError=true", "--run", SCRIPTS / "phase4b_translate.lean",
                        source.stem, target, *roots], cwd=work, env=env, check=True)
        return json.loads(target.read_text(encoding="utf-8"))



def u32(value):
    return struct.pack("<I", value)


def string(value):
    data = value.encode("utf-8")
    return u32(len(data)) + data


CLEAN = b"\x01" + u32(0) * 2


def universe(value):
    if isinstance(value, int):
        return ["succ", universe(value - 1)] if value else ["zero"]
    return value


def sort(level):
    return ["sort", universe(level)]


prop = sort(0)
type0 = sort(1)


def C(name, *levels):
    return ["const", name, [universe(i) for i in levels]]


def V(index):
    return ["var", index]


def app(function, *args):
    for arg in args:
        function = ["app", function, arg]
    return function


def pi(domain, codomain, role=7):
    return ["pi", domain, codomain, role]


def lam(domain, body, role=7):
    return ["lam", domain, body, role]


def encode_level(level):
    tag, *args = level
    if tag == "zero":
        return b"\x00"
    if tag == "param":
        return b"\x04" + u32(args[0])
    return bytes([{"succ": 1, "max": 2, "imax": 3}[tag]]) + b"".join(map(encode_level, args))


def frame(root, declarations):
    data = b"DCERT\x01" + u32(1) + u32(root) + u32(len(declarations)) + b"".join(declarations)
    return data + hashlib.sha256(data).digest()


class Wire:
    def __init__(self):
        self.ids = {}
        self.declarations = []
        self.owners = {}
        self.dependencies = []

    def reserve(self, name):
        if name in self.ids:
            raise ValueError(f"duplicate constant {name}")
        ident = len(self.ids) + 1
        self.ids[name] = ident
        return ident

    def term(self, expr):
        tag, *args = expr
        if tag == "var":
            return b"\x01" + u32(args[0])
        if tag == "sort":
            return b"\x00" + encode_level(args[0])
        if tag == "const":
            name, levels = args
            return (b"\x02" + u32(self.ids[name]) + u32(len(levels))
                    + b"".join(map(encode_level, levels)) + u32(0))
        if tag in ("pi", "lam"):
            domain, body, *roles = args
            return (bytes([3 if tag == "pi" else 4, roles[0] if roles else 7])
                    + CLEAN * 2 + self.term(domain) + self.term(body))
        return bytes([{"app": 5, "let": 6}[tag]]) + b"".join(map(self.term, args))

    def header(self, tag, name, levels):
        return (bytes([tag]) + u32(self.reserve(name)) + string(name)
                + u32(len(levels)) + u32(0) + CLEAN)

    def define(self, name, ty, body, levels=()):
        header = self.header(1, name, levels)
        self.declarations.append(header + b"\x00\x01" + u32(0) + self.term(ty) + self.term(body))

    def theorem(self, name, ty, body, levels=()):
        header = self.header(2, name, levels)
        self.declarations.append(header + b"\x00" + u32(0) + self.term(ty) + self.term(body))

    def ind(self, name, ty, constructors, params=0, levels=()):
        header = self.header(3, name, levels) + u32(params) + u32(1)
        rec = name + ".rec"
        header += u32(self.reserve(rec)) + string(rec) + u32(0) + self.term(ty)
        fields = []
        for cname, ctype in constructors:
            fields.append(u32(self.reserve(cname)) + string(cname.rsplit(".", 1)[-1]) + self.term(ctype))
        self.declarations.append(header + u32(len(fields)) + b"".join(fields))

    def bundle(self, root):
        return frame(self.ids[root], self.declarations)

    def references(self, node):
        if isinstance(node, dict):
            for item in node.values():
                yield from self.references(item)
        elif isinstance(node, list):
            if node and node[0] == "const":
                yield node[1]
            else:
                for item in node:
                    yield from self.references(item)

    def goal(self, ty):
        needed = set()
        pending = list(self.references(ty))
        while pending:
            owner = self.owners[pending.pop()]
            if owner not in needed:
                needed.add(owner)
                pending.extend(self.dependencies[owner])
        root = len(self.ids) + 1
        header = b"\x02" + u32(root) + string("expected") + u32(0) * 2 + CLEAN
        signature = header + b"\x00" + u32(0) + self.term(ty) + self.term(prop)
        return frame(root, [signature, *(self.declarations[i] for i in sorted(needed))])

    def add_elaborated(self, decl):
        kind = decl["kind"]
        index = len(self.declarations)
        self.owners[decl["name"]] = index
        if kind == "ind":
            for child in [decl["rec"], *(c["name"] for c in decl["ctors"])]:
                self.owners[child] = index
        self.dependencies.append(set(self.references(decl)))
        if kind == "ind":
            if decl["rec"] != decl["name"] + ".rec":
                raise ValueError(f"unsupported recursor: {decl['rec']}")
            self.ind(decl["name"], decl["type"],
                     [(c["name"], c["type"]) for c in decl["ctors"]],
                     decl["numParams"], decl["levels"])
        else:
            insert = {"def": self.define, "thm": self.theorem}[kind]
            insert(decl["name"], decl["type"], decl["body"], decl["levels"])
