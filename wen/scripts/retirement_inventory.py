#!/usr/bin/env python3
"""Retirement inventory for Wen: who consumes each artefact, and the counts of KERNEL-0-PLAN section 9.

Python 3.11+ standard library only; safe under ``python3 -B -O`` (no bare ``assert``).

A retirement order needs to know, for every Rust package and every other family of artefacts
(the ``.wen4`` corpora and their verifiers, ``wen4-li`` / ``wen4-meta`` / ``wen4-kernel`` /
``wen4-compiler``, the wasm bundles and ``wen/web``, the seed engine, the specs under
``wen/spec``, ``wen/bridges``, ``wen/proofs`` ...), which files use it.  This script reads the
repository itself and answers that.

How a file is read as a consumer depends on what it is:

* ``Cargo.toml``: parsed; ``[dependencies]``, ``[dev-dependencies]``, ``[build-dependencies]``
  (also under ``[target.*]`` and ``[workspace.dependencies]``) are edges.  Workspace membership
  is recorded, but it is not a use.  ``Cargo.lock`` is not read (it lists everything).
* every other text file: path-like tokens are resolved against the file's own directory, the
  repository root and ``wen/`` (so ``new URL('../spec/x.json', import.meta.url)`` and
  ``wenRel("scripts/v.py")`` resolve); names are matched with word boundaries (package names,
  their ``snake_case`` lib names, which are also the stems of the wasm bundles they build, so a
  name assembled at run time such as ``./dist/${name}.wasm`` with ``name = 'daoli_seed_wasm'``
  is found); Python ``import`` lines are matched to ``.py`` artefacts by module name.
* Markdown: the same, with each hit labelled link, code span or prose.
* in code, literals the code joins are joined first (``'glyph' + '_wasm'``, Python
  ``"wen" / "Cargo.toml"`` and implicit concatenation, JS ``path.join("wen", "Cargo.toml")``).
* ``cargo ... --manifest-path <workspace>`` in code, shell or CI with no literal ``-p`` (a
  ``...pkgFlags`` spread may be empty) uses every effective member of that workspace.
* the oracle registry uses every file an oracle lists, ``files_by_stem`` included.

Generated files: the packager ``wen/web/copy_wasm.mjs`` names what it writes into
``wen/web/dist``; each is an artefact even when absent (``wen/.gitignore`` keeps all but the frozen
kernel out of git), with the packager (and the Rust package whose lib name is the stem) as its
producer.  A producer is not a consumer.

A file inside an artefact's own tree is not its consumer.  The archive ``wen/history/**`` is not
read, except the executables an active file (or such an executable) runs: those are consumers of
kind ``archived-executable``.  Build output and this script with its own test are not read.

A file that lists the tracked files and reads each (the secrets scan of ``cutover_verify.py``) is
an audit reader: its edges are of kind ``audit-read`` and kept apart.  Without a real (non-audit)
consumer an artefact is in one of three buckets, candidates and not verdicts: ``audit_only``,
``review`` (an unresolved dynamic load such as ``./dist/${name}.wasm`` or ``f"{stem}.lean"``
could reach it: same directory, same extension) or ``unused``.

Modes:

* default: a readable table; ``--json``: the whole inventory as JSON.
* ``--counts [--base REF]``: the section-9 counts, each with its members and the change since
  REF (default: the merge base of HEAD with ``main``).
* ``--check [--with-tests]``: the gate (with the script's own unit tests).  It fails if (1) the
  scanner, on a synthetic tree, misses an artefact used only by a dev-dependency, only through a
  wasm file name built at run time from split literals, or only by a Markdown file; (2) on the
  repository, an artefact without a real consumer (any bucket) is named by any file an
  independent plain-substring search reads (a scanner miss); (3) the hand-written registry
  ``wen/spec/gate_oracles.json`` is malformed, names one of the named gates of
  ``run_wen4_all.mjs``, or lists a file that no longer exists.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import tomllib
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]

SELF_FILES: frozenset[str] = frozenset(
    {
        "wen/scripts/retirement_inventory.py",
        "wen/tests/test_retirement_inventory.py",
    }
)
# Not read as consumers: the archive, build output, lock files.
EXCLUDED_PREFIXES: tuple[str, ...] = ("wen/history/", "wen/target/", ".claude/")
EXCLUDED_BASENAMES: frozenset[str] = frozenset({"Cargo.lock", "package-lock.json"})
WALK_SKIP_DIRS: frozenset[str] = frozenset({".git", "target", "node_modules", ".lake", "__pycache__"})
MAX_TEXT_BYTES = 8 * 1024 * 1024

# Families of artefacts that are directories.
FAMILY_DIRS: tuple[tuple[str, str], ...] = (
    ("corpus", "wen/tests/wen4_corpus"),
    ("corpus", "wen/tests/wen4_algebra_yu_corpus"),
    ("wen4-tree", "wen/wen4-li"),
    ("wen4-tree", "wen/wen4-meta"),
    ("wen4-tree", "wen/wen4-kernel"),
    ("wen4-tree", "wen/wen4-compiler"),
    ("seed-engine", "wen/wen4-seed-spec"),
    ("library", "wen/lib"),
    ("library", "wen/wen-core"),
    ("library", "wen/wen-native"),
    ("bridges", "wen/bridges"),
    ("python-bridge", "wen/bridge"),
    ("replayer", "wen/referee-py"),
    ("runtime", "wen/runtime"),
    ("examples", "wen/examples"),
    ("web", "wen/web"),
    ("cgg-tests", "wen/cgg/tests"),
)
# Directories whose top-level files are each an artefact.
FILE_DIRS: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    ("spec", "wen/spec", (".json", ".py")),
    ("spec", "wen/spec/dist", (".json",)),
    ("proof", "wen/proofs", (".lean",)),
    ("script", "wen/scripts", (".py", ".mjs", ".lean")),
    ("proof-oracle", "wen/scripts/oracles", (".lean",)),
    ("proof-source", "wen/scripts/cert_sources", (".lean",)),
    ("test", "wen/tests", (".py", ".mjs", ".lean", ".json")),
    ("web-file", "wen/web", (".mjs", ".html", ".css", ".json")),
    ("wasm-bundle", "wen/web/dist", (".wasm",)),
    ("runtime-file", "wen/runtime", (".mjs", ".py")),
    ("bridge-file", "wen/bridge", (".py", ".mjs")),
)
# Verifiers inside the families (the Python checks of the .wen4 corpora and trees).
VERIFIER_GLOB_DIRS: tuple[str, ...] = (
    "wen/tests/wen4_corpus",
    "wen/tests/wen4_algebra_yu_corpus",
    "wen/wen4-li",
    "wen/wen4-meta",
    "wen/wen4-kernel",
    "wen/wen4-compiler",
    "wen/bridges",
)
NON_DISTINCTIVE_BASENAMES: frozenset[str] = frozenset(
    {
        "README.md",
        "Cargo.toml",
        "__init__.py",
        "index.html",
        "lib.rs",
        "main.rs",
        "mod.rs",
        "styles.css",
        "app.mjs",
        "worker.mjs",
        "viz.mjs",
        "manifest.json",
    }
)
# Packagers and the directory they write: the files they name there are artefacts even when the
# tree does not hold them (wen/.gitignore keeps web/dist out of git but for the frozen kernel).
PACKAGERS: dict[str, str] = {"wen/web/copy_wasm.mjs": "wen/web/dist"}
PACKAGED_NAME_RES: tuple[re.Pattern[str], ...] = (
    re.compile(r"\bcopy\(\s*'([\w.\-]+)'"),  # copy('wen-stage2', ...) -> wen-stage2.wasm
    re.compile(r"new URL\(\s*'([\w\-]+\.\w+)'\s*,\s*dist\s*\)"),  # new URL('x.json', dist)
    re.compile(r"\bconst\s+filename\s*=\s*'([\w\-]+\.\w+)'"),  # const filename='wen-kernel.wasm'
    re.compile(r"\]\s*,\s*'([\w\-]+\.\w+)'\s*,\s*(?:true|false)\s*\)"),  # copyJsonFirst([...],'x.json',false)
)
PACKAGED_LOOP_RE = re.compile(r"for\s*\(\s*const\s+\w+\s+of\s+\[([^\]]*)\]\s*\)\s*\{?\s*await\s+copy\w*\(")
EXECUTABLE_SUFFIXES: tuple[str, ...] = (".py", ".mjs", ".js", ".cjs", ".sh")
AUDIT_KIND = "audit-read"
AUDIT_LIST_RE = re.compile(r"""['"]ls-files['"]""")
AUDIT_READ_RE = re.compile(r"\.read_bytes\(|\.read_text\(|readFileSync\(|readFile\(")

GATE_RUNNERS = {"wen/tests/run_wen4_all.mjs": "gate-runner:wen4", "wen/tests/run_all.mjs": "gate-runner:all"}
ORACLE_REGISTRY = "wen/spec/gate_oracles.json"
RUN_WEN4_ALL = "wen/tests/run_wen4_all.mjs"

_PATH_CHARS = r"[^\s'\"`()<>\[\]{},;|*?=!&^%$#@~+\\]"
PATH_TOKEN_RE = re.compile(_PATH_CHARS + "+")
NAME_TOKEN_RE = re.compile(r"[A-Za-z0-9_\-]+(?:\.[A-Za-z0-9_\-]+)*")


def _name_char(c: str) -> bool:
    return c.isascii() and (c.isalnum() or c in "_-")
PY_IMPORT_RE = re.compile(r"^\s*(?:from\s+([\w.]+)\s+import|import\s+([\w., ]+))", re.M)
MD_LINK_RE = re.compile(r"\]\(([^)\s]+)(?:\s[^)]*)?\)")
GLOB_RUN_RE = re.compile(r"[\w.*\-/]+")
GLOB_WINDOW = 300
FILE_PATTERN_RE = re.compile(r"^[\w.\-]*\*[\w\-]*\.[A-Za-z0-9]+$")  # test_*.py, *.mjs
MD_CODE_RE = re.compile(r"`+[^`\n]+`+")
WORKSPACE_MEMBERS_RE = re.compile(r"^\s*(?:members|exclude)\s*=\s*\[[^\]]*\]", re.M)
_CONCAT_RE = re.compile(r"""(['"])[ \t]*\+[ \t]*(['"])""")  # 'glyph' + '_wasm'
_PYJOIN_RE = re.compile(r"""(['"])[ \t]*/[ \t]*(['"])""")  # "wen" / "Cargo.toml"
_PYADJ_RE = re.compile(r"""(?<!['"])(['"])[ \t]*\n[ \t]*(['"])(?!['"])""")  # implicit "a "\n"b"
_JSJOIN_CALL_RE = re.compile(r"path\.(?:join|resolve)\(([^()\n]*)\)")  # path.join("wen", "Cargo.toml")
_JSJOIN_ARG_RE = re.compile(r"""(['"])[ \t]*,[ \t]*(['"])""")
CODE_SUFFIXES: tuple[str, ...] = (".py", ".mjs", ".js", ".cjs", ".ts")
# Unresolved dynamic loads: a template or f-string with an interpolation, or a literal joined to a
# variable with '+'.
TEMPLATE_RE = re.compile(r"`([^`\n]*\$\{[^`\n]*)`")
FSTRING_RE = re.compile(r"""\b[fF][rR]?(['"])([^'"\n]*\{[^'"\n]*)\1""")
DYN_CONCAT_LINE_RE = re.compile(r"""['"][ \t]*\+[ \t]*[A-Za-z_$(]|[A-Za-z0-9_$)\]][ \t]*\+[ \t]*['"]""")
QUOTED_RE = re.compile(r"""(['"])([^'"\n]*)\1""")
EXT_RE = re.compile(r"\.([A-Za-z][A-Za-z0-9]{0,6})$")
PKG_FLAG_RE = re.compile(r"""(?:^|[\s"'\[,(])(?:-p|--package)(?=[\s"',=)]|$)""")


def join_literals(text: str, suffix: str) -> str:
    """Join string literals the code joins: ``'glyph' + '_wasm'`` (JS, Python), the Python path
    join ``"wen" / "Cargo.toml"`` and implicit concatenation across a line break, and the literal
    arguments of ``path.join`` / ``path.resolve`` (JS), so a name split across literals is still
    one name."""
    if suffix not in CODE_SUFFIXES:
        return text
    text = _CONCAT_RE.sub("", text)
    if suffix == ".py":
        text = _PYJOIN_RE.sub("/", text)
        text = _PYADJ_RE.sub("", text)
    else:
        text = _JSJOIN_CALL_RE.sub(lambda m: m.group(0).replace(m.group(1), _JSJOIN_ARG_RE.sub("/", m.group(1))), text)
    return text


def packaged_names(text: str) -> set[str]:
    """The file names a packager writes into its directory (``.wasm`` added to a bare stem)."""
    found: set[str] = set()
    for rx in PACKAGED_NAME_RES:
        found.update(m.group(1) for m in rx.finditer(text))
    for m in PACKAGED_LOOP_RE.finditer(text):
        found.update(q.group(2) for q in QUOTED_RE.finditer(m.group(1)))
    return {n if EXT_RE.search(n) else f"{n}.wasm" for n in found if n}


# --------------------------------------------------------------------------------------------
# Trees: the working tree, or a git revision (for --base).


class Tree:
    def files(self) -> list[str]:
        raise NotImplementedError

    def read_bytes(self, rel: str) -> bytes | None:
        raise NotImplementedError

    def read(self, rel: str) -> str | None:
        raw = self.read_bytes(rel)
        if raw is None or len(raw) > MAX_TEXT_BYTES or b"\x00" in raw[:8192]:
            return None
        try:
            return raw.decode("utf-8")
        except UnicodeDecodeError:
            return None

    def tracked(self) -> frozenset[str]:
        """The files a ``git ls-files`` reader sees (all files outside a git checkout)."""
        return self._file_set()

    def exists(self, rel: str) -> bool:
        rel = rel.rstrip("/")
        return rel in self._file_set() or any(f.startswith(rel + "/") for f in self.files())

    def _file_set(self) -> frozenset[str]:
        cached = getattr(self, "_fs", None)
        if cached is None:
            cached = frozenset(self.files())
            self._fs = cached
        return cached


def _git(root: Path, *args: str, binary: bool = False, inp: bytes | None = None) -> Any:
    res = subprocess.run(
        ["git", "-c", "core.fsmonitor=false", *args],
        cwd=root,
        input=inp,
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {res.stderr.decode('utf-8', 'replace').strip()}")
    return res.stdout if binary else res.stdout.decode("utf-8")


class WorkTree(Tree):
    def __init__(self, root: Path) -> None:
        self.root = root
        self._files: list[str] | None = None

    def files(self) -> list[str]:
        if self._files is None:
            if (self.root / ".git").exists():
                out = _git(self.root, "ls-files", "-z", "-c", "-o", "--exclude-standard")
                names = sorted({p for p in out.split("\0") if p})
                self._files = [p for p in names if (self.root / p).is_file()]
            else:
                found: list[str] = []
                for dirpath, dirnames, filenames in os.walk(self.root):
                    dirnames[:] = sorted(d for d in dirnames if d not in WALK_SKIP_DIRS)
                    for name in filenames:
                        found.append(Path(dirpath, name).relative_to(self.root).as_posix())
                self._files = sorted(found)
        return self._files

    def tracked(self) -> frozenset[str]:
        if (self.root / ".git").exists():
            cached = getattr(self, "_tracked", None)
            if cached is None:
                out = _git(self.root, "ls-files", "-z", "-c")
                cached = frozenset(p for p in out.split("\0") if p)
                self._tracked = cached
            return cached
        return self._file_set()

    def read_bytes(self, rel: str) -> bytes | None:
        try:
            return (self.root / rel).read_bytes()
        except OSError:
            return None


class GitTree(Tree):
    def __init__(self, root: Path, ref: str) -> None:
        self.root = root
        self.ref = ref
        self._files = [p for p in _git(root, "ls-tree", "-r", "-z", "--name-only", ref).split("\0") if p]
        self._cache: dict[str, bytes | None] = {}

    def files(self) -> list[str]:
        return self._files

    def read_bytes(self, rel: str) -> bytes | None:
        if rel not in self._cache:
            if rel not in self._file_set():
                self._cache[rel] = None
            else:
                self._cache[rel] = _git(self.root, "show", f"{self.ref}:{rel}", binary=True)
        return self._cache[rel]


# --------------------------------------------------------------------------------------------
# Artefacts.


class Artefact:
    def __init__(self, aid: str, kind: str, path: str, *, is_dir: bool) -> None:
        self.id = aid
        self.kind = kind
        self.path = path
        self.is_dir = is_dir
        self.names: set[str] = set()
        self.py_module: str | None = None
        self.workspace: str | None = None
        self.consumers: dict[tuple[str, str], set[str]] = {}
        self.producers: set[str] = set()  # writes it; not a use
        self.present = True  # False: a generated file named by its packager, absent from this tree
        self.review: list[str] = []  # unresolved dynamic loads that could reach it

    def real_consumers(self) -> dict[tuple[str, str], set[str]]:
        return {k: v for k, v in self.consumers.items() if k[1] != AUDIT_KIND}

    def owns(self, rel: str) -> bool:
        return rel == self.path or (self.is_dir and rel.startswith(self.path + "/"))

    def add(self, consumer: str, kind: str, how: str) -> None:
        if self.owns(consumer):
            return
        self.consumers.setdefault((consumer, kind), set()).add(how)

    def to_json(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "kind": self.kind,
            "path": self.path,
            "workspace": self.workspace,
            "names": sorted(self.names),
            "present": self.present,
            "producers": sorted(self.producers),
            "review": self.review,
            "consumers": [
                {"path": c, "kind": k, "how": sorted(h)} for (c, k), h in sorted(self.consumers.items())
            ],
        }


def _manifest(tree: Tree, rel: str) -> dict[str, Any] | None:
    text = tree.read(rel)
    if text is None:
        return None
    try:
        return tomllib.loads(text)
    except tomllib.TOMLDecodeError:
        return None


def is_excluded(rel: str) -> bool:
    return rel in SELF_FILES or rel.startswith(EXCLUDED_PREFIXES) or PurePosixPath(rel).name in EXCLUDED_BASENAMES


def cargo_manifests(tree: Tree) -> list[str]:
    return [f for f in tree.files() if f.endswith("Cargo.toml") and f.startswith("wen/") and not is_excluded(f)]


def package_artefacts(tree: Tree) -> list[Artefact]:
    workspaces: dict[str, str] = {}
    for rel in cargo_manifests(tree):
        data = _manifest(tree, rel) or {}
        ws = data.get("workspace")
        if isinstance(ws, dict):
            base = str(PurePosixPath(rel).parent)
            for member in ws.get("members", []) or []:
                workspaces[os.path.normpath(f"{base}/{member}")] = rel
            if "package" in data:
                workspaces[base] = rel
    out: list[Artefact] = []
    for rel in cargo_manifests(tree):
        data = _manifest(tree, rel) or {}
        pkg = data.get("package")
        if not isinstance(pkg, dict) or "name" not in pkg:
            continue
        name = str(pkg["name"])
        pdir = str(PurePosixPath(rel).parent)
        art = Artefact(f"pkg:{name}", "rust-package", pdir, is_dir=True)
        lib = data.get("lib") if isinstance(data.get("lib"), dict) else {}
        lib_name = str(lib.get("name", name.replace("-", "_")))
        art.names |= {name, name.replace("-", "_"), lib_name}
        crate_types = lib.get("crate-type", []) or []
        if "cdylib" in crate_types:
            art.names.add(f"{lib_name}.wasm")
            art.kind = "rust-package:wasm"
        art.workspace = workspaces.get(pdir, "(none)")
        out.append(art)
    return out


def _distinctive(name: str) -> bool:
    if name in NON_DISTINCTIVE_BASENAMES:
        return False
    return len(name) >= 6 or any(ord(c) > 127 for c in name)


def bundle_artefacts(tree: Tree, packages: list[Artefact]) -> list[Artefact]:
    """Files a packager writes (``wen/web/copy_wasm.mjs`` into ``wen/web/dist``), present or not."""
    by_lib = {n: a for a in packages if a.kind == "rust-package:wasm" for n in a.names}
    present = tree._file_set()
    out: list[Artefact] = []
    for packager, directory in PACKAGERS.items():
        text = tree.read(packager)
        if text is None:
            continue
        for name in sorted(packaged_names(text)):
            p = PurePosixPath(directory, name)
            kind = "wasm-bundle" if p.suffix == ".wasm" else "dist-file"
            art = Artefact(f"file:{p}", kind, str(p), is_dir=False)
            art.present = str(p) in present
            art.producers.add(packager)
            if _distinctive(name):
                art.names.add(name)
            if p.suffix == ".wasm":
                art.names.add(p.stem)
                if p.stem in by_lib:
                    art.producers.add(by_lib[p.stem].id)
            out.append(art)
    return out


def build_artefacts(tree: Tree) -> list[Artefact]:
    arts = package_artefacts(tree)
    arts += bundle_artefacts(tree, arts)
    files = [f for f in tree.files() if not f.startswith(("wen/history/", "wen/target/"))]
    seen: set[str] = {a.path for a in arts}
    for kind, path in FAMILY_DIRS:
        if path in seen or not any(f.startswith(path + "/") for f in files):
            continue
        art = Artefact(f"dir:{path}", kind, path, is_dir=True)
        base = PurePosixPath(path).name
        if re.search(r"[-_0-9]", base) and _distinctive(base):
            art.names.add(base)
        arts.append(art)
        seen.add(path)
    for kind, directory, exts in FILE_DIRS:
        for f in files:
            p = PurePosixPath(f)
            if str(p.parent) != directory or p.suffix not in exts or f in seen or f in SELF_FILES:
                continue
            art = Artefact(f"file:{f}", kind, f, is_dir=False)
            if _distinctive(p.name):
                art.names.add(p.name)
            if p.suffix == ".wasm":
                art.names.add(p.stem)
            if p.suffix == ".py":
                art.py_module = p.stem
            arts.append(art)
            seen.add(f)
    for directory in VERIFIER_GLOB_DIRS:
        for f in files:
            p = PurePosixPath(f)
            if str(p.parent) == directory and p.name.startswith("verify_") and p.suffix == ".py" and f not in seen:
                art = Artefact(f"file:{f}", "verifier", f, is_dir=False)
                art.names.add(p.name)
                art.py_module = p.stem
                arts.append(art)
                seen.add(f)
    return arts


# --------------------------------------------------------------------------------------------
# Consumers.


def consumer_kind(rel: str) -> str:
    p = PurePosixPath(rel)
    if rel in GATE_RUNNERS:
        return GATE_RUNNERS[rel]
    if rel == ORACLE_REGISTRY:
        return "oracle-registry"
    if rel == "wen/scripts/cutover_verify.py":
        return "cutover-gate"
    if rel.startswith(".github/workflows/"):
        return "ci-workflow"
    if p.name == "Cargo.toml":
        return "cargo-manifest"
    if p.name == "build.rs":
        return "build-script"
    if rel.startswith("wen/web/") and not rel.startswith("wen/web/dist/"):
        return "web"
    suffix = p.suffix
    return {
        ".md": "markdown",
        ".py": "python",
        ".rs": "rust-source",
        ".mjs": "js",
        ".js": "js",
        ".lean": "lean",
        ".json": "data",
        ".yml": "ci-workflow",
        ".yaml": "ci-workflow",
    }.get(suffix, "other")


class Index:
    def __init__(self, arts: list[Artefact]) -> None:
        self.arts = arts
        self.by_path: dict[str, list[Artefact]] = {}
        for a in arts:
            self.by_path.setdefault(a.path, []).append(a)
        self.by_name: dict[str, list[Artefact]] = {}
        for a in arts:
            for n in a.names:
                self.by_name.setdefault(n, []).append(a)
        self.by_module: dict[str, list[Artefact]] = {}
        for a in arts:
            if a.py_module:
                self.by_module.setdefault(a.py_module, []).append(a)
        # ASCII names are found by splitting name-like tokens at dots (same boundaries as the
        # regex (?<![A-Za-z0-9_-])name(?![A-Za-z0-9_-]), much faster); the few non-ASCII names
        # are found by substring search with the same boundary test.
        self.wide_names = sorted(n for n in self.by_name if not n.isascii())
        self.max_name_segs = max((n.count(".") + 1 for n in self.by_name), default=1)

    def names_in(self, text: str) -> Iterable[tuple[int, str]]:
        by_name = self.by_name
        max_segs = self.max_name_segs
        for m in NAME_TOKEN_RE.finditer(text):
            tok = m.group(0)
            if "." not in tok:
                if tok in by_name:
                    yield m.start(), tok
                continue
            segs = tok.split(".")
            offs = [0]
            for seg in segs[:-1]:
                offs.append(offs[-1] + len(seg) + 1)
            for i in range(len(segs)):
                for j in range(i + 1, min(len(segs), i + max_segs) + 1):
                    cand = ".".join(segs[i:j])
                    if cand in by_name:
                        yield m.start() + offs[i], cand
        for n in self.wide_names:
            pos = text.find(n)
            while pos != -1:
                before = text[pos - 1] if pos else " "
                end = pos + len(n)
                after = text[end] if end < len(text) else " "
                if not _name_char(before) and not _name_char(after):
                    yield pos, n
                pos = text.find(n, pos + 1)

    def at_path(self, rel: str) -> list[Artefact]:
        """Artefacts at rel or containing it."""
        out: list[Artefact] = []
        parts = rel.split("/")
        for i in range(len(parts), 0, -1):
            out.extend(self.by_path.get("/".join(parts[:i]), []))
        return out


def _resolve(
    token: str, consumer: str, tree_files: frozenset[str], dirs: frozenset[str], *, bare: bool = False
) -> list[str]:
    tok = token.rstrip(".:,;")  # trailing punctuation
    if ("/" not in tok and not bare) or tok.startswith(("http:", "https:", "//")):
        return []
    tok = tok.split("#", 1)[0].split("?", 1)[0]
    if not tok:
        return []
    base = consumer.rpartition("/")[0]
    cands = []
    for prefix in (base, "", "wen"):
        joined = os.path.normpath(f"{prefix}/{tok}" if prefix else tok.lstrip("/"))
        if joined.startswith(".."):
            continue
        if joined in tree_files or joined in dirs:
            cands.append(joined)
    return cands


def _md_spans(text: str) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    links = [m.span(1) for m in MD_LINK_RE.finditer(text)]
    codes = [m.span() for m in MD_CODE_RE.finditer(text)]
    return links, codes


def _label(pos: int, links: list[tuple[int, int]], codes: list[tuple[int, int]]) -> str:
    for s, e in links:
        if s <= pos < e:
            return "link"
    for s, e in codes:
        if s <= pos < e:
            return "code"
    return "prose"


def scan(tree: Tree) -> tuple[list[Artefact], dict[str, Any]]:
    arts = build_artefacts(tree)
    index = Index(arts)
    files = tree.files()
    # Generated files a packager names resolve as paths even when absent.
    virtual = [a.path for a in arts if not a.present]
    file_set = frozenset(files) | frozenset(virtual)
    dirs = frozenset(str(p) for f in file_set for p in PurePosixPath(f).parents if str(p) != ".")
    pkg_by_dir = {a.path: a for a in arts if a.kind.startswith("rust-package")}
    pkg_by_name = {n: a for a in arts if a.kind.startswith("rust-package") for n in a.names}
    children: dict[str, list[str]] = {}
    for f in files:
        children.setdefault(str(PurePosixPath(f).parent), []).append(f)
    manifests: dict[str, dict[str, Any]] = {}
    for rel in cargo_manifests(tree):
        data = _manifest(tree, rel)
        if data is not None:
            manifests[rel] = data
    ctx = _ScanContext(index, file_set, dirs, children, pkg_by_dir, manifests)
    read_count = 0
    workspace_members: dict[str, list[str]] = {}
    archived: list[str] = []
    audit_readers: list[str] = []
    for rel in files:
        if is_excluded(rel):
            continue
        kind = consumer_kind(rel)
        if kind == "cargo-manifest":
            data = manifests.get(rel) or _manifest(tree, rel)
            if data is None:
                continue
            read_count += 1
            _scan_manifest(rel, data, pkg_by_dir, pkg_by_name, workspace_members)
            continue
        text = tree.read(rel)
        if text is None:
            continue
        read_count += 1
        archived += _scan_text(ctx, rel, kind, text)
        if PurePosixPath(rel).suffix in CODE_SUFFIXES and AUDIT_LIST_RE.search(text) and AUDIT_READ_RE.search(text):
            audit_readers.append(rel)
    # Executables in the archive that an active file runs are consumers too (prose there is not).
    reached: list[str] = []
    queue = list(dict.fromkeys(archived))
    while queue:
        rel = queue.pop(0)
        if rel in reached:
            continue
        reached.append(rel)
        text = tree.read(rel)
        if text is None:
            continue
        read_count += 1
        queue += [r for r in _scan_text(ctx, rel, "archived-executable", text) if r not in reached]
    # The oracle registry: every file an oracle lists (stems included) is used by that oracle.
    oracle_ids: list[str] = []
    if ORACLE_REGISTRY in file_set:
        oracles, _ = load_oracles(tree)
        for o in oracles:
            if not isinstance(o, dict):
                continue
            oracle_ids.append(str(o.get("id")))
            for f in oracle_files(o):
                for art in index.at_path(f):
                    art.add(ORACLE_REGISTRY, "oracle-registry", f"registry:{o.get('id')}")
    # A packager writing a file is its producer, not its consumer.
    for a in arts:
        for p in a.producers:
            for key in [k for k in a.consumers if k[0] == p]:
                del a.consumers[key]
    # Repository-wide readers (git ls-files, then read every file): an audit read of each
    # tracked text file. Recorded apart, so a file read only by an audit stays a candidate.
    tracked = tree.tracked()
    for reader in audit_readers:
        for a in arts:
            if a.owns(reader):
                continue
            if a.is_dir:
                if any(f.startswith(a.path + "/") for f in tracked):
                    a.add(reader, AUDIT_KIND, "repository-wide read")
            elif a.path in tracked and tree.read(a.path) is not None:
                a.add(reader, AUDIT_KIND, "repository-wide read")
    # Unresolved dynamic loads: an artefact without a real consumer that one could reach.
    for a in arts:
        if a.real_consumers():
            continue
        p = PurePosixPath(a.path)
        for site, site_dir, ext in ctx.dynamic:
            if ext is not None and p.suffix != ext:
                continue
            if a.is_dir or not (str(p.parent) == site_dir or a.path.startswith(site_dir + "/")):
                continue
            a.review.append(site)
    meta = {
        "files_listed": len(files),
        "files_read_as_consumers": read_count,
        "workspace_members": workspace_members,
        "archived_executables_reached": reached,
        "audit_readers": audit_readers,
        "dynamic_load_sites": len(ctx.dynamic),
        "oracles": oracle_ids,
    }
    return arts, meta


class _ScanContext:
    def __init__(
        self,
        index: Index,
        file_set: frozenset[str],
        dirs: frozenset[str],
        children: dict[str, list[str]],
        pkg_by_dir: dict[str, Artefact],
        manifests: dict[str, dict[str, Any]],
    ) -> None:
        self.index = index
        self.file_set = file_set
        self.dirs = dirs
        self.children = children
        self.pkg_by_dir = pkg_by_dir
        self.manifests = manifests
        self.dynamic: list[tuple[str, str, str | None]] = []  # (site, directory, extension)


def _scan_text(ctx: _ScanContext, rel: str, kind: str, text: str) -> list[str]:
    """Record the edges from one consumer; return the archived executables it names."""
    index = ctx.index
    suffix = PurePosixPath(rel).suffix
    text = join_literals(text, suffix)
    archived: list[str] = []
    links: list[tuple[int, int]] = []
    codes: list[tuple[int, int]] = []
    if kind == "markdown":
        links, codes = _md_spans(text)
    runs_code = suffix in CODE_SUFFIXES + (".sh", ".yml", ".yaml")
    if "/" in text:
        for m in PATH_TOKEN_RE.finditer(text):
            tok = m.group(0)
            if "/" not in tok:
                continue
            for cand in _resolve(tok, rel, ctx.file_set, ctx.dirs):
                how = "path" if kind != "markdown" else f"path:{_label(m.start(), links, codes)}"
                for art in index.at_path(cand):
                    art.add(rel, kind, how)
                if runs_code and cand.startswith("wen/history/") and cand.endswith(EXECUTABLE_SUFFIXES):
                    archived.append(cand)
    if "*" in text:
        for m in GLOB_RUN_RE.finditer(text):
            if "*" in m.group(0):
                _scan_glob(m, text, rel, kind, ctx.file_set, ctx.dirs, ctx.children, index)
    for pos, name in index.names_in(text):
        how = "name" if kind != "markdown" else f"name:{_label(pos, links, codes)}"
        for art in index.by_name.get(name, []):
            art.add(rel, kind, how)
    if suffix == ".py":
        for m in PY_IMPORT_RE.finditer(text):
            mods = [m.group(1)] if m.group(1) else [x.strip().split(" ")[0] for x in m.group(2).split(",")]
            for mod in mods:
                for part in {mod, mod.split(".")[-1], mod.split(".")[0]}:
                    for art in index.by_module.get(part, []):
                        art.add(rel, kind, "python-import")
    if runs_code:
        _scan_cargo_invocations(ctx, rel, kind, text)
    if suffix in CODE_SUFFIXES:
        _scan_dynamic_loads(ctx, rel, text)
    return archived


def _scan_cargo_invocations(ctx: _ScanContext, rel: str, kind: str, text: str) -> None:
    """``cargo <cmd> --manifest-path <workspace>`` with no literal ``-p``/``--package`` runs every
    effective member of that workspace (``default-members``, else ``members``); a dynamic
    ``...pkgFlags`` may be empty, so it counts as no selection."""
    pos = text.find("--manifest-path")
    while pos != -1:
        start = text.rfind("cargo", max(0, pos - 400), pos)
        if start != -1:
            segment = _invocation(text, start, pos)
            m = re.search(r"[\w./\-]*Cargo\.toml", text[pos : pos + 160])
            if m and not PKG_FLAG_RE.search(segment):
                for manifest in _resolve(m.group(0), rel, ctx.file_set, ctx.dirs, bare=True):
                    data = ctx.manifests.get(manifest)
                    if data is None:
                        continue
                    base = str(PurePosixPath(manifest).parent)
                    ws = data.get("workspace") if isinstance(data.get("workspace"), dict) else {}
                    members = ws.get("default-members") or ws.get("members") or []
                    for member in [os.path.normpath(f"{base}/{x}") for x in members] + [base]:
                        art = ctx.pkg_by_dir.get(member)
                        if art is not None:
                            art.add(rel, kind, "cargo-workspace")
        pos = text.find("--manifest-path", pos + 1)


def _invocation(text: str, start: int, pos: int) -> str:
    """The argument list holding ``--manifest-path`` at pos: the enclosing ``[...]`` when it opens
    near the word cargo, else the (backslash-continued) line from cargo on."""
    depth = 0
    i = pos
    lo = max(0, start - 300)
    opened = -1
    while i > lo:
        i -= 1
        c = text[i]
        if c == "]":
            depth += 1
        elif c == "[":
            if depth == 0:
                opened = i
                break
            depth -= 1
    if opened != -1 and abs(opened - start) <= 300:
        depth = 0
        for j in range(opened, min(len(text), opened + 4000)):
            if text[j] == "[":
                depth += 1
            elif text[j] == "]":
                depth -= 1
                if depth == 0:
                    return text[min(opened, start) : j + 1]
    end = start
    while True:
        nl = text.find("\n", end)
        if nl == -1:
            return text[start:]
        if text[:nl].rstrip().endswith("\\"):
            end = nl + 1
            continue
        return text[start:nl]


def _scan_dynamic_loads(ctx: _ScanContext, rel: str, text: str) -> None:
    """Record loads whose file name is computed (``./dist/${name}.wasm``, ``f"{stem}.lean"``,
    ``'./dist/' + name + '.wasm'``) with the directory and extension their literal parts fix.
    Without a literal directory the site counts for the consumer's own directory and below."""
    base = rel.rpartition("/")[0]
    found: list[tuple[int, str, str, str]] = []  # (offset, shown, prefix, tail)
    for m in TEMPLATE_RE.finditer(text):
        lit = m.group(1)
        found.append((m.start(), lit, lit.split("${", 1)[0], lit.rsplit("}", 1)[-1]))
    for m in FSTRING_RE.finditer(text):
        lit = m.group(2)
        found.append((m.start(), lit, lit.split("{", 1)[0], lit.rsplit("}", 1)[-1]))
    offset = 0
    for line in text.split("\n"):
        here = offset
        offset += len(line) + 1
        if not DYN_CONCAT_LINE_RE.search(line):
            continue
        quoted = [q.group(2) for q in QUOTED_RE.finditer(line)]
        prefix = next((q for q in quoted if q.endswith("/") and len(q) > 1), "")
        tail = next((q for q in quoted if q.startswith(".") and EXT_RE.search(q)), "")
        if prefix or tail:
            found.append((here, line.strip()[:120], prefix, tail))
    for off, shown, prefix, tail in found:
        ext_m = EXT_RE.search(tail.split("?", 1)[0])
        ext = "." + ext_m.group(1) if ext_m else None
        directory = None
        if "/" in prefix:
            dpart = prefix.rsplit("/", 1)[0]
            if dpart.startswith(("http:", "https:")):
                continue
            cands = _resolve(dpart + "/", rel, ctx.file_set, ctx.dirs, bare=True) or _resolve(
                dpart, rel, ctx.file_set, ctx.dirs, bare=True
            )
            if not cands:
                continue  # the literal directory does not exist here
            directory = cands[0].rstrip("/")
        elif ext is None:
            continue  # neither a directory nor an extension: nothing to narrow it to
        else:
            directory = base
        line_no = text.count("\n", 0, off) + 1
        ctx.dynamic.append((f"{rel}:{line_no} {shown}", directory, ext))


def _scan_glob(
    m: re.Match[str],
    text: str,
    rel: str,
    kind: str,
    file_set: frozenset[str],
    dirs: frozenset[str],
    children: dict[str, list[str]],
    index: Index,
) -> None:
    """A file pattern such as ``test_*.py`` (unittest discovery, rglob) uses the files it matches
    in the directory named with it (``bridge/test_*.py``) or named near it (``-s wen/bridge``)."""
    glob = m.group(0).rstrip(".")
    dpart, _, pattern = glob.rpartition("/")
    if not FILE_PATTERN_RE.match(pattern):
        return
    if dpart:
        bases = _resolve(dpart + "/", rel, file_set, dirs, bare=True) + _resolve(dpart, rel, file_set, dirs, bare=True)
    else:
        lo, hi = max(0, m.start() - GLOB_WINDOW), m.end() + GLOB_WINDOW
        bases = []
        for t in PATH_TOKEN_RE.finditer(text[lo:hi]):
            bases += _resolve(t.group(0), rel, file_set, dirs, bare=True)
    for base in {b.rstrip("/") for b in bases if b.rstrip("/") in dirs}:
        for f in children.get(base, []):
            if fnmatch.fnmatchcase(PurePosixPath(f).name, pattern):
                for art in index.at_path(f):
                    art.add(rel, kind, "glob")


DEP_TABLES = ("dependencies", "dev-dependencies", "build-dependencies")


def _scan_manifest(
    rel: str,
    data: dict[str, Any],
    pkg_by_dir: dict[str, Artefact],
    pkg_by_name: dict[str, Artefact],
    workspace_members: dict[str, list[str]],
) -> None:
    base = str(PurePosixPath(rel).parent)
    tables: list[tuple[str, dict[str, Any]]] = []
    for t in DEP_TABLES:
        if isinstance(data.get(t), dict):
            tables.append((t, data[t]))
    for target in (data.get("target") or {}).values():
        if isinstance(target, dict):
            for t in DEP_TABLES:
                if isinstance(target.get(t), dict):
                    tables.append((t, target[t]))
    ws = data.get("workspace")
    if isinstance(ws, dict):
        if isinstance(ws.get("dependencies"), dict):
            tables.append(("workspace.dependencies", ws["dependencies"]))
        workspace_members[rel] = [os.path.normpath(f"{base}/{m}") for m in ws.get("members", []) or []]
    for table, deps in tables:
        for key, spec in deps.items():
            target_art = None
            if isinstance(spec, dict) and "path" in spec:
                target_art = pkg_by_dir.get(os.path.normpath(f"{base}/{spec['path']}"))
            if target_art is None:
                real = spec.get("package", key) if isinstance(spec, dict) else key
                target_art = pkg_by_name.get(real)
            if target_art is not None:
                target_art.add(rel, "cargo-manifest", f"cargo:{table}")


# --------------------------------------------------------------------------------------------
# The gate.


def oracle_files(o: dict[str, Any]) -> list[str]:
    """The files an oracle entry lists: ``files`` and the paths ``files_by_stem`` spells.

    ``files_by_stem`` {dir, suffix, stems} is for names the Lean anchor check would misread as
    Lean declarations if written whole in a wen/spec JSON file."""
    listed = [str(f) for f in o.get("files") or []]
    by_stem = o.get("files_by_stem")
    if isinstance(by_stem, dict):
        listed += [f"{by_stem.get('dir')}/{s}{by_stem.get('suffix', '')}" for s in by_stem.get("stems") or []]
    return listed


def load_oracles(tree: Tree, registry: str = ORACLE_REGISTRY) -> tuple[list[dict[str, Any]], list[str]]:
    errors: list[str] = []
    text = tree.read(registry)
    if text is None:
        return [], [f"missing {registry}"]
    try:
        data = json.loads(text)
    except json.JSONDecodeError as exc:
        return [], [f"{registry}: not JSON ({exc})"]
    oracles = data.get("oracles") if isinstance(data, dict) else None
    if not isinstance(oracles, list) or not oracles:
        return [], [f"{registry}: needs a non-empty 'oracles' list"]
    runner = tree.read(RUN_WEN4_ALL) or ""
    gate_names = set(re.findall(r'name:\s*"([^"]+)"', runner))
    ids: set[str] = set()
    for i, o in enumerate(oracles):
        where = f"{registry} oracles[{i}]"
        if not isinstance(o, dict):
            errors.append(f"{where}: not an object")
            continue
        for field in ("id", "command", "guards", "owner"):
            if not o.get(field):
                errors.append(f"{where}: missing or empty '{field}'")
        oid = o.get("id")
        if oid in ids:
            errors.append(f"{where}: duplicate id {oid!r}")
        ids.add(oid)
        if oid in gate_names:
            errors.append(f"{where}: {oid!r} is a named gate of {RUN_WEN4_ALL}; the registry lists only the others")
        listed = oracle_files(o)
        if not listed:
            errors.append(f"{where}: lists no file ('files' or 'files_by_stem')")
        for f in listed:
            if not tree.exists(f):
                errors.append(f"{where} ({oid}): listed file no longer exists: {f}")
    return oracles, errors


def raw_mentions(tree: Tree, arts: list[Artefact]) -> dict[str, list[str]]:
    """Independent check: plain substring search for the raw keys of each given artefact."""
    keys: dict[str, set[str]] = {}
    for a in arts:
        ks = {a.path}
        if a.path.startswith("wen/"):
            ks.add(a.path[len("wen/"):])
        name = PurePosixPath(a.path).name
        if _distinctive(name):
            ks.add(name)
        ks |= set(a.names)
        if a.py_module and len(a.py_module) >= 6:
            ks.add(a.py_module)
        keys[a.id] = ks
    hits: dict[str, list[str]] = {a.id: [] for a in arts}
    if not arts:
        return hits
    for rel in tree.files():
        if is_excluded(rel):
            continue
        text = tree.read(rel)
        if text is None:
            continue
        if PurePosixPath(rel).name == "Cargo.toml":
            text = WORKSPACE_MEMBERS_RE.sub("", text)  # membership is not a use
        text = join_literals(text, PurePosixPath(rel).suffix)
        for a in arts:
            if a.owns(rel):
                continue
            for k in keys[a.id]:
                pos = text.find(k)
                while pos != -1:
                    before = text[pos - 1] if pos > 0 else " "
                    after = text[pos + len(k)] if pos + len(k) < len(text) else " "
                    if not (before.isalnum() or before in "_-") and not (after.isalnum() or after in "_-"):
                        hits[a.id].append(f"{rel}: {k}")
                        break
                    pos = text.find(k, pos + 1)
    return {k: v for k, v in hits.items() if v}


def build_fixture(root: Path) -> dict[str, str]:
    """A synthetic tree with three artefacts that only a careful scanner finds, plus one unused.

    Returns {artefact id: what must be true of it}.
    """

    def w(rel: str, text: str) -> None:
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")

    w("wen/Cargo.toml", '[workspace]\nmembers = ["crates/app", "crates/helper-dev", "crates/glyph-wasm", "crates/doc-only", "crates/orphan"]\n')
    w(
        "wen/crates/app/Cargo.toml",
        '[package]\nname = "app"\nversion = "0.1.0"\n\n[dev-dependencies]\nhelper-dev = { path = "../helper-dev" }\n',
    )
    w("wen/crates/app/src/lib.rs", "pub fn f() {}\n")
    w("wen/crates/helper-dev/Cargo.toml", '[package]\nname = "helper-dev"\nversion = "0.1.0"\n')
    w("wen/crates/helper-dev/src/lib.rs", "pub fn h() {}\n")
    w(
        "wen/crates/glyph-wasm/Cargo.toml",
        '[package]\nname = "glyph-wasm"\nversion = "0.1.0"\n\n[lib]\ncrate-type = ["cdylib", "rlib"]\n',
    )
    w("wen/crates/glyph-wasm/src/lib.rs", "")
    w("wen/crates/doc-only/Cargo.toml", '[package]\nname = "doc-only"\nversion = "0.1.0"\n')
    w("wen/crates/doc-only/src/lib.rs", "")
    w("wen/crates/orphan/Cargo.toml", '[package]\nname = "orphan"\nversion = "0.1.0"\n')
    w("wen/crates/orphan/src/lib.rs", "// orphan talks only about itself: orphan\n")
    # The wasm file name is built at run time from split literals; the stem never appears whole.
    w(
        "wen/web/loader.mjs",
        "const stem = 'glyph' + '_wasm';\nconst resp = await fetch(new URL(`./dist/${stem}.wasm`, import.meta.url));\n",
    )
    w("docs/notes.md", "The documentation crate is [`doc-only`](../wen/crates/doc-only/src/lib.rs).\n")
    w("wen/history/old.md", "orphan was used here once: `orphan`\n")
    w(
        ORACLE_REGISTRY,
        json.dumps(
            {
                "oracles": [
                    {
                        "id": "fixture-oracle",
                        "command": "true",
                        "guards": "nothing",
                        "owner": "fixture",
                        "files": ["wen/crates/app/Cargo.toml"],
                    }
                ]
            }
        ),
    )
    w(RUN_WEN4_ALL, 'const steps = [{ name: "some-gate" }];\n')
    return {
        "pkg:helper-dev": "used: only consumer is a dev-dependency",
        "pkg:glyph-wasm": "used: only consumer builds the wasm file name at run time from split literals",
        "pkg:doc-only": "used: only consumer is a Markdown file",
        "pkg:orphan": "unused: mentions only in its own tree and in wen/history",
    }


def fixture_errors() -> list[str]:
    errors: list[str] = []
    with tempfile.TemporaryDirectory(prefix="retirement-inventory-") as tmp:
        root = Path(tmp)
        expect = build_fixture(root)
        arts, _ = scan(WorkTree(root))
        by_id = {a.id: a for a in arts}
        for aid, what in expect.items():
            art = by_id.get(aid)
            if art is None:
                errors.append(f"fixture: artefact {aid} not found at all")
                continue
            used = bool(art.real_consumers())
            if what.startswith("used") and not used:
                errors.append(f"fixture: {aid} reported unused ({what})")
            if what.startswith("unused") and used:
                errors.append(f"fixture: {aid} reported used by {sorted(art.consumers)} ({what})")
    return errors


def buckets(arts: list[Artefact]) -> dict[str, list[str]]:
    """Artefacts without a real consumer, in three kinds (candidates for retirement, not verdicts):
    ``unused`` (no consumer found), ``audit_only`` (read only by a repository-wide audit such as
    the secrets scan of cutover_verify.py), ``review`` (an unresolved dynamic load could reach it)."""
    out: dict[str, list[str]] = {"unused": [], "audit_only": [], "review": []}
    for a in sorted(arts, key=lambda x: x.id):
        if a.real_consumers():
            continue
        if a.review:
            out["review"].append(a.id)
        elif a.consumers:
            out["audit_only"].append(a.id)
        else:
            out["unused"].append(a.id)
    return out


def edge_counts(arts: list[Artefact]) -> tuple[int, int]:
    real = sum(len(a.real_consumers()) for a in arts)
    return real, sum(len(a.consumers) for a in arts) - real


def run_check(root: Path, registry: str = ORACLE_REGISTRY) -> int:
    errors = fixture_errors()
    tree = WorkTree(root)
    arts, meta = scan(tree)
    b = buckets(arts)
    candidates = set(b["unused"]) | set(b["audit_only"]) | set(b["review"])
    for aid, found in sorted(raw_mentions(tree, [a for a in arts if a.id in candidates]).items()):
        errors.append(f"scanner miss: {aid} reported without a consumer, but named in " + "; ".join(found[:5]))
    oracles, oracle_errors = load_oracles(tree, registry)
    errors.extend(oracle_errors)
    edges, audit_edges = edge_counts(arts)
    print(
        f"[retirement-inventory] artefacts={len(arts)} consumer_edges={edges} audit_edges={audit_edges} "
        f"unused={len(b['unused'])} audit_only={len(b['audit_only'])} review={len(b['review'])} "
        f"oracles={len(oracles)} files_read={meta['files_read_as_consumers']}"
    )
    if errors:
        for e in errors:
            print(f"[FAIL] {e}")
        return 1
    print("[PASS] retirement-inventory: fixtures found; no artefact without a consumer is named elsewhere; oracle registry holds")
    return 0


# --------------------------------------------------------------------------------------------
# Counts (KERNEL-0-PLAN section 9).

TRUSTED_CRATES = ("daoli-wen-ti", "daoli-wen-li", "daoli-wen-referee", "daoli-kernel-v2")
GLYPH_COPIES = ("wen/spec/wen4_canon_05.json", "wen/crates/daoli-seed/src/canon.rs", "wen/web/wen4_workbench.mjs")
READER_RE = re.compile(r"^(?:pub(?:\([^)]*\))?\s+)?fn\s+(parse_module|parse_wenz|parse_signature)\b", re.M)
PRELUDE_RE = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?fn\s+(install_\w*prelude_v2)\b", re.M)
ENV_RS = "wen/crates/daoli-kernel-v2/src/env.rs"


def _strip_rust_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", " ", src, flags=re.S)
    return re.sub(r"//[^\n]*", " ", src)


def enum_variants(src: str, enum: str) -> list[str]:
    src = _strip_rust_comments(src)
    m = re.search(rf"\benum\s+{enum}\b[^{{]*\{{", src)
    if not m:
        return []
    i = m.end()
    depth = 1
    variants: list[str] = []
    expect = True
    while i < len(src) and depth > 0:
        c = src[i]
        if c in "{([":
            depth += 1
        elif c in "})]":
            depth -= 1
        elif depth == 1:
            if c == "#":
                j = src.index("]", i)
                i = j + 1
                continue
            if c == ",":
                expect = True
            elif expect and (c.isalpha() or c == "_"):
                n = re.match(r"[A-Za-z_]\w*", src[i:])
                if n:
                    variants.append(n.group(0))
                    i += len(n.group(0))
                    expect = False
                    continue
        i += 1
    return variants


def _rs_files(tree: Tree, prefixes: tuple[str, ...]) -> list[str]:
    return [f for f in tree.files() if f.endswith(".rs") and f.startswith(prefixes) and not is_excluded(f)]


def compute_counts(tree: Tree) -> list[dict[str, Any]]:
    counts: list[dict[str, Any]] = []

    def add(key: str, label: str, members: list[str], value: int | None = None, note: str = "") -> None:
        counts.append(
            {"key": key, "label": label, "value": len(members) if value is None else value, "members": members, "note": note}
        )

    ledger = json.loads(tree.read("wen/spec/native_port_ledger.json") or "{}")
    admitted = ((ledger.get("totals") or {}).get("admitted") or {})
    native = sorted(k for k in admitted if k != "items" and not k.startswith(("hidden_", "pure_", "sealed_")))
    add("item_forms.native", "forms of item: native (native_port_ledger totals.admitted)", native)
    env = tree.read(ENV_RS) or ""
    add("item_forms.kernel_v2_kind", "forms of item: DeclKindV2 variants (kernel-v2 env.rs)", enum_variants(env, "DeclKindV2"))
    add("item_forms.kernel_v2_input", "forms of item: DeclInputV2 variants (kernel-v2 env.rs)", enum_variants(env, "DeclInputV2"))

    reps = [d for d in ("wen/wen-core", "wen/wen-native") if tree.exists(d)]
    for f in _rs_files(tree, ("wen/crates/", "wen/cgg/")):
        for m in PRELUDE_RE.finditer(tree.read(f) or ""):
            reps.append(f"{f}::{m.group(1)}")
    add("library_representations", "library representations (wen-core, wen-native, install_*prelude_v2)", reps)

    readers: list[str] = []
    for f in _rs_files(tree, ("wen/crates/", "wen/cgg/")):
        for m in READER_RE.finditer(tree.read(f) or ""):
            readers.append(f"{f}::{m.group(1)}")
    add("readers", "readers turning text into items (top-level fn parse_module / parse_wenz / parse_signature)", readers)

    copies = [f for f in GLYPH_COPIES if "Dao.Core.Carrier" in (tree.read(f) or "")]
    add("glyph_meaning_copies", "independently kept copies of glyph meanings (files containing Dao.Core.Carrier)", copies)

    pkgs = sorted(f"{a.id[4:]} ({a.workspace})" for a in package_artefacts(tree))
    add("packages", "Rust packages (Cargo.toml with [package] under wen/)", pkgs)

    trusted: list[str] = []
    total = 0
    for crate in TRUSTED_CRATES:
        n = sum((tree.read(f) or "").count("\n") for f in _rs_files(tree, (f"wen/crates/{crate}/src/",)))
        total += n
        trusted.append(f"{crate}: {n}")
    add("trusted_rust_lines", "source lines on the trusted path (src/**/*.rs, upper bound)", trusted, value=total)

    fid = json.loads(tree.read("wen/spec/statement_fidelity_ledger.json") or "{}")
    typed: list[str] = []
    all_theorems = 0
    for fname, entry in sorted((fid.get("files") or {}).items()):
        for thm, info in sorted((entry.get("theorems") or {}).items()):
            all_theorems += 1
            if isinstance(info, dict) and info.get("class") == "typed":
                typed.append(f"{fname}::{thm}")
    add(
        "fidelity_typed",
        "old theorems that check the written sentence (statement_fidelity_ledger class=typed)",
        typed,
        note=f"of {all_theorems} theorems in the ledger",
    )
    return counts


def default_base(root: Path) -> str | None:
    try:
        return _git(root, "merge-base", "HEAD", "main").strip() or None
    except (RuntimeError, OSError):
        return None


def counts_with_change(root: Path, base: str | None) -> dict[str, Any]:
    now = compute_counts(WorkTree(root))
    base_counts: dict[str, dict[str, Any]] = {}
    if base:
        base_counts = {c["key"]: c for c in compute_counts(GitTree(root, base))}
    for c in now:
        b = base_counts.get(c["key"])
        if b is None:
            c["change"] = None
            continue
        c["base_value"] = b["value"]
        c["change"] = c["value"] - b["value"]
        c["added"] = sorted(set(c["members"]) - set(b["members"]))
        c["removed"] = sorted(set(b["members"]) - set(c["members"]))
    return {"base": base, "counts": now}


def print_counts(report: dict[str, Any]) -> None:
    print(f"Counts of KERNEL-0-PLAN section 9 (change since {report['base'] or 'no base'})")
    for c in report["counts"]:
        ch = c.get("change")
        delta = "" if ch is None else f"  [change {ch:+d} from {c['base_value']}]"
        note = f" ({c['note']})" if c.get("note") else ""
        print(f"\n{c['key']}: {c['value']}{note}{delta}\n  {c['label']}")
        for m in c["members"]:
            print(f"    - {m}")
        for m in c.get("added") or []:
            print(f"    + added since base: {m}")
        for m in c.get("removed") or []:
            print(f"    - removed since base: {m}")


# --------------------------------------------------------------------------------------------


def summarize(a: Artefact) -> str:
    kinds: dict[str, int] = {}
    for (_, k) in a.consumers:
        kinds[k] = kinds.get(k, 0) + 1
    return ", ".join(f"{k}×{n}" for k, n in sorted(kinds.items())) or "NONE"


def markdown_only(arts: list[Artefact]) -> list[str]:
    return sorted(
        a.id for a in arts if a.real_consumers() and all(k == "markdown" for (_, k) in a.real_consumers())
    )


def print_table(arts: list[Artefact], meta: dict[str, Any]) -> None:
    edges, audit_edges = edge_counts(arts)
    print(
        f"Retirement inventory: {len(arts)} artefacts, {edges} consumer edges (+{audit_edges} audit reads), "
        f"{meta['files_read_as_consumers']} files read"
    )
    print(f"{'artefact':58} {'kind':20} consumers by kind")
    for a in sorted(arts, key=lambda x: x.id):
        absent = "" if a.present else "  (generated; absent here)"
        print(f"{a.id:58} {a.kind:20} {summarize(a)}{absent}")
    docs_only = markdown_only(arts)
    print(f"\nOnly Markdown consumers ({len(docs_only)}):")
    for aid in docs_only:
        print(f"  {aid}")
    by_id = {a.id: a for a in arts}
    b = buckets(arts)
    print(f"\nRead only by a repository-wide audit ({len(b['audit_only'])}; candidates, not verdicts):")
    for aid in b["audit_only"]:
        print(f"  {aid}")
    print(f"\nNo static consumer; an unresolved dynamic load could reach it ({len(b['review'])}; review):")
    for aid in b["review"]:
        print(f"  {aid}   <- {'; '.join(by_id[aid].review[:3])}")
    print(f"\nNo consumer found ({len(b['unused'])}; candidates, not verdicts):")
    for aid in b["unused"]:
        print(f"  {aid}")


def main(argv: Iterable[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", type=Path, default=ROOT)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--counts", action="store_true")
    ap.add_argument("--base", default=None, help="git ref for --counts change (default: merge base with main)")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--with-tests", action="store_true", help="with --check: also run this script's unit tests")
    ap.add_argument("--oracles", default=ORACLE_REGISTRY, help="repo-relative path of the oracle registry")
    args = ap.parse_args(list(argv) if argv is not None else None)
    root = args.root.resolve()
    if args.check:
        rc = run_check(root, args.oracles)
        if args.with_tests:
            test = "wen/tests/test_retirement_inventory.py"
            res = subprocess.run([sys.executable, "-B", "-O", "-m", "unittest", test], cwd=root, check=False)
            print(f"[{'PASS' if res.returncode == 0 else 'FAIL'}] {test}")
            rc = rc or res.returncode
        return rc
    if args.counts:
        base = args.base if args.base is not None else default_base(root)
        report = counts_with_change(root, base)
        if args.json:
            print(json.dumps(report, ensure_ascii=False, indent=2))
        else:
            print_counts(report)
        return 0
    arts, meta = scan(WorkTree(root))
    if args.json:
        edges, audit_edges = edge_counts(arts)
        b = buckets(arts)
        out = {
            "schema": "wen-retirement-inventory/v1",
            "artefacts": [a.to_json() for a in sorted(arts, key=lambda x: x.id)],
            "summary": {
                "artefacts": len(arts),
                "consumer_edges": edges,
                "audit_edges": audit_edges,
                "unused": b["unused"],
                "audit_only": b["audit_only"],
                "review": b["review"],
                "markdown_only": markdown_only(arts),
                **meta,
            },
        }
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        print_table(arts, meta)
    return 0


if __name__ == "__main__":
    sys.exit(main())
