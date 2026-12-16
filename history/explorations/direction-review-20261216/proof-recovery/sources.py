"""Read immutable Git objects and the archived Lean catalogue. No checkout or build."""
from collections import Counter
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import json
import re
import runpy
import subprocess
import tempfile


ARCHIVE = "51a1415c6735e7d335ae750331a5ea5ef3d6c4eb"
RESULTS = "theories/becoming/results/"
CATALOGUE = "tools/research/lean_catalogue.py"
CATALOGUE_HASH = "88921bf91c1b48cafec12186a091b9c380034c1b7feb61a2fb332dbed248e190"
ROOT = Path(__file__).resolve().parents[4]
GIT = ["git", "--no-replace-objects", "-C", str(ROOT)]


def git(*args):
    return subprocess.check_output([*GIT, *args])


def tree(commit):
    """Only regular files. An old .lean symlink names another file."""
    for entry in git("ls-tree", "--full-tree", "-rz", commit).split(b"\0"):
        if entry.startswith(b"100"):
            info, path = entry.split(b"\t", 1)
            yield path.decode(), info.split()[2].decode()


@contextmanager
def objects():
    """Fetch by object ID. Avoid thousands of subprocesses for one enquiry."""
    with subprocess.Popen([*GIT, "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        def get(oid):
            if not re.fullmatch(r"[0-9a-f]{40}", oid):
                raise ValueError("Expected a full Git object ID")
            proc.stdin.write(oid.encode() + b"\n")
            proc.stdin.flush()
            info = proc.stdout.readline().split()
            if len(info) != 3 or info[:2] != [oid.encode(), b"blob"]:
                raise ValueError(f"Expected a readable Git blob {oid}")
            data = proc.stdout.read(int(info[2]))
            if proc.stdout.read(1) != b"\n":
                raise ValueError(f"Incomplete blob {oid}")
            return data

        try:
            yield get
        finally:
            proc.stdin.close()
            proc.stdout.close()
            if proc.wait() != 0:
                raise RuntimeError("git cat-file failed")


def archive(tree_map, get, check=False):
    index = json.loads(get(tree_map[RESULTS + "data/lean-index.json"]))
    for f in index["files"]:
        path, digest = f["path"], f["sha256"]
        oid = tree_map[path]
        if check and sha256(get(oid)).hexdigest() != digest:
            raise ValueError(f"Catalogue source changed {path}")
        yield source(ARCHIVE, path, oid, f["role"], digest, index["contents_by_sha256"][digest])


def source(rev, path, oid, role, digest, data):
    return dict(rev=rev, path=path, oid=oid, role=role, sha256=digest,
                warnings={k: v for k, v in data["textual_markers"].items() if v},
                decls=[[d["line"], d["kind"], d["name"], d["qualified_name_hint"]]
                       for d in data["declarations"]])


def historical_parser():
    # Reuse the same textual scanner (nested comments, quoted names, namespace hints).
    # Run only the reviewed, pinned script, never a file taken from an arbitrary ref.
    raw = git("show", ARCHIVE + ":" + CATALOGUE)
    if sha256(raw).hexdigest() != CATALOGUE_HASH:
        raise ValueError("Unrecognised catalogue script")
    with tempfile.TemporaryDirectory() as folder:
        script = Path(folder) / CATALOGUE
        script.parent.mkdir(parents=True)
        script.write_bytes(raw)
        return runpy.run_path(str(script))["parse_lean"]


def changes(stream):
    """Decode git log -z --raw --format=@%H. Path fields may contain tabs/newlines."""
    rev = None
    fields = iter(stream.split(b"\0"))
    for field in fields:
        field = field.lstrip(b"\n")
        if not field:
            continue
        if field.startswith(b"@"):
            rev = field[1:].decode()
            continue
        if not rev or not field.startswith(b":"):
            raise ValueError("Unexpected Git history format")
        _, mode, _, oid, _ = field.split()
        path = next(fields).decode()
        if mode.startswith(b"100"):
            yield rev, path, oid.decode()


def archived_extra(old, known, get, parse=None):
    """Include sources in the archive tree that did not enter the old catalogue."""
    if parse is None:
        parse = historical_parser()
    for path, oid in old.items():
        if path in known or not path.endswith((".lean", ".lean.txt")):
            continue
        data = get(oid)
        yield source(ARCHIVE, path, oid, "uncatalogued", sha256(data).hexdigest(), parse(data))


def supplemental(tips, main, old, known, get):
    """Keep all paths at the two baselines. Keep one locator per extra byte version."""
    parse = historical_parser()
    seen = {oid for path, oid in old.items() if path.endswith((".lean", ".lean.txt"))}
    yield from archived_extra(old, known, get, parse)
    for path, oid in tree(main):
        if not path.endswith((".lean", ".lean.txt")):
            continue
        seen.add(oid)
        data = get(oid)
        yield source(main, path, oid, "main", sha256(data).hexdigest(), parse(data))

    # Walk the full history of these two extensions. Diff merges with each parent.
    stream = subprocess.check_output(
        [*GIT, "log", "--stdin", "-m", "--no-renames", "--full-history", "--root",
         "--format=@%H", "--no-abbrev", "--raw", "-z", "--diff-filter=AMT",
         "--", "*.lean", "*.lean.txt"], input=("\n".join(tips) + "\n").encode())
    for rev, path, oid in changes(stream):
        if oid not in seen:
            seen.add(oid)
            data = get(oid)
            yield source(rev, path, oid, "past", sha256(data).hexdigest(), parse(data))


def counts(files):
    """Qualified names are textual hints. Identical names can hide changed statements."""
    seen, seen_names, seen_short = set(), set(), set()
    stats = {}
    for f in files:
        c = stats.setdefault(f["role"], Counter())
        c["paths"] += 1
        if f["oid"] in seen:
            continue
        seen.add(f["oid"])
        c["additional_blobs"] += 1
        for _, kind, name, hint in f["decls"]:
            if kind in ("theorem", "lemma"):
                c["theorem_lemma_occurrences"] += 1
                c["new_hints"] += hint not in seen_names
                c["new_names"] += name not in seen_short
                seen_names.add(hint)
                seen_short.add(name)
    return stats
