#!/usr/bin/env python3
"""Look up old proofs by name and location, optionally following receipts or history."""
from hashlib import sha256
from itertools import chain
from pathlib import Path
import argparse
import gzip
import json
import os
import re
import tempfile

from sources import ARCHIVE, RESULTS, ROOT, archive, archived_extra, counts, git, objects, supplemental, tree


def emit(data, file=None):
    print(json.dumps(data, ensure_ascii=False, separators=(",", ":")), file=file)


def guide_entries():
    """Read the annotated sources in place. No second hand-maintained table."""
    from replay import BASE, I, L, U

    roots = {"experiments": "experiments/", "F": BASE, "L": L, "I": I, "U": U,
             "B": L + "becoming/Becoming/", "C": L + "constructive-synthesis/ConstructiveSynthesis/",
             "G": L + "generative-viability/GenerativeViability/",
             "O": "experiments/continuation-after-handoff/obligations/",
             "S": "experiments/shared-renewal-capability/"}
    marker = "`"
    for doc in sorted(Path(__file__).parent.glob("*.zh.md")):
        if doc.name == "README.zh.md":
            continue
        parts = re.split(r'(?m)^<a id="([^"]+)"></a>\n', doc.read_text())
        for anchor, body in zip(parts[1::2], parts[2::2]):
            heading = re.search(r"^## (.+)", body, re.M)
            if not heading:
                continue
            section = doc.name + "#" + anchor
            citations = []
            for row in body.splitlines():
                if not row.startswith("> " + marker):
                    continue
                ref, *symbols = row.split(marker)[1::2]
                rev, _, suffix = ref.rpartition(":")
                root, tail = suffix.split("/", 1)
                if not symbols:
                    raise ValueError(f"Empty citation in {section}")
                for symbol in symbols:
                    line, name = symbol.split(" ", 1)
                    citations.append(dict(rev=rev or ARCHIVE, path=roots[root] + tail,
                                          line=int(line), name=name))
            yield dict(section=section, heading=heading[1], citations=citations), body


def guide(args):
    pattern = re.compile(args.pattern, re.I)
    for entry, body in guide_entries():
        if not (pattern.search(body) or pattern.search(entry["section"])
                or any(pattern.search(r["path"]) for r in entry["citations"])):
            continue
        if args.json:
            emit(entry)
            continue
        print(entry["section"], entry["heading"])
        if args.links:
            for ref in entry["citations"]:
                print(f"  {ref['rev']}:{ref['path']}  L{ref['line']}  {ref['name']}")


def build(dest, main, tips, old, files, get):
    if dest.resolve().is_relative_to(ROOT):
        raise ValueError("Keep the local history cache outside the checkout")
    if dest.exists() or dest.is_symlink():
        raise FileExistsError(dest)
    if any(not re.fullmatch(r"[0-9a-f]{40}", x) for x in (*tips, main)):
        raise ValueError("Use full commit IDs")
    meta = {"format": 1, "archive": ARCHIVE, "main": main, "tips": sorted(set(tips))}
    extras = supplemental(meta["tips"], main, old, {f["path"] for f in files}, get)
    # Publish only a complete snapshot and never overwrite another session's file.
    with tempfile.TemporaryDirectory(dir=dest.parent) as folder:
        tmp = Path(folder) / "history.gz"
        with gzip.open(tmp, "xt", encoding="utf-8", compresslevel=2) as stream:
            emit(meta, stream)

            def save():
                for f in extras:
                    emit(f, stream)
                    yield f

            stats = counts(chain(files, save()))
            emit({"counts": stats}, stream)
        tmp.chmod(0o600)
        os.link(tmp, dest)
    emit({**meta, "tips": len(meta["tips"]), "counts": stats})


def read_cache(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        meta = json.loads(next(stream))
        if meta["format"] != 1 or meta["archive"] != ARCHIVE:
            raise ValueError("Incompatible history snapshot")
        for line in stream:
            item = json.loads(line)
            if "counts" in item:
                if stream.read(1):
                    raise ValueError("Unexpected data after snapshot totals")
                return
            yield item
    raise ValueError("Incomplete snapshot")


def compare(files, args):
    """Compare actual tree contents, not the number of commits mentioning a theorem."""
    snapshots = {}
    for ref in args.revisions:
        rev = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
        snapshots[rev] = [oid for path, oid in tree(rev) if path.endswith((".lean", ".lean.txt"))]
    needed = {oid for group in snapshots.values() for oid in group}
    names = {}
    for f in chain(files, read_cache(args.history)):
        if f["oid"] in needed:
            names[f["oid"]] = [d for _, k, d, _ in f["decls"] if k in ("theorem", "lemma")]
    if needed - names.keys():
        raise ValueError("Snapshot lacks some sources. Rerun history to a fresh file.")
    previous = None
    for rev, group in snapshots.items():
        ids = set(group)
        short = {name for oid in ids for name in names[oid]}
        emit(dict(revision=rev, paths=len(group), blobs=len(ids),
                  theorem_lemma_occurrences=sum(len(names[oid]) for oid in ids),
                  distinct_names=len(short),
                  same_blobs_as_previous=None if previous is None else len(previous & ids)))
        previous = ids


def matches(files, args):
    pattern = re.compile(args.pattern, re.I)
    path = re.compile(args.path, re.I)
    for f in files:
        if args.role and f["role"] not in args.role:
            continue
        if not path.search(f["path"]):
            continue
        for line, kind, name, hint in f["decls"]:
            if args.proofs and kind not in ("theorem", "lemma"):
                continue
            if pattern.search(name) or pattern.search(hint):
                yield {k: v for k, v in f.items() if k != "decls"} | dict(
                    line=line, kind=kind, name=name, hint=hint)


def topics(args, old, get):
    """Use the archive's own bilingual question map, including its original limits."""
    chain_map = json.loads(get(old[RESULTS + "data/generativity-chain.json"]))
    pattern = re.compile(args.pattern, re.I)
    for section in chain_map["sections"]:
        for item in section["entries"]:
            if not any(pattern.search(v) for v in item.values() if isinstance(v, str)):
                continue
            if args.json:
                emit(dict(rev=ARCHIVE, updated=chain_map["updated"], section=section["id"], **item))
                continue
            print(item["id"], item["title_zh"], f'({chain_map["updated"]})')
            print(" ", item["claim_zh"])
            print(" ", item["scope_zh"])
            if args.links:
                for link in item["links"]:
                    path, _, anchor = link["path"].partition("#")
                    print(f"  {ARCHIVE}:{path}", "#" + anchor if anchor else "")


def locate(args, old, get):
    """An old experiment may need another copy of the same module."""
    digest = args.sha256.lower()
    found = 0
    for path, oid in old.items():
        if path.endswith((".lean", ".lean.txt")) and sha256(get(oid)).hexdigest() == digest:
            print(f"{ARCHIVE}:{path}")
            found += 1
    if args.history:
        for f in read_cache(args.history):
            if f["rev"] != ARCHIVE and f["sha256"] == digest:
                if sha256(get(f["oid"])).hexdigest() != digest:
                    raise ValueError("Stale cache entry")
                print(f"{f['rev']}:{f['path']}")
                found += 1
    print(f"Located {found} sources. A miss is inconclusive.")


def find(args, old, files, get):
    if args.history:
        files = chain(files, read_cache(args.history))
    selected, total = [], 0
    for match in matches(files, args):
        total += 1
        if not args.limit or total <= args.limit:
            selected.append(match)
    if args.evidence:
        from evidence import trace
        paths = {}
        for s in selected:
            if s["rev"] == ARCHIVE:
                paths.setdefault(s["path"], set()).add(s["hint"])
        notes = trace(old, get, paths) if paths else {}
    for s in selected:
        if args.evidence and s["rev"] == ARCHIVE:
            s["evidence"] = notes.get(s["path"], {}).get(s["hint"], [])
        if args.lines:
            data = get(s["oid"])
            if sha256(data).hexdigest() != s["sha256"]:
                raise ValueError(f"Source mismatch {s['path']}")
            offset = s["line"] - 1
            s["excerpt"] = data.decode().splitlines()[offset:offset + args.lines]
        if args.json:
            emit(s)
            continue
        print(f"{s['rev']}:{s['path']}  L{s['line']}  [{s['role']}]")
        print(f"  {s['kind']} {s['hint']}")
        if s["warnings"]:
            print("  file markers", s["warnings"])
        if "evidence" in s:
            print("  archive evidence", json.dumps(s["evidence"], ensure_ascii=False))
        for line in s.get("excerpt", []):
            print("  " + line)
    if not args.json:
        print(f"Displayed {len(selected)} of {total} textual matches. A miss is inconclusive.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="cmd", required=True)
    route = cmds.add_parser("guide", help="Look up current questions and their cited original proofs")
    route.add_argument("pattern", help="Regex on the Chinese notes, location, or a cited name")
    route.add_argument("--links", action="store_true", help="Expand paths, versions, lines and symbols")
    route.add_argument("--json", action="store_true", help="One entry per matching section")
    receipts = cmds.add_parser("receipts", help="Match detached audit logs in the earlier deeper runs")
    receipts.add_argument("pattern", help="Regex on summary, source, source SHA or printed name")
    receipts.add_argument("--links", action="store_true", help="Include locations and matching reports")
    receipts.add_argument("--json", action="store_true", help="Full audit for each matching module")
    prior = cmds.add_parser("topics", help="Search the archived bilingual generativity chain")
    prior.add_argument("pattern", help="Regex on item IDs, titles, claims and scope")
    prior.add_argument("--links", action="store_true", help="Include original paths and section anchors")
    prior.add_argument("--json", action="store_true", help="Full original entries with links")
    locate_cmd = cmds.add_parser("locate", help="Find matching archived Lean files by SHA-256")
    locate_cmd.add_argument("sha256")
    locate_cmd.add_argument("--history", type=Path, help="Also use a local history snapshot")
    lookup = cmds.add_parser("find", help="Search declaration names in the archived catalogue")
    lookup.add_argument("pattern", help="Case insensitive regex on the name or namespace hint")
    lookup.add_argument("--path", default="", help="Additionally filter paths by regex")
    lookup.add_argument("--proofs", action="store_true", help="Only theorem and lemma")
    lookup.add_argument("--role", action="append", help="Restrict to a role. Can be repeated")
    lookup.add_argument("--limit", type=int, default=12, help="Max rows, 0 for all")
    lookup.add_argument("--lines", type=int, default=0, help="Lines starting at each declaration")
    lookup.add_argument("--history", type=Path, help="Also read a local snapshot made by history")
    lookup.add_argument("--evidence", action="store_true", help="Follow original records and receipts")
    lookup.add_argument("--json", action="store_true", help="One JSON object per displayed match")
    history = cmds.add_parser("history", help="Scan regular Lean files reachable from local Git refs")
    history.add_argument("output", type=Path, help="New local .jsonl.gz file outside the checkout")
    diff = cmds.add_parser("compare", help="Count exact copies and textual declarations in successive trees")
    diff.add_argument("history", type=Path)
    diff.add_argument("revisions", nargs="+")
    checks = cmds.add_parser("audit", help="Check source identity and archived proof bindings, without Lean")
    mode = checks.add_mutually_exclusive_group()
    mode.add_argument("--unmapped", action="store_true", help="Also list unmatched working paths")
    mode.add_argument("--by-source", action="store_true", help="JSON lines with original sources and receipts")
    args = parser.parse_args()
    if args.cmd == "guide":
        return guide(args)
    if args.cmd == "find" and min(args.limit, args.lines) < 0:
        parser.error("Use non-negative limits")
    if args.cmd == "locate" and not re.fullmatch(r"[0-9a-fA-F]{64}", args.sha256):
        parser.error("Use a full SHA-256 digest")
    old = dict(tree(ARCHIVE))
    with objects() as get:
        if args.cmd == "receipts":
            from earlier import search
            return search(args, old, get, emit)
        if args.cmd == "topics":
            return topics(args, old, get)
        if args.cmd == "locate":
            return locate(args, old, get)
        files = sorted(archive(old, get, check=args.cmd in ("history", "audit")),
                       key=lambda f: f["role"] != "working-source")
        if args.cmd == "history":
            main_rev = git("rev-parse", "main^{commit}").decode().strip()
            tips = [main_rev, git("rev-parse", "HEAD^{commit}").decode().strip()]
            refs = git("for-each-ref", "--format=%(objecttype) %(objectname) %(*objecttype) %(*objectname)")
            for ref in refs.decode().splitlines():
                values = ref.split()
                if values[0] == "commit":
                    tips.append(values[1])
                elif values[2:3] == ["commit"]:
                    tips.append(values[3])
            build(args.output, main_rev, tips, old, files, get)
        elif args.cmd == "compare":
            compare(files, args)
        elif args.cmd == "audit":
            from evidence import audit
            if args.by_source:
                files.extend(archived_extra(old, {f["path"] for f in files}, get))
            result = audit(old, files, get, args.unmapped, export=args.by_source)
            if args.by_source:
                for entry in result:
                    emit(entry)
            else:
                emit(result)
        else:
            find(args, old, files, get)


if __name__ == "__main__":
    main()
