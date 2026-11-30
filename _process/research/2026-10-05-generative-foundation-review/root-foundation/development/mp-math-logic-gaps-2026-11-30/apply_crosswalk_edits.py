#!/usr/bin/env python3
"""Apply row MP's crosswalk-edits.json to copies of the two crosswalk source files and check them.

usage: python3 -B apply_crosswalk_edits.py [--root DIR] [--out DIR] [--skip-optional] [--in-place]

--root  the repository whose theories/becoming/results/atlas/entries/ files are read (default: the
        repository holding this script).
--out   where the edited copies are written (default: a new temporary directory). Nothing under
        --root is written unless --in-place is given.
--skip-optional  leave out the edits marked optional.
--in-place  after every check passes, write the edited files back under --root (for the batch,
        once the records and home paragraphs the edits point to are installed).

Checks, in order; any failure stops before anything is written:
1. Both files parse, and json.dumps(indent=1, ensure_ascii=False) plus a newline gives their bytes
   back, so writing them changes only what the edits change.
2. Each edit, in the order n: for 'replace', the current value at path equals 'old' as JSON; for
   'append' and 'insert', the list at path has length 'old_length'.
3. Each edit converted from a raw-text edit ('raw') gives, applied alone to the original text (its
   old string must occur exactly once), the same JSON as the edit applied alone by path. Each
   edit converted from substring edits ('substring') turns 'old' into 'new' by those replacements.
4. The written copies parse again, and their sha256 is compared with the one the file records.
5. Records and anchors named in the new values are listed as present or still to be installed.
"""
import argparse
import copy
import glob
import hashlib
import json
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EDITS = os.path.join(HERE, "crosswalk-edits.json")


def dump(obj):
    return json.dumps(obj, indent=1, ensure_ascii=False) + "\n"


def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def entry(data, eid):
    hits = [e for e in data if e.get("id") == eid]
    if len(hits) != 1:
        raise KeyError(f"{eid}: {len(hits)} entries with this id")
    return hits[0]


def get(obj, path):
    for p in path:
        obj = obj[p]
    return obj


def apply_one(data, e):
    ent = entry(data, e["id"])
    if e["op"] == "replace":
        cur = get(ent, e["path"])
        if cur != e["old"]:
            raise ValueError(f"edit {e['n']} ({e['id']} {e['path']}): current value differs from old")
        parent = get(ent, e["path"][:-1])
        parent[e["path"][-1]] = copy.deepcopy(e["new"])
    elif e["op"] in ("append", "insert"):
        lst = get(ent, e["path"])
        if len(lst) != e["old_length"]:
            raise ValueError(f"edit {e['n']} ({e['id']} {e['path']}): length {len(lst)}, expected {e['old_length']}")
        items = copy.deepcopy(e["items"])
        if e["op"] == "append":
            lst.extend(items)
        else:
            lst[e["index"]:e["index"]] = items
    else:
        raise ValueError(f"edit {e['n']}: unknown op {e['op']}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.abspath(os.path.join(HERE, *[".."] * 6)))
    ap.add_argument("--out")
    ap.add_argument("--skip-optional", action="store_true")
    ap.add_argument("--in-place", action="store_true")
    args = ap.parse_args()

    doc = json.load(open(EDITS, encoding="utf-8"))
    files = doc["files"]
    raw = {f: open(os.path.join(args.root, f), encoding="utf-8").read() for f in files}
    data = {f: json.loads(raw[f]) for f in files}
    problems = []

    # 1. layout
    for f in files:
        if dump(data[f]) != raw[f]:
            problems.append(f"{f}: not in the indent-1 layout; writing it would change more than the edits")
        state = "matches" if sha(raw[f]) == doc["sha256_before"][f] else "DIFFERS from"
        print(f"{f}: sha256 {sha(raw[f])[:16]}…, {state} the base the edits were checked against")

    # 2. apply in order
    edits = [e for e in doc["edits"] if not (args.skip_optional and e.get("optional"))]
    state = copy.deepcopy(data)
    for e in edits:
        try:
            apply_one(state[e["file"]], e)
        except (KeyError, ValueError, IndexError, TypeError) as ex:
            problems.append(str(ex))

    # 3. conversions
    for e in doc["edits"]:
        f = e["file"]
        if "raw" in e:
            old, new = e["raw"]["old"], e["raw"]["new"]
            if raw[f].count(old) != 1:
                problems.append(f"edit {e['n']}: raw old occurs {raw[f].count(old)} times in {f}")
            else:
                by_text = json.loads(raw[f].replace(old, new, 1))
                by_path = copy.deepcopy(data[f])
                try:
                    apply_one(by_path, e)
                except (KeyError, ValueError) as ex:
                    problems.append(f"edit {e['n']} alone: {ex}")
                if by_text != by_path:
                    problems.append(f"edit {e['n']}: the raw-text form and the path form differ")
        if "substring" in e:
            s = e["old"]
            for sub in e["substring"]:
                if s.count(sub["old"]) != 1:
                    problems.append(f"edit {e['n']}: substring occurs {s.count(sub['old'])} times")
                s = s.replace(sub["old"], sub["new"], 1)
            if s != e["new"]:
                problems.append(f"edit {e['n']}: the substring replacements do not give new")

    if problems:
        print("FAILED:")
        for p in problems:
            print("  -", p)
        return 1

    # 4. write copies, parse again
    out = args.out or tempfile.mkdtemp(prefix="mp-crosswalk-")
    key = "sha256_after_without_optional" if args.skip_optional else "sha256_after_all"
    for f in files:
        text = dump(state[f])
        dest = os.path.join(out, f)
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        open(dest, "w", encoding="utf-8").write(text)
        json.loads(open(dest, encoding="utf-8").read())
        same = "matches" if sha(text) == doc[key][f] else "differs from"
        print(f"wrote {dest}: valid JSON, sha256 {sha(text)[:16]}…, {same} {key}")
    print(f"applied {len(edits)} of {len(doc['edits'])} edits in order; every old value and length matched")

    # 5. records and anchors named in the new values
    records_dir = os.path.join(args.root, "theories/becoming/results/records")
    drafts = {}
    for p in glob.glob(os.path.join(HERE, "lanes", "*", "record-draft*.json")):
        d = json.load(open(p, encoding="utf-8"))
        for r in d if isinstance(d, list) else [d]:
            drafts[r["id"]] = os.path.relpath(p, HERE)
    named, anchors = set(), set()

    def walk(v):
        if isinstance(v, dict):
            if isinstance(v.get("record"), str):
                named.add(v["record"])
            if isinstance(v.get("anchor"), str):
                anchors.add(v["anchor"])
            for x in v.values():
                walk(x)
        elif isinstance(v, list):
            for x in v:
                walk(x)

    for e in edits:
        walk(e.get("new"))
        walk(e.get("items"))
    pending = []
    for r in sorted(named):
        if os.path.exists(os.path.join(records_dir, r + ".json")):
            continue
        if r in drafts:
            pending.append(f"{r} (draft {drafts[r]})")
        else:
            problems.append(f"record {r}: neither installed nor drafted in this study")
    print(f"records named: {len(named)}; still to be installed by the batch: {len(pending)}")
    for p in pending:
        print("  -", p)
    missing_anchor = []
    for a in sorted(anchors):
        page, _, frag = a.partition("#")
        path = os.path.join(args.root, page)
        if not os.path.exists(path):
            problems.append(f"anchor page missing: {page}")
        elif frag and f'id="{frag}"' not in open(path, encoding="utf-8").read():
            missing_anchor.append(a)
    print(f"anchors named: {len(anchors)}; not yet in their page (the home paragraphs add them): {len(missing_anchor)}")
    for a in missing_anchor:
        print("  -", a)
    if problems:
        print("FAILED:")
        for p in problems:
            print("  -", p)
        return 1

    if args.in_place:
        for f in files:
            open(os.path.join(args.root, f), "w", encoding="utf-8").write(dump(state[f]))
        print("written in place under", args.root)
    return 0


if __name__ == "__main__":
    sys.exit(main())
