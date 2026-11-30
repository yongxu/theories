#!/usr/bin/env python3
"""Apply row MP2's crosswalk-edits.json to copies of the two crosswalk source files and check them.

usage: python3 -B apply_crosswalk_edits.py [--root DIR] [--out DIR] [--in-place]

--root      the repository whose theories/becoming/results/atlas/entries/ files are read (default: the
            repository holding this script).
--out       where the edited copies are written (default: a new temporary directory). Nothing under
            --root is written unless --in-place is given.
--in-place  after every check passes, write the edited files back under --root (for the batch, once the
            records and home paragraphs the edits point to are installed).

Checks, in order; any failure stops before anything is written:
1. Both files parse, and json.dumps(indent=1, ensure_ascii=False) plus a newline gives their bytes back,
   so writing them changes only what the edits change; their sha256 is the one this file records.
2. Each edit, in the order n: for 'replace', the current value at path equals 'old' as JSON; for 'append',
   the list at path has length 'old_length'.
3. The edited copies parse again, and their sha256 is the one this file records.
"""
import argparse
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.normpath(os.path.join(HERE, *[".."] * 6)))
    ap.add_argument("--out")
    ap.add_argument("--in-place", action="store_true")
    args = ap.parse_args()
    spec = json.load(open(EDITS, encoding="utf-8"))
    data = {}
    for rel in spec["files"]:
        raw = open(os.path.join(args.root, rel), encoding="utf-8").read()
        obj = json.loads(raw)
        if dump(obj) != raw:
            sys.exit(f"{rel}: does not round-trip")
        if sha(raw) != spec["sha256_before"][rel]:
            sys.exit(f"{rel}: bytes differ from those the edits were checked against")
        data[rel] = obj
    for e in spec["edits"]:
        entries = [x for x in data[e["file"]] if x.get("id") == e["id"]]
        if len(entries) != 1:
            sys.exit(f"edit {e['n']}: entry {e['id']} found {len(entries)} times")
        node = entries[0]
        for key in e["path"][:-1]:
            node = node[key]
        last = e["path"][-1]
        if e["op"] == "replace":
            if node[last] != e["old"]:
                sys.exit(f"edit {e['n']}: the value at {e['id']} {e['path']} is not the recorded old value")
            node[last] = e["new"]
        elif e["op"] == "append":
            if len(node[last]) != e["old_length"]:
                sys.exit(f"edit {e['n']}: the list at {e['id']} {e['path']} has length {len(node[last])}")
            node[last].extend(e["items"])
        else:
            sys.exit(f"edit {e['n']}: unknown op {e['op']}")
    out = args.out or tempfile.mkdtemp(prefix="mp2-crosswalk-")
    results = {}
    for rel, obj in data.items():
        text = dump(obj)
        json.loads(text)
        results[rel] = text
        got = sha(text)
        want = spec["sha256_after_all"].get(rel)
        print(f"{rel}: sha256 after {got}" + ("" if want is None else (" (as recorded)" if want == got else " (NOT as recorded)")))
        if want is not None and want != got:
            sys.exit("result differs from the recorded one")
    for rel, text in results.items():
        target = os.path.join(args.root if args.in_place else out, rel)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        open(target, "w", encoding="utf-8").write(text)
    print(f"{len(spec['edits'])} edits applied; written " + ("in place" if args.in_place else f"to copies under {out}"))


if __name__ == "__main__":
    main()
