#!/usr/bin/env python3
"""Verify the Wen <-> Dao bridges (standard library only; safe under python3 -B -O).

Steps:
  1. Wen freshness: when cargo is available (and --no-regen is not given), regenerate the native
     referee's Lean export and compare it byte for byte with wen/bridges/export/NativeCorpus.lean;
  2. Dao freshness: for every Dao module the bridges import or name (with its `import Dao.*`
     closure), the source in the formal directory compiled against must be byte-identical to this
     tree's formal/ source, and its .olean must not be older than its .lean;
  3. compile, in a temporary directory, the export to an .olean, then Common.lean and every bridge
     file against it and against the compiled Dao library of that formal directory (read-only,
     through `lake env lean -DwarningAsError=true`; nothing is built and nothing is written inside
     formal/);
  4. fail on any Lean error or warning, on any axiom printed by `#print axioms`, or when a bridge's
     guard (`WenBridges.Guard.run`) does not pass; check that each record's `exported_as` is the
     law's own cone by name (`WenCone.<law>.DaoliKernelV2Export.<law>`, a cone that ends with the
     law) and that the Wen source states the law with the recorded binder names;
  5. write wen/spec/bridges_ledger.json, or with --check compare it with what is committed.

Usage:
  python3 -B -O wen/bridges/verify_bridges.py [--formal-dir DIR] [--no-regen] [--require-fresh]
                                              [--update-export] [--check] [--keep-tmp]
The formal directory defaults to $WEN_BRIDGES_FORMAL_DIR, else <repo>/formal when it has a built
Dao library, else the formal/ of the main checkout that owns this worktree.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
EXPORT = HERE / "export" / "NativeCorpus.lean"
LEDGER = REPO / "wen" / "spec" / "bridges_ledger.json"
SPINE_EXTRACT = REPO / "docs" / "design" / "formal-spine-review" / "extract" / "stable-laws.json"
# Common is compiled first; every other *.lean here is a bridge.
COMMON = "Common"
LAKE_SIDE_EFFECT = re.compile(r"\b(Building|Downloading|Fetching|Compiling|Cloning|Updating)\b")


def fail(msg):
    print("FAIL: " + msg, file=sys.stderr)
    sys.exit(1)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def built(formal):
    return (formal / ".lake" / "build" / "lib" / "lean" / "Dao").is_dir()


def find_formal(arg):
    if arg:
        return Path(arg).resolve()
    env = os.environ.get("WEN_BRIDGES_FORMAL_DIR")
    if env:
        return Path(env).resolve()
    local = REPO / "formal"
    if built(local):
        return local
    try:
        common = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "rev-parse", "--path-format=absolute",
             "--git-common-dir"], cwd=REPO, capture_output=True, text=True, check=True).stdout.strip()
        main_formal = Path(common).parent / "formal"
        if built(main_formal):
            return main_formal
    except (OSError, subprocess.CalledProcessError):
        pass
    return local


def check_lake_packages(formal):
    """Every package of formal/lake-manifest.json must already be materialised, so that loading
    the workspace cannot clone or update anything inside formal/."""
    manifest = formal / "lake-manifest.json"
    if not manifest.exists():
        fail("no lake-manifest.json in " + str(formal))
    data = json.loads(manifest.read_text(encoding="utf-8"))
    pdir = formal / data.get("packagesDir", ".lake/packages")
    missing = [p["name"] for p in data.get("packages", []) if not (pdir / p["name"]).is_dir()]
    if missing:
        fail("packages missing under " + str(pdir) + ": " + ", ".join(missing)
             + " (lake would fetch them inside formal/; not running it)")


DAO_IMPORT = re.compile(r"^import\s+(Dao(?:\.\w+)+)\s*$", re.M)


def dao_closure(formal, roots):
    """The `import Dao.*` closure of the given modules, read from the sources in `formal`."""
    seen, todo = set(), list(roots)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        src = formal / Path(*m.split(".")).with_suffix(".lean")
        if not src.exists():
            fail("Dao module " + m + " not found under " + str(formal))
        todo.extend(DAO_IMPORT.findall(src.read_text(encoding="utf-8")))
    return sorted(seen)


def check_dao_fresh(formal, modules):
    """Sources compiled against = this tree's sources, and oleans not older than sources.
    Returns {relative source path: sha256}."""
    here = REPO / "formal"
    same_tree = here.resolve() == formal.resolve()
    out = {}
    for m in modules:
        rel = Path(*m.split(".")).with_suffix(".lean")
        src = formal / rel
        olean = formal / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
        if not same_tree:
            mine = here / rel
            if not mine.exists():
                fail("formal/" + str(rel) + " is missing in this tree")
            if mine.read_bytes() != src.read_bytes():
                fail("formal/" + str(rel) + " in this tree differs from " + str(src)
                     + ": the compiled Dao library is not this tree's. Pass --formal-dir to a "
                     "formal/ built from these sources.")
        if not olean.exists():
            fail("no compiled " + str(olean))
        if olean.stat().st_mtime < src.stat().st_mtime:
            fail(str(olean) + " is older than its source: the Dao library is stale")
        out["formal/" + str(rel)] = sha256(src)
    return out


def regenerate_export(out_path):
    env = dict(os.environ)
    env.setdefault("CARGO_BUILD_JOBS", "2")
    env.setdefault("RUSTFLAGS", "-D warnings")
    env["WEN_NATIVE_EXPORT_PATH"] = str(out_path)
    cmd = ["cargo", "test", "--manifest-path", str(REPO / "wen" / "Cargo.toml"),
           "-p", "daoli-wen-referee", "--test", "native_corpus_e2e"]
    print("regenerating the export: " + " ".join(cmd))
    r = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True)
    if r.returncode != 0 or not out_path.exists():
        sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
        fail("could not regenerate the native export (cargo test native_corpus_e2e failed)")


def lean(formal, toolchain, root, module, report_dir):
    src = root / Path(*module.split(".")).with_suffix(".lean")
    olean = src.with_suffix(".olean")
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "1")
    env["LEAN_PATH"] = str(root)  # lake env appends this to the formal/ library path
    env["WEN_BRIDGES_REPORT_DIR"] = str(report_dir)
    cmd = ["lake", "+" + toolchain, "env", "lean", "-DwarningAsError=true", "-R", str(root),
           "-o", str(olean), str(src)]
    try:
        r = subprocess.run(cmd, cwd=formal, env=env, capture_output=True, text=True)
    except FileNotFoundError:
        fail("lake not found (install elan, or put lake on PATH)")
    out = r.stdout + r.stderr
    if LAKE_SIDE_EFFECT.search(out):
        sys.stderr.write(out[-4000:])
        fail("lake started building or downloading in " + str(formal) + "; stopped")
    if r.returncode != 0 or re.search(r"(^|:\d+:\d+: )(error|warning)", out, re.M):
        sys.stderr.write(out[-8000:])
        fail("Lean rejected " + module)
    return out


def check_axiom_lines(module, out):
    clean = re.findall(r"^'([^']+)' does not depend on any axioms$", out, re.M)
    dirty = re.findall(r"^'([^']+)' depends on axioms: (.*)$", out, re.M)
    if dirty:
        fail(module + ": " + "; ".join(n + " depends on " + a for n, a in dirty))
    return clean


CONE_NS = "WenCone"
INNER_NS = "DaoliKernelV2Export"


def export_cones(text):
    """{top-level export namespace: names of its theorems in order (inner namespace stripped)}."""
    out, ns = {}, None
    for line in text.splitlines():
        m = re.match(r"^namespace (\S+)$", line)
        if m and ns is None:
            ns = m.group(1)
            out.setdefault(ns, [])
            continue
        if ns is not None and line == "end " + ns:
            ns = None
            continue
        m = re.match(r"^theorem (\S+?)(?:\.\{[^}]*\})? :", line)
        if m and ns is not None:
            out[ns].append(m.group(1))
    return out


def check_exported_as(rec, export_text):
    """The recorded export name is the law's own cone, by name: the referee puts the cone of the
    law `L` into `WenCone.L`, and that cone ends with `L` itself. Copies of `L` inside other laws'
    cones are named after those laws, so they cannot be mistaken for it."""
    law = rec["wen"]["name_en"]
    home = CONE_NS + "." + law
    expected = home + "." + INNER_NS + "." + law
    full = rec["wen"]["exported_as"]
    cones = export_cones(export_text)
    copies = sorted(ns for ns, thms in cones.items() if law in thms and ns != home)
    if home not in cones:
        fail(rec["id"] + ": the export has no cone " + home + " (the law's own cone)"
             + ("; the law occurs only inside " + ", ".join(copies) if copies else "")
             + ". Either the referee no longer exports it on its own (it is declared by an earlier"
             " cone) or its English name is not the Lean name the referee gave it")
    if not cones[home] or cones[home][-1] != law:
        fail(rec["id"] + ": " + home + " does not end with the theorem " + law)
    if full != expected:
        fail(rec["id"] + ": exported_as is " + full + ", the law's own cone is " + expected
             + "; update the bridge's namespace")


def check_wen_source(rec):
    """The Wen source states the law under the recorded name pair, with the recorded binder names
    (carriers and premises, in order)."""
    zh, en = rec["wen"]["name_zh"], rec["wen"]["name_en"]
    pair = zh + "|" + en
    for key in ("file", "wen_core_file"):
        path = REPO / rec["wen"][key]
        if not path.exists():
            fail(rec["id"] + ": " + rec["wen"][key] + " not found")
        if pair not in path.read_text(encoding="utf-8"):
            fail(rec["id"] + ": " + rec["wen"][key] + " does not contain " + pair)
    text = (REPO / rec["wen"]["file"]).read_text(encoding="utf-8")
    start = text.index(pair)
    end = text.find("]) :", start)
    if end < 0:
        fail(rec["id"] + ": cannot read the telescope of " + pair + " in " + rec["wen"]["file"])
    names = re.findall(r"\[(\S+) :", text[start:end + 1])
    recorded = [e["wen"]["name"] for e in sorted(rec["entries"], key=lambda e: e["wen"]["index"])
                if e["sort"] != "conclusion"]
    if names != recorded:
        fail(rec["id"] + ": Wen binder names in " + rec["wen"]["file"] + " are " + str(names)
             + ", the bridge records " + str(recorded))


def spine_reading(dao_name):
    if not SPINE_EXTRACT.exists():
        print("spine extract: " + str(SPINE_EXTRACT.relative_to(REPO)) + " not found; not compared")
        return None
    data = json.loads(SPINE_EXTRACT.read_text(encoding="utf-8"))
    for law in data.get("laws", []):
        if law.get("name") == dao_name and law.get("kind") == "theorem":
            unused = [t["name"] for t in law["telescope"]
                      if t["sort"] == "premise" and t["status"] == "unused"]
            leaves = [(c["path"], sorted(c["premises_used"])) for c in law["conjuncts"]]
            return unused, leaves
    print("spine extract: no record for " + dao_name + "; not compared")
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--formal-dir")
    ap.add_argument("--no-regen", action="store_true", help="skip the cargo freshness check")
    ap.add_argument("--require-fresh", action="store_true",
                    help="fail when the export's freshness cannot be checked (for gates)")
    ap.add_argument("--update-export", action="store_true",
                    help="copy a regenerated export over the committed one instead of failing")
    ap.add_argument("--check", action="store_true", help="compare the ledger instead of writing it")
    ap.add_argument("--keep-tmp", action="store_true")
    args = ap.parse_args()

    if not EXPORT.exists():
        fail("missing " + str(EXPORT.relative_to(REPO)))
    formal = find_formal(args.formal_dir)
    if not built(formal):
        fail("no compiled Dao library under " + str(formal) + "/.lake/build (pass --formal-dir)")
    toolchain = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
    print("compiling against: " + str(formal) + " (" + toolchain + ")"
          + ("" if formal.resolve() == (REPO / "formal").resolve()
             else "; sources compared with " + str(REPO / "formal")))
    check_lake_packages(formal)

    bridges = sorted(p.stem for p in HERE.glob("*.lean") if p.stem != COMMON)
    roots = set()
    for name in [COMMON] + bridges:
        roots.update(DAO_IMPORT.findall((HERE / (name + ".lean")).read_text(encoding="utf-8")))

    tmp = Path(tempfile.mkdtemp(prefix="wen-bridges-"))
    try:
        # 1. Wen freshness
        fresh = False
        freshness = "NOT checked (cargo not found)"
        if args.no_regen:
            freshness = "NOT checked (--no-regen)"
        elif shutil.which("cargo"):
            regen = tmp / "regen.lean"
            regenerate_export(regen)
            if regen.read_bytes() != EXPORT.read_bytes():
                if args.update_export:
                    shutil.copyfile(regen, EXPORT)
                    print("export updated from the referee")
                else:
                    fail("wen/bridges/export/NativeCorpus.lean is stale: the referee's export differs "
                         "byte for byte. Rerun with --update-export, then re-check every bridge.")
            fresh = True
            freshness = "checked (byte-identical to the referee's export)"
        print("export freshness: " + freshness)
        if args.require_fresh and not fresh:
            fail("--require-fresh: the export's freshness was not checked")
        export_text = EXPORT.read_text(encoding="utf-8")

        # 2. Dao freshness (modules imported by the bridges; the records' files are added below)
        dao_sources = check_dao_fresh(formal, dao_closure(formal, roots))
        print("Dao sources: " + str(len(dao_sources)) + " module(s) match this tree and are compiled")

        # 3. compile
        root = tmp / "root"
        pkg = root / "WenBridges"
        (pkg / "Export").mkdir(parents=True)
        shutil.copyfile(EXPORT, pkg / "Export" / "NativeCorpus.lean")
        for name in [COMMON] + bridges:
            shutil.copyfile(HERE / (name + ".lean"), pkg / (name + ".lean"))
        reports = tmp / "reports"
        reports.mkdir()
        lean(formal, toolchain, root, "WenBridges.Export.NativeCorpus", reports)
        print("compiled the export")
        lean(formal, toolchain, root, "WenBridges." + COMMON, reports)
        print("compiled Common")

        records = []
        for name in bridges:
            out = lean(formal, toolchain, root, "WenBridges." + name, reports)
            clean = check_axiom_lines(name, out)
            if "guard passed" not in out:
                fail(name + ": the guard did not report")
            reps = sorted(reports.glob("*.json"))
            if not reps:
                fail(name + ": no report written")
            for rp in reps:
                rec = json.loads(rp.read_text(encoding="utf-8"))
                rp.unlink()
                rec["source"] = "wen/bridges/" + name + ".lean"
                rec["print_axioms_clean"] = len(clean)
                # 4. the record against the export and the Wen and Dao sources
                check_exported_as(rec, export_text)
                check_wen_source(rec)
                dao_file = rec["dao"]["file"]
                if not dao_file.startswith("formal/"):
                    fail(rec["id"] + ": dao.file must be a path under formal/")
                dao_mod = dao_file[len("formal/"):-len(".lean")].replace("/", ".")
                dao_sources.update(check_dao_fresh(formal, dao_closure(formal, [dao_mod])))
                rec["dao"]["source_sha256"] = dao_sources[dao_file]
                rec["export_sha256"] = sha256(EXPORT)
                # the Dao-side reading must also match the spine line's extract (same proof, two
                # readers: a mismatch is a bug in one of them, so it fails)
                spine = spine_reading(rec["dao"]["name"])
                ucc = rec["usage_cross_check"]
                if spine is None:
                    ucc["spine_extract_agrees"] = None
                else:
                    s_unused, s_leaves = spine
                    mine = [(l["dao_path"], sorted(l["dao_premises_used"]))
                            for l in ucc["leaves"] if l["dao_path"] is not None]
                    ucc["spine_extract_agrees"] = (sorted(s_unused) == sorted(ucc["dao_unused_premises"])
                                                   and s_leaves == mine)
                    if not ucc["spine_extract_agrees"]:
                        fail(name + ": the Dao reading differs from " + str(SPINE_EXTRACT.relative_to(REPO)))
                rec["status"] = "verified" if ucc["agree"] else "verified; usage differs"
                records.append(rec)
                print("bridge " + name + ": " + rec["status"] + " (" + str(len(clean))
                      + " #print axioms lines clean)")

        ledger = {
            "schema": "wen-bridges-ledger/v2",
            "note": "written by wen/bridges/verify_bridges.py; see wen/bridges/README.md",
            "export": {
                "path": "wen/bridges/export/NativeCorpus.lean",
                "sha256": sha256(EXPORT),
                "regenerate": "WEN_NATIVE_EXPORT_PATH=<abs path> cargo test --manifest-path wen/Cargo.toml "
                              "-p daoli-wen-referee --test native_corpus_e2e",
            },
            "dao_sources_sha256": dict(sorted(dao_sources.items())),
            "dao_toolchain": toolchain,
            "bridges": records,
        }
        text = json.dumps(ledger, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        if args.check:
            if not LEDGER.exists() or LEDGER.read_text(encoding="utf-8") != text:
                fail("wen/spec/bridges_ledger.json is out of date; rerun without --check")
            print("ledger: up to date")
        else:
            LEDGER.write_text(text, encoding="utf-8")
            print("ledger: wrote " + str(LEDGER.relative_to(REPO)))
        tail = "" if fresh else ", export freshness " + freshness
        print("OK: " + str(len(records)) + " bridge(s) verified" + tail)
    finally:
        if args.keep_tmp:
            print("kept " + str(tmp))
        else:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
