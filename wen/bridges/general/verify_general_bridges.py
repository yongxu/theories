#!/usr/bin/env python3
"""Verify the General `.gwen` <-> Dao bridges (stdlib only; safe under python3 -B -O).

Steps:
  1. Wen freshness: when cargo is available (and --no-regen is not given), run
     `daoli-wen-referee --example export_general_bridges -- --check` to ensure
     wen/bridges/general/export/GeneralCorpus.lean matches the referee's export byte-for-byte;
  2. Dao freshness: for every Dao module imported or named by the general bridges (and its
     `import Dao.*` closure), confirm the formal directory's source is byte-identical to this
     tree's formal/ source and its .olean is not older than its .lean;
  3. Compile GeneralCorpus.lean, Common.lean, and every bridge *.lean in wen/bridges/general/
     read-only in a temporary directory using `lake +<toolchain> env lean -DwarningAsError=true`;
  4. Fail on any Lean error/warning, any dirty `#print axioms`, any missing guard report,
     or any exported_as mismatch against WenCone.<law>.DaoliKernelV2Export.<law>;
  5. Write wen/bridges/general/general_bridges_ledger.json, or with --check compare against it.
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
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))
from formal.scripts.lean_source import dao_closure, dao_imports  # noqa: E402

EXPORT = HERE / "export" / "GeneralCorpus.lean"
LEDGER = HERE / "general_bridges_ledger.json"
COMMON = "Common"
CONE_NS = "WenCone"
INNER_NS = "DaoliKernelV2Export"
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
             "--git-common-dir"], cwd=REPO, capture_output=True, text=True, check=True
        ).stdout.strip()
        main_formal = Path(common).parent / "formal"
        if built(main_formal):
            return main_formal
    except (OSError, subprocess.CalledProcessError):
        pass
    return local


def check_lake_packages(formal):
    manifest = formal / "lake-manifest.json"
    if not manifest.exists():
        fail("no lake-manifest.json in " + str(formal))
    data = json.loads(manifest.read_text(encoding="utf-8"))
    pdir = formal / data.get("packagesDir", ".lake/packages")
    missing = [p["name"] for p in data.get("packages", []) if not (pdir / p["name"]).is_dir()]
    if missing:
        fail("packages missing under " + str(pdir) + ": " + ", ".join(missing))


def check_outputs(formal, toolchain, roots):
    targets = sorted(set(roots))
    if not targets:
        raise ValueError("no Dao import targets found")
    cmd = ["lake", "+" + toolchain, "--offline", "--no-build", "--no-cache", "--rehash", "build", *targets]
    if subprocess.run(cmd, cwd=formal, stdout=sys.stderr).returncode:
        raise ValueError("missing or stale Dao outputs. In formal/ run ./lakew build " + " ".join(targets))


def is_init_only(src: Path) -> bool:
    return not dao_imports(src.read_text(encoding="utf-8"))


def check_dao_fresh(formal, modules):
    """Returns (sha_map, temp_compile_modules). Modules missing an .olean in formal/ are
    allowed only when they are pure Init-only (zero Dao imports), in which case the verifier
    compiles them inside its temporary directory without touching formal/."""
    here = REPO / "formal"
    same_tree = here.resolve() == formal.resolve()
    out = {}
    missing_init_only = []
    for m in modules:
        rel = Path(*m.split(".")).with_suffix(".lean")
        src = formal / rel
        olean = formal / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
        if not same_tree:
            mine = here / rel
            if not mine.exists():
                fail("formal/" + str(rel) + " is missing in this tree")
            if mine.read_bytes() != src.read_bytes():
                fail("formal/" + str(rel) + " in this tree differs from " + str(src))
        if not olean.exists():
            if is_init_only(src):
                missing_init_only.append(m)
            else:
                fail("no compiled " + str(olean))
        elif olean.stat().st_mtime < src.stat().st_mtime:
            fail(str(olean) + " is older than its source: the Dao library is stale")
        out["formal/" + str(rel)] = sha256(src)
    return out, missing_init_only


def check_export_fresh():
    cargo = shutil.which("cargo")
    if not cargo:
        home_cargo = Path.home() / ".cargo" / "bin" / "cargo"
        if home_cargo.exists():
            cargo = str(home_cargo)
    if not cargo:
        return False, "NOT checked (cargo not found)"
    env = dict(os.environ)
    env.setdefault("CARGO_BUILD_JOBS", "2")
    env["PATH"] = str(Path(cargo).parent) + os.pathsep + env.get("PATH", "")
    cmd = [
        cargo, "run", "--quiet",
        "--manifest-path", str(REPO / "wen" / "Cargo.toml"),
        "-p", "daoli-wen-referee",
        "--example", "export_general_bridges",
        "--", "--check",
    ]
    r = subprocess.run(cmd, cwd=REPO, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
        fail("wen/bridges/general/export/GeneralCorpus.lean is stale or failed regeneration")
    return True, "checked (byte-identical to export_general_bridges)"


def lean_env(formal, toolchain):
    """Resolve `lean` executable and base `LEAN_PATH` from Lake without building anything."""
    r = subprocess.run(
        ["lake", "+" + toolchain, "env", "sh", "-c", "command -v lean && printf '%s' \"$LEAN_PATH\""],
        cwd=formal, capture_output=True, text=True,
    )
    if r.returncode != 0 or "\n" not in r.stdout:
        sys.stderr.write(r.stdout + r.stderr)
        fail("could not query lean environment from Lake")
    lean_bin, base_path = r.stdout.split("\n", 1)
    return lean_bin.strip(), base_path.strip()


def symlink_merge_dir(src_dir: Path, dst_dir: Path, expand_parts: set[Path]):
    """Read-only symlink overlay of src_dir into dst_dir, recursing only into expand_parts."""
    dst_dir.mkdir(parents=True, exist_ok=True)
    for entry in src_dir.iterdir():
        target = dst_dir / entry.name
        if target.exists() or target.is_symlink():
            continue
        if entry.is_dir() and entry in expand_parts:
            symlink_merge_dir(entry, target, expand_parts)
        else:
            target.symlink_to(entry)


def lean(formal, lean_bin, base_lean_path, root, module, report_dir, *, extra_paths=()):
    src = root / Path(*module.split(".")).with_suffix(".lean")
    olean = src.with_suffix(".olean")
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "1")
    parts = [str(p) for p in extra_paths] + [str(root)]
    if base_lean_path:
        parts.append(base_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(parts)
    env["WEN_GENERAL_BRIDGES_REPORT_DIR"] = str(report_dir)
    cmd = [
        lean_bin,
        "-DwarningAsError=true", "-R", str(root),
        "-o", str(olean), str(src),
    ]
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, cwd=formal, env=env, capture_output=True, text=True)
    except FileNotFoundError:
        fail("lean not found at " + lean_bin)
    print("lean " + module + ": %.1f s" % (time.monotonic() - t0), flush=True)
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


def export_cones(text):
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


def check_exported_as(rec, cones):
    law = rec["wen"]["name_en"]
    home = CONE_NS + "." + law
    expected = home + "." + INNER_NS + "." + law
    full = rec["wen"]["exported_as"]
    if home not in cones:
        fail(rec["id"] + ": export has no own cone " + home)
    if not cones[home] or cones[home][-1] != law:
        fail(rec["id"] + ": " + home + " does not end with theorem " + law)
    if full != expected:
        fail(rec["id"] + ": exported_as is " + full + ", expected " + expected)


def check_wen_source(rec):
    path = REPO / rec["wen"]["file"]
    if not path.exists():
        fail(rec["id"] + ": " + rec["wen"]["file"] + " not found")
    pair = rec["wen"]["name_zh"] + "|" + rec["wen"]["name_en"]
    if pair not in path.read_text(encoding="utf-8"):
        fail(rec["id"] + ": " + rec["wen"]["file"] + " does not contain " + pair)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--formal-dir")
    ap.add_argument("--no-regen", action="store_true", help="skip the cargo freshness check")
    ap.add_argument("--require-fresh", action="store_true",
                    help="fail when the export's freshness cannot be checked")
    ap.add_argument("--check", action="store_true", help="compare ledger instead of writing it")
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
    if not bridges:
        fail("no bridge *.lean files found under " + str(HERE))
    roots = set()
    for name in [COMMON] + bridges:
        roots.update(dao_imports((HERE / (name + ".lean")).read_text(encoding="utf-8")))

    tmp = Path(tempfile.mkdtemp(prefix="wen-general-bridges-"))
    try:
        if args.no_regen:
            fresh, freshness = False, "NOT checked (--no-regen)"
        else:
            fresh, freshness = check_export_fresh()
        print("export freshness: " + freshness)
        if args.require_fresh and not fresh:
            fail("--require-fresh: export freshness was not checked")

        export_text = EXPORT.read_text(encoding="utf-8")
        cones = export_cones(export_text)

        dao_sources, temp_dao_mods = check_dao_fresh(formal, dao_closure(formal, roots))
        built_roots = sorted(m for m in roots if m not in temp_dao_mods)
        try:
            if built_roots:
                check_outputs(formal, toolchain, built_roots)
        except ValueError as exc:
            fail(str(exc))
        print("Dao sources: " + str(len(dao_sources)) + " module(s) match this tree"
              + (" (" + str(len(temp_dao_mods)) + " Init-only compiled in tmp)" if temp_dao_mods else " and are compiled"))

        root = tmp / "root"
        pkg = root / "WenBridges" / "General"
        (pkg / "Export").mkdir(parents=True)
        shutil.copyfile(EXPORT, pkg / "Export" / "GeneralCorpus.lean")
        for name in [COMMON] + bridges:
            shutil.copyfile(HERE / (name + ".lean"), pkg / (name + ".lean"))
        reports = tmp / "reports"
        reports.mkdir()

        lean_bin, base_lean_path = lean_env(formal, toolchain)
        extra_paths = []
        if temp_dao_mods:
            # Build a read-only symlink overlay of formal's Dao .olean tree so Lean finds
            # both prebuilt Dao modules and temp-compiled Init-only Dao modules under one dir.
            overlay = tmp / "dao_overlay"
            formal_lean = formal / ".lake" / "build" / "lib" / "lean"
            expand = set()
            for mod in temp_dao_mods:
                cur = formal_lean
                for part in mod.split(".")[:-1]:
                    cur = cur / part
                    expand.add(cur)
            symlink_merge_dir(formal_lean / "Dao", overlay / "Dao", expand)
            for mod in sorted(temp_dao_mods):
                rel = Path(*mod.split(".")).with_suffix(".lean")
                dst = overlay / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(REPO / "formal" / rel, dst)
                lean(formal, lean_bin, base_lean_path, overlay, mod, reports)
                print("compiled Init-only Dao module in tmp overlay: " + mod)
            extra_paths.append(overlay)

        lean(formal, lean_bin, base_lean_path, root, "WenBridges.General.Export.GeneralCorpus", reports, extra_paths=extra_paths)
        print("compiled the general export")
        lean(formal, lean_bin, base_lean_path, root, "WenBridges.General." + COMMON, reports, extra_paths=extra_paths)
        print("compiled General.Common")

        records = []
        for name in bridges:
            out = lean(formal, lean_bin, base_lean_path, root, "WenBridges.General." + name, reports, extra_paths=extra_paths)
            clean = check_axiom_lines(name, out)
            if "guard passed" not in out:
                fail(name + ": the guard did not report")
            reps = sorted(reports.glob("*.json"))
            if not reps:
                fail(name + ": no report written")
            for rp in reps:
                rec = json.loads(rp.read_text(encoding="utf-8"))
                rp.unlink()
                rec["source"] = "wen/bridges/general/" + name + ".lean"
                rec["print_axioms_clean"] = len(clean)
                check_exported_as(rec, cones)
                check_wen_source(rec)
                dao_file = rec["dao"]["file"]
                if not dao_file.startswith("formal/"):
                    fail(rec["id"] + ": dao.file must be under formal/")
                dao_mod = dao_file[len("formal/"):-len(".lean")].replace("/", ".")
                extra_sources, _ = check_dao_fresh(formal, dao_closure(formal, [dao_mod]))
                dao_sources.update(extra_sources)
                rec["dao"]["source_sha256"] = dao_sources[dao_file]
                rec["export_sha256"] = sha256(EXPORT)
                direction = rec["correspondence"]["direction"]
                rec["status"] = (
                    "verified (grade " + rec["correspondence"]["grade"]
                    + ", " + rec["correspondence"]["relation"]
                    + "; direction " + direction + ")"
                )
                records.append(rec)
                print("bridge " + name + " / " + rec["id"] + ": " + rec["status"]
                      + " (" + str(len(rec["axioms"])) + " guarded decls #[] axioms)")

        records.sort(key=lambda r: r["id"])
        ledger = {
            "schema": "wen-general-bridges-ledger/v1",
            "note": "written by wen/bridges/general/verify_general_bridges.py",
            "export": {
                "path": "wen/bridges/general/export/GeneralCorpus.lean",
                "sha256": sha256(EXPORT),
                "cones": len(cones),
                "regenerate": "cargo run --quiet --manifest-path wen/Cargo.toml "
                              "-p daoli-wen-referee --example export_general_bridges",
            },
            "dao_sources_sha256": dict(sorted(dao_sources.items())),
            "dao_toolchain": toolchain,
            "bridges": records,
        }
        text = json.dumps(ledger, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        if args.check:
            if not LEDGER.exists() or LEDGER.read_text(encoding="utf-8") != text:
                fail("wen/bridges/general/general_bridges_ledger.json is out of date; rerun without --check")
            print("ledger: up to date")
        else:
            LEDGER.write_text(text, encoding="utf-8")
            print("ledger: wrote " + str(LEDGER.relative_to(REPO)))
        print("OK: " + str(len(records)) + " general bridge(s) verified across "
              + str(len(bridges)) + " bridge file(s)")
    finally:
        if args.keep_tmp:
            print("kept " + str(tmp))
        else:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        fail(str(exc))
