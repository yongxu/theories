#!/usr/bin/env python3
"""Row SR3 verifier: static hygiene, single-threaded (-j1) Lean 4.30.0-rc2 build, 0-axiom audit, and tamper suite."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
PACKAGE = "StructuralRecurrence"
RECEIPT_FILE = HERE / "structural-recurrence-verification.json"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"

SCOPE = (
    "StructuralRecurrence (Rows SR1-SR3, 0-axiom Init-only L1 constructive package): formalizes "
    "cross-carrier structural recurrence (DiverseReinstantiation), Becoming.Grammar bridges "
    "(shengsheng_yields_recurring_arising, seat_core_preserves_arising_and_ceasing, different_lives_via_yi), "
    "external-feeding and coupled-drawdown necessity via Becoming.Arising and Becoming.Continuation, "
    "concrete EmbodiedSystem/DynSystem dynamical vitality (DynamicalVitality: summaryLoopProc, "
    "refinedLoopProc, DynL0-DynL4, DynA1-DynA2, and eight zero-propext systems projecting via "
    ".toVitalityProfile), the decoupled partial-order VitalitySpectrum (ecological axis MeetsL0-MeetsL2 x "
    "agency axis MeetsA1-MeetsA2, software agent witness a2_without_l2_software_agent_witness, poset "
    "incomparability, L3 summary blindness vs L4 refined readout, and external Orientation), finite Type 0 "
    "countermodels W1/W2/W4/W5, FullPictureBridge unifying all five evaluative axes across both "
    "VitalityProfile and DynSystem (truth_not_entails_empirical_certification, closing Dynamical "
    "Feasibility Boundary, Is-Ought Non-Entailment dynL4_not_entails_towardLife / "
    "dynA2_not_entails_towardLife / dynL4_admits_clearEyed_extractor_witness, orthogonal "
    "collusive_agreement_not_entails_towardLife / dynCollusive_not_entails_external_renewal, "
    "reverse breaks, bounded local agency vs. unenclosed cross-scale unfolding via Becoming.Kernel.Diagonal "
    "(local_family_never_exhausts_unfolding, no_complete_internal_readout_of_nontrivial_domain, "
    "open_unfolding_constructive_witness, OpenDynamicalNexus, and "
    "dynamical_nexus_with_unfolding_not_entails_towardLife), the Four Structural Laws of the "
    "4x2 dynamical matrix (left_pole_only_depletes_or_blinds, bipolar_renewal_necessary_not_sufficient, "
    "stratified_poset_non_total_and_no_terminal_stage, cross_diagonal_no_exhaustive_certification_or_readout, and "
    "external_orientation_asymmetry_and_writeback_law), the NX2 Grand Unification welding Bipolar Persistence "
    "to the GenerativeViability two-wall feasibility cone (bipolarConeFeasible_iff_all_fibers_viable, "
    "bipolarCone_exact_reserve_threshold_iff, bipolarConeFeasible_excludes_both_walls, "
    "bipolarConeWeb_all_diverse_iff_cone_feasible, bipolarCone_sweet_spot_interior_and_recurrence, and "
    "bipolarCone_either_wall_breaks_all_carrier_recurrence), the NX5 cross-package unification embedding "
    "the two-wall cone as the exact zero-lag / zero-pooled slice of BipolarOpenTower.FourWallEnvelope "
    "(bipolarCone_iff_fourWall_zeroLag_zeroPooled, bipolarConeWeb_all_diverse_iff_fourWall_zeroLag_zeroPooled, "
    "fourWall_withinEnvelope_implies_bipolarCone_and_diverse, fourWall_strictly_refines_twoWall_via_lag_or_pooled, "
    "fourWall_cutAt_turnaround_controls_bipolarCone_recurrence, fourWall_late_turnaround_breaches_envelope), and RoleEquivalence (zeroRadius_vsim_bisim_iff_grammar_core, "
    "core_preserves_gfp_viability, twoWay_seat_core_is_intrinsic_role, zero-Quot.sound "
    "BoolEquiv/canonRep, constructive diverseReinstantiation_iff_unceasing_and_unfrozen, "
    "ContinuedClasses split/merge/reidentify bridges, and WhatLasts whole-role loops in time). "
    "Not proved and outside this package (Rule 2 limitations): empirical premise satisfaction on real "
    "ecosystems, biological lineages, or AI weights; eternal recurrence certification from finite logs "
    "(NEVER_CERTIFIED_BY_FINITE_LOGS); or derivation of normative obligations from dynamics or capability."
)

MODULES = [
    ("StructuralRecurrence.Core", "structural-recurrence/StructuralRecurrence/Core.lean"),
    ("StructuralRecurrence.DynamicalVitality", "structural-recurrence/StructuralRecurrence/DynamicalVitality.lean"),
    ("StructuralRecurrence.VitalitySpectrum", "structural-recurrence/StructuralRecurrence/VitalitySpectrum.lean"),
    ("StructuralRecurrence.Witnesses", "structural-recurrence/StructuralRecurrence/Witnesses.lean"),
    ("StructuralRecurrence.FullPictureBridge", "structural-recurrence/StructuralRecurrence/FullPictureBridge.lean"),
    ("StructuralRecurrence.RoleEquivalence", "structural-recurrence/StructuralRecurrence/RoleEquivalence.lean"),
    ("StructuralRecurrence", "structural-recurrence/StructuralRecurrence.lean"),
]

MARKET_WORDS = {
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "revenue", "tax", "taxes", "money",
    "dollar", "dollars", "pay", "pays", "paid", "paying", "payment",
}

FORBIDDEN_ENV_TOKENS = ("sorry", "admit")
AXIOM_DECL_RE = re.compile(r"^\s*(?:private\s+)?axiom\s+", re.M)
HEADER_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure)\s+([^\s:(\[{⦃]+)"
)
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*([A-Za-z0-9_.«»]*)")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.«»]+))?\s*$")
AXIOMS_OUT_RE = re.compile(r"^'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain_bin = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if toolchain_bin.is_file():
        return str(toolchain_bin)
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run([elan, "which", "lean"], capture_output=True, text=True, check=False)
        if res.returncode == 0 and res.stdout.strip():
            return res.stdout.strip()
    lean = shutil.which("lean")
    if lean:
        return lean
    raise RuntimeError("Could not locate Lean binary")


def find_becoming_olean_dir() -> Path:
    candidates: list[Path] = []
    local_lake = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
    candidates.append(local_lake)
    res = subprocess.run(
        ["git", "-C", str(LEAN_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0 and res.stdout.strip():
        common = Path(res.stdout.strip())
        if not common.is_absolute():
            common = (LEAN_ROOT / common).resolve()
        repo_main = common.parent
        candidates.append(
            repo_main
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / ".lake"
            / "build"
            / "lib"
            / "lean"
        )
    for cand in candidates:
        if (cand / "Becoming" / "Grammar.olean").is_file() and (cand / "Becoming" / "Continuation.olean").is_file():
            return cand
    raise RuntimeError("Could not locate precompiled Becoming .olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    bin_path = Path(lean_bin).resolve()
    cand = bin_path.parent.parent / "lib" / "lean"
    if cand.is_dir():
        return cand
    return None


def _strip_comments_lexical(text: str) -> str:
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return re.sub(r"--[^\n]*", " ", text)


def _discover_core_sources() -> dict[str, Path]:
    src_map: dict[str, Path] = {}
    src_roots = [
        LEAN_ROOT / "becoming",
        LEAN_ROOT / "generative-viability",
        LEAN_ROOT / "bipolar-open-tower",
        LEAN_ROOT / "deeper",
        LEAN_ROOT / "inquiry-root",
        LEAN_ROOT / "inquiry-root" / "sufficiency",
        LEAN_ROOT / "conditional",
        LEAN_ROOT,
    ]
    for root_dir in src_roots:
        if not root_dir.is_dir():
            continue
        for p in sorted(root_dir.rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            if root_dir == LEAN_ROOT and p.parent != LEAN_ROOT:
                continue
            rel = p.relative_to(root_dir)
            mod = ".".join(rel.with_suffix("").parts)
            src_map.setdefault(mod, p)
    return src_map


def prepare_becoming_deps(
    pkg_dir: Path,
    out_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    stdlib_dir: Path | None,
) -> list[str]:
    """Ensure all imported Becoming/core .olean deps in out_dir are fresh and consistent (-j1)."""
    repo_main_lean = becoming_oleans.parents[3]
    src_map = _discover_core_sources()
    own_mods = {m for m, _ in MODULES}
    deps: dict[str, list[str]] = {}

    def parse_deps(mod: str, src_override: Path | None = None) -> None:
        if mod in deps or mod.startswith(("Init", "Std", "Lean", "Mathlib")):
            return
        src = src_override or src_map.get(mod)
        if src is None or not src.is_file():
            deps[mod] = []
            return
        txt = _strip_comments_lexical(src.read_text(encoding="utf-8"))
        imps = [
            i.replace("«", "").replace("»", "")
            for i in re.findall(r"\bimport\s+(?:all\s+)?([\w.«»]+)", txt)
        ]
        deps[mod] = [i for i in imps if not i.startswith(("Init", "Std", "Lean", "Mathlib"))]
        for i in deps[mod]:
            parse_deps(i)

    for mod_name, rel_from_lean_root in MODULES:
        rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
        parse_deps(mod_name, pkg_dir / rel_in_pkg)
    parse_deps("Becoming.WhatLasts")

    modal_ol = becoming_oleans / "Becoming" / "Kernel" / "Modal.olean"
    cutoff = (modal_ol.stat().st_mtime - 600.0) if modal_ol.is_file() else 0.0
    need: dict[str, bool] = {}
    build_order: list[tuple[str, Path]] = []

    def compute_need(mod: str) -> bool:
        if mod in need:
            return need[mod]
        child_flags = [compute_need(d) for d in deps.get(mod, [])]
        if mod in own_mods:
            need[mod] = False
            return False
        ol = becoming_oleans / (mod.replace(".", "/") + ".olean")
        stale = not ol.is_file()
        if not stale and cutoff:
            if ol.stat().st_mtime < cutoff:
                stale = True
            elif mod in src_map:
                rel_path = src_map[mod].relative_to(LEAN_ROOT)
                main_src = repo_main_lean / rel_path
                if main_src.is_file() and ol.stat().st_mtime < main_src.stat().st_mtime:
                    stale = True
        res = stale or any(child_flags)
        need[mod] = res
        if res and mod in src_map:
            build_order.append((mod, src_map[mod]))
        return res

    for mod_name, _ in MODULES:
        compute_need(mod_name)
    compute_need("Becoming.WhatLasts")

    skip = {m for m, _ in build_order} | {"Becoming.PredicateIteration"}
    for ol in becoming_oleans.rglob("*.olean"):
        rel = ol.relative_to(becoming_oleans)
        mod = ".".join(rel.with_suffix("").parts)
        if mod in skip:
            continue
        target = out_dir / rel
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(ol)

    if not build_order:
        return []

    deps_cache = Path(tempfile.gettempdir()) / "sr3-becoming-deps-v1"
    deps_cache.mkdir(parents=True, exist_ok=True)
    path_parts = [str(out_dir)]
    if stdlib_dir is not None:
        path_parts.append(str(stdlib_dir))
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(path_parts)
    env["LEAN_NUM_THREADS"] = "1"

    errors: list[str] = []
    for mod, src in build_order:
        rel_ol = Path(mod.replace(".", "/") + ".olean")
        out_ol = out_dir / rel_ol
        out_ol.parent.mkdir(parents=True, exist_ok=True)
        cached_ol = deps_cache / rel_ol
        if cached_ol.is_file() and cached_ol.stat().st_mtime >= src.stat().st_mtime:
            if not out_ol.exists():
                out_ol.symlink_to(cached_ol)
            continue
        rel_src = Path(mod.replace(".", "/") + ".lean")
        dst_src = out_dir / rel_src
        dst_src.parent.mkdir(parents=True, exist_ok=True)
        dst_src.write_bytes(src.read_bytes())
        proc = subprocess.run(
            [lean_bin, "-o", str(rel_ol), str(rel_src)],
            cwd=str(out_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            errors.append(f"Prebuild dependency {mod} failed: {proc.stderr.strip() or proc.stdout.strip()}")
            break
        cached_ol.parent.mkdir(parents=True, exist_ok=True)
        cached_ol.write_bytes(out_ol.read_bytes())
    return errors


def scan_module(rel_path: str, text: str) -> dict:
    errors: list[str] = []
    if "AI-written" not in text[:1500]:
        errors.append(f"{rel_path}: missing AI-written provenance header")
    if PATH_LEAK in text:
        errors.append(f"{rel_path}: absolute home-directory path leak")
    for tok in FORBIDDEN_ENV_TOKENS:
        if re.search(rf"\b{tok}\b", text):
            errors.append(f"{rel_path}: forbidden token {tok!r}")
    if AXIOM_DECL_RE.search(text):
        errors.append(f"{rel_path}: forbidden axiom declaration")
    if re.search(r"@\[\s*implemented_by\b|\bextern\b", text):
        errors.append(f"{rel_path}: forbidden runtime attribute")
    if re.search(r"⟨\s*(?:True|False)\s*,", text) or re.search(r"\bextRenewed\s*:\s*Bool\b", text):
        errors.append(f"{rel_path}: forbidden synthetic Prop/Bool shell")

    header_imports: list[str] = []
    scope_stack: list[tuple[str, str]] = []
    authored: dict[str, str] = {}
    theorem_count = 0
    def_count = 0
    type_count = 0

    for line in text.splitlines():
        im = HEADER_IMPORT_RE.match(line)
        if im:
            header_imports.append(im.group(1))
            continue
        ns_m = SCOPE_OPEN_RE.match(line)
        if ns_m:
            scope_stack.append((ns_m.group(1), ns_m.group(2)))
            continue
        end_m = SCOPE_END_RE.match(line)
        if end_m and scope_stack:
            scope_stack.pop()
            continue
        dm = DECL_RE.match(line)
        if dm:
            kind, short = dm.group(1), dm.group(2)
            ns_parts = [name for skind, name in scope_stack if skind == "namespace" and name]
            full = ".".join([*ns_parts, short]) if ns_parts else short
            authored[full] = kind
            if kind in ("theorem", "lemma"):
                theorem_count += 1
            elif kind in ("def", "abbrev"):
                def_count += 1
            else:
                type_count += 1
            words = {w.lower() for w in re.findall(r"[A-Za-z]+", short)}
            bad_words = sorted(words & MARKET_WORDS)
            if bad_words:
                errors.append(f"{rel_path}: forbidden market words in {short}: {bad_words}")

    return {
        "errors": errors,
        "header_imports": header_imports,
        "authored": authored,
        "theorem_count": theorem_count,
        "def_count": def_count,
        "type_count": type_count,
    }


def compile_and_audit(pkg_dir: Path, lean_bin: str, becoming_oleans: Path, lean_path_extra: list[Path] | None = None) -> dict:
    errors: list[str] = []
    module_records: dict[str, dict] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0

    stdlib_dir = find_lean_stdlib_dir(lean_bin)
    with tempfile.TemporaryDirectory(prefix="sr2_lean_build_") as tmp:
        out_dir = Path(tmp)
        dep_errors = prepare_becoming_deps(pkg_dir, out_dir, lean_bin, becoming_oleans, stdlib_dir)
        errors.extend(dep_errors)

        path_parts = [str(out_dir)]
        if lean_path_extra:
            path_parts.extend(str(p) for p in lean_path_extra)
        if stdlib_dir is not None:
            path_parts.append(str(stdlib_dir))
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(path_parts)
        env["LEAN_NUM_THREADS"] = "1"

        all_authored: list[tuple[str, str, str]] = []
        for mod_name, rel_from_lean_root in MODULES:
            rel_in_pkg = rel_from_lean_root.split("/", 1)[1]
            src_path = pkg_dir / rel_in_pkg
            if not src_path.is_file():
                errors.append(f"Missing source file: {rel_from_lean_root}")
                continue
            text = src_path.read_text(encoding="utf-8")
            scan = scan_module(rel_from_lean_root, text)
            errors.extend(scan["errors"])
            digest = sha256(src_path)
            source_paths[mod_name] = rel_from_lean_root
            source_sha256[mod_name] = digest

            if not dep_errors:
                olean_out = out_dir / (mod_name.replace(".", "/") + ".olean")
                olean_out.parent.mkdir(parents=True, exist_ok=True)
                proc = subprocess.run(
                    [lean_bin, "-DwarningAsError=true", "-o", str(olean_out), str(src_path)],
                    cwd=str(pkg_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc.returncode != 0:
                    errors.append(
                        f"Lean compile failed for {mod_name}: {proc.stderr.strip() or proc.stdout.strip()}"
                    )
            for decl_name, kind in scan["authored"].items():
                all_authored.append((mod_name, decl_name, kind))

            module_records[mod_name] = {
                "file": rel_from_lean_root,
                "sha256": digest,
                "header_imports": scan["header_imports"],
                "authored": {},
                "authored_def_count": scan["def_count"],
                "authored_theorem_count": scan["theorem_count"],
                "authored_type_count": scan["type_count"],
                "union_axioms": [],
            }
            total_thms += scan["theorem_count"]
            total_defs += scan["def_count"]
            total_types += scan["type_count"]

        if not errors and all_authored:
            audit_file = out_dir / "_AxiomAudit.lean"
            audit_lines = ["import StructuralRecurrence", ""]
            for _, decl_name, _ in all_authored:
                audit_lines.append(f"#print axioms {decl_name}")
            audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")
            proc = subprocess.run(
                [lean_bin, "-DwarningAsError=false", str(audit_file)],
                cwd=str(pkg_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                errors.append(f"Axiom audit failed: {proc.stderr.strip() or proc.stdout.strip()}")
            else:
                parsed: dict[str, list[str]] = {}
                for line in (proc.stdout + "\n" + proc.stderr).splitlines():
                    m = AXIOMS_OUT_RE.match(line.strip())
                    if m:
                        name = m.group(1)
                        if m.group(2) == "does not depend on any axioms":
                            parsed[name] = []
                        else:
                            axs = [a.strip() for a in m.group(3).split(",") if a.strip()]
                            parsed[name] = axs
                for mod_name, decl_name, kind in all_authored:
                    if decl_name not in parsed:
                        errors.append(f"Missing #print axioms entry for {decl_name}")
                        continue
                    axs = parsed[decl_name]
                    if axs:
                        errors.append(f"{decl_name} depends on non-empty axioms {axs}")
                    module_records[mod_name]["authored"][decl_name] = {
                        "axioms": axs,
                        "kind": kind,
                    }

    return {
        "errors": errors,
        "modules": module_records,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "counts": {
            "theorem": total_thms,
            "def": total_defs,
            "type": total_types,
        },
    }


def run_tamper_suite(pkg_dir: Path, lean_bin: str, becoming_oleans: Path) -> dict[str, str]:
    tamper_mod_path = pkg_dir / "test_structural_recurrence_tampers.py"
    if not tamper_mod_path.is_file():
        return {"tamper_suite_present": "failed: missing test_structural_recurrence_tampers.py"}
    spec = importlib.util.spec_from_file_location("sr2_tampers", tamper_mod_path)
    if spec is None or spec.loader is None:
        return {"tamper_suite_load": "failed"}
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run_all_controls(pkg_dir=pkg_dir, lean_bin=lean_bin, becoming_oleans=becoming_oleans)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify StructuralRecurrence Lean package.")
    parser.add_argument("--with-tampers", action="store_true", help="Run negative tamper controls.")
    parser.add_argument("--check-only", action="store_true", help="Check existing receipt against disk hashes.")
    args = parser.parse_args()

    if args.check_only:
        if not RECEIPT_FILE.is_file():
            print("FAIL: missing verification receipt", file=sys.stderr)
            return 1
        data = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        for mod_name, rel in data.get("source_paths", {}).items():
            f = LEAN_ROOT / rel
            if not f.is_file() or sha256(f) != data.get("source_sha256", {}).get(mod_name):
                print(f"FAIL: stale or missing source {rel}", file=sys.stderr)
                return 1
        print(json.dumps({"status": data.get("status"), "counts": data.get("counts")}, indent=2))
        return 0 if data.get("status") == "passed" else 1

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    audit = compile_and_audit(HERE, lean_bin, becoming_oleans)
    if audit["errors"]:
        print(json.dumps({"status": "failed", "errors": audit["errors"]}, indent=2), file=sys.stderr)
        return 1

    tests_map: dict[str, str] = {"zero_axiom_audit": "passed", "compile_warning_as_error": "passed"}
    tampers_checked = False
    if args.with_tampers:
        tampers_checked = True
        tamper_results = run_tamper_suite(HERE, lean_bin, becoming_oleans)
        tests_map.update(tamper_results)
        bad = {k: v for k, v in tamper_results.items() if v != "passed"}
        if bad:
            print(json.dumps({"status": "failed", "tamper_failures": bad}, indent=2), file=sys.stderr)
            return 1

    checker_hashes = {
        "check_structural_recurrence.py": sha256(HERE / "check_structural_recurrence.py"),
    }
    tamper_script = HERE / "test_structural_recurrence_tampers.py"
    if tamper_script.is_file():
        checker_hashes["test_structural_recurrence_tampers.py"] = sha256(tamper_script)

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "row": "SR3",
        "status": "passed",
        "toolchain": TOOLCHAIN,
        "allowed_axioms": [],
        "zero_axiom_modules": [m for m, _ in MODULES],
        "scope": SCOPE,
        "tampers_checked": tampers_checked,
        "counts": audit["counts"],
        "modules": audit["modules"],
        "source_paths": audit["source_paths"],
        "source_sha256": audit["source_sha256"],
        "checker_files": checker_hashes,
        "tests": tests_map,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
    }
    RECEIPT_FILE.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": "passed",
        "counts": audit["counts"],
        "tampers_checked": tampers_checked,
        "tests": tests_map,
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
