#!/usr/bin/env python3
"""Row LD2 verifier: static hygiene, single-threaded (-j1) Lean 4.30.0-rc2 build, 0-axiom audit, and tamper suite."""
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
PACKAGE = "DiscoveryAndPhaseOperators"
ROW_ID = "LD2"
RECEIPT_FILE = HERE / "discovery-and-phase-operators-verification.json"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
PATH_LEAK = "/" + "Users" + "/"

SCOPE = (
    "DiscoveryAndPhaseOperators (Row LD2, 0-axiom Init-only L1 constructive package): formalizes "
    "two high-leverage Chinese operator clusters identified beyond LD1 (如): Route A (疑·试·竟·虽/却) "
    "and Route B (未·待·渐·顿·兆·迹), together with their coupled synthesis across three modules "
    "importing only Init and Becoming.Kernel.*: "
    "(1) DiscoveryLoop (Route A): ThreeValuedReading and Doubtful fiber-split stance distinct from "
    "negation (doubt_is_not_negation), premature closure refutation (premature_closure_refutes_sound_cert) "
    "vs sound suspension (suspension_preserves_settled_safety), bounded informative probing "
    "(bounded_probe_resolves_doubt_within_headroom) bounded by probe_headroom_wall and contrasted with "
    "uninformative_probe_drains_without_resolving, concessive non-monotonic override (DefeasibleRule, "
    "monotonic_implication_breaks_under_exception, concessive_override_consistent_and_separates), "
    "surprise-driven rule refinement and rank stabilization (surprise_triggers_rule_refinement, "
    "discovery_cycle_stabilizes_within_rank), self-oracle diagonal obstruction "
    "(discovery_self_oracle_diagonal_obstruction), plus finite-prefix non-certification "
    "(finite_trials_never_certify_no_surprise) and ParamIndep evaluative independence "
    "(discovery_dynamics_not_entails_normative); "
    "(2) PhaseArrow (Route B): open temporal negation NotYetAt (notYet_antitone, "
    "notYet_strictly_weaker_than_never), gated wait horizon (gated_wait_succeeds_before_depletion vs "
    "late_readiness_breaches_wait_horizon), gradual accumulation vs threshold collapse "
    "(gradual_accumulation_invariant_below_threshold, abrupt_phase_flip_at_threshold), precursor intervention "
    "(precursor_window_enables_intervention vs missing_precursor_or_insufficient_lead_collapses), "
    "monotonic trace hysteresis (scar_monotone_along_reach, surface_restoration_does_not_erase_trace), "
    "plus calm_prefix_never_certifies_no_phase_flip and phase_arrow_dynamics_not_entails_normative; "
    "(3) CoupledEngine (Route A x Route B): precursor-triggered pre-flip doubt "
    "(precursor_triggers_doubt_before_flip), proactive scar-free survival "
    "(proactive_probe_avoids_scar_and_survives) vs reactive scarred learning "
    "(reactive_surprise_refines_with_irreversible_scar, proactive_vs_reactive_scar_separation), "
    "competing-clocks lead-time wall (probe_delay_beyond_lead_forces_scar), plus "
    "coupled_finite_calm_never_certifies_safety and coupled_engine_not_entails_normative. "
    "Not proved and outside this package (Rule 2 limitations): empirical correspondence between "
    "discrete discovery/phase models and continuous non-convex neural grokking trajectories, "
    "historical Chinese philology, or deployed LLM logs; eternal absence of surprise or phase collapse "
    "from finite observation prefixes (NEVER_CERTIFIED_BY_FINITE_LOGS); or deriving normative values "
    "from dynamical viability."
)

MODULES = [
    (
        "DiscoveryAndPhaseOperators.DiscoveryLoop",
        "discovery-and-phase-operators/DiscoveryAndPhaseOperators/DiscoveryLoop.lean",
    ),
    (
        "DiscoveryAndPhaseOperators.PhaseArrow",
        "discovery-and-phase-operators/DiscoveryAndPhaseOperators/PhaseArrow.lean",
    ),
    (
        "DiscoveryAndPhaseOperators.CoupledEngine",
        "discovery-and-phase-operators/DiscoveryAndPhaseOperators/CoupledEngine.lean",
    ),
    ("DiscoveryAndPhaseOperators", "discovery-and-phase-operators/DiscoveryAndPhaseOperators.lean"),
]

ALLOWED_IMPORTS = frozenset({
    "Init",
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.Diagonal",
    "DiscoveryAndPhaseOperators.DiscoveryLoop",
    "DiscoveryAndPhaseOperators.PhaseArrow",
    "DiscoveryAndPhaseOperators.CoupledEngine",
})

REQUIRED_HEADLINE_THEOREMS = (
    "DiscoveryAndPhaseOperators.DiscoveryLoop.doubt_is_not_negation",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.premature_closure_refutes_sound_cert",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.suspension_preserves_settled_safety",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.bounded_probe_resolves_doubt_within_headroom",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.probe_headroom_wall",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.uninformative_probe_drains_without_resolving",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.monotonic_implication_breaks_under_exception",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.concessive_override_consistent_and_separates",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.surprise_triggers_rule_refinement",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.discovery_cycle_stabilizes_within_rank",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.discovery_self_oracle_diagonal_obstruction",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.finite_trials_never_certify_no_surprise",
    "DiscoveryAndPhaseOperators.DiscoveryLoop.discovery_dynamics_not_entails_normative",
    "DiscoveryAndPhaseOperators.PhaseArrow.notYet_strictly_weaker_than_never",
    "DiscoveryAndPhaseOperators.PhaseArrow.gated_wait_succeeds_before_depletion",
    "DiscoveryAndPhaseOperators.PhaseArrow.late_readiness_breaches_wait_horizon",
    "DiscoveryAndPhaseOperators.PhaseArrow.gradual_accumulation_invariant_below_threshold",
    "DiscoveryAndPhaseOperators.PhaseArrow.abrupt_phase_flip_at_threshold",
    "DiscoveryAndPhaseOperators.PhaseArrow.precursor_window_enables_intervention",
    "DiscoveryAndPhaseOperators.PhaseArrow.missing_precursor_or_insufficient_lead_collapses",
    "DiscoveryAndPhaseOperators.PhaseArrow.scar_monotone_along_reach",
    "DiscoveryAndPhaseOperators.PhaseArrow.surface_restoration_does_not_erase_trace",
    "DiscoveryAndPhaseOperators.PhaseArrow.calm_prefix_never_certifies_no_phase_flip",
    "DiscoveryAndPhaseOperators.PhaseArrow.phase_arrow_dynamics_not_entails_normative",
    "DiscoveryAndPhaseOperators.CoupledEngine.precursor_triggers_doubt_before_flip",
    "DiscoveryAndPhaseOperators.CoupledEngine.proactive_probe_avoids_scar_and_survives",
    "DiscoveryAndPhaseOperators.CoupledEngine.reactive_surprise_refines_with_irreversible_scar",
    "DiscoveryAndPhaseOperators.CoupledEngine.proactive_vs_reactive_scar_separation",
    "DiscoveryAndPhaseOperators.CoupledEngine.probe_delay_beyond_lead_forces_scar",
    "DiscoveryAndPhaseOperators.CoupledEngine.coupled_finite_calm_never_certifies_safety",
    "DiscoveryAndPhaseOperators.CoupledEngine.coupled_engine_not_entails_normative",
)

MARKET_WORDS = frozenset({
    "cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging",
    "budget", "budgets", "budgeted", "price", "prices", "priced", "pricing",
    "market", "markets", "profit", "profits", "revenue", "tax", "taxes", "money",
    "dollar", "dollars", "pay", "pays", "paid", "paying", "payment",
})

FORBIDDEN_ENV_TOKENS = ("sorry", "admit", "native_decide", "private", "unsafe", "partial", "opaque")
AXIOM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.M)
HEADER_IMPORT_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.]+)\s*$")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure)\s+([^\s:(\[{⦃]+)"
)
SCOPE_OPEN_RE = re.compile(r"^\s*(?:noncomputable\s+)?(namespace|section)\b\s*([A-Za-z0-9_.«»]*)")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.«»]+))?\s*$")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_receipt_sha256(receipt: dict) -> str:
    payload = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
    encoded = json.dumps(payload, indent=2, sort_keys=True).encode("utf-8") + b"\n"
    return hashlib.sha256(encoded).hexdigest()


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
        if (
            (cand / "Becoming" / "Kernel" / "Modal.olean").is_file()
            and (cand / "Becoming" / "Kernel" / "Enriched.olean").is_file()
            and (cand / "Becoming" / "Kernel" / "Diagonal.olean").is_file()
        ):
            return cand
    raise RuntimeError("Could not locate precompiled Becoming/Kernel/*.olean directory")


def find_lean_stdlib_dir(lean_bin: str) -> Path | None:
    bin_path = Path(lean_bin).resolve()
    cand = bin_path.parent.parent / "lib" / "lean"
    if cand.is_dir():
        return cand
    return None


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
    if re.search(r"@\[\s*implemented_by\b|\bextern\b|debug\.skipKernelTC", text):
        errors.append(f"{rel_path}: forbidden runtime attribute or kernel bypass")

    all_words = {w.lower() for w in re.findall(r"[A-Za-z]+", text)}
    bad_market = sorted(all_words & MARKET_WORDS)
    if bad_market:
        errors.append(f"{rel_path}: forbidden MARKET_WORDS in source/comments: {bad_market}")

    header_imports: list[str] = []
    scope_stack: list[tuple[str, str]] = []
    authored: dict[str, str] = {}
    theorem_count = 0
    def_count = 0
    type_count = 0

    for line in text.splitlines():
        im = HEADER_IMPORT_RE.match(line)
        if im:
            imp = im.group(1)
            header_imports.append(imp)
            if imp not in ALLOWED_IMPORTS:
                errors.append(f"{rel_path}: disallowed import {imp!r}")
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
            if "firewall" in short.lower():
                errors.append(f"{rel_path}: forbidden 'firewall' identifier in declaration {short!r}")
            ns_parts = [name for skind, name in scope_stack if skind == "namespace" and name]
            full = ".".join([*ns_parts, short]) if ns_parts else short
            authored[full] = kind
            if kind in ("theorem", "lemma"):
                theorem_count += 1
            elif kind in ("def", "abbrev"):
                def_count += 1
            else:
                type_count += 1

    return {
        "errors": errors,
        "header_imports": header_imports,
        "authored": authored,
        "theorem_count": theorem_count,
        "def_count": def_count,
        "type_count": type_count,
    }


def compile_and_audit(
    pkg_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    lean_path_extra: list[Path] | None = None,
) -> dict:
    errors: list[str] = []
    module_records: dict[str, dict] = {}
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0
    total_types = 0
    total_constants = 0

    stdlib_dir = find_lean_stdlib_dir(lean_bin)
    with tempfile.TemporaryDirectory(prefix="ld2_lean_build_") as tmp:
        out_dir = Path(tmp)
        path_parts = [str(out_dir), str(becoming_oleans)]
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
                "kernel_constant_count": 0,
                "union_axioms": [],
            }
            total_thms += scan["theorem_count"]
            total_defs += scan["def_count"]
            total_types += scan["type_count"]

        if not errors and all_authored:
            mod_list_lean = ", ".join(f"`{m}" for m, _ in MODULES)
            audit_driver = f"""import Lean
import DiscoveryAndPhaseOperators
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := #[{mod_list_lean}]
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "missing module {{mod}}"
    for (n, cinfo) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        let axs ← liftCoreM <| Lean.collectAxioms n
        let isThm := cinfo matches .thmInfo _
        let row := Json.mkObj [
          ("module", toJson mod.toString),
          ("name", toJson n.toString),
          ("is_theorem", toJson isThm),
          ("is_unsafe", toJson cinfo.isUnsafe),
          ("axioms", toJson (axs.toList.map Name.toString))
        ]
        IO.println ("ENV_ROW " ++ row.compress)
  IO.println "ENV_AUDIT_DONE"
"""
            proc = subprocess.run(
                [lean_bin, "-DwarningAsError=true", "--stdin"],
                input=audit_driver,
                cwd=str(pkg_dir),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0 or "ENV_AUDIT_DONE" not in proc.stdout:
                errors.append(
                    f"Kernel environment audit failed: {proc.stderr.strip() or proc.stdout.strip()}"
                )
            else:
                parsed: dict[str, dict] = {}
                per_mod_counts: dict[str, int] = {m: 0 for m, _ in MODULES}
                for line in proc.stdout.splitlines():
                    if line.startswith("ENV_ROW "):
                        row = json.loads(line[len("ENV_ROW "):])
                        name = row["name"]
                        mod = row["module"]
                        per_mod_counts[mod] = per_mod_counts.get(mod, 0) + 1
                        total_constants += 1
                        if row["is_unsafe"]:
                            errors.append(f"{name} is unsafe")
                        axs = row["axioms"]
                        if axs:
                            errors.append(f"{name} depends on non-empty axioms {axs}")
                        parsed[name] = row

                for mod_name, count in per_mod_counts.items():
                    module_records[mod_name]["kernel_constant_count"] = count

                for mod_name, decl_name, kind in all_authored:
                    if decl_name not in parsed:
                        errors.append(f"Missing kernel environment entry for {decl_name}")
                        continue
                    row = parsed[decl_name]
                    module_records[mod_name]["authored"][decl_name] = {
                        "axioms": row["axioms"],
                        "kind": kind,
                    }

                for req_thm in REQUIRED_HEADLINE_THEOREMS:
                    if req_thm not in parsed:
                        errors.append(f"Missing required headline theorem: {req_thm}")
                    elif not parsed[req_thm]["is_theorem"]:
                        errors.append(f"Required headline declaration is not a theorem: {req_thm}")
                    elif parsed[req_thm]["axioms"]:
                        errors.append(
                            f"Required headline theorem {req_thm} has non-empty axioms: {parsed[req_thm]['axioms']}"
                        )

    return {
        "errors": errors,
        "modules": module_records,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "counts": {
            "module": len(MODULES),
            "theorem": total_thms,
            "def": total_defs,
            "type": total_types,
            "authored_decl": total_thms + total_defs + total_types,
            "kernel_constant": total_constants,
        },
    }


def verify_receipt_file(receipt_path: Path, lean_root: Path | None = None) -> list[str]:
    lean_root = lean_root or LEAN_ROOT
    errors: list[str] = []
    if not receipt_path.is_file():
        return [f"Missing verification receipt: {receipt_path}"]
    try:
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return [f"Unreadable verification receipt: {exc}"]

    if data.get("status") != "passed":
        errors.append(f"Receipt status is not 'passed': {data.get('status')!r}")
    if data.get("allowed_axioms") != []:
        errors.append(f"Receipt allowed_axioms is non-empty: {data.get('allowed_axioms')!r}")

    expected_sha = canonical_receipt_sha256(data)
    if data.get("receipt_sha256") != expected_sha:
        errors.append("Receipt integrity mismatch: receipt_sha256 does not match payload")

    for mod_name, rel in data.get("source_paths", {}).items():
        f = lean_root / rel
        if not f.is_file() or sha256(f) != data.get("source_sha256", {}).get(mod_name):
            errors.append(f"Stale or missing source file for {mod_name}: {rel}")

    authored_all: set[str] = set()
    for mod_entry in data.get("modules", {}).values():
        for decl_name, info in mod_entry.get("authored", {}).items():
            authored_all.add(decl_name)
            if info.get("axioms"):
                errors.append(f"Receipt lists non-empty axioms for {decl_name}")

    for req_thm in REQUIRED_HEADLINE_THEOREMS:
        if req_thm not in authored_all:
            errors.append(f"Receipt missing required headline theorem: {req_thm}")

    return errors


def run_tamper_suite(pkg_dir: Path, lean_bin: str, becoming_oleans: Path) -> dict[str, str]:
    tamper_mod_path = pkg_dir / "test_discovery_and_phase_operators_tampers.py"
    if not tamper_mod_path.is_file():
        return {"tamper_suite_present": "failed: missing test_discovery_and_phase_operators_tampers.py"}
    spec = importlib.util.spec_from_file_location("ld2_tampers", tamper_mod_path)
    if spec is None or spec.loader is None:
        return {"tamper_suite_load": "failed"}
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.run_all_controls(pkg_dir=pkg_dir, lean_bin=lean_bin, becoming_oleans=becoming_oleans)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify DiscoveryAndPhaseOperators Lean package (Row LD2).")
    parser.add_argument("--with-tampers", action="store_true", help="Run negative tamper controls.")
    parser.add_argument("--check-only", action="store_true", help="Check existing receipt against disk hashes.")
    args = parser.parse_args()

    if args.check_only:
        errs = verify_receipt_file(RECEIPT_FILE, LEAN_ROOT)
        if errs:
            print(json.dumps({"status": "failed", "errors": errs}, indent=2), file=sys.stderr)
            return 1
        out: dict[str, object] = {}
        data = json.loads(RECEIPT_FILE.read_text(encoding="utf-8"))
        out["status"] = data.get("status")
        out["counts"] = data.get("counts")
        out["receipt_sha256"] = data.get("receipt_sha256")
        if args.with_tampers:
            lean_bin = find_lean_binary()
            becoming_oleans = find_becoming_olean_dir()
            tamper_results = run_tamper_suite(HERE, lean_bin, becoming_oleans)
            bad = {k: v for k, v in tamper_results.items() if v != "passed"}
            out["tamper_controls"] = tamper_results
            if bad:
                out["status"] = "failed"
                out["tamper_failures"] = bad
                print(json.dumps(out, indent=2), file=sys.stderr)
                return 1
        print(json.dumps(out, indent=2))
        return 0

    lean_bin = find_lean_binary()
    becoming_oleans = find_becoming_olean_dir()
    audit = compile_and_audit(HERE, lean_bin, becoming_oleans)
    if audit["errors"]:
        print(json.dumps({"status": "failed", "errors": audit["errors"]}, indent=2), file=sys.stderr)
        return 1

    tests_map: dict[str, str] = {
        "zero_axiom_audit": "passed",
        "compile_warning_as_error": "passed",
        "market_words_scan": "passed",
        "headline_theorems_present": "passed",
    }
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
        "check_discovery_and_phase_operators.py": sha256(HERE / "check_discovery_and_phase_operators.py"),
    }
    tamper_script = HERE / "test_discovery_and_phase_operators_tampers.py"
    if tamper_script.is_file():
        checker_hashes["test_discovery_and_phase_operators_tampers.py"] = sha256(tamper_script)

    receipt = {
        "schema_version": 3,
        "package": PACKAGE,
        "row": ROW_ID,
        "status": "passed",
        "toolchain": TOOLCHAIN,
        "init_only": True,
        "mathlib": False,
        "allowed_axioms": [],
        "allowed_imports": sorted(ALLOWED_IMPORTS),
        "zero_axiom_modules": [m for m, _ in MODULES],
        "required_headline_theorems": list(REQUIRED_HEADLINE_THEOREMS),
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
    receipt["receipt_sha256"] = canonical_receipt_sha256(receipt)
    RECEIPT_FILE.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": "passed",
        "counts": audit["counts"],
        "tampers_checked": tampers_checked,
        "tests": tests_map,
        "utc": receipt["utc"],
        "receipt_sha256": receipt["receipt_sha256"],
        "receipt": str(RECEIPT_FILE.relative_to(LEAN_ROOT)),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
