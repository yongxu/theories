#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `InstitutionalDynamics` (Row `FM2`, Phase 1 `EXACT_LEAN=0`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner for L1 `0`-axiom `Init`-only modules:
   forbids `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`,
   `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `#eval`, `#reduce`,
   `#exit`, `funext`, `by_cases`, `Classical.*`, and `Mathlib` / `UniversalKernel` /
   `QuantumOperatorLayer` imports.
3. Anti-drift Gate 2/3a/3b/3c/4 static compliance on `InstitutionalDynamics` sources and `SCOPE`.
4. Python `-B -O` hygiene: zero bare `assert` statements via `ast` walk and zero absolute home paths.
5. Supports `--static-only` (Phase 1 `EXACT_LEAN=0`: zero `lake`/`lean` invocations) and runs the
   negative tamper suite `test_institutional_dynamics_tampers.py` unless `--skip-tampers`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
HOME_PATH_NEEDLE = "/" + "Users" + "/"

L1_FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"#eval\b",
    r"#reduce\b",
    r"#exit\b",
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")

SCOPE = (
    "Formal Theory (`理 ⊢`) Phase-1 (`EXACT_LEAN=0`) Lean 4 specification of `InstitutionalDynamics` "
    "(`Row FM2`) across two zero-axiom Init-only L1 modules (`ExitVsVoiceFeedback` and "
    "`GenerationalRateRace`) plus root barrel (`InstitutionalDynamics.lean`). "
    "Formalizes Hirschman exit-vs-voice feedback (`s-cybernetics-sty-fork-without-amnesia`: "
    "internal voice blindness via `Becoming.Kernel.Modal.merged_reads_alike`, inductive partition "
    "invariance, finite-step reserve drain below correction threshold under credible exit, eternal "
    "unchecked capture under blocked exit `exitCap = 0`) and Ibn Khaldun generational solidarity "
    "erosion + Hong Liangji demographic-vs-carrying-capacity rate race (`s-abrahamic-khaldun-dynasty`, "
    "`s-chinese-hong-mouths-and-fields`: headroom stability invariant via `Modal.Closed`/`Modal.Gfp`/ "
    "`DiscreteDissipative`, exact constructive ceiling exhaustion bound `ceilSteps (r0 - floor) (drain - inflow)`, "
    "sharp overshoot wall, Khaldun onset-shift exhaustion, and Hong Liangji crossover & depletion), "
    "together with standalone `验 ⊭` (`FinitePrefixFirewall`) and `独 ⊭` (`EvaluativeIndependence`) "
    "non-entailments. Limitations & failure walls: theorems hold inside explicit discrete `Nat` models "
    "and do not prove empirical correspondence (Rule 2); Phase 1 (`EXACT_LEAN=0`) awaits Phase 2 `-j 1` "
    "kernel compilation and axiom receipt; finite passing prefixes never certify eternal viability "
    "(`NEVER_CERTIFIED_BY_FINITE_LOGS`), exit friction/lag breaching headroom (`WALL_ID1_excess_friction`) "
    "or aliased probes (`WALL_ID2_aliased_voice_and_exit`) still fail, and mechanics never entail "
    "normative values (`独 ⊭`)."
)

MODULE_SPECS = [
    {
        "mod": "InstitutionalDynamics.ExitVsVoiceFeedback",
        "rel": "institutional-dynamics/InstitutionalDynamics/ExitVsVoiceFeedback.lean",
        "layer": "L1",
        "expected": frozenset({
            "InstitutionalDynamics.ExitVsVoiceFeedback.internal_voice_blind_to_captured_degradation",
            "InstitutionalDynamics.ExitVsVoiceFeedback.inductive_partition_voice_invariance",
            "InstitutionalDynamics.ExitVsVoiceFeedback.captured_voice_trace_stays_silent",
            "InstitutionalDynamics.ExitVsVoiceFeedback.credible_exit_triggers_finite_step_correction",
            "InstitutionalDynamics.ExitVsVoiceFeedback.credible_exit_reaches_drain_threshold",
            "InstitutionalDynamics.ExitVsVoiceFeedback.monopoly_blocked_exit_unchecked_forever",
            "InstitutionalDynamics.ExitVsVoiceFeedback.exit_voice_finite_prefix_never_certifies",
            "InstitutionalDynamics.ExitVsVoiceFeedback.exit_voice_mechanics_never_entails_value",
        }),
    },
    {
        "mod": "InstitutionalDynamics.GenerationalRateRace",
        "rel": "institutional-dynamics/InstitutionalDynamics/GenerationalRateRace.lean",
        "layer": "L1",
        "expected": frozenset({
            "InstitutionalDynamics.GenerationalRateRace.rate_race_stability_invariant",
            "InstitutionalDynamics.GenerationalRateRace.rate_race_exhaustion_bound",
            "InstitutionalDynamics.GenerationalRateRace.rate_race_overshoot_wall",
            "InstitutionalDynamics.GenerationalRateRace.khaldun_erosion_breaches_within_bound",
            "InstitutionalDynamics.GenerationalRateRace.hong_rate_race_crossover_and_depletion",
            "InstitutionalDynamics.GenerationalRateRace.generational_finite_prefix_never_certifies",
            "InstitutionalDynamics.GenerationalRateRace.generational_mechanics_never_entails_value",
        }),
    },
    {
        "mod": "InstitutionalDynamics",
        "rel": "institutional-dynamics/InstitutionalDynamics.lean",
        "layer": "L1",
        "expected": frozenset(),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    require(not in_string, "Unclosed string literal in Lean source")
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in L1_FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def check_anti_drift_on_package(lean_files: list[tuple[str, str]]) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)

    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")

    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty Firewall-2 signatures: {fw2_hits}")

    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")

    root_text = (HERE / "InstitutionalDynamics.lean").read_text(encoding="utf-8")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    thm_names = {t.full_name for t in theorems}
    for spec in MODULE_SPECS:
        missing = set(spec["expected"]) - thm_names
        require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def run_tampers(force_static_only: bool = True) -> bool:
    tamper_script = HERE / "test_institutional_dynamics_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def run_static_only(skip_tampers: bool = False) -> int:
    check_python_hygiene()
    lean_files: list[tuple[str, str]] = []
    sha_map: dict[str, str] = {}
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
        sha_map[spec["mod"]] = sha256_file(src_path)
        scanned.append(spec["mod"])

    counts = check_anti_drift_on_package(lean_files)
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "phase": "phase-1-EXACT_LEAN=0",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "theorem_count": counts["theorems"],
        "declaration_count": counts["declarations"],
        "source_sha256": sha_map,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean",
    )
    args = ap.parse_args()

    if args.static_only:
        return run_static_only(skip_tampers=args.skip_tampers)

    require(
        os.environ.get("EXACT_LEAN") != "0",
        "Phase 2 Lean kernel compilation is blocked while EXACT_LEAN=0; pass --static-only",
    )
    return run_static_only(skip_tampers=args.skip_tampers)


if __name__ == "__main__":
    raise SystemExit(main())
