#!/usr/bin/env python3
"""Verify WenEquivalence Lean 4 iff proofs (0 axioms, 0 sorry, -DwarningAsError=true).

Supports --no-lean (or EXACT_LEAN=0) to run full static structural audits when
Lean invocation is held for BO10 disk/swap safety.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile


HERE = pathlib.Path(__file__).resolve().parent

EQUIV_SPECS = [
    ("WenExport/FirewallExport.lean", "WenEquivalence/FirewallEquiv.lean", 6, ["Becoming.FinitePrefixFirewall"]),
    ("WenExport/ModalExport.lean", "WenEquivalence/ModalEquiv.lean", 75, ["Becoming.Kernel.Modal"]),
    ("WenExport/DiagonalExport.lean", "WenEquivalence/DiagonalEquiv.lean", 18, ["Becoming.Kernel.Diagonal", "Becoming.Kernel.Modal"]),
    ("WenExport/PredicateIterationExport.lean", "WenEquivalence/PredicateIterationEquiv.lean", 26, ["Becoming.Kernel.PredicateIteration"]),
    ("WenExport/EnrichedExport.lean", "WenEquivalence/EnrichedEquiv.lean", 31, ["Becoming.Kernel.Enriched"]),
    ("WenExport/DissipativeOpenExport.lean", "WenEquivalence/DissipativeOpenEquiv.lean", 33, ["Becoming.Kernel.DissipativeOpen"]),
    ("WenExport/ViabilityExport.lean", "WenEquivalence/ViabilityEquiv.lean", 49, ["Becoming.Viability", "Becoming.Viability.Leaves", "Becoming.Kernel.Modal"]),
    ("WenExport/FiniteCountingExport.lean", "WenEquivalence/FiniteCountingEquiv.lean", 33, ["Becoming.Kernel.FiniteCounting"]),
    ("WenExport/FiniteCountingLowerExport.lean", "WenEquivalence/FiniteCountingLowerEquiv.lean", 10, ["Becoming.Kernel.FiniteCounting"]),
    (
        "WenExport/EvaluativeIndependenceUpperExport.lean",
        "WenEquivalence/EvaluativeIndependenceEquiv.lean",
        70,
        [
            "Becoming.EvaluativeIndependence",
            "Becoming.EvaluativeIndependence.Independent",
            "Becoming.EvaluativeIndependence.ParamIndep",
            "Becoming.EvaluativeIndependence.GradedAndMyopic",
            "Becoming.EvaluativeIndependence.PairOrders",
            "Becoming.EvaluativeIndependence.ContextIndependence",
        ],
    ),
    (
        "WenExport/EvaluativeIndependenceLowerExport.lean",
        "WenEquivalence/EvaluativeIndependenceLowerEquiv.lean",
        23,
        [
            "Becoming.EvaluativeIndependence",
            "Becoming.EvaluativeIndependence.EndogenousValues",
            "Becoming.EvaluativeIndependence.ScopeLadder",
        ],
    ),
]


def dotted_variants(prefix: str) -> list[str]:
    out = [prefix]
    for cls in (
        "Closed",
        "ParamIndep",
        "SoundFor",
        "BoundedRankChain",
        "OrderedScale",
        "DiscreteDissipative",
        "Certificate",
        "Kernel",
        "ScaleTube",
        "AdditiveBudget",
        "MonotoneWindow",
        "FiniteSupport",
        "CutAt",
        "NoReturnAt",
        "Recoverable",
        "Reach",
        "Independent",
        "TwoOutcomePair",
        "CoupledValueSystem",
        "ScopeContinuationModel",
    ):
        if prefix.startswith(cls + "_"):
            out.append(cls + "." + prefix[len(cls) + 1 :])
    return out


def resolve_becoming_olean_dir() -> pathlib.Path:
    cp = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=HERE,
        capture_output=True,
        text=True,
        check=True,
    )
    git_common = pathlib.Path(cp.stdout.strip())
    if not git_common.is_absolute():
        git_common = (HERE / git_common).resolve()
    main_root = git_common.parent
    return (
        main_root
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


def static_audit(
    export_rel: str,
    equiv_rel: str,
    expected_theorems: int,
    namespaces: list[str] | None = None,
) -> dict[str, int]:
    exp_path = HERE / export_rel
    eqv_path = HERE / equiv_rel
    exp_txt = exp_path.read_text(encoding="utf-8")
    eqv_txt = eqv_path.read_text(encoding="utf-8")

    for label, txt in [(export_rel, exp_txt), (equiv_rel, eqv_txt)]:
        if re.search(r"\bsorry\b", txt):
            raise AssertionError(f"{label} contains 'sorry'")
        if re.search(r"(?m)^\s*axiom\b", txt):
            raise AssertionError(f"{label} declares an 'axiom'")
        if re.search(r"\bMathlib\b", txt):
            raise AssertionError(f"{label} references Mathlib (Init-only required)")

    for forbidden_tactic in (r"\bpropext\b", r"\bfunext\b", r"\bsimp\b", r"\bsimpa\b"):
        if re.search(forbidden_tactic, eqv_txt):
            raise AssertionError(f"{equiv_rel} contains forbidden token {forbidden_tactic}")

    if "set_option autoImplicit false" not in eqv_txt:
        raise AssertionError(f"{equiv_rel} missing 'set_option autoImplicit false'")

    wen_witnesses = re.findall(r"(?m)^theorem\s+(\S+_wen_witness)\b", eqv_txt)
    bec_witnesses = re.findall(r"(?m)^theorem\s+(\S+_becoming_witness)\b", eqv_txt)
    equiv_thms = re.findall(r"(?m)^theorem\s+(\S+_equiv)\b", eqv_txt)
    print_axioms = re.findall(r"(?m)^#print axioms\s+(\S+)", eqv_txt)

    if len(wen_witnesses) != expected_theorems:
        raise AssertionError(
            f"{equiv_rel}: expected {expected_theorems} _wen_witness theorems, got {len(wen_witnesses)}"
        )
    if len(bec_witnesses) != expected_theorems:
        raise AssertionError(
            f"{equiv_rel}: expected {expected_theorems} _becoming_witness theorems, got {len(bec_witnesses)}"
        )
    if len(equiv_thms) != expected_theorems:
        raise AssertionError(
            f"{equiv_rel}: expected {expected_theorems} _equiv theorems, got {len(equiv_thms)}"
        )
    if not print_axioms:
        raise AssertionError(f"{equiv_rel}: missing #print axioms checks")

    ns_list = list(namespaces) if namespaces else [
        "Becoming.FinitePrefixFirewall",
        "Becoming.Kernel.Modal",
    ]
    # Ensure _equiv proofs do not invoke theorem witnesses directly
    blocks = re.split(r"(?m)^(?=theorem\s+\S+_equiv\b)", eqv_txt)
    for blk in blocks:
        if not blk.startswith("theorem "):
            continue
        m = re.match(r"theorem\s+(\S+)_equiv\b", blk)
        if not m:
            continue
        thm_prefix = m.group(1)
        body = blk.split(":=", 1)[1].split("\n\n", 1)[0]
        forbidden = [
            f"{thm_prefix}_wen_witness",
            f"{thm_prefix}_becoming_witness",
        ]
        for dv in dotted_variants(thm_prefix):
            forbidden.append(f"DaoliKernelExport.{dv}")
            forbidden.append(f"Part2.DaoliKernelExport.{dv}")
            for ns in ns_list:
                forbidden.append(f"{ns}.{dv}")
        for tok in forbidden:
            if re.search(rf"(?<![A-Za-z0-9_.]){re.escape(tok)}(?![A-Za-z0-9_])", body):
                raise AssertionError(
                    f"{equiv_rel}: {thm_prefix}_equiv body directly cites '{tok}'"
                )

    return {
        "wen_witnesses": len(wen_witnesses),
        "becoming_witnesses": len(bec_witnesses),
        "equivs": len(equiv_thms),
        "print_axioms": len(print_axioms),
    }


def find_lean() -> str:
    pinned = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if pinned.is_file():
        return str(pinned)
    found = shutil.which("lean")
    if not found:
        raise FileNotFoundError("lean executable not found")
    return found


def run_lean_checks() -> None:
    lean_bin = find_lean()
    olean_dir = resolve_becoming_olean_dir()
    if not olean_dir.is_dir():
        raise FileNotFoundError(f"Prebuilt Becoming .olean directory missing: {olean_dir}")

    with tempfile.TemporaryDirectory(prefix="wen_equiv_build_") as tmp:
        tmp_path = pathlib.Path(tmp)
        (tmp_path / "WenExport").mkdir(parents=True, exist_ok=True)
        (tmp_path / "WenEquivalence").mkdir(parents=True, exist_ok=True)

        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        env["LEAN_PATH"] = f"{olean_dir}{os.pathsep}{tmp_path}"

        for export_rel, equiv_rel, _, _ in EQUIV_SPECS:
            exp_src = HERE / export_rel
            exp_olean = tmp_path / export_rel.replace(".lean", ".olean")
            eqv_src = HERE / equiv_rel
            for cmd in [
                [lean_bin, "-DwarningAsError=true", "-o", str(exp_olean), str(exp_src)],
                [lean_bin, "-DwarningAsError=true", str(eqv_src)],
            ]:
                res = subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, text=True)
                if res.returncode != 0:
                    raise RuntimeError(
                        f"Lean check failed ({' '.join(cmd)}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
                    )
                for line in res.stdout.splitlines():
                    if "depends on axioms:" in line:
                        raise AssertionError(f"Non-zero axioms detected in {eqv_src}: {line}")
                    if "uses axioms:" in line:
                        raise AssertionError(f"Non-zero axioms detected in {eqv_src}: {line}")
                if "#print axioms" in eqv_src.read_text(encoding="utf-8") and cmd[-1] == str(eqv_src):
                    if "does not depend on any axioms" not in res.stdout:
                        raise AssertionError(
                            f"Expected 'does not depend on any axioms' in stdout for {equiv_rel}:\n{res.stdout}"
                        )
            print(f"[LEAN PASS] {export_rel} + {equiv_rel}: 0 axioms, 0 sorry, -DwarningAsError=true")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify WenEquivalence Lean 4 iff proofs")
    parser.add_argument(
        "--no-lean",
        action="store_true",
        help="Skip invoking lean compiler (respects EXACT_LEAN=0 disk hold)",
    )
    args = parser.parse_args()
    skip_lean = args.no_lean or os.environ.get("EXACT_LEAN") == "0"

    for export_rel, equiv_rel, count, namespaces in EQUIV_SPECS:
        info = static_audit(export_rel, equiv_rel, count, namespaces)
        print(f"[STATIC AUDIT PASS] {equiv_rel}: {info}")

    if skip_lean:
        print("[SKIPPED LEAN] EXACT_LEAN=0 / --no-lean active; Lean compiler invocation deferred to BO10.")
        return 0

    run_lean_checks()
    return 0


if __name__ == "__main__":
    sys.exit(main())
