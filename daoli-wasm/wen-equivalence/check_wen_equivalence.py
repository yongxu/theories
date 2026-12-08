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
    ("WenExport/FirewallExport.lean", "WenEquivalence/FirewallEquiv.lean", 6),
    ("WenExport/ModalExport.lean", "WenEquivalence/ModalEquiv.lean", 48),
]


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


def static_audit(export_rel: str, equiv_rel: str, expected_theorems: int) -> dict[str, int]:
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

    # Ensure _equiv proofs do not invoke theorem witnesses directly
    blocks = re.split(r"(?m)^(?=theorem\s+\S+_equiv\b)", eqv_txt)
    for blk in blocks:
        if not blk.startswith("theorem "):
            continue
        m = re.match(r"theorem\s+(\S+)_equiv\b", blk)
        if not m:
            continue
        thm_prefix = m.group(1)
        thm_dotted = thm_prefix.replace("Closed_", "Closed.").replace("ParamIndep_", "ParamIndep.").replace("SoundFor_", "SoundFor.")
        body = blk.split(":=", 1)[1].split("\n\n", 1)[0]
        forbidden = [
            f"{thm_prefix}_wen_witness",
            f"{thm_prefix}_becoming_witness",
            f"DaoliKernelExport.{thm_dotted}",
            f"Becoming.FinitePrefixFirewall.{thm_dotted}",
            f"Becoming.Kernel.Modal.{thm_dotted}",
        ]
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

        for export_rel, equiv_rel, _ in EQUIV_SPECS:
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

    for export_rel, equiv_rel, count in EQUIV_SPECS:
        info = static_audit(export_rel, equiv_rel, count)
        print(f"[STATIC AUDIT PASS] {equiv_rel}: {info}")

    if skip_lean:
        print("[SKIPPED LEAN] EXACT_LEAN=0 / --no-lean active; Lean compiler invocation deferred to BO10.")
        return 0

    run_lean_checks()
    return 0


if __name__ == "__main__":
    sys.exit(main())
