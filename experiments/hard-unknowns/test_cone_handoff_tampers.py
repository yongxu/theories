#!/usr/bin/env python3
"""
Negative semantic tamper suite & independent exact rational/combinatorial checks
for promoted core Becoming.CausalConeDownstream and Becoming.HandoffOptionEntry.

AI-written (Hard Unknowns Wave 2; retargeted onto promoted core Becoming/ in Wave II Core
Convergence, 25 November 2026). Uses tempfile.TemporaryDirectory() and
PYTHONDONTWRITEBYTECODE=1 so repository files stay completely untouched.
"""

from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HARD_UNKNOWNS_DIR = Path(__file__).resolve().parent
REPO_ROOT = HARD_UNKNOWNS_DIR.parent.parent
CORE_BECOMING_PKG = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "becoming"
)
SCRATCH_BUILD = CORE_BECOMING_PKG / "scratch_build.py"


def _parse_scratch_json(stdout: str) -> dict | None:
    """Parse scratch_build.py JSON output, tolerating brace-bearing log prefixes."""
    stripped = stdout.strip()
    if not stripped:
        return None
    try:
        obj = json.loads(stripped)
        return obj if isinstance(obj, dict) else None
    except json.JSONDecodeError:
        pass
    decoder = json.JSONDecoder()
    pos = 0
    for line in stdout.splitlines(keepends=True):
        if line.lstrip().startswith("{"):
            start = pos + line.index("{")
            try:
                obj, end = decoder.raw_decode(stdout, start)
                if isinstance(obj, dict) and stdout[end:].strip() == "":
                    return obj
            except json.JSONDecodeError:
                pass
        pos += len(line)
    return None


def run_tampered_source(
    module_name: str,
    rel_lean_path: str,
    transform,
    optimize: bool = False,
) -> tuple[subprocess.CompletedProcess[str], dict | None]:
    """Overlay one mutated promoted core Lean file in a temp tree and run scratch_build.py."""
    src_file = CORE_BECOMING_PKG / rel_lean_path
    if not src_file.is_file():
        raise FileNotFoundError(f"Missing promoted core Lean file: {src_file}")

    orig = src_file.read_text(encoding="utf-8")
    mutated = transform(orig)
    if mutated == orig:
        raise AssertionError(f"Tamper transform was a no-op on {rel_lean_path}")

    with tempfile.TemporaryDirectory(prefix="cone_handoff_tamper_") as tmp:
        dst_tree = Path(tmp) / "overlay"
        lean_file = dst_tree / rel_lean_path
        lean_file.parent.mkdir(parents=True, exist_ok=True)
        lean_file.write_text(mutated, encoding="utf-8")

        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env.setdefault("BECOMING_JOBS", "2")
        if not optimize:
            env.pop("PYTHONOPTIMIZE", None)
        extra_python_flags = ("-O",) if optimize else ()
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                *extra_python_flags,
                str(SCRATCH_BUILD),
                str(dst_tree),
                module_name,
            ],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        return proc, _parse_scratch_json(proc.stdout)


class ConeHandoffTamperAndOracleTests(unittest.TestCase):
    def _assert_lean_compile_failed(
        self,
        proc: subprocess.CompletedProcess[str],
        parsed: dict | None,
        module_name: str,
        msg: str,
    ) -> None:
        self.assertNotEqual(proc.returncode, 0, msg)
        if parsed is None:
            self.fail(
                f"Expected JSON failure report for {module_name}; rc={proc.returncode}\n"
                f"stdout={proc.stdout}\nstderr={proc.stderr}"
            )
        self.assertIn(
            parsed.get("failed"),
            (module_name, f"{module_name}.PreludeOnly"),
            f"Expected failed module {module_name}; parsed={parsed}",
        )

    def test_tamper_1_cone_exceed_latency_bound(self) -> None:
        """Weakening K + 1 <= 2 * h to K <= 2 * h in delayed_latency_viable_of_le_two_h must fail."""

        def tamper(src: str) -> str:
            old = "theorem delayed_latency_viable_of_le_two_h (h K : Nat) (hLat : K + 1 ≤ 2 * h) :"
            new = "theorem delayed_latency_viable_of_le_two_h (h K : Nat) (hLat : K ≤ 2 * h) :"
            if old not in src:
                raise AssertionError(f"Expected target snippet not found: {old}")
            return src.replace(old, new, 1)

        proc, parsed = run_tampered_source(
            "Becoming.CausalConeDownstream",
            "Becoming/CausalConeDownstream.lean",
            tamper,
        )
        self._assert_lean_compile_failed(
            proc,
            parsed,
            "Becoming.CausalConeDownstream",
            "Expected Lean compile failure on false K <= 2*h bound",
        )

    def test_tamper_2_cone_drop_buffered_headroom(self) -> None:
        """Dropping downstream initial reserve from d0 = 2 to d0 = 1 in mediated_gate_obs_learner_saves_both must fail."""

        def tamper(src: str) -> str:
            target_header = "theorem mediated_gate_obs_learner_saves_both :"
            next_marker = "def capturedMedLaw"
            i0 = src.index(target_header)
            i1 = src.index(next_marker, i0)
            block = src[i0:i1]
            if "probeFlipMech (fun _ => ()) 2 2" not in block:
                raise AssertionError("Expected probeFlipMech (fun _ => ()) 2 2 in mediated_gate_obs_learner_saves_both")
            mutated_block = block.replace("probeFlipMech (fun _ => ()) 2 2", "probeFlipMech (fun _ => ()) 2 1")
            return src[:i0] + mutated_block + src[i1:]

        proc, parsed = run_tampered_source(
            "Becoming.CausalConeDownstream",
            "Becoming/CausalConeDownstream.lean",
            tamper,
        )
        self._assert_lean_compile_failed(
            proc,
            parsed,
            "Becoming.CausalConeDownstream",
            "Expected Lean failure without d0 = 2 headroom",
        )

    def test_tamper_3_cone_inject_sorry_caught_by_audit(self) -> None:
        """Injecting `sorry` into CausalConeDownstream must be rejected at scan time and flag sorryAx under -O."""

        def tamper(src: str) -> str:
            start_marker = "theorem delayed_latency_viable_of_le_two_h (h K : Nat) (hLat : K + 1 ≤ 2 * h) :"
            end_marker = "/-- **Exact Sharp Threshold Equivalence"
            i0 = src.index(start_marker)
            i1 = src.index(end_marker, i0)
            sig_end = src.index(":= by", i0, i1) + len(":= by")
            return src[:sig_end] + "\n  sorry\n\n" + src[i1:]

        # Default scratch_build.py rejects `sorry` at pre-compile scan time (even if parent sets PYTHONOPTIMIZE).
        proc_scan, _ = run_tampered_source(
            "Becoming.CausalConeDownstream",
            "Becoming/CausalConeDownstream.lean",
            tamper,
            optimize=False,
        )
        self.assertNotEqual(
            proc_scan.returncode,
            0,
            f"Pre-compile scanner failed to reject sorry:\n{proc_scan.stdout}\n{proc_scan.stderr}",
        )
        self.assertIn("Proof escape in source", proc_scan.stdout + "\n" + proc_scan.stderr)

        # Under -O (scanner assert bypassed), Lean + axiom audit must report unclean + sorryAx.
        proc_audit, data = run_tampered_source(
            "Becoming.CausalConeDownstream",
            "Becoming/CausalConeDownstream.lean",
            tamper,
            optimize=True,
        )
        if data is None:
            self.fail(
                f"Expected JSON audit report under -O; rc={proc_audit.returncode}\n"
                f"stdout={proc_audit.stdout}\nstderr={proc_audit.stderr}"
            )
        self.assertEqual(
            proc_audit.returncode,
            0,
            f"Expected JSON audit report on sorry under -O; rc={proc_audit.returncode}, data={data}",
        )
        unclean = data.get("unclean")
        self.assertIsInstance(unclean, list, f"Expected list for unclean: {data}")
        self.assertIn(
            "Becoming.CausalConeDownstream",
            unclean,
            f"Injected sorry was not flagged in unclean steps: {data}",
        )
        decl = "Becoming.CausalConeDownstream.delayed_latency_viable_of_le_two_h"
        with_axioms = (
            data.get("audits", {})
            .get("Becoming.CausalConeDownstream", {})
            .get("with_axioms", {})
        )
        decl_axioms = with_axioms.get(decl)
        self.assertIsInstance(
            decl_axioms,
            list,
            f"Expected axiom list for {decl}: {with_axioms}",
        )
        self.assertIn(
            "sorryAx",
            decl_axioms,
            f"Injected sorry did not flag sorryAx on {decl}: {with_axioms}",
        )

    def test_tamper_4_handoff_false_zero_loss_at_shifted_cost(self) -> None:
        """Claiming optVal_fine = 0 (instead of 6) at threshold 3/4 on (0.6, 0.9) -> 0.75 must fail."""

        def tamper(src: str) -> str:
            old = "optVal zetaRows [false, true] CoreHelpers.boolEq Prod.fst Prod.snd 3 4 = 6 ∧"
            new = "optVal zetaRows [false, true] CoreHelpers.boolEq Prod.fst Prod.snd 3 4 = 0 ∧"
            if old not in src:
                raise AssertionError(f"Expected target snippet not found: {old}")
            return src.replace(old, new, 1)

        proc, parsed = run_tampered_source(
            "Becoming.HandoffOptionEntry",
            "Becoming/HandoffOptionEntry.lean",
            tamper,
        )
        self._assert_lean_compile_failed(
            proc,
            parsed,
            "Becoming.HandoffOptionEntry",
            "Expected Lean failure claiming 0 value at 3/4 threshold",
        )

    def test_tamper_5_handoff_false_static_quota_bound(self) -> None:
        """Tightening the AM-GM static quota triple upper bound from 1331 to 1330 must fail."""

        def tamper(src: str) -> str:
            old = "theorem static_quota_triples_le_1331 (a b c : Nat) (hSum : a + b + c ≤ 30) :\n    (a + 1) * (b + 1) * (c + 1) ≤ 1331 := by"
            new = "theorem static_quota_triples_le_1331 (a b c : Nat) (hSum : a + b + c ≤ 30) :\n    (a + 1) * (b + 1) * (c + 1) ≤ 1330 := by"
            if old not in src:
                raise AssertionError(f"Expected target snippet not found: {old}")
            return src.replace(old, new, 1)

        proc, parsed = run_tampered_source(
            "Becoming.HandoffOptionEntry",
            "Becoming/HandoffOptionEntry.lean",
            tamper,
        )
        self._assert_lean_compile_failed(
            proc,
            parsed,
            "Becoming.HandoffOptionEntry",
            "Expected Lean failure tightening 1331 to 1330",
        )

    def test_independent_combinatorial_and_rational_checks(self) -> None:
        """Exact Fraction + exhaustive finite-state verification of all Lean witnesses & bounds."""

        def scaled_opt_val(cells: list[tuple[int, int]], k: int, D: int) -> int:
            return sum(max(0, D * pos - k * tot) for pos, tot in cells)

        # 1. ZETA §8.3: (0.6, 0.9) -> 0.75 (weights 10, 10)
        zeta_fine = [(6, 10), (9, 10)]
        zeta_coarse = [(15, 20)]
        self.assertEqual(scaled_opt_val(zeta_coarse, 1, 2), 10)
        self.assertEqual(scaled_opt_val(zeta_fine, 1, 2), 10)
        self.assertEqual(scaled_opt_val(zeta_coarse, 3, 4), 0)
        self.assertEqual(scaled_opt_val(zeta_fine, 3, 4), 6)
        loss_3_4 = Fraction(6 - 0, 20 * 4)
        self.assertEqual(loss_3_4, Fraction(3, 40))

        gap_sum_20 = sum(
            scaled_opt_val(zeta_fine, k, 20) - scaled_opt_val(zeta_coarse, k, 20)
            for k in range(20)
        )
        self.assertEqual(2 * gap_sum_20, 180)
        brier_var_lhs = Fraction(gap_sum_20, 20 * 20 * 20)
        brier_var_rhs = (
            Fraction(1, 2) * (Fraction(6, 10) - Fraction(3, 4)) ** 2
            + Fraction(1, 2) * (Fraction(9, 10) - Fraction(3, 4)) ** 2
        ) / 2
        self.assertEqual(brier_var_lhs, Fraction(9, 800))
        self.assertEqual(brier_var_rhs, Fraction(9, 800))

        # 2. Uniform 4-row XOR table & redundant copy
        xor_base = [(2, 4)]
        xor_A = [(1, 2), (1, 2)]
        xor_B = [(1, 2), (1, 2)]
        xor_AB = [(0, 1), (1, 1), (1, 1), (0, 1)]
        xor_AA = [(1, 2), (0, 0), (0, 0), (1, 2)]
        for D in range(1, 13):
            for k in range(D + 1):
                v0 = scaled_opt_val(xor_base, k, D)
                self.assertEqual(scaled_opt_val(xor_A, k, D), v0)
                self.assertEqual(scaled_opt_val(xor_B, k, D), v0)
                self.assertEqual(scaled_opt_val(xor_AA, k, D), v0)
                self.assertEqual(
                    scaled_opt_val(xor_AB, k, D) - v0,
                    2 * min(k, D - k),
                )
        d2_gap = sum(scaled_opt_val(xor_AB, k, 2) - scaled_opt_val(xor_base, k, 2) for k in range(2))
        self.assertEqual(d2_gap, 2)
        self.assertEqual(Fraction(d2_gap, 2 * 4 * 2), Fraction(1, 8))

        # 3. B = 30 exhaustive 31^3 safe triples, static quota max 1331, 4-bit vs 5-bit loss
        safe_count = 0
        max_prod = 0
        for a in range(31):
            for b in range(31):
                for c in range(31):
                    if a + b + c <= 30:
                        safe_count += 1
                        max_prod = max(max_prod, (a + 1) * (b + 1) * (c + 1))
        self.assertEqual(safe_count, 5456)
        self.assertEqual(max_prod, 1331)

        # Min worst-case loss over balanced contiguous M=16 binning (4 bits) vs M=32 (5 bits)
        L_4bit = 30 // 16 + 1
        loss_4bit = max(
            sum(1 for q in range(r + 1) if q > (r // L_4bit) * L_4bit)
            for r in range(31)
        )
        self.assertEqual(loss_4bit, 1)
        L_5bit = 30 // 32 + 1
        loss_5bit = max(
            sum(1 for q in range(r + 1) if q > (r // L_5bit) * L_5bit)
            for r in range(31)
        )
        self.assertEqual(loss_5bit, 0)

        # 4. Exhaustive Moore-controller DFS for delayed signal K and headroom h
        # During t = 0..K, obs is identically None in both worlds, so any deterministic
        # mechanism outputs a fixed binary string a_0..a_K of length K + 1; after t = K + 1
        # it sees Some(theta) and can match theta perfectly for 0 additional mistakes.
        for h in range(3):
            for K in range(6):
                can_survive = any(
                    bin(mask).count("1") <= h and ((K + 1) - bin(mask).count("1")) <= h
                    for mask in range(1 << (K + 1))
                )
                self.assertEqual(
                    can_survive,
                    (K + 1 <= 2 * h),
                    f"Mismatch at h={h}, K={K}",
                )


if __name__ == "__main__":
    unittest.main()
