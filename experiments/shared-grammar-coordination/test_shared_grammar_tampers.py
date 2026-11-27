#!/usr/bin/env python3
"""AI-written (28 November 2026) -O-safe Lean verification, receipt writer, and negative tamper
suite for `Becoming.SharedGrammarCoordination`.

Verifies:
1. Clean `0`-axiom (`with_axioms == {}`), `0`-sorry, `0`-warning build via `scratch_build.py`
   on Lean v4.30.0-rc2, emitting or checking `lean-audit.json` with exact `source_sha256` and
   audited declaration names.
2. Zero market words across every declaration name in the module.
3. Six independent semantic negative tampers — mutating a theorem conclusion or witness into a
   well-typed FALSE statement (never an unbound identifier) must fail Lean compilation.
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
SCRATCH_BUILD_DIR = (
    REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/becoming"
)
SCRATCH_BUILD = SCRATCH_BUILD_DIR / "scratch_build.py"
LEAN_TREE = HERE / "lean"
SRC_FILE = LEAN_TREE / "Becoming/SharedGrammarCoordination.lean"
AUDIT_RECEIPT = HERE / "lean-audit.json"

MARKET_WORDS = ("cost", "charge", "budget", "paid", "price", "spent", "credit", "fund")


def _strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def run_scratch_build(tree: Path) -> tuple[int, str, str]:
    proc = subprocess.run(
        [sys.executable, "-B", str(SCRATCH_BUILD), str(tree), "Becoming.SharedGrammarCoordination"],
        capture_output=True,
        text=True,
        cwd=str(REPO_ROOT),
    )
    return proc.returncode, proc.stdout, proc.stderr


def build_and_collect_audit() -> dict:
    rc, out, err = run_scratch_build(LEAN_TREE)
    if rc != 0:
        raise RuntimeError(f"scratch_build failed:\nSTDOUT:\n{out}\nSTDERR:\n{err}")
    report = json.loads(out)
    if "failed" in report or report.get("unclean"):
        raise RuntimeError(f"unclean or failed build: {report}")
    sys.path.insert(0, str(SCRATCH_BUILD_DIR))
    import check_becoming as cb  # type: ignore

    src_bytes = SRC_FILE.read_bytes()
    registry = cb.declarations(src_bytes)
    mod_audit = report["audits"]["Becoming.SharedGrammarCoordination"]
    return {
        "module": "Becoming.SharedGrammarCoordination",
        "status": "passed" if not mod_audit["with_axioms"] else "failed",
        "toolchain": getattr(cb, "TOOLCHAIN", cb.audit_support.TOOLCHAIN),
        "source_path": str(SRC_FILE.relative_to(REPO_ROOT)),
        "source_sha256": hashlib.sha256(src_bytes).hexdigest(),
        "theorems": mod_audit["theorems"],
        "declarations_count": mod_audit["declarations"],
        "with_axioms": mod_audit["with_axioms"],
        "declarations": [item["name"] for item in registry],
    }


class SharedGrammarLeanTests(unittest.TestCase):
    def test_clean_zero_axiom_build_receipt_and_no_market_words(self):
        audit = build_and_collect_audit()
        self.assertEqual(audit["status"], "passed", audit)
        self.assertEqual(audit["with_axioms"], {}, f"Non-empty axioms found: {audit['with_axioms']}")
        self.assertGreaterEqual(audit["theorems"], 18)
        self.assertEqual(len(audit["declarations"]), audit["declarations_count"])
        for decl in audit["declarations"]:
            lower = decl.lower()
            for word in MARKET_WORDS:
                self.assertNotIn(word, lower, f"market word {word!r} in {decl}")
        code_only = _strip_lean_comments(SRC_FILE.read_text(encoding="utf-8"))
        for forbidden in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b"):
            self.assertIsNone(re.search(forbidden, code_only), f"Forbidden token {forbidden} in Lean code")
        if AUDIT_RECEIPT.is_file():
            saved = json.loads(AUDIT_RECEIPT.read_text(encoding="utf-8"))
            self.assertEqual(saved, audit, "lean-audit.json is stale; re-run with --write-receipt")

    def _assert_tamper_fails(self, label: str, target: str, replacement: str):
        orig = SRC_FILE.read_text(encoding="utf-8")
        self.assertIn(target, orig, f"tamper target missing for {label}")
        mutated = orig.replace(target, replacement, 1)
        self.assertNotEqual(orig, mutated, f"tamper no-op for {label}")
        with tempfile.TemporaryDirectory(prefix="sgc_tamper_") as tmp:
            t_tree = Path(tmp) / "lean"
            (t_tree / "Becoming").mkdir(parents=True)
            (t_tree / "Becoming/SharedGrammarCoordination.lean").write_text(mutated, encoding="utf-8")
            rc, out, err = run_scratch_build(t_tree)
            failed = rc != 0
            if not failed:
                try:
                    rep = json.loads(out)
                    mod_a = rep.get("audits", {}).get("Becoming.SharedGrammarCoordination", {})
                    failed = ("failed" in rep) or bool(rep.get("unclean")) or bool(mod_a.get("with_axioms"))
                except json.JSONDecodeError:
                    failed = True
            self.assertTrue(
                failed,
                f"Tamper {label!r} unexpectedly passed Lean check!\nSTDOUT:\n{out}\nSTDERR:\n{err}",
            )

    def test_tamper_1_false_obsA_closed_loop_viability(self):
        """Claiming an obsA-only policy is closed-loop viable across healthy starts must fail."""
        self._assert_tamper_fails(
            "obsA_viable",
            "theorem no_obsA_policy_closed_loop_viable (f : Bool → Bool) :\n"
            "    ¬ (∀ st, PlantHealthy st →\n"
            "        Viability.Kernel (detProcess (plantStep (fun s => f (obsA s)))) PlantSafe st)",
            "theorem no_obsA_policy_closed_loop_viable (f : Bool → Bool) :\n"
            "    (∀ st, PlantHealthy st →\n"
            "        Viability.Kernel (detProcess (plantStep (fun s => f (obsA s)))) PlantSafe st)",
        )

    def test_tamper_2_false_obsB_closed_loop_viability(self):
        """Claiming an obsB-only policy is closed-loop viable across healthy starts must fail."""
        self._assert_tamper_fails(
            "obsB_viable",
            "theorem no_obsB_policy_closed_loop_viable (g : Bool → Bool) :\n"
            "    ¬ (∀ st, PlantHealthy st →\n"
            "        Viability.Kernel (detProcess (plantStep (fun s => g (obsB s)))) PlantSafe st)",
            "theorem no_obsB_policy_closed_loop_viable (g : Bool → Bool) :\n"
            "    (∀ st, PlantHealthy st →\n"
            "        Viability.Kernel (detProcess (plantStep (fun s => g (obsB s)))) PlantSafe st)",
        )

    def test_tamper_3_false_always_true_constant_policy_viable(self):
        """Claiming blind constant throttling (AlwaysSafe) is closed-loop viable must fail."""
        self._assert_tamper_fails(
            "always_true_viable",
            "theorem no_always_true_policy_viable :\n"
            "    ¬ Viability.Kernel (detProcess (plantStep (fun _ => true))) PlantSafe stHighFalse",
            "theorem no_always_true_policy_viable :\n"
            "    Viability.Kernel (detProcess (plantStep (fun _ => true))) PlantSafe stHighFalse",
        )

    def test_tamper_4_false_written_reserve_equals_obsA(self):
        """Claiming obsA alone equals isLowReserve must fail."""
        self._assert_tamper_fails(
            "obsA_recovers_isLow",
            "theorem writtenReserve_eq_isLow (st : PlantState) :\n"
            "    writtenReserve st = isLowReserve st.reserve",
            "theorem writtenReserve_eq_isLow (st : PlantState) :\n"
            "    obsA st = isLowReserve st.reserve",
        )

    def test_tamper_5_false_paced_stock_survival(self):
        """Claiming PacedStock impossible witness keeps Goes for all t must fail."""
        self._assert_tamper_fails(
            "paced_stock_survives",
            "∃ t, ¬ LineOnAStock.Goes PacedStock.SandwichWitness.need",
            "∀ t, LineOnAStock.Goes PacedStock.SandwichWitness.need",
        )

    def test_tamper_6_false_oneway_entails_unrestricted(self):
        """Claiming upstream-only dynamics entail Unrestricted significance must fail."""
        self._assert_tamper_fails(
            "oneway_entails_unrestricted",
            "¬ (∀ (U' : EndogenousOrder.OrderUpdater Nat) (sig : Pos → Nat → F → Prop),\n"
            "        (∀ t, U'.posAt feedback t S.hops = 0) → Unrestricted sig)",
            "(∀ (U' : EndogenousOrder.OrderUpdater Nat) (sig : Pos → Nat → F → Prop),\n"
            "        (∀ t, U'.posAt feedback t S.hops = 0) → Unrestricted sig)",
        )


if __name__ == "__main__":
    if "--write-receipt" in sys.argv:
        data = build_and_collect_audit()
        if data["status"] != "passed":
            raise SystemExit(f"Cannot write failing receipt: {data}")
        AUDIT_RECEIPT.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Wrote verified 0-axiom receipt: {AUDIT_RECEIPT} ({data['theorems']} theorems, {data['declarations_count']} declarations)")
        raise SystemExit(0)
    unittest.main()
