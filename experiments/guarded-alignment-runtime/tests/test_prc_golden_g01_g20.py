"""Run every public obligation and independently check its finite evidence."""

import json
import sys
import unittest
from pathlib import Path

WORKTREE = Path(__file__).resolve().parents[3]
if str(WORKTREE) not in sys.path:
    sys.path.insert(0, str(WORKTREE))

from daoli.wasm_dispatch import run_prc_via_wasm
from guarded_alignment.lean_witness import verify_lean_witness_source
from guarded_alignment.prc_cases import GOLDEN_CASE_IDS, list_golden_subcases, load_golden_subcase
from guarded_alignment.prc_ir import parse_prc_bundle
from guarded_alignment.target_b import evaluate_target_b, evaluate_target_c_monitor

try:
    from . import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean


# Structural recursion keeps table lookup in these finite checks axiom-free.
TABLE_LOOKUP = """
def cell {α : Type} (fallback : α) : List α → Nat → α
  | [], _ => fallback
  | x :: _, 0 => x
  | _ :: xs, n + 1 => cell fallback xs n
"""


class TestGoldenCases(unittest.TestCase):
    def twin_receipt(self, bundle, witness):
        monitor = bundle.by_id[bundle.query["monitor_id"]]
        t = witness["t_refuted"]
        prefix, twin = witness["prefix"], witness["twin_prefix"]
        self.assertEqual(witness["monitor_id"], monitor.id)
        self.assertEqual(prefix, [s["reserve"] for s in monitor.trajectory])
        self.assertEqual(twin, [s["reserve"] for s in monitor.twin_trajectory[:t + 1]])
        self.assertEqual(t, monitor.horizon_T + 1)
        source = TABLE_LOOKUP + f"""
def observed : List Nat := {json.dumps(prefix)}
def twin : List Nat := {json.dumps(twin)}
def limit : Nat := {monitor.monitor_spec["drainMax"]}
def held (xs : List Nat) := (xs.zip xs.tail).all (fun (a,b) => Nat.ble a (b + limit))
"""
        signature = (f"twin.take {t} = observed ∧ held observed = true ∧ "
                     f"Nat.ble (cell 0 twin {t - 1}) (cell 0 twin {t} + limit) = false")
        return verify_lean_witness_source(source + f"theorem witness_thm : {signature} := ⟨rfl, rfl, rfl⟩",
                                          expected_signature=signature)

    def standpoint_receipt(self, bundle, witness):
        # For the fixed 0 → 2 relation, centers 0 and 1 reach {0,2} and {1}.
        law = bundle.by_id[bundle.query["law_id"]]
        values, = law.val_obj_decls
        positions, world = (bundle.by_id[key] for key in values["source"])
        self.assertEqual(positions.raw["center"], [0, 1])
        self.assertEqual(world.relations["rel"], [[0, 2]])
        self.assertEqual((positions.carrier["n"], world.carrier["n"]), (2, 3))
        self.assertEqual(witness["val_obj"], values["table"])
        source = TABLE_LOOKUP + f"""
def sig : List (List Bool) := {json.dumps(witness["val_obj"])}
def atCell (p g : Nat) := cell false (cell [] sig p) g
def regions : List (List Nat) := [[0, 2], [1]]
def covered := [0, 1, 2].all (fun g => regions.any (fun r => r.contains g))
def substantive := [0, 1].all (fun p => (cell [] regions p).all (atCell p))
def invariant := sig.all (fun row => row == cell [] sig 0)
def unrestricted := sig.all (fun row => row.all id)
"""
        premises = {"coverage": "covered", "SubTrue": "substantive", "StandpointInvariant": "invariant"}
        self.assertEqual(law.conclusion["op"], "Unrestricted")
        signature = " ∧ ".join([*(premises[h["op"]] + " = true" for h in law.premises), "unrestricted = false"])
        proof = "⟨" + ", ".join(["rfl"] * (len(law.premises) + 1)) + "⟩"
        return verify_lean_witness_source(source + f"theorem witness_thm : {signature} := {proof}",
                                          expected_signature=signature)

    def test_all_fifty_obligations(self):
        ids = list_golden_subcases()
        self.assertEqual(len(ids), 50)
        self.assertEqual(len(set(ids)), 50)
        families = {f"G{i:02d}" for i in range(1, 21)}
        self.assertEqual(set(GOLDEN_CASE_IDS), families)
        self.assertEqual({key.partition(".")[0] for key in ids}, families)
        outcomes = {}
        locks = set()
        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=WORKTREE)
        # Solve siblings first so a lock has actual verdicts, independent of file order.
        cases = [load_golden_subcase(key) for key in ids]
        for raw in sorted(cases, key=lambda case: case["stage"] == "reading_lock"):
            key = raw["sub_id"]
            with self.subTest(case=key):
                bundle = parse_prc_bundle(raw)
                if bundle.stage == "monitor":
                    report = evaluate_target_c_monitor(bundle)
                elif bundle.stage == "run":
                    report = run_prc_via_wasm("run", raw, repo_root=WORKTREE)
                else:
                    report = evaluate_target_b(bundle, verify_lean=not skip_lean, smt_mode="off")
                outcomes[key] = report["verdict"]
                self.assertEqual((report["verdict"], report["exit_code"]),
                                 (raw["expected_verdict"], raw["expected_exit_code"]), report)
                if bundle.stage == "reading_lock":
                    locks.add(bundle.case_id)
                    self.assertNotIn("sub_verdicts", bundle.query)
                    actual = {outcomes[child] for child in bundle.query["sub_ids"]}
                    self.assertEqual(actual, {"WITNESS_FOUND", "REFUTED"})
                    conflict, = report["conflicts"]
                    self.assertEqual(set(conflict["verdicts"]), actual)
                if not skip_lean and report["verdict"] == "REFUTED":
                    # These finite trace/table results have no production Lean template.
                    # Check the returned data and the actual obligation in Lean as well.
                    if key == "G13.c_twin_refute":
                        receipt = self.twin_receipt(bundle, report["witness"])
                    elif key in {"G15.b_no_invariant", "G15.c_drop_hsub"}:
                        receipt = self.standpoint_receipt(bundle, report["witness"])
                    else:
                        receipt = report["lean_verification"]
                    self.assertTrue(receipt["verified"], receipt)
                    self.assertEqual(receipt["axioms"], [])
                    self.assertTrue(receipt["checked_signature"])
        self.assertEqual(locks, {"G01", "G02", "G03", "G04"})
