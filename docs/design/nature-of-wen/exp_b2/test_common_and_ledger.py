"""Unit tests for exp_b2 common.py, d_ledger.py, and cost_counter.py."""
from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
from pathlib import Path
import sys
import unittest

EXP_B2_DIR = Path(__file__).resolve().parent
if str(EXP_B2_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B2_DIR))

from common import (  # noqa: E402
    BindingId,
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffTable,
    ReceiptRecord,
    compute_evidence_digest,
    compute_source_digest,
    compute_type_digest,
    eval_handoff_table,
    is_strict_bool,
    is_strict_int,
    validate_receipt_strict,
)
from cost_counter import audit_ast_hygiene  # noqa: E402
from d_ledger import (  # noqa: E402
    LeanKernelTarget,
    LedgerTargetSpec,
    evaluate_d_ledger,
)


def _sample_decl(
    decl_name: str = "Dao.Core.Observation.agreeRefutesClosedCert",
    decl_kind: str = "theorem",
    type_head: str = "And",
    axioms: list[str] | None = None,
    n_binders: int = 10,
) -> dict:
    binders = [
        {
            "index": i,
            "fvarId": f"_uniq.{100 + i}",
            "name": f"b{i}",
            "binderInfo": "explicit",
            "isInstImplicit": False,
            "isHigherOrderArrow": False,
            "typePretty": "Prop",
        }
        for i in range(n_binders)
    ]
    return {
        "elaborated": True,
        "declName": decl_name,
        "declKind": decl_kind,
        "axioms": [] if axioms is None else axioms,
        "typeHead": type_head,
        "isRecursive": False,
        "binders": binders,
        "conclusionUsedFVars": ["_uniq.100"],
        "valueUsedFVars": ["_uniq.100"],
        "bodyUsedBinders": ["b0"],
        "branchUsedBinders": [["b0"]],
        "structureFields": [],
    }


def _sample_bundle(decl: dict) -> dict:
    return {"elaborated": True, "errors": [], "declarations": [decl]}


class CommonAndLedgerTests(unittest.TestCase):
    def test_strict_bool_and_int(self) -> None:
        self.assertTrue(is_strict_bool(True))
        self.assertTrue(is_strict_bool(False))
        self.assertFalse(is_strict_bool(1))
        self.assertFalse(is_strict_bool(0))
        self.assertFalse(is_strict_bool("false"))
        self.assertTrue(is_strict_int(0))
        self.assertTrue(is_strict_int(1))
        self.assertFalse(is_strict_int(True))
        self.assertFalse(is_strict_int(False))

    def test_ast_hygiene_on_exp_b2_core(self) -> None:
        reports = audit_ast_hygiene(
            (EXP_B2_DIR / "common.py", EXP_B2_DIR / "d_ledger.py", EXP_B2_DIR / "cost_counter.py")
        )
        for rep in reports:
            self.assertEqual(rep.bare_asserts, 0, rep.path)
            self.assertEqual(rep.float_literals, 0, rep.path)
            self.assertEqual(rep.semicolons, 0, rep.path)
            self.assertEqual(rep.forbidden_imports, (), rep.path)
            self.assertEqual(rep.long_lines, (), rep.path)

    def test_ledger_passes_valid_and_blocks_spoofing(self) -> None:
        decl = _sample_decl()
        src_digest = compute_source_digest("theorem agreeRefutesClosedCert := sorry_free")
        ty_digest = compute_type_digest(decl)
        bid = BindingId(
            module="Dao.Core.Observation",
            decl_name=decl["declName"],
            decl_kind="theorem",
            binder_index=0,
            fvar_id="_uniq.100",
            source_digest=src_digest,
            type_digest=ty_digest,
        )
        payload = {"claim": "agree_refutes_closed_cert", "branch": "all"}
        rec = ReceiptRecord(
            receipt_id="r1",
            seq=2,
            binding_id=bid,
            target=decl["declName"],
            evidence_digest=compute_evidence_digest(decl["declName"], payload),
            expected_payload=payload,
            binder_count=10,
            discharged=True,
            reason="kernel_verified",
            unit="prop_predicate",
            window="stage_1",
            polarity="support",
            standing="LI",
            verified=True,
            stale=False,
            pre_reg_epoch=0,
            receipt_epoch=1,
            pre_reg_seq=1,
            eval_data_isolated=True,
            strength="FormallyProved",
            exact_ratio=(1, 1),
        )
        spec = LedgerTargetSpec(
            target_id="T-B1",
            expected_target_ref="agree_refutes_closed_cert",
            expected_unit="prop_predicate",
            expected_window="stage_1",
            expected_polarity="support",
            lean_targets=(
                LeanKernelTarget(
                    module="Dao.Core.Observation",
                    decl_name=decl["declName"],
                    decl_kind="theorem",
                    source_digest=src_digest,
                    expected_binder_count=10,
                    expected_type_head="And",
                    expected_type_digest=ty_digest,
                ),
            ),
            expected_binding_ids=(bid,),
            expected_ratio=(1, 1),
        )
        req = EvalRequest("Agent-A", "w_front", "Cut", 2, 1, 1, 10, 1, 1, "att:1", True)
        norms = (ExecNorm("n1", ("Agent-A",), "w_front", ("Cut",), 20, False),)
        bundles = {decl["declName"]: _sample_bundle(decl)}

        ok_v = evaluate_d_ledger(spec, (rec,), req, norms, (), 5, export_bundles=bundles)
        self.assertTrue(ok_v.passed, ok_v.reasons)

        # Reject int masquerading as bool in discharged
        bad_bool = replace(rec, discharged=1)  # type: ignore[arg-type]
        v_bool = evaluate_d_ledger(spec, (bad_bool,), req, norms, (), 5, export_bundles=bundles)
        self.assertFalse(v_bool.passed)
        self.assertTrue(any("non_strict_discharged_bool" in r for r in v_bool.reasons))

        # Reject tampered evidence_digest
        bad_ev = replace(rec, evidence_digest="0" * 64)
        v_ev = evaluate_d_ledger(spec, (bad_ev,), req, norms, (), 5, export_bundles=bundles)
        self.assertFalse(v_ev.passed)
        self.assertTrue(any("evidence_digest_spoof_or_mismatch" in r for r in v_ev.reasons))

        # Reject stale source_digest
        stale_bid = replace(bid, source_digest="f" * 64)
        stale_rec = replace(rec, binding_id=stale_bid)
        v_stale = evaluate_d_ledger(spec, (stale_rec,), req, norms, (), 5, export_bundles=bundles)
        self.assertFalse(v_stale.passed)
        self.assertTrue(any("stale_source_digest" in r for r in v_stale.reasons))

        # Reject wrong binder_count parity
        bad_bc = replace(rec, binder_count=9)
        v_bc = evaluate_d_ledger(spec, (bad_bc,), req, norms, (), 5, export_bundles=bundles)
        self.assertFalse(v_bc.passed)
        self.assertTrue(any("binder_count_parity_mismatch" in r for r in v_bc.reasons))

        # Reject typeHead mismatch
        bad_head_decl = _sample_decl(type_head="PropConst:False")
        v_head = evaluate_d_ledger(
            spec, (rec,), req, norms, (), 5,
            export_bundles={decl["declName"]: _sample_bundle(bad_head_decl)},
        )
        self.assertFalse(v_head.passed)
        self.assertTrue(any("type_head_mismatch" in r for r in v_head.reasons))

        # Reject nonzero axioms
        ax_decl = _sample_decl(axioms=["customAx"])
        v_ax = evaluate_d_ledger(
            spec, (rec,), req, norms, (), 5,
            export_bundles={decl["declName"]: _sample_bundle(ax_decl)},
        )
        self.assertFalse(v_ax.passed)
        self.assertTrue(any("nonzero_axioms" in r for r in v_ax.reasons))

        # Reject missing exact_ratio when expected_ratio is set (P1-06)
        no_ratio = replace(rec, exact_ratio=None)
        v_ratio = evaluate_d_ledger(spec, (no_ratio,), req, norms, (), 5, export_bundles=bundles)
        self.assertFalse(v_ratio.passed)
        self.assertTrue(any("missing_exact_ratio" in r for r in v_ratio.reasons))

    def test_handoff_table_fixes_p1_05(self) -> None:
        # Reject negative metrics and out-of-domain post_states, compute domain-only stock_post_min
        tbl_good = HandoffTable(
            states=("s1", "s2"),
            post_states=("p1", "p2"),
            probe_safe={"s1": True, "s2": True},
            probe_delay=1,
            probe_cost=1,
            transitions=(
                ("s1", "p1", "o1", 6, 5, 5),
                ("s2", "p2", "o2", 5, 5, 5),
                ("outside", "p1", "o1", 1, 5, 5),
            ),
            menu=(("actA", 5, 2, 2),),
            observed_report="o1",
        )
        res = eval_handoff_table(tbl_good)
        self.assertTrue(res.valid)
        self.assertEqual(res.stock_post_min, 5)
        self.assertTrue(res.all_branches_recoverable)
        self.assertFalse(res.empty_image)
        self.assertEqual(res.branch_selectors, {"o1": "actA", "o2": "actA"})

        tbl_neg = replace(tbl_good, probe_cost=-1)
        res_neg = eval_handoff_table(tbl_neg)
        self.assertFalse(res_neg.valid)


if __name__ == "__main__":
    unittest.main()
