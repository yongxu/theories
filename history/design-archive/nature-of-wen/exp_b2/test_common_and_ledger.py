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
    SemanticKey,
    compute_evidence_digest,
    compute_source_digest,
    compute_type_digest,
    eval_handoff_table,
    is_strict_bool,
    is_strict_int,
    sha256_json,
    strict_member,
    validate_receipt_strict,
)
from cost_counter import audit_ast_hygiene  # noqa: E402
from d_ledger import (  # noqa: E402
    TAINT_EFF,
    TAINT_S2,
    LeanKernelTarget,
    LedgerTargetSpec,
    WallTaint,
    evaluate_d_ledger,
    verify_lean_export_target,
)


def _sample_decl(
    decl_name: str = "Dao.Core.Observation.agreeRefutesClosedCert",
    decl_kind: str = "theorem",
    type_head: str = "And",
    axioms: list[str] | None = None,
    n_binders: int = 10,
    conclusion_pretty: str = "True /\\ True",
    struct_field_types: list[dict[str, str]] | None = None,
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
        "inspectionErrors": [],
        "declName": decl_name,
        "declKind": decl_kind,
        "axioms": [] if axioms is None else axioms,
        "typeHead": type_head,
        "conclusionPretty": conclusion_pretty,
        "isRecursive": False,
        "binders": binders,
        "conclusionUsedFVars": ["_uniq.100"],
        "valueUsedFVars": ["_uniq.100"],
        "bodyUsedBinders": ["b0"],
        "proofBranchesResolved": True,
        "branchUsedBinders": [],
        "structureFields": [],
        "structureFieldTypes": [] if struct_field_types is None else struct_field_types,
    }


def _sample_bundle(decl: dict) -> dict:
    return {"elaborated": True, "errors": [], "declarations": [decl]}


def _sample_semantic_key(
    target_ref: str = "agree_refutes_closed_cert",
    epoch: int = 1,
    role: str = "actual_in_d",
    scope: str = "C2-HORIZON",
    unit: str = "prop_predicate",
    source: str = "Observation",
    slot_ty: str = "Prop",
) -> SemanticKey:
    return SemanticKey(
        target_ref=target_ref,
        epoch=epoch,
        role=role,
        scope=scope,
        unit=unit,
        source=source,
        slot_ty=slot_ty,
    )


def _sample_setup() -> tuple[dict, str, str, BindingId, ReceiptRecord, LedgerTargetSpec]:
    decl = _sample_decl()
    src_digest = compute_source_digest("theorem agreeRefutesClosedCert := sorry_free")
    ty_digest = compute_type_digest(decl)
    sk = _sample_semantic_key()
    bid = BindingId(
        module="Dao.Core.Observation",
        decl_name=decl["declName"],
        decl_kind="theorem",
        binder_index=0,
        binder_name="b0",
        source_digest=src_digest,
        type_digest=ty_digest,
        semantic_key=sk,
        fvar_id="_uniq.100",
    )
    act_state = {"agree_u1_u2": True, "closed_cert": True}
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
        actual_state_digest=sha256_json(act_state),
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
        expected_epoch=1,
        expected_scope="C2-HORIZON",
        expected_source="Observation",
        expected_ratio=(1, 1),
        requires_actual_state=True,
    )
    return (decl, src_digest, ty_digest, bid, rec, spec)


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

    def test_strict_member_rejects_bool_int_confusion(self) -> None:
        self.assertFalse(strict_member(1, (True,)))
        self.assertFalse(strict_member(0, (False,)))
        self.assertFalse(strict_member(True, (1,)))
        self.assertFalse(strict_member(False, (0,)))
        self.assertFalse(strict_member(1, {True}))
        self.assertTrue(strict_member(True, (True, False)))
        self.assertTrue(strict_member(1, (1, 2)))
        self.assertTrue(strict_member("ok", ("ok", "no")))

    def test_semantic_key_and_binding_id_equality(self) -> None:
        sk1 = _sample_semantic_key()
        self.assertEqual(sk1.validate(), [])
        sk_bad_epoch = _sample_semantic_key(epoch=True)  # type: ignore[arg-type]
        self.assertIn("semantic_key_invalid_epoch", sk_bad_epoch.validate())
        self.assertNotEqual(sk1, sk_bad_epoch)
        sk_empty = _sample_semantic_key(slot_ty="")
        self.assertIn("semantic_key_invalid_slot_ty", sk_empty.validate())

        b1 = BindingId("M", "M.d", "theorem", 1, "b1", "a" * 64, "b" * 64, sk1, "_uniq.1")
        b2 = BindingId("M", "M.d", "theorem", 1, "b1", "a" * 64, "b" * 64, sk1, "_uniq.905")
        self.assertEqual(b1, b2)
        self.assertEqual(hash(b1), hash(b2))
        self.assertEqual(b1.as_tuple(), b2.as_tuple())
        b_bool = BindingId(
            "M", "M.d", "theorem", True, "b1",  # type: ignore[arg-type]
            "a" * 64, "b" * 64, sk1, "_uniq.1",
        )
        self.assertNotEqual(b1, b_bool)
        self.assertIn("binding_invalid_binder_index", b_bool.validate())

    def test_compute_type_digest_captures_conclusion_and_fields(self) -> None:
        d1 = _sample_decl(conclusion_pretty="P -> Q")
        d2 = _sample_decl(conclusion_pretty="P -> R")
        self.assertNotEqual(compute_type_digest(d1), compute_type_digest(d2))
        s1 = _sample_decl(
            decl_kind="structure",
            type_head="Type",
            n_binders=0,
            struct_field_types=[{"name": "x", "typePretty": "Nat"}],
        )
        s2 = _sample_decl(
            decl_kind="structure",
            type_head="Type",
            n_binders=0,
            struct_field_types=[{"name": "x", "typePretty": "Bool"}],
        )
        self.assertNotEqual(compute_type_digest(s1), compute_type_digest(s2))

    def test_ast_hygiene_on_exp_b2_core(self) -> None:
        reports = audit_ast_hygiene(
            (
                EXP_B2_DIR / "common.py",
                EXP_B2_DIR / "d_ledger.py",
                EXP_B2_DIR / "cost_counter.py",
                EXP_B2_DIR / "test_common_and_ledger.py",
            )
        )
        for rep in reports:
            self.assertEqual(rep.bare_asserts, 0, rep.path)
            self.assertEqual(rep.float_literals, 0, rep.path)
            self.assertEqual(rep.semicolons, 0, rep.path)
            self.assertEqual(rep.forbidden_imports, (), rep.path)
            self.assertEqual(rep.long_lines, (), rep.path)

    def test_ledger_passes_valid_and_blocks_spoofing(self) -> None:
        decl, _, _, bid, rec, spec = _sample_setup()
        act_state = {"agree_u1_u2": True, "closed_cert": True}
        req = EvalRequest("Agent-A", "w_front", "Cut", 2, 1, 1, 10, 1, 1, "att:1", True)
        norms = (ExecNorm("n1", ("Agent-A",), "w_front", ("Cut",), 20, False),)
        bundles = {decl["declName"]: _sample_bundle(decl)}

        ok_v = evaluate_d_ledger(
            spec, (rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertTrue(ok_v.passed, ok_v.reasons)

        # Reject binder_index=999 bypass in both validate_receipt_strict and D-Ledger
        bad_idx_bid = replace(bid, binder_index=999)
        bad_idx_rec = replace(rec, binding_id=bad_idx_bid)
        self.assertTrue(
            any(
                "binder_index_out_of_range" in e
                for e in validate_receipt_strict(bad_idx_rec, expected_binder_count=10)
            )
        )
        v_idx = evaluate_d_ledger(
            spec, (bad_idx_rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_idx.passed)
        self.assertTrue(any("binder_index_out_of_range" in r for r in v_idx.reasons))

        bad_spec_idx = replace(spec, expected_binding_ids=(bad_idx_bid,))
        v_spec_idx = evaluate_d_ledger(
            bad_spec_idx, (bad_idx_rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_spec_idx.passed)
        self.assertTrue(any("spec_binder_index_out_of_range" in r for r in v_spec_idx.reasons))

        # Reject binder_name mismatch
        bad_name_bid = replace(bid, binder_name="wrong_name")
        bad_name_rec = replace(rec, binding_id=bad_name_bid)
        v_bname = evaluate_d_ledger(
            spec, (bad_name_rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_bname.passed)
        self.assertTrue(any("binder_name_mismatch" in r for r in v_bname.reasons))

        # Reject SemanticKey tampering
        tampered_sk = replace(bid.semantic_key, scope="OTHER-SCOPE")
        tampered_bid = replace(bid, semantic_key=tampered_sk)
        tampered_rec = replace(rec, binding_id=tampered_bid)
        v_sk = evaluate_d_ledger(
            spec, (tampered_rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_sk.passed)
        self.assertTrue(any("semantic_key_scope_mismatch" in r for r in v_sk.reasons))

        # Reject int masquerading as bool in discharged
        bad_bool = replace(rec, discharged=1)  # type: ignore[arg-type]
        v_bool = evaluate_d_ledger(
            spec, (bad_bool,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_bool.passed)
        self.assertTrue(any("non_strict_discharged_bool" in r for r in v_bool.reasons))

        # Reject tampered evidence_digest and expected_payload mismatch
        bad_ev = replace(rec, evidence_digest="0" * 64)
        v_ev = evaluate_d_ledger(
            spec, (bad_ev,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_ev.passed)
        self.assertTrue(any("evidence_digest_spoof_or_mismatch" in r for r in v_ev.reasons))
        self.assertTrue(
            any(
                "expected_payload_mismatch" in e
                for e in validate_receipt_strict(rec, expected_payload={"claim": "other"})
            )
        )

        # Reject empty expected_payload
        empty_pl_rec = replace(
            rec,
            expected_payload={},
            evidence_digest=compute_evidence_digest(rec.target, {}),
        )
        self.assertTrue(
            any(
                "invalid_or_empty_expected_payload" in e
                for e in validate_receipt_strict(empty_pl_rec)
            )
        )

        # Reject actual_state_digest mismatch when actual_state differs
        bad_state = {"agree_u1_u2": False, "closed_cert": True}
        v_state = evaluate_d_ledger(
            spec, (rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=bad_state,
        )
        self.assertFalse(v_state.passed)
        self.assertTrue(any("actual_state_digest_mismatch" in r for r in v_state.reasons))

        # Reject eval_data_isolated=False
        v_iso = evaluate_d_ledger(
            spec, (rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state, eval_data_isolated=False,
        )
        self.assertFalse(v_iso.passed)
        self.assertTrue(any("eval_data_not_isolated_global" in r for r in v_iso.reasons))

        # Reject stale source_digest, wrong binder_count, typeHead, nonzero axioms, missing ratio
        stale_bid = replace(bid, source_digest="f" * 64)
        stale_rec = replace(rec, binding_id=stale_bid)
        v_stale = evaluate_d_ledger(
            spec, (stale_rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_stale.passed)
        self.assertTrue(any("stale_source_digest" in r for r in v_stale.reasons))

        bad_bc = replace(rec, binder_count=9)
        v_bc = evaluate_d_ledger(
            spec, (bad_bc,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_bc.passed)
        self.assertTrue(any("binder_count_parity_mismatch" in r for r in v_bc.reasons))

        bad_head_decl = _sample_decl(type_head="PropConst:False")
        v_head = evaluate_d_ledger(
            spec, (rec,), req, norms, (), 5,
            export_bundles={decl["declName"]: _sample_bundle(bad_head_decl)},
            actual_state=act_state,
        )
        self.assertFalse(v_head.passed)
        self.assertTrue(any("type_head_mismatch" in r for r in v_head.reasons))

        ax_decl = _sample_decl(axioms=["customAx"])
        v_ax = evaluate_d_ledger(
            spec, (rec,), req, norms, (), 5,
            export_bundles={decl["declName"]: _sample_bundle(ax_decl)},
            actual_state=act_state,
        )
        self.assertFalse(v_ax.passed)
        self.assertTrue(any("nonzero_axioms" in r for r in v_ax.reasons))

        no_ratio = replace(rec, exact_ratio=None)
        v_ratio = evaluate_d_ledger(
            spec, (no_ratio,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_ratio.passed)
        self.assertTrue(any("missing_exact_ratio" in r for r in v_ratio.reasons))

        # Refute receipt with slot_ref="" yields Refuted
        ref_pl = {"claim": "counterexample"}
        ref_rec = replace(
            rec,
            receipt_id="r_ref",
            seq=3,
            polarity="refute",
            expected_payload=ref_pl,
            evidence_digest=compute_evidence_digest(rec.target, ref_pl),
            slot_ref="",
        )
        v_ref = evaluate_d_ledger(
            spec, (rec, ref_rec), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_ref.passed)
        self.assertEqual(v_ref.verdict, "Refuted")

        # Reject unregistered declaration on extra receipt (UNBUNDLED_EXTRA_SLOT_999)
        unreg_bid = replace(bid, decl_name="M.unbundled", binder_index=999)
        unreg_pl = {"slot": "unbundled"}
        unreg_rec = replace(
            rec,
            receipt_id="r_unreg",
            seq=4,
            binding_id=unreg_bid,
            target="M.unbundled",
            expected_payload=unreg_pl,
            evidence_digest=compute_evidence_digest("M.unbundled", unreg_pl),
            binder_count=1000,
        )
        v_unreg = evaluate_d_ledger(
            spec, (rec, unreg_rec), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_unreg.passed)
        self.assertTrue(any("receipt_unregistered_lean_decl" in r for r in v_unreg.reasons))

    def test_handoff_mandatory_and_evidence_digest_crosscheck(self) -> None:
        decl, _, _, _, rec, spec = _sample_setup()
        act_state = {"agree_u1_u2": True, "closed_cert": True}
        req = EvalRequest("Agent-A", "w_front", "Cut", 2, 1, 1, 10, 1, 1, "att:1", True)
        norms = (ExecNorm("n1", ("Agent-A",), "w_front", ("Cut",), 20, False),)
        bundles = {decl["declName"]: _sample_bundle(decl)}
        tbl = HandoffTable(
            states=("s1",),
            post_states=("p1",),
            probe_safe={"s1": True},
            probe_delay=1,
            probe_cost=1,
            transitions=(("s1", "p1", "o1", 6, 5, 5),),
            menu=(("actA", 5, 2, 2),),
            observed_report="o1",
        )
        h_res = eval_handoff_table(tbl)
        h_spec = replace(spec, requires_handoff=True, min_post_stock=5)

        # Missing handoff_table fails closed
        v_miss_tbl = evaluate_d_ledger(
            h_spec, (rec,), req, norms, (), 5,
            export_bundles=bundles, handoff_table=None, actual_state=act_state,
        )
        self.assertFalse(v_miss_tbl.passed)
        self.assertIn("missing_mandatory_handoff_table", v_miss_tbl.reasons)

        # Missing handoff_evidence_digest on receipts fails closed
        v_miss_rec = evaluate_d_ledger(
            h_spec, (rec,), req, norms, (), 5,
            export_bundles=bundles, handoff_table=tbl, actual_state=act_state,
        )
        self.assertFalse(v_miss_rec.passed)
        self.assertIn("missing_handoff_receipt", v_miss_rec.reasons)

        # Mismatched handoff_evidence_digest fails closed
        bad_h_rec = replace(rec, handoff_evidence_digest="f" * 64)
        v_bad_h = evaluate_d_ledger(
            h_spec, (bad_h_rec,), req, norms, (), 5,
            export_bundles=bundles, handoff_table=tbl, actual_state=act_state,
        )
        self.assertFalse(v_bad_h.passed)
        self.assertTrue(any("handoff_evidence_digest_mismatch" in r for r in v_bad_h.reasons))

        # Matching handoff_evidence_digest passes
        good_h_rec = replace(rec, handoff_evidence_digest=h_res.evidence_digest)
        v_ok_h = evaluate_d_ledger(
            h_spec, (good_h_rec,), req, norms, (), 5,
            export_bundles=bundles, handoff_table=tbl, actual_state=act_state,
        )
        self.assertTrue(v_ok_h.passed, v_ok_h.reasons)

    def test_handoff_table_fixes_p1_05(self) -> None:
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

    def test_group_b_and_c_absorbed_into_d_ledger(self) -> None:
        decl, src_digest, ty_digest, bid, rec, spec = _sample_setup()
        act_state = {"agree_u1_u2": True, "closed_cert": True}
        req = EvalRequest("Agent-A", "w_front", "Cut", 2, 1, 1, 10, 1, 1, "att:gc", True)
        norms = (ExecNorm("n1", ("Agent-A",), "w_front", ("Cut",), 20, False),)
        bundles = {decl["declName"]: _sample_bundle(decl)}

        # Group C.1: actual_in_d role uniqueness when requires_actual_state=True
        aliased_bid = replace(bid, semantic_key=replace(bid.semantic_key, role="hPremise"))
        aliased_spec = replace(spec, expected_binding_ids=(aliased_bid,))
        aliased_rec = replace(rec, binding_id=aliased_bid)
        v_alias = evaluate_d_ledger(
            aliased_spec, (aliased_rec,), req, norms, (), 5,
            export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_alias.passed)
        self.assertIn("invalid_or_aliased_actual_in_d_role", v_alias.reasons)

        # Group C.2: WallTaint bitmask validation (KNOWN_TAINT_MASK = 15)
        self.assertEqual(WallTaint.from_flags(15)[1], True)
        self.assertEqual(WallTaint.from_flags(16)[1], False)
        v_bit16 = evaluate_d_ledger(
            replace(spec, binding_taints=(("actual_in_d", 16),)),
            (rec,), req, norms, (), 5, export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_bit16.passed)
        self.assertIn("invalid_taint_flags:actual_in_d", v_bit16.reasons)

        # Group C.3: m4_risk_authorized strict-bool gating
        v_m4_str = evaluate_d_ledger(
            replace(
                spec,
                binding_taints=(("actual_in_d", TAINT_S2),),
                m4_risk_authorized="false",  # type: ignore[arg-type]
            ),
            (rec,), req, norms, (), 5, export_bundles=bundles, actual_state=act_state,
        )
        self.assertFalse(v_m4_str.passed)
        self.assertIn("non_strict_m4_risk_authorized_bool", v_m4_str.reasons)
        self.assertIn("wall_taint_non_s1_unauthorized", v_m4_str.reasons)

        v_m4_ok = evaluate_d_ledger(
            replace(spec, binding_taints=(("actual_in_d", TAINT_S2),), m4_risk_authorized=True),
            (rec,), req, norms, (), 5, export_bundles=bundles, actual_state=act_state,
        )
        self.assertTrue(v_m4_ok.passed, v_m4_ok.reasons)

        # TAINT_EFF alone passes M3/M4 bitmask check (anchor discharge belongs to ΔΦ_min)
        v_eff = evaluate_d_ledger(
            replace(spec, binding_taints=(("actual_in_d", TAINT_EFF),)),
            (rec,), req, norms, (), 5, export_bundles=bundles, actual_state=act_state,
        )
        self.assertTrue(v_eff.passed, v_eff.reasons)

        # Group B: proof-cone check absorbed into verify_lean_export_target
        lt_unused = LeanKernelTarget(
            "Dao.Core.Observation", decl["declName"], "theorem", src_digest, 10,
            "And", expected_type_digest=ty_digest, required_used_indices=(0, 1),
        )
        ok_cone, cone_errs, _ = verify_lean_export_target(lt_unused, bundles[decl["declName"]])
        self.assertFalse(ok_cone)
        self.assertTrue(any("binder_unused_in_value" in e for e in cone_errs))


if __name__ == "__main__":
    unittest.main()
