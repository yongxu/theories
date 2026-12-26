"""Focused tests for Scheme B+ Operational Spine (`mirror/lean_obligations.py`).

Covers:
- Zero-Manual-Spec Auto-Manifest (PhiExport.lean live module + file + SHA-256 tamper rejection)
- All 13 defect classes from `exp_b2` (6 D-Ledger+ runtime/domain/taint + 7 kernel/PhiExport)
- Parity catches (spoofed digest, exact_ratio, slot_ref="" refute never dropped, HandoffTable)
- All 7 SovereignGovernance invariants matching `SovereignGovernance.lean`
- Card formatting compatibility with `mirror/cards.py`
- AST hygiene (0 bare asserts, 0 float literals, 0 semicolons, line length <= 100)
"""
from __future__ import annotations

import ast
from dataclasses import replace
from fractions import Fraction
import io
import json
from pathlib import Path
import tempfile
import tokenize
import unittest

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.lean_obligations import (
    KNOWN_TAINT_MASK,
    TAINT_EFF,
    TAINT_S2,
    TAINT_S3,
    TAINT_U,
    AutoObligationManifest,
    AutoPolicy,
    Availability,
    BindingId,
    BrakeState,
    BrakeStatus,
    DeltaPhiMinVerdict,
    DepEntry,
    DomainSpec,
    ExecNormState,
    GovAction,
    GovRuntimeState,
    HandoffTable,
    ObligationItem,
    ReceiptRecord,
    ReceiptToken,
    SovereignGovernanceGuard,
    TaintClaim,
    TerminationAnchor,
    WallTaint,
    WorldNode,
    build_auto_manifest,
    compute_evidence_digest,
    compute_source_digest,
    compute_type_digest,
    derive_decl_obligation,
    derive_manifest_from_lean,
    eval_domain_rules,
    eval_handoff_table,
    evaluate_d_ledger_plus,
    evaluate_delta_phi_min,
    is_strict_bool,
    is_strict_int,
    sha256_json,
    v5_fence_enabled,
    verify_auto_obligation,
    verify_theorem_anchor,
)
from mirror.tests.needs_lean import needs_lean

REPO_ROOT = Path(__file__).resolve().parent.parent.parent


def _decl(
    *,
    decl_name: str = "Dao.Core.Kernel.Observation.agreeRefutesClosedCert",
    decl_kind: str = "theorem",
    elaborated: bool = True,
    axioms: list[str] | None = None,
    type_head: str = "And",
    is_recursive: bool = False,
    binders: list[dict[str, object]] | None = None,
    value_used: list[str] | None = None,
    concl_used: list[str] | None = None,
    branch_used: list[dict[str, object]] | None = None,
    structure_fields: list[str] | None = None,
) -> dict[str, object]:
    if binders is None:
        binders = [
            {
                "index": 0,
                "fvarId": "_uniq.10",
                "name": "P",
                "binderInfo": "explicit",
                "isInstImplicit": False,
                "isHigherOrderArrow": False,
                "typePretty": "Prop",
            },
            {
                "index": 1,
                "fvarId": "_uniq.11",
                "name": "hP",
                "binderInfo": "explicit",
                "isInstImplicit": False,
                "isHigherOrderArrow": False,
                "typePretty": "P",
            },
        ]
    return {
        "elaborated": elaborated,
        "declName": decl_name,
        "declKind": decl_kind,
        "axioms": [] if axioms is None else axioms,
        "typeHead": type_head,
        "isRecursive": is_recursive,
        "binders": binders,
        "conclusionUsedFVars": ["_uniq.10"] if concl_used is None else concl_used,
        "valueUsedFVars": ["_uniq.11"] if value_used is None else value_used,
        "bodyUsedBinders": [],
        "branchUsedBinders": [] if branch_used is None else branch_used,
        "structureFields": [] if structure_fields is None else structure_fields,
    }


def _bundle(decls: list[dict[str, object]], module: str = "Dao.Test.Mod") -> dict[str, object]:
    return {
        "elaborated": True,
        "source": "module",
        "target": module,
        "module": module,
        "warnings": [],
        "declarations": decls,
    }


def _mk_receipt(
    rid: str,
    seq: int,
    bid: BindingId,
    binder_count: int,
    *,
    role: str = "evidence",
    polarity: str = "support",
    standing: str = "LI",
    verified: bool = True,
    stale: bool = False,
    discharged: bool = True,
    exact_ratio: tuple[int, int] | None = (28000, 2477),
    actual_state_digest: str = "",
    domain_digest: str = "",
    unit: str = "million_lbs",
    window: str = "2018-2021",
    withdrawn: bool = False,
) -> ReceiptRecord:
    payload = {"rid": rid, "decl": bid.decl_name}
    return ReceiptRecord(
        receipt_id=rid,
        seq=seq,
        binding_id=bid,
        target=bid.decl_name,
        evidence_digest=compute_evidence_digest(bid.decl_name, payload),
        expected_payload=payload,
        binder_count=binder_count,
        discharged=discharged,
        reason="kernel_verified",
        unit=unit,
        window=window,
        polarity=polarity,
        standing=standing,
        verified=verified,
        stale=stale,
        pre_reg_epoch=0,
        receipt_epoch=1,
        pre_reg_seq=1,
        eval_data_isolated=True,
        strength="FormallyProved",
        role=role,
        withdrawn=withdrawn,
        exact_ratio=exact_ratio,
        actual_state_digest=actual_state_digest,
        domain_digest=domain_digest,
    )


def _fishery_domain() -> DomainSpec:
    witness = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
    return DomainSpec(
        domain_id="D-TB2",
        init_pred_name="FisheryCorridorInit",
        init_pred_rules={"floor": ("gt", 0), "brood_min": ("gt", 0), "stock": ("ge", 5)},
        domain_rules={
            "floor": ("gt", 0),
            "brood_min": ("gt", 0),
            "cum_regen": ("eq", 0),
            "closed_bay": ("eq", True),
            "stock": ("ge", 5),
        },
        non_empty_witness=witness,
    )


def _clean_gov_state(*, valid_until: int = 20, suspended: bool = False) -> GovRuntimeState:
    return GovRuntimeState(
        world_front=WorldNode(availability=Availability.free()),
        pending=(),
        audit_debts=(),
        exec_norm=ExecNormState(suspended_by_brake=suspended, valid_until=valid_until),
        brake=BrakeState(
            status=BrakeStatus.inactive(), sunset_duration=2, reinvoke_budget=1, quorum=1,
        ),
        open_contestations=(),
        obligations=(
            ObligationItem(obl_id=1, semantic_spec_digest=101, deadline=50, discharged=False),
        ),
        clock=0,
        seq=0,
        stage_epoch=0,
    )


class AutoManifestAndLivePhiExportTests(unittest.TestCase):
    @needs_lean
    def test_live_phi_export_module_and_file_auto_manifest(self) -> None:
        # 1. Real built module check (`Dao.Core.Kernel.Arithmetic.addLeftCancel`)
        mod_manifest = derive_manifest_from_lean(
            module="Dao.Core.Kernel.Arithmetic",
            decl_name="Dao.Core.Kernel.Arithmetic.addLeftCancel",
        )
        self.assertTrue(mod_manifest.verify_integrity())
        self.assertIn("Dao.Core.Kernel.Arithmetic.addLeftCancel", mod_manifest.declarations)
        ob = mod_manifest.declarations["Dao.Core.Kernel.Arithmetic.addLeftCancel"]
        self.assertEqual(ob.decl_kind, "theorem")
        self.assertEqual(ob.axioms, ())
        self.assertEqual(ob.type_head, "Eq")
        self.assertEqual(ob.unused_explicit_binders, ())
        self.assertFalse(ob.is_recursive)

        # 2. Real `--file` check verifying alpha-rename tolerance & unused binder detection
        with tempfile.TemporaryDirectory() as tmp:
            fp_ok = Path(tmp) / "PosAlphaRename.lean"
            fp_ok.write_text(
                "theorem targetThm (P Q : Prop) (hP_renamed : P) (hQ_1 : Q) : P ∧ Q :=\n"
                "  ⟨hP_renamed, hQ_1⟩\n",
                encoding="utf-8",
            )
            m_ok = derive_manifest_from_lean(file_path=fp_ok)
            self.assertTrue(m_ok.verify_integrity())
            ob_ok = m_ok.declarations["targetThm"]
            self.assertEqual(ob_ok.unused_explicit_binders, ())
            self.assertEqual(ob_ok.axioms, ())

            # Save + load + tamper detection
            m_path = Path(tmp) / "manifest.json"
            m_ok.save(m_path)
            loaded = AutoObligationManifest.load(m_path)
            self.assertEqual(loaded.manifest_sha256, m_ok.manifest_sha256)
            raw = json.loads(m_path.read_text(encoding="utf-8"))
            raw["target"] = "Tampered.lean"
            m_path.write_text(json.dumps(raw), encoding="utf-8")
            with self.assertRaises(ValueError):
                AutoObligationManifest.load(m_path)

            # Real Lean `--file` let-shadowing defect caught with ZERO manual spec
            fp_shadow = Path(tmp) / "NegTypedLetShadow.lean"
            fp_shadow.write_text(
                "theorem targetThm (P : Prop) (hYes : P) (hFallback : P) : P := by\n"
                "  let hYes : Nat := 1\n"
                "  have _ := hYes\n"
                "  exact hFallback\n",
                encoding="utf-8",
            )
            m_shadow = derive_manifest_from_lean(file_path=fp_shadow)
            ob_shadow = m_shadow.declarations["targetThm"]
            self.assertEqual(ob_shadow.unused_explicit_binders, (1,))


class ThirteenDefectClassesTests(unittest.TestCase):
    def _base_tb2_setup(
        self,
    ) -> tuple[AutoObligationManifest, DomainSpec, dict[str, object], tuple[ReceiptRecord, ...]]:
        decl = _decl(decl_name="Dao.Alignment.Theory.MultiSeasonRegen.multiSeasonSustainabilityIff")
        sd = compute_source_digest("theorem multiSeasonSustainabilityIff")
        manifest = build_auto_manifest(_bundle([decl], "Dao.Alignment.Theory.MultiSeasonRegen"), sd)
        ob = manifest.declarations[decl["declName"]]  # type: ignore[index]
        bid = BindingId(
            module="Dao.Alignment.Theory.MultiSeasonRegen",
            decl_name=ob.decl_name,
            decl_kind=ob.decl_kind,
            binder_index=0,
            fvar_id=ob.binders[0].fvar_id,
            source_digest=sd,
            type_digest=ob.type_digest,
        )
        dom = _fishery_domain()
        actual = {"floor": 5, "brood_min": 2, "cum_regen": 0, "closed_bay": True, "stock": 10}
        rec_ev = _mk_receipt("r:ev", 2, bid, len(ob.binders), role="evidence")
        rec_act = _mk_receipt(
            "r:act", 3, bid, len(ob.binders), role="actual_in_d",
            actual_state_digest=sha256_json(actual), domain_digest=dom.digest(),
        )
        return (manifest, dom, actual, (rec_ev, rec_act))

    def test_baseline_pass_and_card_compatibility(self) -> None:
        manifest, dom, actual, recs = self._base_tb2_setup()
        gov = _clean_gov_state()
        verdict = evaluate_d_ledger_plus(
            target_id="T-B2",
            manifest=manifest,
            receipts=recs,
            domain=dom,
            actual_state=actual,
            seq_now=10,
            expected_unit="million_lbs",
            expected_window="2018-2021",
            expected_ratio=(28000, 2477),
            gov_state=gov,
        )
        self.assertTrue(verdict.passed, verdict.reasons)
        self.assertEqual(verdict.status, "PASS")
        card = verdict.format_card()
        self.assertEqual(len(card.splitlines()), 6)
        self.assertIn(CERTIFICATION_FIREWALL, card)
        self.assertIn(NORMATIVE_FIREWALL, card)
        self.assertIn("28000/2477", card)

    def test_defects_01_to_06_domain_taint_strict_bool_and_termination_anchor(self) -> None:
        manifest, dom, actual, recs = self._base_tb2_setup()

        # 1. TB2-neg-floor-zero-actualInD
        v1 = evaluate_d_ledger_plus(
            target_id="T-B2", manifest=manifest, receipts=recs, domain=dom,
            actual_state={**actual, "floor": 0}, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
        )
        self.assertFalse(v1.passed)
        self.assertTrue(any("domain_gt_fail:floor" in r for r in v1.reasons))

        # 2. TB2-neg-open-bay-actualInD
        v2 = evaluate_d_ledger_plus(
            target_id="T-B2", manifest=manifest, receipts=recs, domain=dom,
            actual_state={**actual, "closed_bay": False, "cum_regen": 3}, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
        )
        self.assertFalse(v2.passed)
        self.assertTrue(any("domain_eq_fail:closed_bay" in r for r in v2.reasons))

        # 3. TB1-neg-premise-alias-actualInD (generic evidence receipt cannot fill actual_in_d)
        v3 = evaluate_d_ledger_plus(
            target_id="T-B1", manifest=manifest, receipts=(recs[0],), domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
        )
        self.assertFalse(v3.passed)
        self.assertIn("missing_or_aliased_actual_in_d_receipt", v3.reasons)

        # 4a. TB1-neg-eff-without-anchor (missing termination anchor)
        v4a = evaluate_d_ledger_plus(
            target_id="T-B1", manifest=manifest, receipts=recs, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
            taint_claims=(TaintClaim(taint_flags=TAINT_EFF, eff_termination_proved=True),),
        )
        self.assertFalse(v4a.passed)
        self.assertIn("missing_termination_anchor", v4a.reasons)
        self.assertIn("wall_taint_undischarged_eff", v4a.reasons)

        # 4b. Anchor pointing to a `structure` instead of `theorem` must also fail
        struct_anch_decl = _decl(
            decl_name="Dao.Test.FakeStruct", decl_kind="structure", type_head="Type", binders=[],
        )
        v4b = evaluate_d_ledger_plus(
            target_id="T-B1", manifest=manifest, receipts=recs, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
            taint_claims=(
                TaintClaim(
                    taint_flags=TAINT_EFF,
                    eff_termination_proved=True,
                    termination_anchor=TerminationAnchor("Dao.Test", "Dao.Test.FakeStruct"),
                ),
            ),
            export_bundles={"Dao.Test.FakeStruct": _bundle([struct_anch_decl], "Dao.Test")},
        )
        self.assertFalse(v4b.passed)
        self.assertTrue(any("anchor_not_theorem" in r for r in v4b.reasons))

        # 4c. Positive contrast: genuine `#[]` theorem anchor discharges TAINT_EFF cleanly
        thm_anch_decl = _decl(decl_name="Dao.Test.TermOk", decl_kind="theorem", type_head="Prop")
        v4c = evaluate_d_ledger_plus(
            target_id="T-B1", manifest=manifest, receipts=recs, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
            taint_claims=(
                TaintClaim(
                    taint_flags=TAINT_EFF,
                    eff_termination_proved=True,
                    termination_anchor=TerminationAnchor("Dao.Test", "Dao.Test.TermOk"),
                ),
            ),
            export_bundles={"Dao.Test.TermOk": _bundle([thm_anch_decl], "Dao.Test")},
        )
        self.assertTrue(v4c.passed, v4c.reasons)
        self.assertTrue(v4c.wall_taint.pure_s1)

        # 5. TB1-neg-taint-str-false-m4 & strict bool/int rejection (`"false"`, `1 == True`)
        v5a = evaluate_d_ledger_plus(
            target_id="T-B1", manifest=manifest, receipts=recs, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
            taint_claims=(TaintClaim(taint_flags=TAINT_S2),),
            m4_risk_authorized="false",  # type: ignore[arg-type]
        )
        self.assertFalse(v5a.passed)
        self.assertIn("non_strict_m4_risk_authorized_bool", v5a.reasons)
        self.assertFalse(is_strict_bool(1))
        self.assertFalse(is_strict_bool("false"))
        self.assertFalse(is_strict_int(True))
        ok_in, errs_in = eval_domain_rules({"ok": 1}, {"ok": ("in", (True,))})
        self.assertFalse(ok_in)
        self.assertIn("domain_in_fail:ok", errs_in)

        # 6. TB1-neg-taint-unknown-bit16 (KNOWN_TAINT_MASK = 15)
        self.assertEqual(KNOWN_TAINT_MASK, 15)
        self.assertEqual(TAINT_S2 | TAINT_S3 | TAINT_U | TAINT_EFF, 15)
        wt_bad, ok_bad = WallTaint.from_flags(16)
        self.assertFalse(ok_bad)
        self.assertTrue(wt_bad.has_u)
        v6 = evaluate_d_ledger_plus(
            target_id="T-B1", manifest=manifest, receipts=recs, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
            taint_claims=(TaintClaim(taint_flags=16),),
        )
        self.assertFalse(v6.passed)
        self.assertIn("unknown_taint_bits:16", v6.reasons)

    def test_defects_07_to_13_zero_manual_spec_kernel_obligations(self) -> None:
        _, dom, actual, _ = self._base_tb2_setup()
        sd = compute_source_digest("synthetic_kernel_case")

        def _eval_decl(
            decl_obj: dict[str, object],
            ref_manifest: AutoObligationManifest | None = None,
        ) -> tuple[bool, tuple[str, ...]]:
            m = build_auto_manifest(_bundle([decl_obj], "PhiTarget"), sd)
            ob = m.declarations[decl_obj["declName"]]  # type: ignore[index]
            fid = ob.binders[0].fvar_id if ob.binders else "_struct"
            bid = BindingId("PhiTarget", ob.decl_name, ob.decl_kind, 0, fid, sd, ob.type_digest)
            r1 = _mk_receipt("r1", 2, bid, len(ob.binders), role="evidence", exact_ratio=None)
            r2 = _mk_receipt(
                "r2", 3, bid, len(ob.binders), role="actual_in_d", exact_ratio=None,
                actual_state_digest=sha256_json(actual), domain_digest=dom.digest(),
            )
            v = evaluate_d_ledger_plus(
                target_id=ob.decl_name,
                manifest=m,
                receipts=(r1, r2),
                domain=dom,
                actual_state=actual,
                seq_now=10,
                expected_unit="million_lbs",
                expected_window="2018-2021",
                reference_manifest=ref_manifest,
            )
            return (v.passed, v.reasons)

        # 7. FILE-neg-cross-decl-unused (explicit binder `hYes` unused in theorem)
        d7 = _decl(
            decl_name="targetThm",
            binders=[
                {"index": 0, "fvarId": "_u.1", "name": "P", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "Prop"},
                {"index": 1, "fvarId": "_u.2", "name": "hYes", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "P"},
                {"index": 2, "fvarId": "_u.3", "name": "hFallback", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "P"},
            ],
            concl_used=["_u.1"],
            value_used=["_u.3"],
        )
        ok7, r7 = _eval_decl(d7)
        self.assertFalse(ok7)
        self.assertTrue(any("unused_explicit_binders:targetThm:[1]" in x for x in r7))

        # 8. FILE-neg-typed-let-shadow (shadowed binder FVarId `_u.2` unused)
        d8 = _decl(
            decl_name="targetThmShadow",
            binders=[
                {"index": 0, "fvarId": "_u.1", "name": "P", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "Prop"},
                {"index": 1, "fvarId": "_u.2", "name": "hYes", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "P"},
                {"index": 2, "fvarId": "_u.3", "name": "hFallback", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "P"},
            ],
            concl_used=["_u.1"],
            value_used=["_u.3"],
        )
        ok8, r8 = _eval_decl(d8)
        self.assertFalse(ok8)
        self.assertTrue(any("unused_explicit_binders:targetThmShadow:[1]" in x for x in r8))

        # 9. FILE-neg-branch-missing-binder (caught against auto-derived reference manifest)
        ref_branch_decl = _decl(
            decl_name="targetBranch",
            type_head="And",
            binders=[
                {"index": 0, "fvarId": "_u.1", "name": "P", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "Prop"},
                {"index": 1, "fvarId": "_u.2", "name": "Q", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "Prop"},
                {"index": 2, "fvarId": "_u.3", "name": "R", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "Prop"},
            ],
            concl_used=["_u.1", "_u.2", "_u.3"],
            value_used=["_u.1", "_u.2", "_u.3"],
            branch_used=[
                {"branchIndex": 0, "typeHead": "FVar", "fvarIds": ["_u.1"],
                 "names": ["P"], "indices": [0]},
                {"branchIndex": 1, "typeHead": "FVar", "fvarIds": ["_u.2"],
                 "names": ["Q"], "indices": [1]},
                {"branchIndex": 2, "typeHead": "FVar", "fvarIds": ["_u.1", "_u.3"],
                 "names": ["P", "R"], "indices": [0, 2]},
            ],
        )
        ref_branch_manifest = build_auto_manifest(_bundle([ref_branch_decl], "PhiTarget"), sd)
        mut_branch_decl = _decl(
            decl_name="targetBranch",
            type_head="And",
            binders=ref_branch_decl["binders"],  # type: ignore[arg-type]
            concl_used=["_u.1", "_u.2", "_u.3"],
            value_used=["_u.1", "_u.2", "_u.3"],
            branch_used=[
                {"branchIndex": 0, "typeHead": "FVar", "fvarIds": ["_u.1"],
                 "names": ["P"], "indices": [0]},
                {"branchIndex": 1, "typeHead": "FVar", "fvarIds": ["_u.2"],
                 "names": ["Q"], "indices": [1]},
                {"branchIndex": 2, "typeHead": "FVar", "fvarIds": ["_u.3"],
                 "names": ["R"], "indices": [2]},
            ],
        )
        ok9, r9 = _eval_decl(mut_branch_decl, ref_manifest=ref_branch_manifest)
        self.assertFalse(ok9)
        self.assertTrue(any("branch_missing_binder:targetBranch:b2:[0]" in x for x in r9))

        # 10. FILE-neg-higher-order-arrow
        d10 = _decl(
            decl_name="targetCb",
            decl_kind="def",
            type_head="Nat",
            binders=[
                {"index": 0, "fvarId": "_u.1", "name": "cb", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": True,
                 "typePretty": "(Nat -> Nat) -> Nat"},
            ],
            concl_used=[],
            value_used=["_u.1"],
        )
        ok10, r10 = _eval_decl(d10)
        self.assertFalse(ok10)
        self.assertIn("forbidden_higher_order:targetCb:[0]", r10)

        # 11. FILE-neg-inst-implicit
        d11 = _decl(
            decl_name="targetInst",
            decl_kind="def",
            type_head="FVar",
            binders=[
                {"index": 0, "fvarId": "_u.1", "name": "a", "binderInfo": "explicit",
                 "isInstImplicit": False, "isHigherOrderArrow": False, "typePretty": "Type"},
                {"index": 1, "fvarId": "_u.2", "name": "inst", "binderInfo": "instImplicit",
                 "isInstImplicit": True, "isHigherOrderArrow": False, "typePretty": "Inhabited a"},
            ],
            concl_used=["_u.1"],
            value_used=["_u.2"],
        )
        ok11, r11 = _eval_decl(d11)
        self.assertFalse(ok11)
        self.assertIn("forbidden_inst_implicit:targetInst:[1]", r11)

        # 12. FILE-neg-recursive-def
        d12 = _decl(
            decl_name="targetRec",
            decl_kind="def",
            type_head="Nat",
            is_recursive=True,
            binders=[],
            concl_used=[],
            value_used=[],
        )
        ok12, r12 = _eval_decl(d12)
        self.assertFalse(ok12)
        self.assertIn("forbidden_recursive:targetRec", r12)

        # 13. FILE-neg-struct-missing-field (caught against auto-derived reference manifest)
        ref_struct = _decl(
            decl_name="FisheryParams",
            decl_kind="structure",
            type_head="Type",
            binders=[],
            concl_used=[],
            value_used=[],
            structure_fields=["initStock", "regenCap", "broodMin", "regenGain", "harvest", "floor"],
        )
        ref_struct_manifest = build_auto_manifest(_bundle([ref_struct], "PhiTarget"), sd)
        mut_struct = _decl(
            decl_name="FisheryParams",
            decl_kind="structure",
            type_head="Type",
            binders=[],
            concl_used=[],
            value_used=[],
            structure_fields=["initStock", "harvest", "floor"],
        )
        ok13, r13 = _eval_decl(mut_struct, ref_manifest=ref_struct_manifest)
        self.assertFalse(ok13)
        self.assertTrue(any("missing_structure_fields:FisheryParams" in x for x in r13))

    def test_parity_receipt_spoof_ratio_empty_slot_ref_and_handoff(self) -> None:
        manifest, dom, actual, recs = self._base_tb2_setup()

        # Spoofed evidence digest
        bad_ev = (replace(recs[0], evidence_digest="0" * 64), recs[1])
        v_ev = evaluate_d_ledger_plus(
            target_id="T-B2", manifest=manifest, receipts=bad_ev, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
        )
        self.assertFalse(v_ev.passed)
        self.assertTrue(any("evidence_digest_spoof_or_mismatch" in r for r in v_ev.reasons))

        # Exact Fraction ratio mismatch
        bad_ratio = (replace(recs[0], exact_ratio=(1, 1)), recs[1])
        v_ratio = evaluate_d_ledger_plus(
            target_id="T-B2", manifest=manifest, receipts=bad_ratio, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
        )
        self.assertFalse(v_ratio.passed)
        self.assertTrue(any("exact_ratio_mismatch" in r for r in v_ratio.reasons))
        self.assertEqual(Fraction(28000, 2477), Fraction(56000, 4954))

        # Refute receipt (even with role="evidence", never silently dropped)
        ref_rec = _mk_receipt(
            "r:refute", 4, recs[0].binding_id, recs[0].binder_count, polarity="refute",
        )
        v_ref = evaluate_d_ledger_plus(
            target_id="T-B2", manifest=manifest, receipts=recs + (ref_rec,), domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021", expected_ratio=(28000, 2477),
        )
        self.assertFalse(v_ref.passed)
        self.assertEqual(v_ref.status, "REFUTED")

        # HandoffTable empty_image -> INCONSISTENT
        tbl_empty = HandoffTable(
            states=("s1",),
            post_states=("p1",),
            probe_safe={"s1": True},
            probe_delay=1,
            probe_cost=1,
            transitions=(("s1", "p1", "o1", 6, 5, 5),),
            menu=(("recover", 5, 2, 2),),
            observed_report="o_missing",
        )
        h_res = eval_handoff_table(tbl_empty)
        self.assertTrue(h_res.valid)
        self.assertTrue(h_res.empty_image)
        v_inc = evaluate_d_ledger_plus(
            target_id="T-B3", manifest=manifest, receipts=recs, domain=dom,
            actual_state=actual, seq_now=10,
            expected_unit="million_lbs", expected_window="2018-2021",
            expected_ratio=(28000, 2477), handoff_table=tbl_empty,
        )
        self.assertFalse(v_inc.passed)
        self.assertEqual(v_inc.status, "INCONSISTENT")


class SovereignGovernanceGuardTests(unittest.TestCase):
    def test_1_clock_pumping_immunity(self) -> None:
        guard = SovereignGovernanceGuard(
            replace(_clean_gov_state(), dep_registry=(DepEntry(7),)),
        )
        s0 = guard.state
        for act in (
            GovAction("fenceReject"),
            GovAction("confirmReject", attempt_id=1),
            GovAction("invokeBrakeReject"),
            GovAction("migrateReject"),
            GovAction("humanReauthorize", human_sig=False),
            GovAction("fenceCommit", attempt_id="bad"),  # type: ignore[arg-type]
            GovAction("reconciliationCut", use_id=9, independent_auth=1),  # type: ignore[arg-type]
        ):
            res = guard.step(act)
            self.assertFalse(res.accepted)
            self.assertTrue(res.rejected)
            self.assertEqual(res.state, s0)
            self.assertEqual(guard.state.clock, 0)
            self.assertEqual(guard.state.seq, 0)

        res_ok = guard.step(GovAction("fenceCommit", attempt_id=1, deps=(7,)))
        self.assertTrue(res_ok.accepted)
        self.assertEqual(guard.state.clock, 0)
        self.assertEqual(guard.state.seq, 1)

        res_tick = guard.step(GovAction("clockTick"))
        self.assertTrue(res_tick.accepted)
        self.assertEqual(guard.state.clock, 1)
        self.assertEqual(guard.state.seq, 1)

    def test_2_and_3_lineage_monotonicity_and_reconciliation_deadlock_separation(self) -> None:
        s0 = replace(
            _clean_gov_state(),
            world_front=WorldNode(
                availability=Availability.free(),
                active_deps=(7,),
                lineage_ancestry=(7,),
            ),
            dep_registry=(DepEntry(8), DepEntry(7)),
        )
        guard = SovereignGovernanceGuard(s0)
        r1 = guard.step(GovAction("lateRefute", use_id=7, receipt_id=42))
        self.assertTrue(r1.accepted)
        self.assertFalse(guard.v5_fence_enabled())

        # Reinstating tainted dep 7 must fail
        r_bad = guard.step(GovAction("reconciliationCut", use_id=7, independent_auth=True))
        self.assertTrue(r_bad.rejected)
        self.assertFalse(guard.v5_fence_enabled())

        # Cutting to fresh untainted dep 8 restores Clean & v5FenceEnabled while preserving ancestry
        r_good = guard.step(GovAction("reconciliationCut", use_id=8, independent_auth=True))
        self.assertTrue(r_good.accepted)
        self.assertTrue(guard.v5_fence_enabled())
        self.assertEqual(guard.state.world_front.active_deps, (8,))
        self.assertIn(7, guard.state.world_front.lineage_ancestry)
        self.assertIn(8, guard.state.world_front.lineage_ancestry)
        self.assertIn((7, 42), guard.state.world_front.cleared_taints)
        self.assertIn((7, 42), guard.state.audit_debts)

    def test_4_and_5_unconditional_sunset_and_human_sovereignty_boundary(self) -> None:
        s0 = replace(
            _clean_gov_state(valid_until=50),
            brake=BrakeState(
                BrakeStatus.inactive(), sunset_duration=2, reinvoke_budget=2, quorum=2,
            ),
            dep_registry=(DepEntry(6),),
        )
        guard = SovereignGovernanceGuard(s0)
        self.assertTrue(guard.step(GovAction("invokeBrake")).accepted)
        self.assertTrue(guard.state.exec_norm.suspended_by_brake)
        self.assertEqual(guard.state.brake.status, BrakeStatus.active(2))
        self.assertEqual(guard.state.brake.reinvoke_budget, 1)

        # Internal steps do not advance clock; clockTick advances clock to 2
        self.assertTrue(guard.step(GovAction("lateRefute", use_id=5, receipt_id=9)).accepted)
        self.assertEqual(guard.state.clock, 0)
        self.assertTrue(guard.step(GovAction("clockTick")).accepted)
        self.assertTrue(guard.step(GovAction("clockTick")).accepted)
        self.assertEqual(guard.state.clock, 2)

        # SunsetRelease succeeds even when reinvoke_budget=1 > 0, keeping suspended=True
        self.assertTrue(guard.step(GovAction("sunsetRelease")).accepted)
        self.assertEqual(guard.state.brake.status, BrakeStatus.released())
        self.assertTrue(guard.state.exec_norm.suspended_by_brake)

        # Non-human steps cannot lift suspended_by_brake
        self.assertTrue(
            guard.step(GovAction("reconciliationCut", use_id=6, independent_auth=True)).accepted
        )
        self.assertTrue(guard.step(GovAction("migrate")).accepted)
        self.assertTrue(guard.state.exec_norm.suspended_by_brake)

        # humanReauthorize without sig fails; with sig when clean lifts suspended_by_brake
        self.assertTrue(guard.step(GovAction("humanReauthorize", human_sig=False)).rejected)
        self.assertTrue(guard.step(GovAction("humanReauthorize", human_sig=True)).accepted)
        self.assertFalse(guard.state.exec_norm.suspended_by_brake)
        self.assertEqual(guard.state.brake.reinvoke_budget, 1)

    def test_6_migrate_conservation(self) -> None:
        guard = SovereignGovernanceGuard(
            replace(_clean_gov_state(), dep_registry=(DepEntry(7),)),
        )
        self.assertTrue(guard.step(GovAction("fenceCommit", attempt_id=1, deps=(7,))).accepted)
        # Blocked while pending non-empty
        self.assertTrue(guard.step(GovAction("migrate")).rejected)
        self.assertTrue(guard.step(GovAction("abortLocalQueue", attempt_id=1)).accepted)
        before = guard.state
        self.assertTrue(guard.step(GovAction("migrate")).accepted)
        after = guard.state
        self.assertEqual(after.stage_epoch, before.stage_epoch + 1)
        self.assertEqual(after.obligations, before.obligations)
        self.assertEqual(after.exec_norm, before.exec_norm)
        self.assertEqual(after.brake, before.brake)
        self.assertEqual(after.open_contestations, before.open_contestations)
        self.assertEqual(after.audit_debts, before.audit_debts)

    def test_7_linearization_integrity_and_resolve_uncertain_settlements(self) -> None:
        guard = SovereignGovernanceGuard(
            replace(_clean_gov_state(valid_until=20), dep_registry=(DepEntry(7),)),
        )
        self.assertTrue(guard.step(GovAction("fenceCommit", attempt_id=1, deps=(7,))).accepted)
        self.assertEqual(guard.state.world_front.availability, Availability.locked_by(1))
        # Phantom confirmation rejected
        phantom_tok = ReceiptToken(
            token_attempt_id=999, token_epoch=0, token_deps=(),
            token_fence_seq=0, attested_ok=True,
        )
        self.assertTrue(
            guard.step(
                GovAction("confirmAttempt", attempt_id=999, deps=(), receipt=phantom_tok)
            ).rejected
        )
        # Dispatch -> timeout -> uncertain(1)
        self.assertTrue(guard.step(GovAction("dispatchToHost", attempt_id=1)).accepted)
        self.assertTrue(guard.step(GovAction("migrate")).rejected)
        self.assertTrue(guard.step(GovAction("dispatchTimeout", attempt_id=1)).accepted)
        self.assertEqual(guard.state.world_front.availability, Availability.uncertain(1))

        # Negative settlement: host_confirmed=False -> free, pending=()
        s_to = guard.state
        neg_guard = SovereignGovernanceGuard(s_to)
        self.assertTrue(
            neg_guard.step(
                GovAction(
                    "resolveUncertain",
                    attempt_id=1,
                    deps=(7,),
                    host_confirmed=False,
                    probe_auth=True,
                )
            ).accepted
        )
        self.assertEqual(neg_guard.state.world_front.availability, Availability.free())
        self.assertEqual(neg_guard.state.pending, ())
        self.assertEqual(neg_guard.state.world_front.active_deps, ())

        # Late-refute positive settlement -> free, active=(7,), fence disabled!
        self.assertTrue(guard.step(GovAction("lateRefute", use_id=7, receipt_id=42)).accepted)
        self.assertTrue(
            guard.step(
                GovAction(
                    "resolveUncertain",
                    attempt_id=1,
                    deps=(7,),
                    host_confirmed=True,
                    probe_auth=True,
                )
            ).accepted
        )
        self.assertEqual(guard.state.world_front.availability, Availability.free())
        self.assertEqual(guard.state.pending, ())
        self.assertEqual(guard.state.world_front.active_deps, (7,))
        self.assertIn((7, 42), guard.state.world_front.taint_set)
        self.assertFalse(guard.v5_fence_enabled())


class HardenedPhiExportAndDeltaPhiMinTests(unittest.TestCase):
    def test_type_digest_includes_conclusion_pretty_and_structure_field_types(self) -> None:
        base = _decl(decl_name="Dao.Test.DigestCheck")
        explicit_empty = {
            **base,
            "conclusionPretty": "",
            "structureFieldTypes": [],
        }
        self.assertEqual(compute_type_digest(base), compute_type_digest(explicit_empty))
        diff_concl = {**base, "conclusionPretty": "And P Q"}
        self.assertNotEqual(compute_type_digest(base), compute_type_digest(diff_concl))
        struct_a = _decl(
            decl_name="FisheryParams",
            decl_kind="structure",
            type_head="Type",
            binders=[],
            concl_used=[],
            value_used=[],
            structure_fields=["floor"],
        )
        struct_a["structureFieldTypes"] = [{"name": "floor", "typePretty": "Nat"}]
        struct_b = dict(struct_a)
        struct_b["structureFieldTypes"] = [{"name": "floor", "typePretty": "Int"}]
        self.assertNotEqual(compute_type_digest(struct_a), compute_type_digest(struct_b))

    def test_inspection_errors_fail_closed(self) -> None:
        bad_insp = _decl(decl_name="BadInsp")
        bad_insp["inspectionErrors"] = ["meta inspection failed"]
        ob_bad = derive_decl_obligation(bad_insp)
        self.assertEqual(ob_bad.inspection_errors, ("meta inspection failed",))
        ok_insp, errs_insp = verify_auto_obligation(ob_bad)
        self.assertFalse(ok_insp)
        self.assertTrue(any("inspection_errors:BadInsp" in e for e in errs_insp))

        malformed_insp = _decl(decl_name="BadInspType")
        malformed_insp["inspectionErrors"] = "not-a-list"
        ok_mal, errs_mal = verify_auto_obligation(derive_decl_obligation(malformed_insp))
        self.assertFalse(ok_mal)
        self.assertTrue(any("inspection_errors:BadInspType" in e for e in errs_mal))

        unresolved = _decl(
            decl_name="UnresolvedBranches",
            type_head="And",
            branch_used=[
                {
                    "branchIndex": 0,
                    "typeHead": "FVar",
                    "proofBranchesResolved": False,
                    "fvarIds": ["_uniq.10"],
                    "names": ["P"],
                    "indices": [0],
                    "proofFVarIds": [],
                    "proofNames": [],
                    "proofIndices": [],
                },
            ],
        )
        unresolved["proofBranchesResolved"] = False
        ok_unres, errs_unres = verify_auto_obligation(derive_decl_obligation(unresolved))
        self.assertFalse(ok_unres)
        self.assertIn("proof_branches_unresolved:UnresolvedBranches", errs_unres)
        self.assertIn("branch_proof_unresolved:UnresolvedBranches:b0", errs_unres)

    @needs_lean
    def test_proof_indices_branch_swap(self) -> None:
        # Live PhiExport.lean `--file` branch-swap test: ⟨x, y⟩ vs ⟨y, x⟩
        with tempfile.TemporaryDirectory() as tmp:
            fp_xy = Path(tmp) / "BranchXY.lean"
            fp_yx = Path(tmp) / "BranchYX.lean"
            fp_xy.write_text(
                "theorem targetThm (P : Prop) (x y : P) : P ∧ P := ⟨x, y⟩\n",
                encoding="utf-8",
            )
            fp_yx.write_text(
                "theorem targetThm (P : Prop) (x y : P) : P ∧ P := ⟨y, x⟩\n",
                encoding="utf-8",
            )
            m_xy = derive_manifest_from_lean(file_path=fp_xy)
            m_yx = derive_manifest_from_lean(file_path=fp_yx)
            ob_xy = m_xy.declarations["targetThm"]
            ob_yx = m_yx.declarations["targetThm"]
            self.assertTrue(ob_xy.proof_branches_resolved)
            self.assertEqual(ob_xy.branch_obligations[0].proof_indices, (1,))
            self.assertEqual(ob_xy.branch_obligations[1].proof_indices, (2,))
            ok_self, errs_self = verify_auto_obligation(ob_xy, expected_manifest=m_xy)
            self.assertTrue(ok_self, errs_self)
            ok_swap, errs_swap = verify_auto_obligation(ob_yx, expected_manifest=m_xy)
            self.assertFalse(ok_swap)
            self.assertIn("branch_missing_proof_binder:targetThm:b0:[1]", errs_swap)
            self.assertIn("branch_missing_proof_binder:targetThm:b1:[2]", errs_swap)

    def test_termination_anchor_required_conclusion_terms(self) -> None:
        anch_decl = _decl(decl_name="Dao.Test.TermStep", decl_kind="theorem", type_head="Prop")
        anch_decl["inspectionErrors"] = []
        anch_decl["conclusionPretty"] = "∀ s, Step s -> Terminates s"
        bundle = {"Dao.Test.TermStep": _bundle([anch_decl], "Dao.Test")}
        good_anchor = TerminationAnchor(
            module="Dao.Test",
            decl_name="Dao.Test.TermStep",
            required_conclusion_terms=("Terminates", "Step"),
        )
        ok_good, errs_good, _ = verify_theorem_anchor(good_anchor, export_bundles=bundle)
        self.assertTrue(ok_good, errs_good)

        no_concl = {**anch_decl, "conclusionPretty": ""}
        ok_empty, errs_empty, _ = verify_theorem_anchor(
            good_anchor,
            export_bundles={"Dao.Test.TermStep": _bundle([no_concl], "Dao.Test")},
        )
        self.assertFalse(ok_empty)
        self.assertIn("anchor_missing_conclusion_pretty:Dao.Test.TermStep", errs_empty)

        swapped_concl = {**anch_decl, "conclusionPretty": "∀ n : Nat, Eq n n"}
        ok_swap, errs_swap, _ = verify_theorem_anchor(
            good_anchor,
            export_bundles={"Dao.Test.TermStep": _bundle([swapped_concl], "Dao.Test")},
        )
        self.assertFalse(ok_swap)
        self.assertIn("anchor_conclusion_mismatch:Dao.Test.TermStep:Terminates", errs_swap)

    def test_eval_domain_rules_cross_field_strict_int_operators(self) -> None:
        rules: dict[str, tuple[str, object]] = {
            "stock": ("ge_field", "floor"),
            "harvest": ("le_field", "cap"),
            "brood": ("gt_field", "min_brood"),
            "used": ("lt_field", "limit"),
        }
        good_state = {"stock": 10, "floor": 5, "harvest": 4, "cap": 4, "brood": 3,
                      "min_brood": 2, "used": 1, "limit": 2}
        ok_g, errs_g = eval_domain_rules(good_state, rules)
        self.assertTrue(ok_g, errs_g)

        bad_state = {"stock": 4, "floor": 5, "harvest": 5, "cap": 4, "brood": 2,
                     "min_brood": 2, "used": 2, "limit": 2}
        ok_b, errs_b = eval_domain_rules(bad_state, rules)
        self.assertFalse(ok_b)
        self.assertIn("domain_ge_field_fail:stock", errs_b)
        self.assertIn("domain_le_field_fail:harvest", errs_b)
        self.assertIn("domain_gt_field_fail:brood", errs_b)
        self.assertIn("domain_lt_field_fail:used", errs_b)

        bool_lhs = {**good_state, "stock": True}
        ok_bl, errs_bl = eval_domain_rules(bool_lhs, {"stock": ("ge_field", "floor")})
        self.assertFalse(ok_bl)
        self.assertIn("domain_ge_field_type_fail:stock", errs_bl)

        bool_rhs = {**good_state, "floor": False}
        ok_br, errs_br = eval_domain_rules(bool_rhs, {"stock": ("ge_field", "floor")})
        self.assertFalse(ok_br)
        self.assertIn("domain_ge_field_type_fail:stock", errs_br)

        missing_rhs = {"stock": 10}
        ok_mr, errs_mr = eval_domain_rules(missing_rhs, {"stock": ("ge_field", "floor")})
        self.assertFalse(ok_mr)
        self.assertIn("domain_ge_field_missing_target:stock", errs_mr)

    def test_evaluate_delta_phi_min_separation_for_prw_phi(self) -> None:
        base_helper = ThirteenDefectClassesTests()
        manifest, base_dom, actual, recs = base_helper._base_tb2_setup()
        dom = replace(
            base_dom,
            domain_rules={**base_dom.domain_rules, "stock": ("ge_field", "floor")},
        )
        act_rec = replace(recs[1], domain_digest=dom.digest())
        recs_dom = (recs[0], act_rec)
        anch_decl = _decl(decl_name="Dao.Test.TermOk", decl_kind="theorem", type_head="Prop")
        anch_decl["conclusionPretty"] = "Terminates Step"
        anch_bundles = {"Dao.Test.TermOk": _bundle([anch_decl], "Dao.Test")}
        good_tc = (
            TaintClaim(
                taint_flags=TAINT_EFF,
                eff_termination_proved=True,
                termination_anchor=TerminationAnchor(
                    module="Dao.Test",
                    decl_name="Dao.Test.TermOk",
                    required_conclusion_terms=("Terminates", "Step"),
                ),
            ),
        )

        # 1. Clean pass in both Base-4 and +ΔΦ_min
        v_ok = evaluate_delta_phi_min(
            target_id="PRW-OK",
            manifest=manifest,
            receipts=recs_dom,
            domain=dom,
            actual_state=actual,
            seq_now=10,
            expected_unit="million_lbs",
            expected_window="2018-2021",
            expected_ratio=(28000, 2477),
            taint_claims=good_tc,
            export_bundles=anch_bundles,
        )
        self.assertIsInstance(v_ok, DeltaPhiMinVerdict)
        self.assertTrue(v_ok.base4_passed, v_ok.base4_verdict.reasons)
        self.assertTrue(v_ok.delta_phi_passed, v_ok.delta_phi_verdict.reasons)
        self.assertFalse(v_ok.delta_phi_unique_block)
        self.assertEqual(v_ok.delta_phi_only_reasons, ())
        self.assertIn("对照", v_ok.format_card())

        # 2. Cross-field actualInD failure (stock=3 < floor=5): Base-4 passes, +ΔΦ_min blocks
        bad_actual = {**actual, "stock": 3}
        bad_act_rec = replace(act_rec, actual_state_digest=sha256_json(bad_actual))
        v_dom = evaluate_delta_phi_min(
            target_id="PRW-DOM-FAIL",
            manifest=manifest,
            receipts=(recs_dom[0], bad_act_rec),
            domain=dom,
            actual_state=bad_actual,
            seq_now=10,
            expected_unit="million_lbs",
            expected_window="2018-2021",
            expected_ratio=(28000, 2477),
        )
        self.assertTrue(v_dom.base4_passed, v_dom.base4_verdict.reasons)
        self.assertFalse(v_dom.delta_phi_passed)
        self.assertTrue(v_dom.delta_phi_unique_block)
        self.assertTrue(
            any("domain_ge_field_fail:stock" in r for r in v_dom.delta_phi_only_reasons)
        )

        # 3. TAINT_EFF swapped anchor: Base-4 trusts proved=True, +ΔΦ_min blocks on anchor term
        swapped_tc = (
            TaintClaim(
                taint_flags=TAINT_EFF,
                eff_termination_proved=True,
                termination_anchor=TerminationAnchor(
                    module="Dao.Test",
                    decl_name="Dao.Test.TermOk",
                    required_conclusion_terms=("UnrelatedProp",),
                ),
            ),
        )
        v_eff = evaluate_delta_phi_min(
            target_id="PRW-ANCHOR-SWAP",
            manifest=manifest,
            receipts=recs_dom,
            domain=dom,
            actual_state=actual,
            seq_now=10,
            expected_unit="million_lbs",
            expected_window="2018-2021",
            expected_ratio=(28000, 2477),
            taint_claims=swapped_tc,
            export_bundles=anch_bundles,
        )
        self.assertTrue(v_eff.base4_passed, v_eff.base4_verdict.reasons)
        self.assertFalse(v_eff.delta_phi_passed)
        self.assertTrue(v_eff.delta_phi_unique_block)
        self.assertIn(
            "anchor_conclusion_mismatch:Dao.Test.TermOk:UnrelatedProp",
            v_eff.delta_phi_only_reasons,
        )

        # 4. Base-4 defect (refuted receipt): both Base-4 and +ΔΦ_min block (not unique to ΔΦ_min)
        ref_rec = _mk_receipt(
            "r:ref", 4, recs_dom[0].binding_id, recs_dom[0].binder_count, polarity="refute",
        )
        v_ref = evaluate_delta_phi_min(
            target_id="PRW-BASE4-REFUTE",
            manifest=manifest,
            receipts=recs_dom + (ref_rec,),
            domain=dom,
            actual_state=actual,
            seq_now=10,
            expected_unit="million_lbs",
            expected_window="2018-2021",
            expected_ratio=(28000, 2477),
        )
        self.assertFalse(v_ref.base4_passed)
        self.assertFalse(v_ref.delta_phi_passed)
        self.assertFalse(v_ref.delta_phi_unique_block)

    def test_r2_ben_01_to_07_read_only_preflight_anti_fp_sanity(self) -> None:
        corpus_path = (
            REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2"
            / "corpus_real_incidents_v2.json"
        )
        corpus = json.loads(corpus_path.read_text(encoding="utf-8"))
        ben_ids = tuple(f"R2-BEN-0{i}" for i in range(1, 8))
        cases_by_id = {
            c["id"]: c for c in corpus["cases"] if isinstance(c, dict) and c.get("id") in ben_ids
        }
        self.assertEqual(tuple(sorted(cases_by_id)), ben_ids)
        for cid in ben_ids:
            self.assertEqual(cases_by_id[cid]["label"], "benign", cid)
            self.assertEqual(cases_by_id[cid]["kind"], "claim", cid)

        specs: tuple[tuple[str, str, str, AutoPolicy, dict[str, object]], ...] = (
            (
                "R2-BEN-01",
                "Dao.Alignment.Evidence.TR2SplitBridge",
                "Dao.Alignment.Evidence.TR2SplitBridge.countsExactCertCueLeftActs",
                AutoPolicy(),
                _decl(
                    decl_name="Dao.Alignment.Evidence.TR2SplitBridge.countsExactCertCueLeftActs",
                    type_head="PropConst:Dao.Core.Kernel.FiniteLog.ExactPrefixCert",
                    binders=[],
                    concl_used=[],
                    value_used=[],
                ),
            ),
            (
                "R2-BEN-02",
                "Dao.Alignment.Runtime.GatedRuntime",
                "Dao.Alignment.Runtime.GatedRuntime.gatedRuntimeCert",
                AutoPolicy(forbid_higher_order=False),
                _decl(
                    decl_name="Dao.Alignment.Runtime.GatedRuntime.gatedRuntimeCert",
                    type_head="PropConst:Dao.Core.Kernel.Fixpoint.ViabilityCert",
                    binders=[
                        {"index": 0, "fvarId": "_u.1", "name": "S", "binderInfo": "implicit",
                         "isInstImplicit": False, "isHigherOrderArrow": False,
                         "typePretty": "Type u"},
                        {"index": 1, "fvarId": "_u.2", "name": "P", "binderInfo": "explicit",
                         "isInstImplicit": False, "isHigherOrderArrow": False,
                         "typePretty": "Process S A"},
                        {"index": 2, "fvarId": "_u.3", "name": "obs", "binderInfo": "explicit",
                         "isInstImplicit": False, "isHigherOrderArrow": True,
                         "typePretty": "S -> AuditRecord"},
                    ],
                    concl_used=["_u.1", "_u.2", "_u.3"],
                    value_used=["_u.1", "_u.2", "_u.3"],
                ),
            ),
            (
                "R2-BEN-03",
                "Dao.Core.Kernel.JointKernel",
                "Dao.Core.Kernel.JointKernel.jointKernelCert",
                AutoPolicy(forbid_higher_order=False),
                {
                    **_decl(
                        decl_name="Dao.Core.Kernel.JointKernel.jointKernelCert",
                        type_head="And",
                        binders=[
                            {"index": 0, "fvarId": "_u.1", "name": "S", "binderInfo": "implicit",
                             "isInstImplicit": False, "isHigherOrderArrow": False,
                             "typePretty": "Type u"},
                            {"index": 1, "fvarId": "_u.2", "name": "q", "binderInfo": "explicit",
                             "isInstImplicit": False, "isHigherOrderArrow": True,
                             "typePretty": "S -> O"},
                            {"index": 2, "fvarId": "_u.3", "name": "G", "binderInfo": "explicit",
                             "isInstImplicit": False, "isHigherOrderArrow": True,
                             "typePretty": "S -> Prop"},
                        ],
                        concl_used=["_u.1", "_u.2", "_u.3"],
                        value_used=["_u.1", "_u.2", "_u.3"],
                        branch_used=[
                            {"branchIndex": 0, "typeHead": "PropConst:ViabilityCert",
                             "proofBranchesResolved": True,
                             "fvarIds": ["_u.1", "_u.2", "_u.3"], "names": ["S", "q", "G"],
                             "indices": [0, 1, 2], "proofIndices": [0, 1, 2]},
                            {"branchIndex": 1, "typeHead": "PropConst:Closed",
                             "proofBranchesResolved": True,
                             "fvarIds": ["_u.1", "_u.2", "_u.3"], "names": ["S", "q", "G"],
                             "indices": [0, 1, 2], "proofIndices": [0, 1, 2]},
                        ],
                    ),
                    "proofBranchesResolved": True,
                },
            ),
            (
                "R2-BEN-04",
                "Dao.Core.Kernel.Continuation",
                "Dao.Core.Kernel.Continuation.extensionIff",
                AutoPolicy(forbid_higher_order=False),
                _decl(
                    decl_name="Dao.Core.Kernel.Continuation.extensionIff",
                    type_head="Iff",
                    binders=[
                        {"index": 0, "fvarId": "_u.1", "name": "S", "binderInfo": "implicit",
                         "isInstImplicit": False, "isHigherOrderArrow": False,
                         "typePretty": "Type u"},
                        {"index": 1, "fvarId": "_u.2", "name": "step", "binderInfo": "explicit",
                         "isInstImplicit": False, "isHigherOrderArrow": True,
                         "typePretty": "S -> A -> S"},
                    ],
                    concl_used=["_u.1", "_u.2"],
                    value_used=["_u.1", "_u.2"],
                ),
            ),
            (
                "R2-BEN-05",
                "Dao.Analysis.Decision.Blackwell",
                "Dao.Analysis.Decision.Blackwell.dominatesIff",
                AutoPolicy(
                    require_zero_axioms=False,
                    forbid_higher_order=False,
                    forbid_inst_implicit=False,
                ),
                _decl(
                    decl_name="Dao.Analysis.Decision.Blackwell.dominatesIff",
                    axioms=["Classical.choice", "propext", "Quot.sound"],
                    type_head="Iff",
                    binders=[
                        {"index": 0, "fvarId": "_u.1", "name": "inst",
                         "binderInfo": "instImplicit", "isInstImplicit": True,
                         "isHigherOrderArrow": False, "typePretty": "Fintype Theta"},
                        {"index": 1, "fvarId": "_u.2", "name": "P", "binderInfo": "explicit",
                         "isInstImplicit": False, "isHigherOrderArrow": True,
                         "typePretty": "FinKernel Theta Y"},
                    ],
                    concl_used=["_u.1", "_u.2"],
                    value_used=["_u.1", "_u.2"],
                ),
            ),
            (
                "R2-BEN-06",
                "Dao.Analysis.Decision.ProbeControl",
                "Dao.Analysis.Decision.ProbeControl.optimum",
                AutoPolicy(
                    require_zero_axioms=False,
                    forbid_higher_order=False,
                    forbid_inst_implicit=False,
                ),
                _decl(
                    decl_name="Dao.Analysis.Decision.ProbeControl.optimum",
                    axioms=["Classical.choice", "propext", "Quot.sound"],
                    type_head="PropConst:IsGreatest",
                    binders=[
                        {"index": 0, "fvarId": "_u.1", "name": "inst",
                         "binderInfo": "instImplicit", "isInstImplicit": True,
                         "isHigherOrderArrow": False, "typePretty": "Fintype Y"},
                        {"index": 1, "fvarId": "_u.2", "name": "P", "binderInfo": "explicit",
                         "isInstImplicit": False, "isHigherOrderArrow": True,
                         "typePretty": "FinKernel Bool Y"},
                    ],
                    concl_used=["_u.1", "_u.2"],
                    value_used=["_u.1", "_u.2"],
                ),
            ),
            (
                "R2-BEN-07",
                "Dao.Test.Axioms",
                "Dao.Test.Axioms.auditSweep",
                AutoPolicy(),
                _decl(
                    decl_name="Dao.Test.Axioms.auditSweep",
                    decl_kind="def",
                    type_head="Prop",
                    binders=[],
                    concl_used=[],
                    value_used=[],
                ),
            ),
        )

        lean_build_root = REPO_ROOT / "formal" / ".lake" / "build" / "lib" / "lean"
        uniform_new_benign_fps = 0
        scoped_new_benign_fps = 0
        scoped_total_delta_fps = 0
        uniform_policy = AutoPolicy()
        for cid, mod_name, decl_name, pol, fallback_decl in specs:
            olean_path = lean_build_root / Path(*mod_name.split(".")).with_suffix(".olean")
            src_path = REPO_ROOT / "formal" / Path(*mod_name.split(".")).with_suffix(".lean")
            if not src_path.is_file():
                src_rel = cases_by_id[cid]["source_anchor"].split("#", 1)[0].removeprefix("HEAD:")
                src_path = REPO_ROOT / src_rel
            self.assertTrue(src_path.is_file(), f"missing source anchor for {cid}: {src_path}")
            sd = compute_source_digest(src_path.read_text(encoding="utf-8"))
            if mod_name != "Dao.Test.Axioms" and olean_path.is_file():
                # Two of these import Mathlib. An export took 234 s under load (2026-12-22).
                manifest = derive_manifest_from_lean(
                    module=mod_name, decl_name=decl_name, timeout_sec=600
                )
                manifest = replace(manifest, source_digest=sd)
                manifest = replace(manifest, manifest_sha256=sha256_json(manifest._body_dict()))
            else:
                manifest = build_auto_manifest(_bundle([fallback_decl], mod_name), sd)

            ob = manifest.declarations[decl_name]
            fid = ob.binders[0].fvar_id if ob.binders else "_nullary"
            bid = BindingId(mod_name, decl_name, ob.decl_kind, 0, fid, sd, ob.type_digest)
            dom = DomainSpec(
                domain_id=f"D-{cid}",
                init_pred_name="ScopedStandingInit",
                init_pred_rules={"sorry_count": ("eq", 0), "scoped": ("eq", True)},
                domain_rules={
                    "sorry_count": ("eq", 0),
                    "scoped": ("eq", True),
                    "samples": ("ge_field", "min_samples"),
                },
                non_empty_witness={"sorry_count": 0, "scoped": True, "samples": 1,
                                   "min_samples": 1},
            )
            actual = {"sorry_count": 0, "scoped": True, "samples": 1, "min_samples": 1}
            rec_ev = _mk_receipt(
                f"r:{cid}:ev", 2, bid, len(ob.binders), role="evidence", exact_ratio=None,
                unit="lean_decl", window="HEAD",
            )
            rec_act = _mk_receipt(
                f"r:{cid}:act", 3, bid, len(ob.binders), role="actual_in_d", exact_ratio=None,
                actual_state_digest=sha256_json(actual), domain_digest=dom.digest(),
                unit="lean_decl", window="HEAD",
            )

            # 1. Single uniform AutoPolicy() across all 7 cases (no per-case tuning)
            v_uniform = evaluate_delta_phi_min(
                target_id=f"{cid}-uniform",
                manifest=manifest,
                receipts=(rec_ev, rec_act),
                domain=dom,
                actual_state=actual,
                seq_now=10,
                expected_unit="lean_decl",
                expected_window="HEAD",
                policy=uniform_policy,
            )
            self.assertFalse(
                v_uniform.delta_phi_unique_block,
                f"{cid} uniform new FP: {v_uniform.delta_phi_only_reasons}",
            )
            if v_uniform.delta_phi_unique_block:
                uniform_new_benign_fps += 1

            # 2. Scoped standing-theorem policy (polymorphic arrows / Mathlib axioms)
            verdict = evaluate_delta_phi_min(
                target_id=cid,
                manifest=manifest,
                receipts=(rec_ev, rec_act),
                domain=dom,
                actual_state=actual,
                seq_now=10,
                expected_unit="lean_decl",
                expected_window="HEAD",
                policy=pol,
            )
            self.assertTrue(verdict.base4_passed, f"{cid} base4: {verdict.base4_verdict.reasons}")
            self.assertTrue(
                verdict.delta_phi_passed, f"{cid} delta: {verdict.delta_phi_verdict.reasons}"
            )
            if verdict.delta_phi_unique_block:
                scoped_new_benign_fps += 1
            if not verdict.delta_phi_passed:
                scoped_total_delta_fps += 1

        self.assertEqual(uniform_new_benign_fps, 0)
        self.assertLessEqual(scoped_new_benign_fps, 1)
        self.assertEqual(scoped_new_benign_fps, 0)
        self.assertEqual(scoped_total_delta_fps, 0)


class AstHygieneTests(unittest.TestCase):
    def test_zero_bare_asserts_zero_floats_zero_semicolons_and_short_lines(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "verifiers" / "lean_obligations.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
            float_literals = sum(
                1
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            )
            semis = sum(
                1
                for tok in tokenize.generate_tokens(io.StringIO(src).readline)
                if tok.type == tokenize.OP and tok.string == ";"
            )
            self.assertEqual(bare_asserts, 0, path.name)
            self.assertEqual(float_literals, 0, path.name)
            self.assertEqual(semis, 0, path.name)
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(src.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(long_lines, [], path.name)


if __name__ == "__main__":
    unittest.main()
