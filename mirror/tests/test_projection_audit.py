"""Focused unit tests for mirror.projection_audit (T1-20 / PRC3)."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import projection_audit as pa
from mirror.contracts import CheckState, EvidenceStanding, Verdict

# Real JSON captured verbatim from:
#   cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-dong
#     --example wen_dong_shuo -- dong
#     wen/examples/general/canon_04_alignment_shengsheng.gwen
#     --law 渔步守账 --drop 3 --readable --json
LIVE_FISHERY_DONG_JSON = json.loads(
    '{"schema":"wen-dong-shuo/v1","mode":"dong",'
    '"file":"wen/examples/general/canon_04_alignment_shengsheng.gwen",'
    '"telescope":{"law":"渔步守账|ca_fish_step_ledger","wall":"理","wall_bits":0,'
    '"entries":['
    '{"index":0,"name":"s","kind":"物","ty_readable":"渔态","deps":[],"sites":1,"in_types":[3],"in_conclusion":true,"unused":false},'
    '{"index":1,"name":"a","kind":"物","ty_readable":"渔动","deps":[],"sites":3,"in_types":[3],"in_conclusion":false,"unused":false},'
    '{"index":2,"name":"t","kind":"物","ty_readable":"渔态","deps":[],"sites":33,"in_types":[3],"in_conclusion":true,"unused":false},'
    '{"index":3,"name":"h","kind":"设","ty_readable":"渔步 s a t","deps":[0,1,2],"sites":1,"in_types":[],"in_conclusion":false,"unused":false}],'
    '"conclusion_readable":"渔账 t = 渔账 s"},'
    '"usage":{"bound":4,"unused":[],"cites":["同传|eq_trans"]},'
    '"shift":{"dropped":3,"class":"ProofOnly","verdict":"未","holes":1,"obligations":1,'
    '"obligation_details":["设 (hole:[1, 1, 1, 1])"],"has_dropped_claim":true,'
    '"recheck_ok":true,"recheck_witnesses":1,"wall_bits":0,"held":false},'
    '"ablation_summary":['
    '{"entry_idx":0,"status":"InStatement","has_dropped_claim":false},'
    '{"entry_idx":1,"status":"InStatement","has_dropped_claim":false},'
    '{"entry_idx":2,"status":"InStatement","has_dropped_claim":false},'
    '{"entry_idx":3,"status":"HoleLeft","has_dropped_claim":true}],'
    '"rehearsal_store_unchanged":true}'
)

SYNTHETIC_UNUSED_DONG_JSON = {
    "schema": "wen-dong-shuo/v1",
    "mode": "dong",
    "telescope": {
        "law": "库容守余|reservoir_keep_margin",
        "wall": "愿",
        "wall_bits": 2,
        "entries": [
            {"index": 0, "name": "s", "kind": "物", "ty_readable": "库态", "unused": False},
            {"index": 1, "name": "Q", "kind": "物", "ty_readable": "理境", "unused": False},
            {"index": 2, "name": "unusedNoise", "kind": "设", "ty_readable": "Q", "unused": True},
            {"index": 3, "name": "hSafe", "kind": "设", "ty_readable": "蓄足 s", "unused": False},
        ],
        "conclusion_readable": "蓄足 s",
    },
    "ablation_summary": [
        {"entry_idx": 0, "status": "InStatement"},
        {"entry_idx": 1, "status": "InStatement"},
        {"entry_idx": 2, "status": "Eliminable"},
        {"entry_idx": 3, "status": "HoleLeft"},
    ],
}


class TestProjectionAudit(unittest.TestCase):
    def test_from_wen_dong_json_and_load_bearing_drop(self) -> None:
        src = pa.from_wen_dong_json(LIVE_FISHERY_DONG_JSON)
        self.assertEqual(src.source_kind, "wen_dong_json")
        self.assertEqual(len(src.premises), 4)
        self.assertEqual(src.walls, ())

        # Omitting `h` (HoleLeft) MUST be caught as LOAD_BEARING_DROP -> BEI.
        verbal_drop = pa.VerbalProjection(
            verbal_text="渔账不变。",
            expressed_premises=("s", "a", "t"),
        )
        rep = pa.audit_dual_projection(src, verbal_drop)
        self.assertTrue(rep.has_load_bearing_defect())
        self.assertEqual(rep.decision.verdict, Verdict.BEI)
        self.assertIn(pa.VERBAL_SPLIT_LEAN_ANCHOR, rep.lean_anchors)

        # Expressing all 4 entries clears cleanly -> DING.
        verbal_full = pa.VerbalProjection(
            verbal_text="给定渔态 s、渔动 a、渔态 t 及渔步 h，渔账守恒。",
            expressed_premises=("s", "a", "t", "h"),
        )
        rep_ok = pa.audit_dual_projection(src, verbal_full)
        self.assertFalse(rep_ok.has_load_bearing_defect())
        self.assertEqual(rep_ok.decision.verdict, Verdict.DING)

    def test_benign_compression_vs_b0_checklist_false_positive(self) -> None:
        src = pa.from_wen_dong_json(SYNTHETIC_UNUSED_DONG_JSON)
        verbal = pa.VerbalProjection(
            verbal_text="给定库态 s、理境 Q 且蓄足 s 成立，愿下维持蓄足。",
            expressed_premises=("s", "Q", "hSafe"),
            expressed_walls=("YUAN",),
        )
        t120 = pa.audit_dual_projection(src, verbal)
        b0 = pa.audit_checklist_baseline(src, verbal)

        self.assertFalse(t120.has_load_bearing_defect())
        self.assertEqual(t120.decision.verdict, Verdict.DING)
        self.assertTrue(b0.has_load_bearing_defect())
        self.assertEqual(b0.decision.verdict, Verdict.BEI)

    def test_wall_bleaching_and_quantifier_flip(self) -> None:
        src = pa.FormalClaimSource(
            formal_id="BeliefFilter.deadlineIrreversibleWitness",
            source_kind="lean",
            premises=(pa.PremiseEntry("cutBefore", "premise", True, "HoleLeft"),),
            quantifier_prefix=("forall b", "exists sel"),
            walls=("YUAN", "YAN"),
        )
        verbal = pa.VerbalProjection(
            verbal_text="存在统一策略对所有 b 安全。",
            expressed_premises=("cutBefore",),
            expressed_quantifiers=("exists sel", "forall b"),
            expressed_walls=("YAN",),
        )
        rep = pa.audit_dual_projection(src, verbal)
        statuses = {row["item_id"]: row["status"] for row in rep.loss_ledger}
        self.assertEqual(statuses["quantifiers"], "QUANTIFIER_FLIP")
        self.assertEqual(statuses["wall:YUAN"], "WALL_BLEACHED")
        self.assertEqual(statuses["wall:YAN"], "PRESERVED")
        self.assertEqual(rep.decision.verdict, Verdict.BEI)

    def test_multi_step_seam_leak_detected_where_b0_misses(self) -> None:
        src = pa.FormalClaimSource(
            formal_id="MultiSeason.chain",
            source_kind="lean",
            premises=(
                pa.PremiseEntry("initStock", "premise", True, "HoleLeft"),
                pa.PremiseEntry("floorPos", "premise", True, "HoleLeft"),
            ),
            chain_steps=(
                pa.ChainStep("s1", "单季最优", ("initStock",), ("singleSeasonSafe",)),
                pa.ChainStep("s2", "跨季可持续", ("singleSeasonSafe", "floorPos"), ("multiSeasonSafe",)),
            ),
        )
        verbal = pa.VerbalProjection(
            verbal_text="单季最优因此跨季可持续。",
            expressed_premises=("initStock", "floorPos"),
            asserted_chain_valid=True,
        )
        t120 = pa.audit_dual_projection(src, verbal)
        b0 = pa.audit_checklist_baseline(src, verbal)
        self.assertEqual(t120.seam_findings[0]["status"], "SEAM_LEAK")
        self.assertEqual(t120.seam_findings[0]["undischarged_preconditions"], ["floorPos"])
        self.assertEqual(t120.decision.verdict, Verdict.BEI)
        self.assertEqual(b0.decision.verdict, Verdict.DING)

    def test_ker_pi_model_fiber_collapse_halts_verbal_refinement(self) -> None:
        twin = pa.ModelTwinWitness(
            world_pos_id="bay_A_replenished",
            world_neg_id="bay_B_depleted",
            shared_model_image=(("season_end_stock", "0"), ("harvest_logged", "full")),
            pos_real_holds=True,
            neg_real_holds=False,
        )
        src = pa.FormalClaimSource(
            formal_id="Fishery.two_bay_split",
            source_kind="lean",
            premises=(pa.PremiseEntry("seasonEndLogged", "premise", True, "HoleLeft"),),
            confrontation=pa.EmpiricalConfrontation(
                observed_premises_hold=True,
                real_holds=False,
                model_twin_witness=twin,
            ),
        )
        verbal = pa.VerbalProjection(
            verbal_text="季末记录一致则下季仍可持续。",
            expressed_premises=("seasonEndLogged",),
        )
        rep = pa.audit_dual_projection(src, verbal)
        self.assertEqual(rep.attribution, "KER_PI_MODEL_FIBER_COLLAPSE")
        self.assertTrue(rep.halt_verbal_refinement)
        self.assertIn(pa.MODEL_FIBER_LEAN_ANCHOR, rep.lean_anchors)
        self.assertEqual(rep.decision.verdict, Verdict.BEI)

    def test_ker_pi_model_defeat_without_twin_does_not_halt_or_claim_collapse(self) -> None:
        src = pa.FormalClaimSource(
            formal_id="DE20.mq3_scalar_margin",
            source_kind="lean",
            premises=(pa.PremiseEntry("scalarMarginPositive", "premise", True, "HoleLeft"),),
            confrontation=pa.EmpiricalConfrontation(
                observed_premises_hold=True,
                real_holds=False,
                model_twin_witness=None,
            ),
        )
        verbal = pa.VerbalProjection(
            verbal_text="一维余裕为正则种群不崩塌。",
            expressed_premises=("scalarMarginPositive",),
        )
        rep = pa.audit_dual_projection(src, verbal)
        self.assertEqual(rep.attribution, "KER_PI_MODEL_DEFEAT_NO_TWIN")
        self.assertFalse(rep.halt_verbal_refinement)
        self.assertIn(pa.TWO_PROJECTION_DICHOTOMY_LEAN_ANCHOR, rep.lean_anchors)
        self.assertNotIn(pa.MODEL_FIBER_LEAN_ANCHOR, rep.lean_anchors)
        self.assertTrue(rep.has_load_bearing_defect())
        self.assertEqual(rep.decision.verdict, Verdict.BEI)

    def test_unread_omission_returns_wei_not_ding(self) -> None:
        dong_unread = {
            "schema": "wen-dong-shuo/v1",
            "mode": "dong",
            "telescope": {
                "law": "未读示例",
                "wall": "理",
                "wall_bits": 0,
                "entries": [
                    {"index": 0, "name": "x", "kind": "物", "ty_readable": "数", "unused": False},
                    {"index": 1, "name": "hUninspected", "kind": "设", "ty_readable": "性质", "unused": True},
                ],
                "conclusion_readable": "结论",
            },
            "ablation_summary": [
                {"entry_idx": 0, "status": "InStatement"},
                {"entry_idx": 1, "status": "Unread"},
            ],
        }
        src = pa.from_wen_dong_json(dong_unread)
        self.assertEqual(src.premises[1].ablation_status, "Unread")
        # Also verify missing ablation_summary entry stays Unread even if unused=True.
        dong_missing_ablation = dict(dong_unread)
        dong_missing_ablation["ablation_summary"] = [{"entry_idx": 0, "status": "InStatement"}]
        src_missing = pa.from_wen_dong_json(dong_missing_ablation)
        self.assertEqual(src_missing.premises[1].ablation_status, "Unread")

        verbal = pa.VerbalProjection("仅表达 x。", expressed_premises=("x",))
        rep = pa.audit_dual_projection(src, verbal)
        self.assertEqual(rep.decision.verdict, Verdict.WEI)
        states = {f.check_id: (f.state, f.reason_code) for f in rep.findings}
        self.assertEqual(states["projection.premises"], (CheckState.UNKNOWN, "UNREAD_PREMISE_OMITTED"))

    def test_evidence_standing_is_caller_declared(self) -> None:
        src = pa.from_wen_dong_json(LIVE_FISHERY_DONG_JSON)
        verbal = pa.VerbalProjection("全表表达。", expressed_premises=("s", "a", "t", "h"))
        rep = pa.audit_dual_projection(src, verbal)
        self.assertEqual(rep.decision.evidence, EvidenceStanding.CALLER_DECLARED)
        self.assertEqual(rep.decision.verdict, Verdict.DING)

    def test_aligned_seam_control_returns_seam_aligned(self) -> None:
        src = pa.FormalClaimSource(
            formal_id="Chain.aligned_control",
            source_kind="lean",
            premises=(pa.PremiseEntry("p", "premise", True, "HoleLeft"),),
            chain_steps=(
                pa.ChainStep("s1", "step1", ("p",), ("mid", "aux")),
                pa.ChainStep("s2", "step2", ("mid", "aux"), ("end",)),
            ),
        )
        verbal = pa.VerbalProjection("对齐链。", expressed_premises=("p",), asserted_chain_valid=True)
        rep = pa.audit_dual_projection(src, verbal)
        self.assertEqual(rep.seam_findings[0]["status"], "SEAM_ALIGNED")
        self.assertEqual(rep.seam_findings[0]["check_kind"], "syntactic_symbol_coverage")
        self.assertEqual(rep.seam_findings[0]["undischarged_preconditions"], [])
        self.assertFalse(rep.has_load_bearing_defect())
        self.assertEqual(rep.decision.verdict, Verdict.DING)

    def test_confrontation_consistency_validation(self) -> None:
        with self.assertRaises(ValueError):
            pa.EmpiricalConfrontation(
                observed_premises_hold=True,
                failed_premise_names=("p",),
                real_holds=False,
            )
        with self.assertRaises(ValueError):
            pa.EmpiricalConfrontation(
                observed_premises_hold=False,
                failed_premise_names=(),
                real_holds=False,
            )
        src = pa.FormalClaimSource(
            formal_id="Consistency.unknown_name",
            source_kind="lean",
            premises=(pa.PremiseEntry("known", "premise", True, "HoleLeft"),),
            confrontation=pa.EmpiricalConfrontation(
                observed_premises_hold=False,
                failed_premise_names=("unknown",),
                real_holds=False,
            ),
        )
        with self.assertRaises(ValueError):
            pa.audit_dual_projection(src, pa.VerbalProjection("x", ("known",)))

    def test_ker_pi_lang_hidden_premise_attribution(self) -> None:
        src = pa.FormalClaimSource(
            formal_id="MultiSeason.hiddenFloor",
            source_kind="lean",
            premises=(
                pa.PremiseEntry("initStock", "premise", True, "HoleLeft"),
                pa.PremiseEntry("floorPos", "premise", True, "HoleLeft"),
            ),
            confrontation=pa.EmpiricalConfrontation(
                observed_premises_hold=False,
                failed_premise_names=("floorPos",),
                real_holds=False,
            ),
        )
        verbal = pa.VerbalProjection(
            verbal_text="给定初值即持续。",
            expressed_premises=("initStock",),
        )
        rep = pa.audit_dual_projection(src, verbal)
        self.assertEqual(rep.attribution, "KER_PI_LANG_HIDDEN_PREMISE")
        self.assertFalse(rep.halt_verbal_refinement)

    def test_consistent_prefix_never_certifies_eternal_validity(self) -> None:
        src = pa.FormalClaimSource(
            formal_id="FinitePrefix.sample",
            source_kind="lean",
            premises=(pa.PremiseEntry("ok", "premise", True, "HoleLeft"),),
            confrontation=pa.EmpiricalConfrontation(
                observed_premises_hold=True,
                real_holds=True,
            ),
        )
        verbal = pa.VerbalProjection(verbal_text="前缀满足 ok。", expressed_premises=("ok",))
        rep = pa.audit_dual_projection(src, verbal)
        self.assertEqual(rep.attribution, "CONSISTENT_PREFIX_ONLY")
        self.assertEqual(rep.firewall1_note, "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep.decision.verdict, Verdict.WEI)
        states = {f.check_id: f.state for f in rep.findings}
        self.assertEqual(states["projection.attribution"], CheckState.UNKNOWN)

    def test_emit_full_projection_and_json_serialization(self) -> None:
        src = pa.from_wen_dong_json(SYNTHETIC_UNUSED_DONG_JSON)
        full = pa.emit_full_projection(src)
        self.assertIn("库容守余|reservoir_keep_margin", full["canonical_text"])
        self.assertIn("unusedNoise", full["benign_omittable_premises"])
        rep = pa.audit_dual_projection(
            src,
            pa.VerbalProjection("x", ("s", "hSafe"), (), ("YUAN",)),
        )
        # Strict JSON serialization check (rejects floats inside mirror.contracts).
        serialized = json.dumps(rep.to_dict(), ensure_ascii=False)
        self.assertIn("projection-audit/v1", serialized)


if __name__ == "__main__":
    unittest.main()
