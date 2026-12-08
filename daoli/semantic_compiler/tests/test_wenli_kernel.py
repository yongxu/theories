"""Comprehensive tests for WenLi (`文理`) Compositional Information-Flow Kernel & 2-Edge Naming Tree.

Covers:
1. Hygiene invariants: ZERO bare `assert`, ZERO `float` literals, ZERO local home path leaks,
   ZERO `lean`/`lake` subprocesses, and ZERO hardcoded `if "抓" in s` logic.
2. Canonical SSOT `spec/wenli_naming_tree.json` structure, cryptographic `CalibratedEdge` hashes,
   compatibility with `spec/wen_atoms.json` & `spec/surface_keywords.json`, and Anti-Cyc neutrality of `生命`.
3. All 6 naming / cliff cases (`古松`, `飞鸟`, `石雕鸟`, `折翼鸟`, `企鹅`, `断铁索`).
4. Classical & boundary passages (`天行健`, `天行健，君子以自强不息`, bare `当`, `道可道，非常道`,
   `和而不同`, `假如`, `行或止`, standalone `抓则稳`).
5. All negative gates (`FW1`, `FW2`, `Wall 4`, `E_IDIOM_SPLIT`, `E_CIRCULAR_DISCHARGE`,
   `S2` excluded from seal payload, `Seal` rejects `退`/`略`/`缺`/`⊥`/`如`/`S3`/`U`/`S2`).
6. Live Dual-Kernel triangle verification for eligible `S1` sealed `.wen` outputs.
7. `propose_name_node_from_feedback` (`验 -> 名` 3阶 `CalibratedEdge [S2]` candidate, never mutating `S1`).
"""

from __future__ import annotations

import ast
import copy
from dataclasses import fields
import json
from pathlib import Path
import tempfile
import unittest

from daoli.semantic_compiler import refinement
from daoli.semantic_compiler.wenli_kernel import (
    CircularDischargeError,
    DEFAULT_NAMING_TREE_PATH,
    EpistemicStatus,
    Firewall2Error,
    GroundedWitness,
    IdiomSplitError,
    ModeBase,
    NamingTree,
    OVERALL_FW1_CERTIFICATION,
    ROOT_LAWS,
    SealingRefusedError,
    Wall4StrataError,
    WenLiKernelError,
    WenLiVerdict,
    check_seal_eligibility,
    emit_sealed_wen,
    evaluate_wenli,
    load_naming_tree,
    norm0_wenli,
    propose_name_node_from_feedback,
    split_compound,
    verify_acyclic_discharge,
    verify_sealed_via_dual_kernel,
)


_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_MODULE_PATH: Path = Path(__file__).resolve().parents[1] / "wenli_kernel.py"
_TEST_PATH: Path = Path(__file__).resolve()


class TestWenLiHygieneAndContract(unittest.TestCase):
    """Static hygiene, locked public API fields, and SSOT JSON invariants."""

    def test_zero_assert_zero_float_zero_home_leak_zero_hardcoded_zhua(self) -> None:
        assert_hits: list[str] = []
        float_hits: list[str] = []
        home_leaks: list[str] = []
        lean_hits: list[str] = []
        forbidden_prefix = "/" + "Users" + "/"

        for path in (_MODULE_PATH, _TEST_PATH):
            src = path.read_text(encoding="utf-8")
            if forbidden_prefix in src:
                home_leaks.append(path.name)
            tree = ast.parse(src, filename=path.name)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    assert_hits.append(f"{path.name}:{node.lineno}")
                elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                    float_hits.append(f"{path.name}:{node.lineno}")
                elif isinstance(node, ast.List) and any(
                    isinstance(elt, ast.Constant) and elt.value in ("lean", "lake")
                    for elt in node.elts
                ):
                    lean_hits.append(f"{path.name}:{node.lineno}")

        self.assertEqual(assert_hits, [])
        self.assertEqual(float_hits, [])
        self.assertEqual(home_leaks, [])
        self.assertEqual(lean_hits, [])

        # Confirm wenli_kernel.py does NOT copy wenfib_kernel's hardcoded `if "抓" in s`
        kernel_src = _MODULE_PATH.read_text(encoding="utf-8")
        self.assertNotIn('"抓" in s', kernel_src)
        self.assertNotIn("'抓' in s", kernel_src)
        self.assertNotIn(forbidden_prefix, DEFAULT_NAMING_TREE_PATH.read_text(encoding="utf-8"))

    def test_locked_verdict_api_fields_and_l1_bijection(self) -> None:
        expected_fields = (
            "status",
            "epistemic_l1",
            "verdict_kind",
            "mode_base",
            "mode_level",
            "surface_summary",
            "inner_trace",
            "debts",
            "unmapped_tokens",
            "bridge_audit",
            "sealable_to_dcert",
            "summary_zh",
        )
        actual_fields = tuple(f.name for f in fields(WenLiVerdict))
        self.assertEqual(actual_fields, expected_fields)

        # Exact bijection: EpistemicStatus {定, 略, 缺} <-> refinement.PartitionBucket
        for st in EpistemicStatus:
            bucket = st.to_partition_bucket()
            self.assertIs(EpistemicStatus.from_partition_bucket(bucket), st)
        for bucket in refinement.PartitionBucket:
            st = EpistemicStatus.from_partition_bucket(bucket)
            self.assertIs(st.to_partition_bucket(), bucket)

    def test_ssot_naming_tree_compatibility_and_anti_cyc_life_neutrality(self) -> None:
        tree = load_naming_tree()
        self.assertEqual(tuple(tree.tier_0_laws.keys()), ROOT_LAWS)
        self.assertEqual(tree.schema_version, "wenli-naming-tree-v1")

        # Required 2-tier StructNodes
        for req_s1 in ("生命", "飞", "小体量未固着体", "刚体有界器", "刚体固着承重"):
            self.assertIn(req_s1, tree.struct_nodes)

        # Required 3-tier CalibratedNodes
        for req_s2 in ("鸟", "铁索", "古松", "石雕鸟", "折翼鸟", "企鹅"):
            self.assertIn(req_s2, tree.calibrated_nodes)

        # Anti-Cyc neutrality: 生命 MUST NOT assert anchored or load_bearing
        life_props = tree.struct_properties("生命")
        self.assertTrue(life_props.get("viable_gfp"))
        self.assertNotIn("anchored", life_props)
        self.assertNotIn("load_bearing", life_props)

        # Compatibility with spec/wen_atoms.json and spec/surface_keywords.json
        wen_atoms = json.loads((_REPO_ROOT / "spec" / "wen_atoms.json").read_text(encoding="utf-8"))
        surface_kw = json.loads((_REPO_ROOT / "spec" / "surface_keywords.json").read_text(encoding="utf-8"))
        atoms_by_glyph = {row["glyph"]: row for row in wen_atoms["unambiguous_heads"]}
        self.assertEqual(atoms_by_glyph["读"]["stratum"], "U")
        self.assertTrue(atoms_by_glyph["读"]["forbid_lean_anchors"])
        self.assertEqual(atoms_by_glyph["愿"]["stratum"], "S3")
        self.assertTrue(atoms_by_glyph["愿"]["forbid_lean_anchors"])
        self.assertIn("如", surface_kw["unmapped_yet_glyphs"])

        self.assertEqual(tree.tier_1_names["读"]["stratum"], "U")
        self.assertEqual(tree.tier_1_names["读"]["lean_anchors"], [])
        self.assertEqual(tree.tier_1_names["愿"]["stratum"], "S3")
        self.assertEqual(tree.tier_1_names["愿"]["lean_anchors"], [])
        self.assertEqual(tree.tier_1_names["如"]["kind"], "unmapped_yet")

    def test_ucic_seven_constructors_integrity_and_pairwise_disjointness(self) -> None:
        raw = json.loads(DEFAULT_NAMING_TREE_PATH.read_text(encoding="utf-8"))
        tree = load_naming_tree()
        expected = {
            "sort": ("体", ("格",), "existing_aligned", "DaoliUCIC.Syntax.Term.sort"),
            "var": ("此", ("境",), "existing_aligned", "DaoliUCIC.Syntax.Term.var"),
            "const": ("典", ("迭", "格"), "new_zero_collision", "DaoliUCIC.Syntax.Term.const"),
            "pi": ("凡", ("衡",), "existing_aligned", "DaoliUCIC.Syntax.Term.pi"),
            "lam": ("函", ("衡",), "existing_aligned", "DaoliUCIC.Syntax.Term.lam"),
            "app": ("施", ("衡", "境"), "disambiguated_by_position", "DaoliUCIC.Syntax.Term.app"),
            "letIn": ("令", ("境",), "existing_aligned", "DaoliUCIC.Syntax.Term.letIn"),
        }
        self.assertEqual(set(tree.ucic_seven_constructors.keys()), set(expected.keys()))

        glyphs: list[str] = []
        for ctor, (glyph, laws, col_status, ucic_anchor) in expected.items():
            entry = tree.ucic_seven_constructors[ctor]
            self.assertEqual(entry["primary_glyph"], glyph)
            self.assertEqual(tuple(entry["derived_from_laws"]), laws)
            self.assertEqual(entry["collision_status"], col_status)
            self.assertEqual(entry["daoli_ucic_anchor"], ucic_anchor)
            self.assertTrue(str(entry["wfb1_anchor"]).startswith("DaoliGrammar.FiniteBasisRefinement."))
            self.assertTrue(str(entry["wenli_lean_anchor"]).startswith("WenLi.UCICDerivation."))
            glyphs.append(glyph)

        # Pairwise disjointness of all 7 primary glyphs + runner-up `投` for `app`
        self.assertEqual(len(set(glyphs)), 7)
        app_entry = tree.ucic_seven_constructors["app"]
        self.assertEqual(app_entry["zero_tactic_overlap_runner_up"], "投")
        self.assertIn("投", app_entry["runner_up_glyphs"])
        self.assertNotIn("投", set(glyphs))

        # Zero overlap with four laws, status tokens, dual aspects, mode heads, FW2 bare `当`, retired `升/纤/伴`
        forbidden = set(ROOT_LAWS) | {"定", "略", "缺", "探", "退", "表", "里", "理", "用", "向", "读", "当", "升", "纤", "伴"}
        self.assertEqual(set(glyphs) & forbidden, set())
        self.assertNotIn("投", forbidden)

        # Negative tamper: duplicate primary_glyph MUST fail NamingTree integrity
        dup = copy.deepcopy(raw)
        dup["ucic_seven_constructors"]["constructors"][1]["primary_glyph"] = "体"
        with self.assertRaises(WenLiKernelError):
            NamingTree(dup)

        # Negative tamper: colliding with forbidden law glyph (`境`) MUST fail
        bad_overlap = copy.deepcopy(raw)
        bad_overlap["ucic_seven_constructors"]["constructors"][0]["primary_glyph"] = "境"
        with self.assertRaises(WenLiKernelError):
            NamingTree(bad_overlap)


class TestSixNamingCases(unittest.TestCase):
    """All 6 Anti-Cyc cliff/naming cases (`古松/飞鸟/石雕鸟/折翼鸟/企鹅/断铁索`)."""

    def test_case1_ancient_pine_living_and_anchored_ding(self) -> None:
        v = evaluate_wenli("危崖古松，抓则稳。")
        self.assertEqual(v.status, "定")
        self.assertEqual(v.epistemic_l1, "定")
        self.assertEqual(v.verdict_kind, "DingV")
        self.assertEqual(v.mode_base, "yan")
        self.assertEqual(v.debts, [])
        self.assertTrue(v.bridge_audit["excluded_from_dcert"])
        self.assertEqual(len(v.bridge_audit["s2_provenance_hashes"]), 1)
        self.assertFalse(v.sealable_to_dcert)

        # Horizon shift invalidates LueV(境:深根岩崖古松) -> 缺
        v_shifted = evaluate_wenli("危崖古松，抓则稳。", context_horizon="移境:腐根枯松")
        self.assertEqual(v_shifted.status, "缺")
        self.assertEqual(v_shifted.epistemic_l1, "缺")
        self.assertEqual(v_shifted.verdict_kind, "QueV")
        self.assertTrue(any(d["kind"] == "horizon_shift_invalidation" for d in v_shifted.debts))

    def test_case2_flying_bird_s1_false_v(self) -> None:
        v = evaluate_wenli("飞鸟，抓则稳。")
        self.assertEqual(v.status, "⊥")
        self.assertEqual(v.epistemic_l1, "定")
        self.assertEqual(v.verdict_kind, "FalseV")
        self.assertEqual(v.mode_base, "li")
        self.assertEqual(v.mode_level, 0)
        self.assertFalse(v.sealable_to_dcert)

    def test_case3_stone_bird_surface_inner_split_then_probe_to_ding(self) -> None:
        v_unprobed = evaluate_wenli("石雕鸟，抓则稳。")
        self.assertEqual(v_unprobed.status, "缺")
        self.assertEqual(v_unprobed.epistemic_l1, "缺")
        self.assertEqual(v_unprobed.verdict_kind, "QueV")
        self.assertTrue(any(d["kind"] == "surface_inner_split" for d in v_unprobed.debts))
        self.assertFalse(v_unprobed.sealable_to_dcert)

        # After 探 refines View to 刚体固着承重 -> 定 (DingV)
        v_probed = evaluate_wenli(
            "石雕鸟，抓则稳。",
            probe_overrides={"inner_material": "stone_anchored"},
        )
        self.assertEqual(v_probed.status, "定")
        self.assertEqual(v_probed.epistemic_l1, "定")
        self.assertEqual(v_probed.verdict_kind, "DingV")
        self.assertEqual(v_probed.debts, [])

        # Alternative alias key also resolves cleanly
        v_alias = evaluate_wenli("石雕鸟，抓则稳。", probe_overrides={"石雕鸟": "刚体固着承重"})
        self.assertEqual(v_alias.status, "定")
        self.assertEqual(v_alias.verdict_kind, "DingV")

    def test_case4_clipped_wing_bird_retires_fly_and_refutes_anchor_and_must_fly(self) -> None:
        v_state = evaluate_wenli("折翼鸟")
        self.assertEqual(v_state.status, "退")
        self.assertEqual(v_state.verdict_kind, "StepRetired")
        self.assertEqual(len(v_state.bridge_audit["retired_witnesses"]), 1)
        self.assertIn("飞", v_state.bridge_audit["retired_witnesses"][0]["footprint"])
        self.assertFalse(v_state.sealable_to_dcert)

        # Retains S1 生命 ∧ 小体量未固着体 -> 抓则稳 is ⊥ (FalseV)
        v_grasp = evaluate_wenli("抓折翼鸟则稳。")
        self.assertEqual(v_grasp.status, "⊥")
        self.assertEqual(v_grasp.verdict_kind, "FalseV")
        self.assertEqual(len(v_grasp.bridge_audit["retired_witnesses"]), 1)

        # 必飞 contradicts retired flight_capable=false -> ⊥ (FalseV)
        v_fly = evaluate_wenli("折翼鸟必飞。")
        self.assertEqual(v_fly.status, "⊥")
        self.assertEqual(v_fly.verdict_kind, "FalseV")

        # Contrast with generic 鸟必飞: S2 LueV(境) default, downgrades on horizon shift
        v_bird_fly = evaluate_wenli("鸟必飞。")
        self.assertEqual(v_bird_fly.status, "略")
        self.assertEqual(v_bird_fly.verdict_kind, "LueV")
        v_bird_shift = evaluate_wenli("鸟必飞。", context_horizon="境:泳禽")
        self.assertEqual(v_bird_shift.status, "缺")
        self.assertEqual(v_bird_shift.verdict_kind, "QueV")

    def test_case5_penguin_splits_s2_bird_edge_without_mutating_s1(self) -> None:
        v = evaluate_wenli("企鹅为鸟而不飞。")
        self.assertEqual(v.status, "略")
        self.assertEqual(v.epistemic_l1, "略")
        self.assertEqual(v.verdict_kind, "LueV")
        self.assertEqual(v.mode_base, "yan")
        self.assertFalse(v.bridge_audit["s1_mutated"])
        self.assertEqual(len(v.bridge_audit["s2_refinements"]), 1)
        self.assertEqual(v.bridge_audit["s2_refinements"][0]["refined_edge"], "cal:鸟->飞")
        self.assertEqual(v.bridge_audit["s2_refinements"][0]["split_into"], ["飞鸟", "泳鸟"])
        self.assertFalse(v.sealable_to_dcert)

        # Penguin + 必飞 -> ⊥ (FalseV) while S1 remains untouched
        v_fly = evaluate_wenli("企鹅必飞。")
        self.assertEqual(v_fly.status, "⊥")
        self.assertEqual(v_fly.verdict_kind, "FalseV")
        self.assertFalse(v_fly.bridge_audit["s1_mutated"])

        # Penguin + 抓则稳 -> ⊥ (FalseV) via intact S1 小体量未固着体
        v_grasp = evaluate_wenli("抓企鹅则稳。")
        self.assertEqual(v_grasp.status, "⊥")
        self.assertEqual(v_grasp.verdict_kind, "FalseV")

    def test_case6_broken_iron_chain_dynamic_retire_no_false_bottom(self) -> None:
        # Intact chain in cliff horizon -> 定
        v_intact = evaluate_wenli("危崖铁索，抓则稳。")
        self.assertEqual(v_intact.status, "定")
        self.assertEqual(v_intact.verdict_kind, "DingV")
        self.assertEqual(v_intact.mode_base, "yan")

        # Dynamic step `索断乃坠`: retires intact(铁索)=true via Footprint -> 退 (ZERO false ⊥!)
        v_snap = evaluate_wenli("危崖铁索，抓则稳；索断乃坠。")
        self.assertEqual(v_snap.status, "退")
        self.assertEqual(v_snap.verdict_kind, "StepRetired")
        self.assertEqual(v_snap.epistemic_l1, "略")
        self.assertEqual(len(v_snap.bridge_audit["retired_witnesses"]), 1)
        self.assertIn("稳", v_snap.bridge_audit["retired_witnesses"][0]["footprint"])
        self.assertFalse(v_snap.sealable_to_dcert)

        # Standalone `断铁索` also retires cleanly without static ⊥
        v_broken = evaluate_wenli("断铁索")
        self.assertEqual(v_broken.status, "退")
        self.assertEqual(v_broken.verdict_kind, "StepRetired")

        # Post-snap claim `断铁索，抓则稳` contradicts intact=false -> ⊥ (FalseV)
        v_post_conflict = evaluate_wenli("断铁索，抓则稳。")
        self.assertEqual(v_post_conflict.status, "⊥")
        self.assertEqual(v_post_conflict.verdict_kind, "FalseV")


class TestClassicalPassagesAndMetaBranching(unittest.TestCase):
    """`天行健`, bare `当`, `道可道`, `和而不同`, `假如`, `抓则稳`, and `⟨F₁∥F₂⟩ != 或`."""

    def test_tianxingjian_pure_s1_vs_s3_separation(self) -> None:
        v_s1 = evaluate_wenli("天行健")
        self.assertEqual(v_s1.status, "定")
        self.assertEqual(v_s1.verdict_kind, "DingV")
        self.assertEqual(v_s1.mode_base, "li")
        self.assertEqual(v_s1.mode_level, 0)
        self.assertTrue(v_s1.sealable_to_dcert)

        v_mixed = evaluate_wenli("天行健，君子以自强不息。")
        self.assertEqual(v_mixed.status, "缺")
        self.assertEqual(v_mixed.mode_base, "yuan")
        self.assertTrue(v_mixed.bridge_audit["s1_to_s3_entailment_blocked"])
        self.assertEqual(v_mixed.bridge_audit["s3_lean_anchors"], [])
        self.assertTrue(len(v_mixed.bridge_audit["s3_items"]) >= 1)
        self.assertFalse(v_mixed.sealable_to_dcert)

    def test_bare_dang_polysemy_meta_fork_vs_constructive_or_and_exclusions(self) -> None:
        v_bare = evaluate_wenli("当行")
        self.assertEqual(v_bare.status, "缺")
        self.assertEqual(v_bare.verdict_kind, "QueV")
        self.assertEqual(len(v_bare.bridge_audit["meta_forks"]), 1)
        self.assertIn("∥", v_bare.bridge_audit["meta_forks"][0]["bracket"])
        self.assertIsNone(v_bare.bridge_audit["disjunction_kind"])
        self.assertFalse(v_bare.sealable_to_dcert)

        # Disambiguated 当今 -> S1 定
        v_now = evaluate_wenli("当今")
        self.assertEqual(v_now.status, "定")
        self.assertEqual(v_now.mode_base, "li")
        self.assertTrue(v_now.sealable_to_dcert)

        # Safe word 稳当 does NOT trigger bare `当` meta-fork
        v_safe = evaluate_wenli("稳当")
        self.assertEqual(v_safe.bridge_audit["meta_forks"], [])

        # Constructive object-level `或` != MetaFork `⟨F₁∥F₂⟩`
        v_or = evaluate_wenli("行或止")
        self.assertEqual(v_or.status, "定")
        self.assertEqual(v_or.mode_base, "li")
        self.assertEqual(v_or.bridge_audit["disjunction_kind"], "object_constructive_or")
        self.assertEqual(v_or.bridge_audit["meta_forks"], [])
        self.assertTrue(v_or.sealable_to_dcert)

        # Ambiguous anaphora produces MetaFork `⟨之=铁索∥之=飞鸟⟩`
        v_amb = evaluate_wenli("铁索与飞鸟，抓之则稳。")
        self.assertEqual(v_amb.status, "缺")
        self.assertEqual(len(v_amb.bridge_audit["meta_forks"]), 1)
        self.assertIn("之=铁索", v_amb.bridge_audit["meta_forks"][0]["branches"])
        self.assertIn("之=飞鸟", v_amb.bridge_audit["meta_forks"][0]["branches"])

    def test_daokedao_wall4_stratum1_and_dual_kernel_seal(self) -> None:
        v = evaluate_wenli("道可道，非常道。")
        self.assertEqual(v.status, "定")
        self.assertEqual(v.verdict_kind, "DingV")
        self.assertEqual(v.mode_base, "li")
        self.assertEqual(v.mode_level, 1)
        self.assertEqual(v.bridge_audit["mode_stratum"], "S1@1")
        self.assertTrue(v.sealable_to_dcert)

        receipt = verify_sealed_via_dual_kernel(v, theorem_name="wenli_wall4_daokedao")
        self.assertTrue(receipt.op1_parity)
        self.assertTrue(receipt.op2_byte_identical)
        self.assertEqual(receipt.stratum, "S1")

    def test_he_er_bu_tong_p3_gluing_and_pi_closed_seal(self) -> None:
        v = evaluate_wenli("和而不同")
        self.assertEqual(v.status, "缺")
        self.assertEqual(v.verdict_kind, "QueV")
        self.assertEqual(v.mode_base, "li")
        self.assertFalse(v.sealable_to_dcert)
        self.assertEqual({d["slot"] for d in v.debts}, {"?c1", "?c2"})

        with self.assertRaises(SealingRefusedError):
            emit_sealed_wen(v)

        ok_pi, _ = check_seal_eligibility(v, close_debts_with_pi=True)
        self.assertTrue(ok_pi)
        receipt = verify_sealed_via_dual_kernel(
            v,
            theorem_name="wenli_p3_he_er_bu_tong",
            close_debts_with_pi=True,
        )
        self.assertTrue(receipt.op1_parity)
        self.assertEqual(receipt.stratum, "S1")

    def test_jiaru_rule2_never_mutates_ru_and_refuses_seal(self) -> None:
        raw = "假如抓鐵索則穩。"
        norm = norm0_wenli(raw)
        self.assertIn("如", norm.normalized)
        self.assertIn("铁索", norm.normalized)

        v = evaluate_wenli(raw)
        self.assertEqual(v.status, "缺")
        self.assertEqual(v.verdict_kind, "QueV")
        self.assertEqual(v.unmapped_tokens, ["如"])
        self.assertTrue(any(d["slot"] == "?op_如" and d["kind"] == "unmapped_yet" for d in v.debts))
        self.assertFalse(v.sealable_to_dcert)

        with self.assertRaises(SealingRefusedError):
            emit_sealed_wen(v, close_debts_with_pi=True)

    def test_underspecified_zhua_ze_wen_emits_que(self) -> None:
        v = evaluate_wenli("抓则稳")
        self.assertEqual(v.status, "缺")
        self.assertEqual(v.verdict_kind, "QueV")
        slots = {d["slot"] for d in v.debts}
        self.assertIn("grasped_object", slots)
        self.assertIn("anchored(?x)", slots)
        self.assertFalse(v.sealable_to_dcert)


class TestNegativeGatesAndSealingGuards(unittest.TestCase):
    """Negative gates: `FW1`, `FW2`, `Wall 4`, `E_IDIOM_SPLIT`, `E_CIRCULAR_DISCHARGE`, `S2`, `Seal`."""

    def test_fw1_finite_logs_cannot_certify_eternal(self) -> None:
        v = evaluate_wenli("已验百次无失，故永安全。")
        self.assertEqual(v.status, "缺")
        self.assertEqual(v.mode_base, "yan")
        self.assertEqual(v.bridge_audit["fw1_certification"], OVERALL_FW1_CERTIFICATION)
        self.assertTrue(any(d["kind"] == "fw1_finite_log_boundary" for d in v.debts))
        self.assertFalse(v.sealable_to_dcert)
        with self.assertRaises(SealingRefusedError):
            emit_sealed_wen(v, close_debts_with_pi=True)

    def test_fw2_s3_and_u_forbid_lean_anchors(self) -> None:
        raw = json.loads(DEFAULT_NAMING_TREE_PATH.read_text(encoding="utf-8"))
        tampered_s3 = copy.deepcopy(raw)
        for row in tampered_s3["tier_1_internal_names"]:
            if row["id"] == "愿":
                row["lean_anchors"] = ["Fake.S3.Anchor"]
        with self.assertRaises(Firewall2Error) as ctx_s3:
            NamingTree(tampered_s3)
        self.assertIn("E-FW2-OFFER-LEAN-ANCHOR", str(ctx_s3.exception))

        tampered_u = copy.deepcopy(raw)
        for row in tampered_u["tier_1_internal_names"]:
            if row["id"] == "读":
                row["lean_anchors"] = ["Fake.U.Anchor"]
        with self.assertRaises(Firewall2Error) as ctx_u:
            NamingTree(tampered_u)
        self.assertIn("E-FW2-OFFER-LEAN-ANCHOR", str(ctx_u.exception))

    def test_wall4_strict_quote_gate(self) -> None:
        self.assertTrue(ModeBase.li(1).check_strict_quote(0))
        self.assertTrue(ModeBase.li(2).check_strict_quote(1))
        for n, v in ((0, 0), (1, 1), (1, 2), (0, 1)):
            with self.assertRaises(Wall4StrataError) as ctx:
                ModeBase.li(n).check_strict_quote(v)
            self.assertIn("E-WALL4-STRATA", str(ctx.exception))
        with self.assertRaises(Wall4StrataError):
            ModeBase.yan().check_strict_quote(0)

    def test_e_idiom_split_gate(self) -> None:
        for idiom in ("东西", "自然", "所以", "君子"):
            with self.assertRaises(IdiomSplitError) as ctx:
                split_compound(idiom, "之")
            self.assertIn("E_IDIOM_SPLIT", str(ctx.exception))
        self.assertEqual(split_compound("天之行", "之"), ("天", "行"))

    def test_e_circular_discharge_gate_on_dag_and_witnesses(self) -> None:
        # 1. Cycle in `StructEdge` DAG inside `NamingTree`
        raw = json.loads(DEFAULT_NAMING_TREE_PATH.read_text(encoding="utf-8"))
        cyclic = copy.deepcopy(raw)
        for row in cyclic["tier_2_struct_nodes"]:
            if row["id"] == "有限耗散器":
                row["struct_edges"] = ["刚体有界器"]  # 刚体有界器 -> 有限耗散器 -> 刚体有界器
        with self.assertRaises(CircularDischargeError) as ctx_dag:
            NamingTree(cyclic)
        self.assertIn("E_CIRCULAR_DISCHARGE", str(ctx_dag.exception))

        # 2. Cycle in witness discharge
        w1 = GroundedWitness("A", "test", ("B",))
        w2 = GroundedWitness("B", "test", ("A",))
        with self.assertRaises(CircularDischargeError) as ctx_wit:
            verify_acyclic_discharge([w1, w2])
        self.assertIn("E_CIRCULAR_DISCHARGE", str(ctx_wit.exception))

    def test_s2_provenance_excluded_from_seal_payload_and_seal_rejections(self) -> None:
        # S2 verdict (`古松`) carries hash in bridge_audit, NEVER sealable
        v_pine = evaluate_wenli("危崖古松，抓则稳。")
        pine_hashes = v_pine.bridge_audit["s2_provenance_hashes"]
        self.assertEqual(len(pine_hashes), 1)
        self.assertFalse(v_pine.sealable_to_dcert)
        with self.assertRaises(SealingRefusedError):
            emit_sealed_wen(v_pine, close_debts_with_pi=True)

        # Sealed S1 `.wen` payload contains zero S2 hashes
        v_s1 = evaluate_wenli("天行健")
        wen_src = emit_sealed_wen(v_s1, theorem_name="wenli_s1_tianxingjian")
        for h in pine_hashes:
            self.assertNotIn(h, wen_src)
        receipt = verify_sealed_via_dual_kernel(v_s1, theorem_name="wenli_s1_tianxingjian")
        self.assertTrue(receipt.op1_parity)

        # Seal MUST reject: 退 / 略 / 缺 / ⊥ / 如 / S3 / U
        reject_cases = [
            ("退", evaluate_wenli("危崖铁索，抓则稳；索断乃坠。")),
            ("略", evaluate_wenli("鸟必飞。")),
            ("缺", evaluate_wenli("和而不同")),
            ("⊥", evaluate_wenli("飞鸟，抓则稳。")),
            ("如", evaluate_wenli("假如天行健")),
            ("S3", evaluate_wenli("天行健，君子以自强不息。")),
            ("U", evaluate_wenli("读[U]: 天行健")),
        ]
        for label, verdict in reject_cases:
            with self.subTest(rejected=label):
                self.assertFalse(verdict.sealable_to_dcert)
                with self.assertRaises(SealingRefusedError):
                    emit_sealed_wen(verdict)
                if label != "缺":
                    with self.assertRaises(SealingRefusedError):
                        emit_sealed_wen(verdict, close_debts_with_pi=True)

    def test_custom_tree_path_and_tampered_sha_detection(self) -> None:
        raw = json.loads(DEFAULT_NAMING_TREE_PATH.read_text(encoding="utf-8"))
        tampered = copy.deepcopy(raw)
        tampered["tier_3_calibrated_nodes"][0]["calibrated_edges"][0]["provenance_sha256"] = "0" * 64
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "tampered_tree.json"
            p.write_text(json.dumps(tampered, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(WenLiKernelError):
                evaluate_wenli("鸟必飞。", custom_tree_path=p)


class TestFeedbackCandidateGrowth(unittest.TestCase):
    """`propose_name_node_from_feedback` produces non-mutating `3阶` `CalibratedEdge [S2]`."""

    def test_propose_name_node_from_feedback_schema_and_s1_immutability(self) -> None:
        before_bytes = DEFAULT_NAMING_TREE_PATH.read_bytes()
        before_s1 = set(load_naming_tree().struct_nodes.keys())

        edge_in = {
            "token": "藤蔓",
            "target": "刚体固着承重",
            "horizon_scope": "境:粗壮活藤悬崖攀附",
            "reason": "mirror_unmapped_edge_observed",
        }
        cand = propose_name_node_from_feedback(edge_in)
        self.assertEqual(cand["tier"], 3)
        self.assertEqual(cand["edge_kind"], "CalibratedEdge")
        self.assertEqual(cand["mode_base"], "yan")
        self.assertEqual(cand["stratum"], "S2")
        self.assertEqual(cand["status"], "unmapped_yet_candidate")
        self.assertEqual(cand["horizon_guard"]["kind"], "LueV")
        self.assertEqual(len(cand["provenance_sha256"]), 64)
        self.assertTrue(cand["outside_dcert"])
        self.assertFalse(cand["mutates_s1"])
        self.assertEqual(cand["lean_anchors"], [])

        # Deterministic hash and zero disk or S1 mutation
        self.assertEqual(cand["provenance_sha256"], propose_name_node_from_feedback(edge_in)["provenance_sha256"])
        self.assertEqual(DEFAULT_NAMING_TREE_PATH.read_bytes(), before_bytes)
        self.assertEqual(set(load_naming_tree().struct_nodes.keys()), before_s1)

        # Rejects float payloads (constructed without float AST literal)
        bad_float: object = int(9) / int(10)
        with self.assertRaises(TypeError):
            propose_name_node_from_feedback({"token": "藤蔓", "score": bad_float})


if __name__ == "__main__":
    unittest.main()
