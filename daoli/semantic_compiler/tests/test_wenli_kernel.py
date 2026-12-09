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
import re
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
    ModeIsolationError,
    NamingTree,
    OVERALL_FW1_CERTIFICATION,
    ROOT_LAWS,
    SealingRefusedError,
    Wall4StrataError,
    WenLiError,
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
            self.assertTrue(str(entry["wenli_lean_anchor"]).startswith("WenLi.CoreTerm.mk"))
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

    def test_all_wenli_lean_anchors_exist_in_verification_receipt(self) -> None:
        receipt_path = (
            _REPO_ROOT
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / "wen-li"
            / "wen-li-verification.json"
        )
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(receipt.get("status"), "passed")
        self.assertEqual(receipt.get("axioms_union"), [])

        verified_modules = set(receipt["modules"].keys())
        verified_decls: set[str] = set()
        for mod_info in receipt["modules"].values():
            for decl_name, decl_meta in mod_info["authored"].items():
                self.assertEqual(decl_meta.get("axioms"), [], f"Non-zero axioms on {decl_name}")
                verified_decls.add(decl_name)

        anchor_re = re.compile(r"WenLi(?:\.[A-Za-z0-9_]+)+")

        # 1. Check ALL WenLi.* anchors in spec/wenli_naming_tree.json
        naming_tree_src = DEFAULT_NAMING_TREE_PATH.read_text(encoding="utf-8")
        raw_tree = json.loads(naming_tree_src)
        structured_anchors: list[str] = []
        for row in raw_tree["tier_0_laws"]["four_laws"]:
            structured_anchors.extend(row.get("lean_anchors", []))
        for row in raw_tree["tier_1_internal_names"]:
            structured_anchors.extend(row.get("lean_anchors", []))
        for row in raw_tree["tier_2_struct_nodes"]:
            structured_anchors.extend(row.get("lean_anchors", []))
        for row in raw_tree["ucic_seven_constructors"]["constructors"]:
            structured_anchors.append(row["wenli_lean_anchor"])

        dangling_structured = [a for a in structured_anchors if a not in verified_decls]
        self.assertEqual(dangling_structured, [])
        self.assertIn(raw_tree["ucic_seven_constructors"]["lean_module"], verified_modules)

        # Also check every raw regex match in spec/wenli_naming_tree.json
        all_tree_refs = set(anchor_re.findall(naming_tree_src))
        dangling_tree_refs = sorted(
            ref for ref in all_tree_refs if ref not in verified_decls and ref not in verified_modules
        )
        self.assertEqual(dangling_tree_refs, [])

        # 2. Check ALL WenLi.* anchors in daoli/semantic_compiler/wenli_kernel.py
        kernel_src = _MODULE_PATH.read_text(encoding="utf-8")
        kernel_refs = set(anchor_re.findall(kernel_src))
        self.assertTrue(len(kernel_refs) >= 3)
        dangling_kernel_refs = sorted(
            ref for ref in kernel_refs if ref not in verified_decls
        )
        self.assertEqual(dangling_kernel_refs, [])
        self.assertNotIn("WenLi.Laws.ConstructiveOr", kernel_src)
        self.assertNotIn("WenLi.Laws.", kernel_src)
        self.assertNotIn("WenLi.Naming.", kernel_src)
        self.assertNotIn("WenLi.Taxonomy.", kernel_src)
        self.assertNotIn("WenLi.Sealing.", kernel_src)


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
        self.assertIn("OPEN-LOCUS-MULTI-FIBER", v_bare.bridge_audit["meta_forks"][0]["reason"])
        self.assertIsNone(v_bare.bridge_audit["disjunction_kind"])
        self.assertFalse(v_bare.sealable_to_dcert)

        # Disambiguated 当今 -> S1 定, but generic prose (no formal S1 theorem schema) refuses sealing
        v_now = evaluate_wenli("当今")
        self.assertEqual(v_now.status, "定")
        self.assertEqual(v_now.mode_base, "li")
        self.assertFalse(v_now.sealable_to_dcert)
        self.assertEqual(check_seal_eligibility(v_now), (False, "no_formal_s1_theorem_schema"))
        with self.assertRaises(SealingRefusedError):
            emit_sealed_wen(v_now)

        # Safe word 稳当 does NOT trigger bare `当` meta-fork
        v_safe = evaluate_wenli("稳当")
        self.assertEqual(v_safe.bridge_audit["meta_forks"], [])

        # Constructive object-level `或` != MetaFork `⟨F₁∥F₂⟩` and seals via WenLiOr.rec
        v_or = evaluate_wenli("行或止")
        self.assertEqual(v_or.status, "定")
        self.assertEqual(v_or.mode_base, "li")
        self.assertEqual(v_or.bridge_audit["disjunction_kind"], "object_constructive_or")
        self.assertEqual(v_or.bridge_audit["meta_forks"], [])
        self.assertTrue(v_or.sealable_to_dcert)
        or_wen = emit_sealed_wen(v_or, theorem_name="wenli_or_xing_huo_zhi")
        self.assertIn("WenLiOr.rec", or_wen)
        or_receipt = verify_sealed_via_dual_kernel(v_or, theorem_name="wenli_or_xing_huo_zhi")
        self.assertTrue(or_receipt.op1_parity)
        self.assertTrue(or_receipt.op2_byte_identical)
        self.assertEqual(or_receipt.stratum, "S1")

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


class TestDFIB1CounterexampleRegressions(unittest.TestCase):
    """Regressions for P0 #2 (S3/常/ModeBase.du), P0 #3 (Scoped Negation), and P0 #4 (Non-tautological Sealing)."""

    def test_p0_2_unbypassable_s3_prescan_and_span_masking(self) -> None:
        s3_counterexamples = (
            "天行健，故人应自强",
            "天行健，欲守生生，敢行仁道",
            "天行健，定义其仁义",
        )
        for passage in s3_counterexamples:
            with self.subTest(passage=passage):
                v = evaluate_wenli(passage)
                self.assertEqual(v.mode_base, "yuan")
                self.assertEqual(v.bridge_audit["mode_stratum"], "S3")
                self.assertEqual(v.bridge_audit["lean_anchors"], ())
                self.assertEqual(v.bridge_audit["s3_lean_anchors"], [])
                self.assertFalse(v.sealable_to_dcert)
                self.assertEqual(v.status, "缺")
                self.assertEqual(v.verdict_kind, "QueV")
                with self.assertRaises(SealingRefusedError):
                    emit_sealed_wen(v, close_debts_with_pi=True)

        # Safe compound spans (`定义`, `对应`, `语义`, `适应`) alone MUST NOT trigger S3
        v_safe_span = evaluate_wenli("定义对应语义")
        self.assertNotEqual(v_safe_span.mode_base, "yuan")
        self.assertEqual(v_safe_span.bridge_audit["s3_items"], [])

    def test_p0_2_bare_chang_leak_meta_fork_and_safe_exclusions(self) -> None:
        for bare_chang in ("常。", "道常守之"):
            with self.subTest(bare_chang=bare_chang):
                v = evaluate_wenli(bare_chang)
                self.assertEqual(v.status, "缺")
                self.assertEqual(v.verdict_kind, "QueV")
                self.assertFalse(v.sealable_to_dcert)
                chang_forks = [mf for mf in v.bridge_audit["meta_forks"] if mf["locus"] == "常"]
                self.assertEqual(len(chang_forks), 1)
                self.assertEqual(
                    chang_forks[0]["branches"],
                    ["常@恒[S1:需证永恒前提]", "常@频[S2:有限窗经验]", "常@纲[S3:伦理常纲]"],
                )
                self.assertIn("OPEN-LOCUS-MULTI-FIBER", chang_forks[0]["reason"])
                self.assertTrue(any(d["kind"] == "polysemy_meta_fork" and d["slot"] == "?常_split" for d in v.debts))

        # `非常道` and safe `常` compounds (`常稳`, `恒常`, `非常`, `常态`, `常规`, `正常`, `日常`) stay clear of MetaFork
        v_dao = evaluate_wenli("道可道，非常道。")
        self.assertEqual(v_dao.status, "定")
        self.assertEqual(v_dao.bridge_audit["meta_forks"], [])
        v_changwen = evaluate_wenli("铁索常稳")
        self.assertEqual(v_changwen.status, "定")
        self.assertEqual(v_changwen.bridge_audit["meta_forks"], [])
        for safe_word in ("恒常", "非常", "常态", "常规", "正常", "日常"):
            with self.subTest(safe_word=safe_word):
                v_sw = evaluate_wenli(safe_word)
                self.assertFalse(any(mf["locus"] == "常" for mf in v_sw.bridge_audit["meta_forks"]))

    def test_multi_fiber_s1_contexts_conditional_fa_and_fw2_guards(self) -> None:
        # 1. Positive S1 uses of multi-fiber operators
        for s1_sent in ("当且仅当", "当今", "当下", "担当", "甲欲存", "知危而敢行", "因果相应", "器宜其境", "莫不"):
            with self.subTest(s1_sent=s1_sent):
                v = evaluate_wenli(s1_sent)
                self.assertEqual(v.status, "定", v.inner_trace)
                self.assertEqual(v.verdict_kind, "DingV")
                self.assertEqual(v.mode_base, "li")
                self.assertEqual(v.bridge_audit["s3_items"], [])
                self.assertEqual(v.bridge_audit["meta_forks"], [])

        # 2. Ambiguous bare uses (`当。`, `常。`) -> honest MetaFork `缺`
        for bare in ("当。", "常。"):
            with self.subTest(bare=bare):
                v_b = evaluate_wenli(bare)
                self.assertEqual(v_b.status, "缺")
                self.assertEqual(v_b.verdict_kind, "QueV")
                self.assertTrue(v_b.bridge_audit["meta_forks"])
                self.assertFalse(v_b.sealable_to_dcert)

        # 3. Explicit-Val conditional `法` (`既欲V，则宜A，勿B` / `既欲V，应A` / `既欲V，当A`) -> valid, NOT S3
        v_fa_cliff = evaluate_wenli("既欲不坠，则宜抓古松，勿抓飞鸟")
        self.assertEqual(v_fa_cliff.status, "定", v_fa_cliff.inner_trace)
        self.assertEqual(v_fa_cliff.verdict_kind, "DingV")
        self.assertIn(v_fa_cliff.mode_base, ("li", "yan"))
        self.assertTrue(v_fa_cliff.bridge_audit["fa_conditional"])
        self.assertEqual(v_fa_cliff.bridge_audit["s3_items"], [])

        # Situational falsification check: recommending grasping flying bird without `勿` -> FalseV (⊥)
        v_fa_bad = evaluate_wenli("既欲不坠，则宜抓飞鸟")
        self.assertEqual(v_fa_bad.status, "⊥")
        self.assertEqual(v_fa_bad.verdict_kind, "FalseV")

        for fa_sent in ("既欲存，应守界", "既欲存，当守界"):
            with self.subTest(fa_sent=fa_sent):
                v_fa = evaluate_wenli(fa_sent)
                self.assertEqual(v_fa.status, "定", v_fa.inner_trace)
                self.assertEqual(v_fa.verdict_kind, "DingV")
                self.assertEqual(v_fa.mode_base, "li")
                self.assertEqual(v_fa.bridge_audit["s3_items"], [])
                self.assertEqual(v_fa.bridge_audit["meta_forks"], [])

        # 4. True FW2 unconditioned S3 smuggling remains strictly isolated with lean_anchors=()
        for s3_sent in ("律推义。", "天行健，故应当自强", "人宜守义"):
            with self.subTest(s3_sent=s3_sent):
                v_s3 = evaluate_wenli(s3_sent)
                self.assertEqual(v_s3.mode_base, "yuan")
                self.assertEqual(v_s3.bridge_audit["mode_stratum"], "S3")
                self.assertEqual(v_s3.bridge_audit["lean_anchors"], ())
                self.assertEqual(v_s3.bridge_audit["s3_lean_anchors"], [])
                self.assertFalse(v_s3.sealable_to_dcert)

    def test_p0_2_mode_base_du_strict_isolation(self) -> None:
        # Reflexive du.join(du) == du
        self.assertEqual(ModeBase.du().join(ModeBase.du()), ModeBase.du())
        self.assertTrue(issubclass(ModeIsolationError, WenLiError))

        # Joining du with any non-du raises ModeIsolationError (`E-WALL3-DU-ISOLATED`)
        for other in (ModeBase.li(0), ModeBase.li(1), ModeBase.yan(), ModeBase.yuan()):
            with self.subTest(other=other):
                with self.assertRaises(ModeIsolationError) as ctx_l:
                    ModeBase.du().join(other)
                self.assertIn("E-WALL3-DU-ISOLATED", str(ctx_l.exception))
                with self.assertRaises(ModeIsolationError) as ctx_r:
                    other.join(ModeBase.du())
                self.assertIn("E-WALL3-DU-ISOLATED", str(ctx_r.exception))

        # In evaluate_wenli, U + non-U stays isolated as ModeBase.du() and records E-WALL3-DU-ISOLATED
        v_u_mix = evaluate_wenli("读[U]: 天行健")
        self.assertEqual(v_u_mix.mode_base, "du")
        self.assertEqual(v_u_mix.bridge_audit["mode_stratum"], "U")
        self.assertEqual(v_u_mix.bridge_audit["lean_anchors"], ())
        self.assertEqual(v_u_mix.bridge_audit["u_lean_anchors"], [])
        self.assertTrue(v_u_mix.bridge_audit["u_isolation_violation"])
        self.assertFalse(v_u_mix.sealable_to_dcert)
        self.assertTrue(
            any(d.get("code") == "E-WALL3-DU-ISOLATED" for d in v_u_mix.debts)
        )

    def test_p0_3_scoped_negation_polarity_frames_and_s1_anchors(self) -> None:
        # 1. Flying bird + negated stability -> DingV (定)
        v_bird = evaluate_wenli("见飞鸟，抓则不稳")
        self.assertEqual(v_bird.status, "定")
        self.assertEqual(v_bird.verdict_kind, "DingV")
        self.assertEqual(v_bird.mode_base, "li")

        # 2. Ancient pine + negated stability -> FalseV (⊥)
        v_pine = evaluate_wenli("见古松，抓则不稳")
        self.assertEqual(v_pine.status, "⊥")
        self.assertEqual(v_pine.verdict_kind, "FalseV")

        # 3. Stone bird + negated stability: unprobed -> QueV (缺), probed 里=刚体固着 -> FalseV (⊥)
        v_stone_unprobed = evaluate_wenli("见石雕鸟，抓则不稳")
        self.assertEqual(v_stone_unprobed.status, "缺")
        self.assertEqual(v_stone_unprobed.verdict_kind, "QueV")
        self.assertTrue(any(d["kind"] == "surface_inner_split" for d in v_stone_unprobed.debts))

        v_stone_probed = evaluate_wenli("见石雕鸟，抓则不稳", probe_overrides={"里": "刚体固着"})
        self.assertEqual(v_stone_probed.status, "⊥")
        self.assertEqual(v_stone_probed.verdict_kind, "FalseV")

        v_stone_refuted = evaluate_wenli("见石雕鸟，抓则不稳", probe_overrides={"里": "活鸟"})
        self.assertEqual(v_stone_refuted.status, "定")
        self.assertEqual(v_stone_refuted.verdict_kind, "DingV")

        # 4. Negated classical S1 anchors -> QueV with `negated_s1_anchor` debt & sealable=False
        for neg_anchor in ("非天行健", "天行不健"):
            with self.subTest(neg_anchor=neg_anchor):
                v_neg = evaluate_wenli(neg_anchor)
                self.assertEqual(v_neg.status, "缺")
                self.assertEqual(v_neg.verdict_kind, "QueV")
                self.assertFalse(v_neg.sealable_to_dcert)
                self.assertTrue(any(d["kind"] == "negated_s1_anchor" for d in v_neg.debts))
                with self.assertRaises(SealingRefusedError):
                    emit_sealed_wen(v_neg, close_debts_with_pi=True)

    def test_p0_4_non_tautological_sealing_and_generic_prose_refusal(self) -> None:
        # Confirm tautological fallback is completely gone from wenli_kernel.py
        kernel_src = _MODULE_PATH.read_text(encoding="utf-8")
        self.assertNotIn("确 hw0。", kernel_src)
        self.assertNotIn("(w0:命) (hw0:w0):w0", kernel_src)

        # 1. `天行健` -> `gfp_viable_step` (`Closed` + `StepReach.rec`) passes live dual kernel
        v_txj = evaluate_wenli("天行健")
        self.assertEqual(v_txj.bridge_audit["formal_s1_schema"], "gfp_viable_step")
        txj_wen = emit_sealed_wen(v_txj, theorem_name="wenli_gfp_tianxingjian")
        self.assertIn("定 Closed", txj_wen)
        self.assertIn("StepReach.rec", txj_wen)
        self.assertNotIn("确 hw0", txj_wen)
        r_txj = verify_sealed_via_dual_kernel(v_txj, theorem_name="wenli_gfp_tianxingjian")
        self.assertTrue(r_txj.op1_parity)
        self.assertTrue(r_txj.op2_byte_identical)

        # 2. `和而不同` -> `p3_gluing_pi_closed` (`WenLiGlued` + non-eq witness) passes live dual kernel
        v_he = evaluate_wenli("和而不同")
        self.assertEqual(v_he.bridge_audit["formal_s1_schema"], "p3_gluing_pi_closed")
        he_wen = emit_sealed_wen(v_he, theorem_name="wenli_p3_glued", close_debts_with_pi=True)
        self.assertIn("WenLiGlued", he_wen)
        self.assertIn("~(c1=c2)", he_wen)
        r_he = verify_sealed_via_dual_kernel(v_he, theorem_name="wenli_p3_glued", close_debts_with_pi=True)
        self.assertTrue(r_he.op1_parity)
        self.assertTrue(r_he.op2_byte_identical)

        # 3. `见飞鸟，抓则不稳` -> `struct_edge_chain` transitive implication chain passes live dual kernel
        v_chain = evaluate_wenli("见飞鸟，抓则不稳")
        self.assertEqual(v_chain.bridge_audit["formal_s1_schema"], "struct_edge_chain")
        self.assertTrue(v_chain.sealable_to_dcert)
        chain_wen = emit_sealed_wen(v_chain, theorem_name="wenli_struct_chain_feiniao")
        self.assertIn("P0", chain_wen)
        self.assertIn("P2", chain_wen)
        r_chain = verify_sealed_via_dual_kernel(v_chain, theorem_name="wenli_struct_chain_feiniao")
        self.assertTrue(r_chain.op1_parity)
        self.assertTrue(r_chain.op2_byte_identical)

        # 4. Generic prose / schema-less DingV verdict is refused with `no_formal_s1_theorem_schema`
        generic_verdict = WenLiVerdict(
            status="定",
            epistemic_l1="定",
            verdict_kind="DingV",
            mode_base="li",
            mode_level=0,
            surface_summary="泛语",
            inner_trace=[],
            debts=[],
            unmapped_tokens=[],
            bridge_audit={"formal_s1_schema": None, "raw_text": "泛语"},
            sealable_to_dcert=False,
            summary_zh="文理[定/DingV · S1] | 泛语 | 不封存DCERT",
        )
        self.assertEqual(check_seal_eligibility(generic_verdict), (False, "no_formal_s1_theorem_schema"))
        with self.assertRaises(SealingRefusedError) as ctx:
            emit_sealed_wen(generic_verdict)
        self.assertIn("no_formal_s1_theorem_schema", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
