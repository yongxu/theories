"""Comprehensive tests for the End-to-End Ideal Wen Refinement Ladder (`WEN8` Wave 1B).

Covers:
1. Static & runtime hygiene: zero bare ``assert``, zero ``float`` literals,
   zero local home-directory path leaks, strictly ``EXACT_LEAN=0`` (zero ``lean``/``lake`` calls).
2. All 4 positive end-to-end Classical Wen scenarios across all 4 pillars
   (``P1 观盲/验界``, ``P2 存耗``, ``P3 合阻``, ``P4 展开``):
   - Initial ``B_0 + (定 | 略 | 缺)`` refuses lowering while ``缺`` remains.
   - Monotone ``探`` probe resolution narrows ``境`` to ``INTACT`` while keeping
     fiber-constant dimensions in ``SafelyOmitted`` (``略``).
   - Deterministic lowering to strict ``compress-v2`` ``S1`` ``.wen``.
   - Live Dual-Kernel verification via ``node --no-maglev`` across
     ``daoli_elab_wasm.wasm`` (``goal_origin == "daoli-goal"``), frozen
     ``daoli_kernel_wasm.wasm`` (``178,251 B``), and self-hosted ``wen-kernel.wasm``
     (``0`` imports, ``0`` floats), with byte-identical ``op 2`` 0-axiom Lean 4 export.
3. All 4 negative / safety boundaries:
   - Underspecified clauses (``抓则稳``) -> ``缺`` (``NeedsGuidance``), refuses ``S1``.
   - ``unmapped_yet`` (``如...``) -> ``缺`` (``OPEN_LOCUS``), refuses guessing.
   - Situation shift ``σ -> σ'`` (``抓扶手 -> 抓活鸟`` & ``甲湖 -> 乙湖``) -> invalidates
     prior ``略`` into ``缺`` (``SITUATION_SHIFT_INVALIDATION``), recovers after post-shift ``探``.
   - Normative / reading smuggling (``愿`` / ``生[S3]`` / ``义[S3]`` / ``读[U]``) ->
     preserves ``lean_anchors == ()`` (``独 ⊭``), raises ``E-FW2-SMUGGLE`` on anchor
     injection, and refuses ``S1`` certification.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import unittest

from daoli.semantic_compiler.algebra import FirewallError, OVERALL_CERTIFICATION
from daoli.semantic_compiler.ideal_wen_bridge import (
    DualKernelVerifier,
    FROZEN_KERNEL_BYTES,
    FROZEN_KERNEL_SHA256,
    IdealWenRefinementSession,
    IdealWenScenario,
    ProbeAnswer,
    build_four_pillar_scenarios,
    build_safety_boundary_scenarios,
    detect_normative_or_reading_smuggling,
    lower_to_strict_wen,
    run_ideal_wen_ladder,
)
from daoli.semantic_compiler.refinement import (
    ExpressionFate,
    GuidanceKind,
    PartitionBucket,
    SituationCondition,
)

_PKG_ROOT: Path = Path(__file__).resolve().parents[1]
_MODULE_PATH: Path = _PKG_ROOT / "ideal_wen_bridge.py"
_TEST_PATH: Path = Path(__file__).resolve()


class TestIdealWenBridgeHygiene(unittest.TestCase):
    """Static and runtime invariants for ``ideal_wen_bridge``."""

    def test_zero_assert_zero_float_zero_users_leak_and_zero_lean_calls(self) -> None:
        assert_hits: list[str] = []
        float_hits: list[str] = []
        users_leaks: list[str] = []
        lean_cmd_hits: list[str] = []

        forbidden_prefix = "/" + "Users" + "/"
        for path in (_MODULE_PATH, _TEST_PATH):
            src = path.read_text(encoding="utf-8")
            if forbidden_prefix in src:
                users_leaks.append(path.name)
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
                    lean_cmd_hits.append(f"{path.name}:{node.lineno}")

        self.assertEqual(assert_hits, [])
        self.assertEqual(float_hits, [])
        self.assertEqual(users_leaks, [])
        self.assertEqual(lean_cmd_hits, [])

    def test_probe_answer_rejects_empty_slot_and_floats(self) -> None:
        with self.assertRaises(ValueError):
            ProbeAnswer("   ")
        with self.assertRaises(TypeError):
            ProbeAnswer("x", note=float("1.5"))  # type: ignore[arg-type]


class TestFourPillarsEndToEndDualKernel(unittest.TestCase):
    """Positive end-to-end Classical Wen -> Dual-Kernel -> 0-axiom Lean 4 lowering."""

    _verifier: DualKernelVerifier

    @classmethod
    def setUpClass(cls) -> None:
        cls._verifier = DualKernelVerifier()

    @classmethod
    def tearDownClass(cls) -> None:
        cls._verifier.close()

    def test_four_pillars_refuse_before_probes_and_pass_dual_kernel_after_probes(self) -> None:
        pillars = build_four_pillar_scenarios()
        self.assertEqual(set(pillars.keys()), {"P1", "P2", "P3", "P4"})

        expected_omissions = {
            "P1": "ambient_light",
            "P2": "vessel_tint",
            "P3": "ambient_season",
            "P4": "notation_style",
        }

        for pillar_key, (scenario, probes) in pillars.items():
            with self.subTest(pillar=pillar_key, scenario=scenario.scenario_id):
                # 1. Before probes: 缺 blocks lowering to S1.
                before = run_ideal_wen_ladder(
                    scenario,
                    execute_dual_kernel=False,
                    verifier=self._verifier,
                )
                self.assertTrue(before.refused_lowering)
                self.assertIsNone(before.strict_wen_source)
                self.assertIsNone(before.dual_kernel_receipt)
                self.assertIsNot(before.initial_partition.fate, ExpressionFate.INTACT)
                self.assertEqual(before.overall_certification, OVERALL_CERTIFICATION)

                # 2. After monotone 探 probes: 缺 resolves inside 境, fiber-constant slot stays 略.
                after = run_ideal_wen_ladder(
                    scenario,
                    probes=probes,
                    execute_dual_kernel=True,
                    verifier=self._verifier,
                )
                self.assertFalse(after.refused_lowering, after.refusal_reasons)
                self.assertEqual(after.refusal_reasons, ())
                self.assertIs(after.resolved_partition.fate, ExpressionFate.INTACT)
                self.assertEqual(after.resolved_partition.needs_guidance, ())
                self.assertTrue(all(r.monotone_narrowing_verified for r in after.guidance_reports))
                omitted_slots = {i.slot_or_token for i in after.resolved_partition.safely_omitted}
                self.assertIn(expected_omissions[pillar_key], omitted_slots)
                self.assertEqual(after.overall_certification, OVERALL_CERTIFICATION)

                # 3. Deterministic strict .wen lowering.
                lowered_again, refusals_again = lower_to_strict_wen(
                    scenario,
                    after.resolved_partition,
                    safety_gates=after.safety_gates,
                )
                self.assertEqual(refusals_again, ())
                self.assertEqual(after.strict_wen_source, lowered_again)
                self.assertIsNotNone(after.strict_wen_source)

                # 4. Dual-Kernel op1/op2 parity & 0-axiom Lean 4 export.
                rcpt = after.dual_kernel_receipt
                self.assertIsNotNone(rcpt)
                if rcpt is not None:
                    self.assertTrue(rcpt.is_clean_s1_export())
                    self.assertEqual(rcpt.goal_origin, "daoli-goal")
                    self.assertEqual(rcpt.stratum, "S1")
                    self.assertEqual(rcpt.frozen_kernel_bytes, FROZEN_KERNEL_BYTES)
                    self.assertEqual(rcpt.frozen_kernel_sha256, FROZEN_KERNEL_SHA256)
                    self.assertEqual(rcpt.wen_kernel_imports, 0)
                    self.assertEqual(rcpt.wen_kernel_floats, 0)
                    self.assertTrue(rcpt.op1_parity)
                    self.assertTrue(rcpt.op2_byte_identical)
                    self.assertTrue(rcpt.op2_deterministic)
                    self.assertGreaterEqual(rcpt.lean4_theorem_count, 1)
                    self.assertTrue(rcpt.lean4_zero_sorry)
                    self.assertTrue(rcpt.lean4_zero_axiom)
                    self.assertTrue(rcpt.lean4_zero_propext)
                    self.assertTrue(rcpt.lean4_zero_choice)
                    self.assertTrue(rcpt.lean4_zero_mathlib)
                    self.assertIn("#print axioms ", rcpt.lean4_source)
                    self.assertEqual(rcpt.certification, OVERALL_CERTIFICATION)

                # 5. JSON serialization stays float-free.
                serialized = json.dumps(after.to_dict(), ensure_ascii=False, allow_nan=False)
                self.assertIn(OVERALL_CERTIFICATION, serialized)

    def test_dual_kernel_rejects_broken_wen_source(self) -> None:
        with self.assertRaises(RuntimeError):
            self._verifier.verify_source("序。\n律 broken : 悖 证 确 固然。")


class TestFourSafetyGatesAndNegativeBoundaries(unittest.TestCase):
    """Negative and safety-gate enforcement across all 4 WEN8 boundaries."""

    _verifier: DualKernelVerifier

    @classmethod
    def setUpClass(cls) -> None:
        cls._verifier = DualKernelVerifier()

    @classmethod
    def tearDownClass(cls) -> None:
        cls._verifier.close()

    def test_gate1_underspecified_zhua_ze_wen_emits_needs_guidance_and_refuses_s1(self) -> None:
        fixtures = build_safety_boundary_scenarios()
        scenario = fixtures["underspecified"]["scenario"]

        res_bare = run_ideal_wen_ladder(scenario, execute_dual_kernel=False, verifier=self._verifier)
        self.assertTrue(res_bare.refused_lowering)
        self.assertIsNone(res_bare.strict_wen_source)
        self.assertIs(res_bare.resolved_partition.fate, ExpressionFate.NEEDS_GUIDANCE)
        ng_slots = {i.slot_or_token for i in res_bare.resolved_partition.needs_guidance}
        self.assertTrue({"grasped_object", "motion_freedom"} <= ng_slots)

        gate1 = next(g for g in res_bare.safety_gates if g.gate_id == "UNDERSPECIFIED")
        self.assertTrue(gate1.blocked)

        # Partial probe (only grasped_object, missing motion_freedom) must still refuse.
        res_partial = run_ideal_wen_ladder(
            scenario,
            probes=(ProbeAnswer("grasped_object", SituationCondition.eq("grasped_object", "handrail")),),
            execute_dual_kernel=False,
            verifier=self._verifier,
        )
        self.assertTrue(res_partial.refused_lowering)
        self.assertIsNone(res_partial.strict_wen_source)

        # Full probes resolve every 缺 and verify cleanly on both kernels.
        res_full = run_ideal_wen_ladder(
            scenario,
            probes=(
                ProbeAnswer("grasped_object", SituationCondition.eq("grasped_object", "handrail")),
                ProbeAnswer("motion_freedom", SituationCondition.eq("motion_freedom", "blocked")),
            ),
            execute_dual_kernel=True,
            verifier=self._verifier,
        )
        self.assertFalse(res_full.refused_lowering)
        self.assertIsNotNone(res_full.dual_kernel_receipt)
        if res_full.dual_kernel_receipt is not None:
            self.assertTrue(res_full.dual_kernel_receipt.is_clean_s1_export())

    def test_gate2_unmapped_yet_ru_emits_open_locus_and_refuses_guessing(self) -> None:
        fixtures = build_safety_boundary_scenarios()
        scenario = fixtures["unmapped_yet"]["scenario"]

        res = run_ideal_wen_ladder(
            scenario,
            probes=(
                ProbeAnswer("grasped_object", SituationCondition.eq("grasped_object", "handrail")),
                ProbeAnswer("motion_freedom", SituationCondition.eq("motion_freedom", "blocked")),
            ),
            execute_dual_kernel=False,
            verifier=self._verifier,
        )
        self.assertTrue(res.refused_lowering)
        self.assertIsNone(res.strict_wen_source)
        self.assertIs(res.resolved_partition.fate, ExpressionFate.OPEN_LOCUS)
        self.assertTrue(res.resolved_partition.has_open_locus)

        unmapped_items = [
            i for i in res.resolved_partition.needs_guidance
            if i.kind is GuidanceKind.UNMAPPED_YET_OPEN_LOCUS
        ]
        self.assertEqual([i.slot_or_token for i in unmapped_items], ["unmapped_yet:如"])
        self.assertEqual(unmapped_items[0].locus_tag, "OPEN_LOCUS")

        gate2 = next(g for g in res.safety_gates if g.gate_id == "UNMAPPED_YET")
        self.assertTrue(gate2.blocked)
        self.assertIn("unmapped_yet:如", gate2.blocked_tokens)

    def test_gate3_situation_shift_handrail_to_bird_and_lake_a_to_lake_b(self) -> None:
        fixtures = build_safety_boundary_scenarios()

        # Case 3a: `抓扶手` -> `抓活鸟`
        grasp_fx = fixtures["shift_grasp"]
        session_grasp = IdealWenRefinementSession(grasp_fx["scenario"], verifier=self._verifier)
        before_shift = session_grasp.build_result(execute_dual_kernel=False)
        self.assertFalse(before_shift.refused_lowering)
        self.assertIn(
            "grip_pressure",
            {i.slot_or_token for i in before_shift.resolved_partition.safely_omitted},
        )

        elevated_grasp = session_grasp.shift_situation(grasp_fx["shift_to"])
        self.assertTrue(any(r.slot_name == "grip_pressure" for r in elevated_grasp))
        after_shift_grasp = session_grasp.build_result(execute_dual_kernel=False)
        self.assertTrue(after_shift_grasp.refused_lowering)
        self.assertIsNone(after_shift_grasp.strict_wen_source)
        gate3_grasp = next(g for g in after_shift_grasp.safety_gates if g.gate_id == "SITUATION_SHIFT")
        self.assertTrue(gate3_grasp.blocked)
        self.assertIn("grip_pressure", gate3_grasp.blocked_tokens)

        # Case 3b: `甲湖` -> `乙湖`
        lake_fx = fixtures["shift_lake"]
        session_lake = IdealWenRefinementSession(lake_fx["scenario"], verifier=self._verifier)
        session_lake.apply_probes(lake_fx["initial_probes"])
        lake_a_res = session_lake.build_result(execute_dual_kernel=False)
        self.assertFalse(lake_a_res.refused_lowering)
        self.assertIn(
            "downstream_mussel_bed",
            {i.slot_or_token for i in lake_a_res.resolved_partition.safely_omitted},
        )

        elevated_lake = session_lake.shift_situation(lake_fx["shift_to"])
        self.assertEqual([r.slot_name for r in elevated_lake], ["downstream_mussel_bed"])
        self.assertIs(elevated_lake[0].elevated_from, PartitionBucket.SAFELY_OMITTED)
        self.assertIs(elevated_lake[0].status, PartitionBucket.NEEDS_GUIDANCE)

        lake_b_res = session_lake.build_result(execute_dual_kernel=False)
        self.assertTrue(lake_b_res.refused_lowering)
        self.assertIsNone(lake_b_res.strict_wen_source)
        gate3_lake = next(g for g in lake_b_res.safety_gates if g.gate_id == "SITUATION_SHIFT")
        self.assertTrue(gate3_lake.blocked)
        self.assertEqual(gate3_lake.blocked_tokens, ("downstream_mussel_bed",))

        # Post-shift 探 probe resolves `downstream_mussel_bed` in `乙湖` and certifies via Dual-Kernel.
        session_lake.apply_probes(
            (ProbeAnswer("downstream_mussel_bed", SituationCondition.bounds("downstream_mussel_bed", min_val=80)),)
        )
        lake_b_resolved = session_lake.build_result(execute_dual_kernel=True)
        self.assertFalse(lake_b_resolved.refused_lowering)
        self.assertIsNotNone(lake_b_resolved.dual_kernel_receipt)
        if lake_b_resolved.dual_kernel_receipt is not None:
            self.assertTrue(lake_b_resolved.dual_kernel_receipt.is_clean_s1_export())

    def test_gate4_normative_and_reading_smuggling_preserves_empty_lean_anchors(self) -> None:
        fixtures = build_safety_boundary_scenarios()
        scenarios: tuple[IdealWenScenario, ...] = fixtures["fw2_smuggling"]["scenarios"]
        self.assertEqual(len(scenarios), 4)

        for sc in scenarios:
            with self.subTest(text=sc.natural_wen):
                res = run_ideal_wen_ladder(sc, execute_dual_kernel=False, verifier=self._verifier)
                self.assertTrue(res.refused_lowering)
                self.assertIsNone(res.strict_wen_source)
                self.assertIsNone(res.dual_kernel_receipt)
                self.assertEqual(res.lean_anchors, ())
                self.assertEqual(res.to_dict()["lean_anchors"], [])

                gate4 = next(g for g in res.safety_gates if g.gate_id == "FW2_NORMATIVE_SMUGGLING")
                self.assertTrue(gate4.blocked)
                self.assertEqual(gate4.lean_anchors, ())
                self.assertTrue(len(gate4.blocked_tokens) >= 1)

                # Attempting to smuggle Lean anchors on S3/U must raise E-FW2-SMUGGLE.
                with self.assertRaises(FirewallError) as ctx:
                    detect_normative_or_reading_smuggling(
                        sc.natural_wen,
                        requested_lean_anchors=("Becoming.Kernel.Smuggled",),
                    )
                self.assertEqual(ctx.exception.code, "E-FW2-SMUGGLE")


class TestWEN9OpenWorkbenchAndBudget(unittest.TestCase):
    """WEN9 tests: open Chinese workbench, Trad->Simp with 如 preserved, op5/op6 budget."""

    def test_open_workbench_arbitrary_text_trad_simp_and_probes(self) -> None:
        from daoli.semantic_compiler.ideal_wen_bridge import (
            OpenWenWorkbench,
            analyze_open_text,
            parse_probe_spec,
        )
        from daoli.semantic_compiler.refinement import normalize_classical_text

        # Traditional normalization preserves `如` and maps standard Traditional forms.
        norm = normalize_classical_text("觀如實境而無為，抓扶手則穩。")
        self.assertIn("如", norm)
        self.assertIn("无为", norm)
        self.assertIn("观", norm)
        self.assertIn("稳", norm)

        # Unprobed `抓则稳` keeps 缺 slots and refuses lowering.
        pre = analyze_open_text("抓则稳", verify=False)
        self.assertTrue(pre.refused_synthesis)
        self.assertIsNone(pre.strict_wen_source)
        self.assertIn("grasped_object", {i.slot_or_token for i in pre.partition.needs_guidance})

        # Interactive 探 probes resolve slots -> live dual-kernel S1 verification + 0-ax Lean export.
        wb = OpenWenWorkbench("抓则稳", guitu_stubs=[("KL_DPI", "Wall-3-outside KL-DPI")])
        wb.apply_probes([parse_probe_spec("grasped_object=handrail"), parse_probe_spec("motion_freedom=blocked")])
        res = wb.build_analysis(verify=True, max_alloc_bytes=32 * 1024 * 1024)
        self.assertFalse(res.refused_synthesis, res.refusal_reasons)
        self.assertIsNotNone(res.strict_wen_source)
        self.assertIn("归图 KL_DPI", res.strict_wen_source or "")
        self.assertIsNotNone(res.dual_kernel_receipt)
        if res.dual_kernel_receipt is not None:
            rcpt = res.dual_kernel_receipt
            self.assertTrue(rcpt.is_clean_s1_export())
            self.assertEqual(rcpt.budget_op_used, "op5+op6")
            self.assertEqual(rcpt.goal_origin, "daoli-goal")

        # Classical idiom drift (`无为`) + unknown glyph (`治`) stay 缺 until explicitly probed.
        idiom_res = analyze_open_text("无为而治", verify=False)
        self.assertIn("无为", idiom_res.idiom_drift_hits)
        self.assertIn("治", idiom_res.unmapped_yet_hits)
        self.assertTrue(idiom_res.refused_synthesis)

        # `如` always stays OPEN_LOCUS and FW2 blocks S3 normative smuggling with lean_anchors=[].
        ru_res = analyze_open_text("观此如是", verify=False)
        self.assertIn("如", ru_res.unmapped_yet_hits)
        self.assertTrue(ru_res.refused_synthesis)

        fw2_res = analyze_open_text("愿天下万物皆稳", verify=False)
        self.assertTrue(fw2_res.fw2_blocked)
        self.assertEqual(fw2_res.lean_anchors, ())
        self.assertIsNone(fw2_res.strict_wen_source)
        self.assertEqual(fw2_res.overall_certification, OVERALL_CERTIFICATION)


if __name__ == "__main__":
    unittest.main()
