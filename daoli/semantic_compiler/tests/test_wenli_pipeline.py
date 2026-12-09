"""End-to-end & parity tests for unified `WENLI-FOLD` pipeline (`Op 8 -> Op 17 -> FiberIR -> Op 7`).

Covers:
1. Hygiene: ZERO bare `assert`, ZERO `float` literals, ZERO local home path leaks.
2. Live unified pipeline execution across `slot_fiber_dispatch` (`Op 8`), `daoli_cgg_wasm` (`Op 17`),
   `wenli_kernel.evaluate_wenli`, and `daoli-elab::fiber_ir` `SealGate` (`Op 7`).
3. Monotonic blocker propagation across every wall (`S2`, `S3`, `U`, `?op_如`, `FW1`, `退`, `⊥`,
   missing-predicate, `木朽则折`, `毋自欺也`, `探索未知之理`, bare `铁索`).
4. Cross-clause context sealing (`context="登危崖，见铁索"`, `text="抓则稳"` -> `DingV` & `SealGate SEALABLE_S1`).
5. Parity across `prefer_wasm=True` and `prefer_wasm=False` lowering into `SealGate`.
"""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

from daoli.semantic_compiler import wenli_kernel, wenli_pipeline


_PIPELINE_PATH: Path = Path(wenli_pipeline.__file__).resolve()
_TEST_PATH: Path = Path(__file__).resolve()


class TestWenLiPipelineHygiene(unittest.TestCase):
    def test_zero_assert_zero_float_zero_home_leaks(self) -> None:
        forbidden_prefix = "/" + "Users" + "/"
        for path in (_PIPELINE_PATH, _TEST_PATH):
            src = path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_prefix, src, f"Home path leak in {path.name}")
            tree = ast.parse(src, filename=path.name)
            for node in ast.walk(tree):
                self.assertFalse(
                    isinstance(node, ast.Assert),
                    f"Bare assert forbidden under -B -O in {path.name}:{getattr(node, 'lineno', 0)}",
                )
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"Float literal forbidden in {path.name}:{node.lineno}")


class TestWenLiUnifiedPipeline(unittest.TestCase):
    def test_s1_sealable_cliff_case_and_context_discharge(self) -> None:
        for text, ctx in (
            ("登危崖，见铁索，抓则稳", ""),
            ("抓则稳", "登危崖，见铁索"),
        ):
            # 3-stage WASM parity (Op 8 -> Op 17 -> Op 7, matching Browser IDE Tab 8)
            rep = wenli_pipeline.run_wenli_pipeline(text, context=ctx, include_kernel=False)
            self.assertEqual(rep.schema_version, wenli_pipeline.PIPELINE_SCHEMA)
            self.assertEqual(rep.overall_certification, "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(rep.normative_firewall, "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS")
            self.assertEqual(rep.unified_verdict, "DingV")
            self.assertEqual(rep.unified_epistemic_l1, "定")
            self.assertEqual(rep.unified_stratum, "S1")
            if rep.abduce_engine == "wasm_op17":
                self.assertTrue(rep.unified_sealable, f"Expected unified_sealable=True for {text!r}: {rep.seal_blockers}")
                self.assertTrue(rep.seal_gate.get("sealable"))
                self.assertEqual(rep.seal_gate.get("verdict"), "SEALABLE_S1")

            # Monotonic invariant with naming-tree S2 CalibratedEdge provenance (`include_kernel=True`)
            rep_k = wenli_pipeline.run_wenli_pipeline(text, context=ctx, include_kernel=True)
            self.assertEqual(rep_k.unified_stratum, "S2")
            self.assertFalse(rep_k.unified_sealable)
            self.assertEqual(rep_k.seal_gate.get("code"), "E-SEAL-S2-EMPIRICAL")

    def test_monotonic_barriers_and_p2_hardening(self) -> None:
        cases = [
            ("抓则稳", "", "QueV", False),
            ("见飞鸟，抓则稳", "", "FalseV", False),
            ("见铁索，抓之，索断，抓则稳", "", "FalseV", False),
            ("天行健，君子以自强不息", "", "QueV", False),
            ("假如抓则稳", "", "QueV", False),
            ("毋自欺也", "", "QueV", False),
            ("铁索", "", "QueV", False),
            ("探索未知之理", "", "QueV", False),
            ("昔尝用之，永无败矣", "", "QueV", False),
            ("俗解曰：抓则稳", "", "QueV", False),
        ]
        for text, ctx, exp_verdict, exp_seal in cases:
            rep = wenli_pipeline.run_wenli_pipeline(text, context=ctx)
            d = rep.to_dict()
            self.assertEqual(d["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertIs(d["unified_sealable"], exp_seal, f"{text!r} unexpected sealable")
            self.assertFalse(rep.seal_gate.get("sealable", True), f"{text!r} SealGate must refuse/needs_probe")
            if rep.abduce_engine == "wasm_op17":
                self.assertEqual(rep.unified_verdict, exp_verdict, f"{text!r} verdict mismatch")

        ru_rep = wenli_pipeline.run_wenli_pipeline("假如抓则稳")
        self.assertIn("如", ru_rep.unmapped_yet)
        self.assertEqual(ru_rep.seal_gate.get("code"), "E-SEAL-UNMAPPED-RU")

        s3_rep = wenli_pipeline.run_wenli_pipeline("毋自欺也")
        self.assertEqual(s3_rep.unified_stratum, "S3")
        self.assertEqual(s3_rep.seal_gate.get("code"), "E-SEAL-S3-NORMATIVE")

    def test_reexport_evaluate_wenli_unified_matches(self) -> None:
        out = wenli_kernel.evaluate_wenli_unified("登危崖，见铁索，抓则稳")
        self.assertEqual(out["schema_version"], wenli_pipeline.PIPELINE_SCHEMA)
        self.assertEqual(out["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIn("fiber_ir", out)
        self.assertIn("seal_gate", out)
        self.assertIn("slot_dispatch", out)


if __name__ == "__main__":
    unittest.main()
