"""Parity & barrier tests for `fiber_ir_bridge.py` <-> Rust `daoli-elab::fiber_ir` / WASM `op = 7`.

Covers:
1. Hygiene invariants: ZERO bare `assert`, ZERO `float` literals, ZERO local home path leaks.
2. Canonical `to_fiber_ir` schema across all WenLi verdict classes.
3. Exact 1-to-1 parity between WASM `op = 7` and Python fallback across all 9 sealing barriers
   (`S2`, `S3`, `U`, `StepRetired`, unclosed `LueGuard`, `如`, Wall-4, `QueV`, `⊥`, `E_CIRCULAR_DISCHARGE`).
4. `shift_reopens_que` horizon shift + `ProbeSubst` discharge parity.
5. `closeCleanS1DebtWithPi` (`和而不同` & `{{PI_PREFIX}}`) sealing -> `DCERT\\x01` + `goal_origin == "daoli-goal"`.
6. Frozen `daoli_kernel_wasm.wasm` SHA-256 integrity.
"""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

from daoli.semantic_compiler import fiber_ir_bridge, wenli_kernel
from daoli.semantic_compiler.ideal_wen_bridge import FROZEN_KERNEL_SHA256


_BRIDGE_PATH: Path = Path(fiber_ir_bridge.__file__).resolve()
_TEST_PATH: Path = Path(__file__).resolve()


class TestFiberIRHygiene(unittest.TestCase):
    def test_zero_assert_zero_float_zero_home_leaks(self) -> None:
        forbidden_prefix = "/" + "Users" + "/"
        for path in (_BRIDGE_PATH, _TEST_PATH):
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

    def test_frozen_kernel_sha256_unchanged(self) -> None:
        ok, digest = fiber_ir_bridge.verify_frozen_kernel_sha256()
        self.assertTrue(ok)
        self.assertEqual(digest, FROZEN_KERNEL_SHA256)

    def test_mode_hom_matches_wenli_laws(self) -> None:
        li0 = {"kind": "li", "level": 0}
        li2 = {"kind": "li", "level": 2}
        yan = {"kind": "yan", "level": 0}
        yuan = {"kind": "yuan", "level": 0}
        du = {"kind": "du", "level": 0}
        self.assertTrue(fiber_ir_bridge.mode_hom(li0, li0))
        self.assertTrue(fiber_ir_bridge.mode_hom(li0, li2))
        self.assertFalse(fiber_ir_bridge.mode_hom(li2, li0))
        self.assertTrue(fiber_ir_bridge.mode_hom(li0, yan))
        self.assertTrue(fiber_ir_bridge.mode_hom(yan, yan))
        self.assertTrue(fiber_ir_bridge.mode_hom(yuan, yuan))
        self.assertTrue(fiber_ir_bridge.mode_hom(du, du))
        self.assertFalse(fiber_ir_bridge.mode_hom(yan, li0))
        self.assertFalse(fiber_ir_bridge.mode_hom(li0, yuan))
        self.assertFalse(fiber_ir_bridge.mode_hom(du, li0))
        self.assertFalse(fiber_ir_bridge.mode_hom(li0, du))


class TestFiberIRWasmParityAndBarriers(unittest.TestCase):
    def _assert_wasm_vs_python_inspect(self, ir: dict[str, object]) -> tuple[dict, dict]:
        py_res = fiber_ir_bridge.invoke_fiber_ir("inspect", ir, prefer_wasm=False)
        client = fiber_ir_bridge.get_shared_fiber_ir_client()
        if client.supports_op7():
            wasm_res = fiber_ir_bridge.invoke_fiber_ir("inspect", ir, prefer_wasm=True)
            for key in (
                "ok",
                "action",
                "verdict",
                "code",
                "sealable",
                "pi_closed",
                "pi_prefix_wen",
                "closed_debt_slots",
                "open_debt_count",
                "all_open_clean_s1",
            ):
                self.assertEqual(
                    wasm_res.get(key),
                    py_res.get(key),
                    f"WASM/Python mismatch on {key}: wasm={wasm_res!r} py={py_res!r}",
                )
            return wasm_res, py_res
        return py_res, py_res

    def test_wasm_op7_available_in_build(self) -> None:
        client = fiber_ir_bridge.get_shared_fiber_ir_client()
        self.assertTrue(
            client.supports_op7(),
            "daoli_elab_wasm.wasm must be built with op 7 support",
        )

    def test_all_sealing_barriers_1_to_1_parity(self) -> None:
        cases = [
            # 1. Yan (S2) -> E-SEAL-S2-EMPIRICAL
            ("危崖古松，抓则稳。", False, "REFUSED", "E-SEAL-S2-EMPIRICAL"),
            ("已验百次无失，故永安全。", False, "REFUSED", "E-SEAL-S2-EMPIRICAL"),
            # 2. Yuan (S3) -> E-SEAL-S3-NORMATIVE
            ("天行健，君子以自强不息。", False, "REFUSED", "E-SEAL-S3-NORMATIVE"),
            # 3. Du (U) -> E-READ-IMPORT
            ("读[U]: 天行健", False, "REFUSED", "E-READ-IMPORT"),
            # 4. StepRetired -> E-SEAL-STEP-RETIRED
            ("危崖铁索，抓则稳；索断乃坠。", False, "REFUSED", "E-SEAL-STEP-RETIRED"),
            # 5. Unmapped 如 -> E-SEAL-UNMAPPED-RU
            ("假如抓鐵索則穩。", False, "REFUSED", "E-SEAL-UNMAPPED-RU"),
            # 6. Conflict FalseV (⊥) -> E-SEAL-CONFLICT
            ("飞鸟，抓则稳。", False, "REFUSED", "E-SEAL-CONFLICT"),
            # 7. Open QueV without auto_pi_close -> NEEDS_PROBE E-OPEN-LOCUS
            ("和而不同", False, "NEEDS_PROBE", "E-OPEN-LOCUS"),
            # 8. Open QueV with clean S1 + auto_pi_close=True -> SEALABLE_S1
            ("和而不同", True, "SEALABLE_S1", "OK"),
            # 9. Clean S1 direct -> SEALABLE_S1
            ("天行健", False, "SEALABLE_S1", "OK"),
            ("道可道，非常道。", False, "SEALABLE_S1", "OK"),
        ]
        for text, auto_pi, exp_verdict, exp_code in cases:
            with self.subTest(text=text, auto_pi=auto_pi):
                v = wenli_kernel.evaluate_wenli(text)
                ir = fiber_ir_bridge.to_fiber_ir(v, close_debts_with_pi=auto_pi)
                self.assertEqual(ir["schema"], fiber_ir_bridge.FIBER_IR_SCHEMA)
                wasm_res, _ = self._assert_wasm_vs_python_inspect(ir)
                self.assertEqual(wasm_res["verdict"], exp_verdict)
                self.assertEqual(wasm_res["code"], exp_code)

        # Synthetic unclosed LueGuard -> E-SEAL-UNCLOSED-LUE
        unclosed_lue_ir = {
            "unit_id": "unclosed_lue",
            "mode": {"kind": "li", "level": 0},
            "fiber_kind": "LueV",
            "lue_guards": [
                {
                    "scope": "境:崖松",
                    "predicate": "anchored",
                    "requires_probe": True,
                    "invalidated_by_horizons": ["腐根"],
                    "active_horizon": "腐根",
                    "closed": False,
                    "mode": {"kind": "li", "level": 0},
                }
            ],
        }
        res_lue, _ = self._assert_wasm_vs_python_inspect(unclosed_lue_ir)
        self.assertEqual(res_lue["verdict"], "REFUSED")
        self.assertEqual(res_lue["code"], "E-SEAL-UNCLOSED-LUE")

        # Synthetic Wall-4 violation quote_level >= ambient_level -> E-WALL4-STRATA
        wall4_bad_ir = {
            "unit_id": "wall4_bad",
            "mode": {"kind": "li", "level": 1},
            "fiber_kind": "DingV",
            "quote_level": 1,
            "ambient_level": 1,
        }
        res_w4, _ = self._assert_wasm_vs_python_inspect(wall4_bad_ir)
        self.assertEqual(res_w4["verdict"], "REFUSED")
        self.assertEqual(res_w4["code"], "E-WALL4-STRATA")

        # Synthetic cycle in DebtTelescope -> E_CIRCULAR_DISCHARGE
        cyclic_ir = {
            "unit_id": "cyclic_debt",
            "mode": {"kind": "li", "level": 0},
            "fiber_kind": "QueV",
            "debts": [
                {
                    "slot": "?a",
                    "kind": "missing_premise",
                    "mode": {"kind": "li", "level": 0},
                    "depends_on": ["?b"],
                },
                {
                    "slot": "?b",
                    "kind": "missing_premise",
                    "mode": {"kind": "li", "level": 0},
                    "depends_on": ["?a"],
                },
            ],
        }
        # In WASM, from_json calls push_debt which rejects cycles at parse time with REJECTED E_CIRCULAR_DISCHARGE
        py_cyc = fiber_ir_bridge.invoke_fiber_ir("inspect", cyclic_ir, prefer_wasm=False)
        wasm_cyc = fiber_ir_bridge.invoke_fiber_ir("inspect", cyclic_ir, prefer_wasm=True)
        self.assertEqual(py_cyc["code"], "E_CIRCULAR_DISCHARGE")
        self.assertEqual(wasm_cyc["code"], "E_CIRCULAR_DISCHARGE")

    def test_shift_reopens_que_and_probe_subst_parity_and_seal(self) -> None:
        base_ir = {
            "unit_id": "cliff_guard",
            "mode": {"kind": "li", "level": 0},
            "fiber_kind": "LueV",
            "lue_guards": [
                {
                    "scope": "境:深根岩崖",
                    "predicate": "solid_bedrock",
                    "requires_probe": False,
                    "invalidated_by_horizons": ["移境", "松动"],
                    "active_horizon": "境:深根岩崖",
                    "closed": True,
                    "mode": {"kind": "li", "level": 0},
                }
            ],
        }

        py_shift = fiber_ir_bridge.invoke_fiber_ir(
            "shift_horizon",
            base_ir,
            new_horizon="移境:松动岩崖",
            prefer_wasm=False,
        )
        wasm_shift = fiber_ir_bridge.invoke_fiber_ir(
            "shift_horizon",
            base_ir,
            new_horizon="移境:松动岩崖",
            prefer_wasm=True,
        )
        self.assertEqual(py_shift["reopened"], True)
        self.assertEqual(wasm_shift["reopened"], True)
        self.assertEqual(wasm_shift["trigger"], "shift_reopens_que")
        self.assertEqual(py_shift["trigger"], wasm_shift["trigger"])
        self.assertEqual(wasm_shift["fiber_ir"]["fiber_kind"], "QueV")
        self.assertEqual(wasm_shift["fiber_ir"]["epistemic"], "缺")
        self.assertEqual(wasm_shift["open_debt_count"], 1)
        self.assertFalse(wasm_shift["fiber_ir"]["lue_guards"][0]["closed"])

        # ProbeSubst discharges the reopened debt and restores DingV
        py_dis = fiber_ir_bridge.invoke_fiber_ir(
            "discharge_probe",
            py_shift["fiber_ir"],
            target_slot="?horizon_shift:境:深根岩崖",
            probe_witness="ProbeSubst:granite_anchored",
            prefer_wasm=False,
        )
        wasm_dis = fiber_ir_bridge.invoke_fiber_ir(
            "discharge_probe",
            wasm_shift["fiber_ir"],
            target_slot="?horizon_shift:境:深根岩崖",
            probe_witness="ProbeSubst:granite_anchored",
            prefer_wasm=True,
        )
        self.assertEqual(py_dis["discharged"], True)
        self.assertEqual(wasm_dis["discharged"], True)
        self.assertEqual(wasm_dis["open_debt_count"], 0)
        self.assertEqual(wasm_dis["fiber_ir"]["fiber_kind"], "DingV")
        self.assertEqual(wasm_dis["fiber_ir"]["epistemic"], "定")
        self.assertTrue(wasm_dis["fiber_ir"]["lue_guards"][0]["closed"])

        # Now sealing with valid S1 .wen succeeds via WASM op 7 -> DCERT\x01 + daoli-goal
        src = "序。\n律 probed_s1 : 凡 (P : 命), P -> P 证\n  入 P hp、确 hp。"
        sealed = fiber_ir_bridge.invoke_fiber_ir(
            "seal",
            wasm_dis["fiber_ir"],
            source=src,
            export_lean4=True,
            prefer_wasm=True,
        )
        self.assertTrue(sealed["ok"], sealed)
        self.assertEqual(sealed["goal_origin"], "daoli-goal")
        self.assertTrue(bytes(sealed["dcert"]).startswith(b"DCERT\x01"))
        self.assertIn("#print axioms ", sealed["lean4"])
        self.assertTrue(sealed["fiber_report"]["sealable_s1"])

    def test_close_clean_s1_debt_with_pi_and_wenli_kernel_sealing(self) -> None:
        # 1. `和而不同` via wenli_kernel + fiber_ir_bridge -> DCERT\x01 + daoli-goal
        v_he = wenli_kernel.evaluate_wenli("和而不同")
        wen_src = wenli_kernel.emit_sealed_wen(
            v_he,
            theorem_name="wenli_p3_fiber_ir",
            close_debts_with_pi=True,
        )
        seal_res = fiber_ir_bridge.seal_verdict_via_fiber_ir(
            v_he,
            wen_src,
            close_debts_with_pi=True,
            export_lean4=True,
        )
        self.assertTrue(seal_res["ok"], seal_res)
        self.assertTrue(seal_res["pi_closed"])
        self.assertEqual(seal_res["closed_debt_slots"], ["?c1", "?c2"])
        self.assertEqual(seal_res["goal_origin"], "daoli-goal")
        self.assertTrue(bytes(seal_res["dcert"]).startswith(b"DCERT\x01"))
        self.assertTrue(seal_res["fiber_report"]["pi_closed"])
        self.assertIn("#print axioms ", seal_res["lean4"])

        # 2. Direct `{{PI_PREFIX}}` expansion via WASM op 7 matches Python `to_pi_prefix_wen`
        ir_he = fiber_ir_bridge.to_fiber_ir(v_he, close_debts_with_pi=True)
        for d in ir_he["debts"]:
            d["ty_expr"] = "命"
        py_pref = fiber_ir_bridge.to_pi_prefix_wen(ir_he["debts"])
        self.assertEqual(py_pref, "∀ (c1 : 命) (c2 : 命), ")
        templated = "序。\n律 pi_template : {{PI_PREFIX}}c1 -> c2 -> c1 证\n  入 c1 c2 h1 h2、确 h1。"
        wasm_sealed = fiber_ir_bridge.invoke_fiber_ir(
            "seal",
            ir_he,
            source=templated,
            export_lean4=True,
            prefer_wasm=True,
        )
        self.assertTrue(wasm_sealed["ok"], wasm_sealed)
        self.assertEqual(wasm_sealed["pi_prefix_wen"], py_pref)
        self.assertEqual(wasm_sealed["goal_origin"], "daoli-goal")
        self.assertTrue(bytes(wasm_sealed["dcert"]).startswith(b"DCERT\x01"))
        self.assertIn("#print axioms ", wasm_sealed["lean4"])


if __name__ == "__main__":
    unittest.main()
