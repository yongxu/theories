"""Tests for Python Slot-Driven CP1 Fiber Dispatch (`slot_fiber_dispatch.py`),
`wenli_kernel.py` / `fiber_ir_bridge.py` integration, and WASM `op = 8` parity.

Pure Python 3.11+ stdlib only; safe under `python3 -B -O` (ZERO bare `assert`,
ZERO `float` literals, ZERO hardcoded local home paths).
"""

from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import tempfile
import unittest

from daoli.semantic_compiler import fiber_ir_bridge, slot_fiber_dispatch, wenli_kernel


_MODULE_PATH: Path = Path(slot_fiber_dispatch.__file__).resolve()
_TEST_PATH: Path = Path(__file__).resolve()


class TestSlotFiberDispatchHygieneAndAudit(unittest.TestCase):
    def test_zero_assert_zero_float_zero_home_leaks(self) -> None:
        forbidden_prefix = "/" + "Users" + "/"
        for path in (_MODULE_PATH, _TEST_PATH):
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

    def test_atlas_28_glyphs_19_slots_83_senses_audit(self) -> None:
        atlas = slot_fiber_dispatch.load_slot_atlas()
        audit = atlas.audit()
        self.assertTrue(audit["ok"])
        self.assertEqual(audit["schema_version"], "wenli-slot-fiber-atlas-v1")
        self.assertEqual(audit["glyph_count"], 28)
        self.assertEqual(audit["slot_count"], 19)
        self.assertEqual(audit["sense_count"], 83)
        self.assertEqual(audit["s3_u_sense_count"], 6)
        self.assertEqual(audit["same_slot_meta_fork_count"], 2)
        self.assertEqual(audit["rule2_ru_bare_fallback"], "unmapped_yet:?op_如")

    def test_tamper_atlas_rejects_disjoint_fw2_and_rule2_violations(self) -> None:
        atlas_path = slot_fiber_dispatch.resolve_slot_atlas_path()
        base_raw = json.loads(atlas_path.read_text(encoding="utf-8"))

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)

            # 1. Violate FiberContextDisjoint (two senses sharing (如, CondHead))
            bad_disjoint = copy.deepcopy(base_raw)
            dup_sense = copy.deepcopy(bad_disjoint["glyphs"]["如"]["senses"][0])
            dup_sense["sense_id"] = "ru.cond_duplicate"
            bad_disjoint["glyphs"]["如"]["senses"].append(dup_sense)
            p1 = tmp / "bad_disjoint.json"
            p1.write_text(json.dumps(bad_disjoint, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(slot_fiber_dispatch.SlotAtlasViolationError):
                slot_fiber_dispatch.load_slot_atlas(p1)

            # 2. Violate FW2 (S3 sense with forbid_lean_anchors=False or non-empty lean_anchors)
            bad_fw2 = copy.deepcopy(base_raw)
            for s in bad_fw2["glyphs"]["生"]["senses"]:
                if s["stratum"] == "S3":
                    s["forbid_lean_anchors"] = False
                    s["lean_anchors"] = ["WenLi.FakeLeak"]
            p2 = tmp / "bad_fw2.json"
            p2.write_text(json.dumps(bad_fw2, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(slot_fiber_dispatch.SlotAtlasViolationError):
                slot_fiber_dispatch.load_slot_atlas(p2)

            # 3. Violate Rule 2 bare-`如` fallback
            bad_rule2 = copy.deepcopy(base_raw)
            bad_rule2["glyphs"]["如"]["bare_fallback"] = "CondHead"
            p3 = tmp / "bad_rule2.json"
            p3.write_text(json.dumps(bad_rule2, ensure_ascii=False), encoding="utf-8")
            with self.assertRaises(slot_fiber_dispatch.SlotAtlasViolationError):
                slot_fiber_dispatch.load_slot_atlas(p3)


class TestSlotTaggerAndGuards(unittest.TestCase):
    def test_all_83_atlas_examples_resolve_deterministically(self) -> None:
        atlas = slot_fiber_dispatch.load_slot_atlas()
        for glyph, entry in atlas.glyphs.items():
            for sense in entry.senses:
                with self.subTest(glyph=glyph, sense_id=sense.sense_id):
                    report = slot_fiber_dispatch.dispatch_clause(sense.example_zh)
                    matching = [
                        h for h in report.dispatches
                        if h.glyph == glyph and h.sense_id == sense.sense_id
                    ]
                    self.assertTrue(
                        bool(matching),
                        f"Expected {sense.sense_id} in {sense.example_zh!r}, got {report.dispatches}",
                    )
                    if sense.stratum in ("S3", "U"):
                        self.assertTrue(matching[0].forbid_lean_anchors)
                        self.assertEqual(matching[0].lean_anchors, ())

    def test_atomic_compound_guards_and_fw2_isolation(self) -> None:
        cases = [
            ("如实观之", "如实", "AdverbMod", "ru.adverb_fidelity", "S1", False),
            ("如是观之", "如是", "AdverbMod", "ru.adverb_fidelity", "S1", False),
            ("假如抓鐵索則穩。", "假如", "CondHead", "ru.cond_suppose", "S1", False),
            ("所以然者", "所以", "ClauseJoin", "yi.join_purpose", "S1", False),
            ("道法自然", "自然", "AdverbMod", "zi.mod_spontaneous", "S1", False),
            ("护佑众生", "众生", "CarrierNoun", "sheng.noun_viability", "S1", False),
            ("护其生命", "生命", "CarrierNoun", "sheng.noun_viability", "S1", False),
            ("生生不息", "生生", "NormativeHead", "sheng.norm_shengsheng", "S3", True),
            ("君子自强", "自强", None, None, "S3", True),
            ("自证其伪", "自证", "ReflexiveSource", "zi.reflexive_self", "S1", False),
        ]
        for text, compound, exp_slot, exp_sense, exp_stratum, exp_forbid in cases:
            with self.subTest(compound=compound):
                rep = slot_fiber_dispatch.dispatch_clause(text)
                guard_hits = [h for h in rep.dispatches if h.surface == compound and h.resolution_kind == "atomic_guard"]
                self.assertEqual(len(guard_hits), 1, f"Missing guard {compound} in {rep.dispatches}")
                hit = guard_hits[0]
                self.assertEqual(hit.slot, exp_slot)
                self.assertEqual(hit.sense_id, exp_sense)
                self.assertEqual(hit.stratum, exp_stratum)
                self.assertEqual(hit.forbid_lean_anchors, exp_forbid)
                if exp_forbid:
                    self.assertEqual(hit.lean_anchors, ())

    def test_bare_ru_and_bare_dang_chang_honest_abstention(self) -> None:
        for text in ("如。", "抓如稳", "如之何"):
            rep = slot_fiber_dispatch.dispatch_clause(text)
            self.assertTrue(bool(rep.unmapped_ru), f"Expected bare ?op_如 in {text!r}")
            ru_hits = [h for h in rep.dispatches if h.glyph == "如"]
            self.assertEqual(ru_hits[0].operator, "unmapped_yet:?op_如")
            self.assertEqual(ru_hits[0].resolution_kind, "unmapped_yet")

        rep_dang = slot_fiber_dispatch.dispatch_clause("甲当乙")
        self.assertEqual(len(rep_dang.meta_forks), 1)
        self.assertEqual(rep_dang.meta_forks[0]["glyph"], "当")

        rep_chang = slot_fiber_dispatch.dispatch_clause("甲常乙")
        self.assertEqual(len(rep_chang.meta_forks), 1)
        self.assertEqual(rep_chang.meta_forks[0]["glyph"], "常")


class TestWenLiKernelAndFiberIRIntegration(unittest.TestCase):
    def test_jiaru_preserves_rule2_empirical_boundary(self) -> None:
        v = wenli_kernel.evaluate_wenli("假如抓鐵索則穩。")
        self.assertEqual(v.status, "缺")
        self.assertEqual(v.verdict_kind, "QueV")
        self.assertEqual(v.unmapped_tokens, ["如"])
        self.assertFalse(v.sealable_to_dcert)
        self.assertIn("slot_dispatches", v.bridge_audit)
        ir = fiber_ir_bridge.to_fiber_ir(v)
        self.assertEqual(ir["unmapped_tokens"], ["如"])
        self.assertGreaterEqual(len(ir["slot_dispatches"]), 1)
        insp = fiber_ir_bridge.invoke_fiber_ir("inspect", ir, prefer_wasm=True)
        self.assertEqual(insp["verdict"], "REFUSED")
        self.assertEqual(insp["code"], "E-SEAL-UNMAPPED-RU")

    def test_formal_slotted_clauses_resolve_and_attach_slot_dispatches(self) -> None:
        expected_cases = [
            ("如 甲 则 乙", [("如", "CondHead", "ru.cond_suppose"), ("则", "ClauseJoin", "ze.join_then")]),
            ("甲 如[观] 乙", [("如", "RelPred", "ru.rel_sim"), ("观", "CarrierNoun", "guan.noun_horizon")]),
            ("器 之 储", [("之", "ProjField", "zhi.proj_field")]),
            ("可 存 者", [("者", "SubjPredNom", "zhe.nom_slice")]),
            ("以 探 破 盲", [("以", "BearerSlot", "yi.bearer_instrument")]),
            ("表 同 而 里 异", [("而", "ClauseJoin", "er.join_seq_conj")]),
        ]
        for text, expected_slots in expected_cases:
            with self.subTest(text=text):
                v = wenli_kernel.evaluate_wenli(text)
                self.assertEqual(v.status, "定")
                self.assertEqual(v.verdict_kind, "DingV")
                self.assertEqual(v.mode_base, "li")
                self.assertEqual(v.unmapped_tokens, [])
                dispatches = v.bridge_audit.get("slot_dispatches", [])
                got = [(d["glyph"], d["slot"], d["sense_id"]) for d in dispatches]
                self.assertEqual(got, expected_slots)

                ir = fiber_ir_bridge.to_fiber_ir(v)
                self.assertEqual(ir["fiber_kind"], "DingV")
                self.assertEqual(
                    [(d["glyph"], d["slot"], d["sense_id"]) for d in ir["slot_dispatches"]],
                    expected_slots,
                )


class TestSlotDispatchWasmOp8AndParity(unittest.TestCase):
    def test_python_op8_contract_shapes_and_float_rejection(self) -> None:
        audit = slot_fiber_dispatch.invoke_slot_dispatch_wasm("audit_atlas", prefer_wasm=False)
        self.assertTrue(audit["ok"])
        self.assertEqual(audit["verdict"], "ATLAS_VERIFIED")
        self.assertEqual(audit["glyph_count"], 28)
        self.assertEqual(audit["slot_count"], 19)
        self.assertEqual(audit["sense_count"], 83)

        res = slot_fiber_dispatch.invoke_slot_dispatch_wasm(
            "resolve_slot",
            {"glyph": "如", "slot": "CondHead"},
            prefer_wasm=False,
        )
        self.assertTrue(res["ok"])
        self.assertEqual(res["status"], "resolved")
        self.assertEqual(res["sense_id"], "ru.cond_suppose")

        bad_slot = slot_fiber_dispatch.invoke_slot_dispatch_wasm(
            "resolve_slot",
            {"glyph": "如", "slot": "NonExistentSlot"},
            prefer_wasm=False,
        )
        self.assertFalse(bad_slot["ok"])
        self.assertEqual(bad_slot["code"], "E-SCHEMA:SLOT")

        clause = slot_fiber_dispatch.invoke_slot_dispatch_wasm(
            "analyze_clause",
            {"text": "如 甲 则 乙"},
            prefer_wasm=False,
        )
        self.assertTrue(clause["ok"])
        self.assertEqual(clause["verdict"], "SEALABLE_S1")
        self.assertEqual(clause["seal_code"], "OK")

        with self.assertRaises(TypeError):
            slot_fiber_dispatch.invoke_slot_dispatch_wasm("analyze_clause", {"score": 1 / 2})

    def test_wasm_op8_parity_when_available(self) -> None:
        if not slot_fiber_dispatch.supports_wasm_op8():
            self.skipTest("daoli_elab_wasm.wasm in current worktree not yet built with op = 8")
        py_audit = slot_fiber_dispatch.invoke_slot_dispatch_wasm("audit_atlas", prefer_wasm=False)
        wasm_audit = slot_fiber_dispatch.invoke_slot_dispatch_wasm("audit_atlas", prefer_wasm=True)
        for key in ("ok", "verdict", "glyph_count", "slot_count", "sense_count", "disjoint_ok", "fw2_ok", "rule2_ok"):
            self.assertEqual(wasm_audit.get(key), py_audit.get(key))

        for text in ("如 甲 则 乙", "甲 如[观] 乙", "假如抓鐵索則穩。"):
            py_cl = slot_fiber_dispatch.invoke_slot_dispatch_wasm("analyze_clause", {"text": text}, prefer_wasm=False)
            wasm_cl = slot_fiber_dispatch.invoke_slot_dispatch_wasm("analyze_clause", {"text": text}, prefer_wasm=True)
            self.assertEqual(wasm_cl.get("ok"), py_cl.get("ok"))
            self.assertEqual(wasm_cl.get("verdict"), py_cl.get("verdict"))
            self.assertEqual(wasm_cl.get("seal_code"), py_cl.get("seal_code"))
            self.assertEqual(wasm_cl.get("fw2_taint"), py_cl.get("fw2_taint"))

        wasm_ru_cond = slot_fiber_dispatch.invoke_slot_dispatch_wasm("analyze_clause", {"text": "如 甲 则 乙"}, prefer_wasm=True)
        py_ru_cond = slot_fiber_dispatch.invoke_slot_dispatch_wasm("analyze_clause", {"text": "如 甲 则 乙"}, prefer_wasm=False)
        self.assertEqual(wasm_ru_cond.get("resolved_operators"), py_ru_cond.get("resolved_operators"))

        wasm_ru_sim = slot_fiber_dispatch.invoke_slot_dispatch_wasm("analyze_clause", {"text": "甲 如[观] 乙"}, prefer_wasm=True)
        self.assertEqual([op["sense_id"] for op in wasm_ru_sim.get("resolved_operators", [])], ["ru.rel_sim"])

        desugared = slot_fiber_dispatch.invoke_slot_dispatch_wasm(
            "desugar_and_verify",
            {"source": "序。\n律 demo : 凡 (P : 命), 如 P 则 P 证\n  入 P h、确 h。", "export_lean4": True},
            prefer_wasm=True,
        )
        self.assertTrue(desugared.get("ok"), desugared)
        self.assertEqual(desugared.get("goal_origin"), "daoli-goal")
        self.assertTrue(bytes(desugared.get("dcert") or ()).startswith(b"DCERT\x01"))


if __name__ == "__main__":
    unittest.main()
