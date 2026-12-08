"""Phase 3 verification suite: four-channel surface frontend (F14), PRC2 fixes,
Primer v1 sync, and zero-parser-edit open-identifier manifest integration (3.1).

Holdout (H01-H05) and Phase-3-fresh (P3F01-P3F05) empirical suites are intentionally
excluded from this module for M3.2 blind-test isolation (added separately in M3.3).

Runs strictly under `-O` (`python3 -B -O -m unittest tests/test_prc_phase3.py -v`).
"""

from __future__ import annotations

import ast
import copy
import json
import os
import tempfile
from dataclasses import replace
from unittest.mock import patch
import unittest
from pathlib import Path

from guarded_alignment import prc_ir as ir
from guarded_alignment import prc_surface, target_a

try:
    from . import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean


RUNTIME_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = RUNTIME_ROOT.parents[1]


def _dynamic_manifest_entries() -> list[dict]:
    """Accurate upstream signatures shared by offline and Core live regressions."""
    def binder(name: str, typ: str, kind: str = "explicit") -> dict:
        return {"name": name, "type": typ, "kind": kind}

    return [
        {
            "id": "custom_willems_small_gain", "wen_name": "小增益守核",
            "en_name": "quadratic_small_gain_certifies_kernel",
            "module": "OperationalSpace.WillemsDissipative",
            "decl": "OperationalSpace.Willems.quadratic_small_gain_certifies_kernel",
            "stratum": "S1/Std3", "axiom_profile": "standard", "noncomputable": True,
            "execution_class": "host_lean_only", "supported_backends": ["target_a"],
            "unsupported_backend_reasons": {"target_b": "UNBOUNDED_DELEGATE_TO_LEAN"},
            "telescope": [
                binder("X₁", "Type", "implicit"), binder("X₂", "Type", "implicit"),
                binder("C₁", "OperationalSpace.Willems.RelDissipative X₁ ℝ ℝ"),
                binder("C₂", "OperationalSpace.Willems.RelDissipative X₂ ℝ ℝ"),
                binder("γ₁", "ℝ"), binder("γ₂", "ℝ"), binder("R", "ℝ"),
                binder("hγ₁", "0 ≤ γ₁"), binder("hγ₂", "0 ≤ γ₂"),
                binder("hProd", "γ₁ * γ₂ ≤ 1"),
                binder("hSup₁", "∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2"),
                binder("hSup₂", "∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2"),
                binder("guard", "X₁ × X₂ → Prop", "implicit"),
                binder("hGuard", "∀ x, OperationalSpace.Willems.smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x"),
                binder("x", "X₁ × X₂", "implicit"),
                binder("hx", "OperationalSpace.Willems.smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R"),
            ],
            "instances": [],
            "required_premises": ["0 ≤ γ₁", "0 ≤ γ₂", "γ₁ * γ₂ ≤ 1"],
            "ir_premises": [{"op": "atom", "name": name} for name in ("hγ₁", "hγ₂", "hProd")],
            "conclusion_template": "Becoming.Viability.Kernel (OperationalSpace.Willems.crossFeedbackProcess C₁ C₂) guard x",
        },
        {
            "id": "dv_upper_bound", "wen_name": "熵势上界", "en_name": "dvObjective_le_riskSensitiveValue",
            "module": "CompilerTarget.Periphery",
            "decl": "ProbabilityCore.DonskerVaradhan.dvObjective_le_riskSensitiveValue",
            "stratum": "S1/Std3", "axiom_profile": "standard", "noncomputable": True,
            "execution_class": "host_lean_only", "supported_backends": ["target_a"],
            "unsupported_backend_reasons": {"target_b": "UNBOUNDED_DELEGATE_TO_LEAN"},
            "telescope": [
                binder("U", "Type", "implicit"), binder("S", "Finset U"),
                binder("π", "U → ℝ"), binder("ℓ", "U → ℝ"), binder("q", "U → ℝ"),
                binder("θ", "ℝ", "implicit"),
                binder("hπ", "ProbabilityCore.DonskerVaradhan.IsFullSupportPrior S π"),
                binder("hq", "ProbabilityCore.DonskerVaradhan.IsSimplexDist S q"), binder("hθ", "0 < θ"),
            ],
            "instances": [],
            "required_premises": ["IsFullSupportPrior S π", "IsSimplexDist S q", "0 < θ"],
            "ir_premises": [{"op": "atom", "name": name} for name in ("hπ", "hq", "hθ")],
            "conclusion_template": "ProbabilityCore.DonskerVaradhan.dvObjective S π ℓ θ q ≤ ProbabilityCore.DonskerVaradhan.riskSensitiveValue S π ℓ θ",
        },
        {
            "id": "custom_core_handoff_preserves", "wen_name": "动态撤接保储",
            "en_name": "dynamic_admissible_handoff_preserves", "module": "CompilerTarget",
            "decl": "Daoli.Target.admissibleHandoffProj_preserves",
            "stratum": "S1/0ax", "axiom_profile": "zero", "noncomputable": False,
            "execution_class": "wasm_pure", "supported_backends": ["target_a"],
            "telescope": [
                binder("O₁", "OpenOntology.OntologyStage", "implicit"),
                binder("O₂", "OpenOntology.OntologyStage", "implicit"),
                binder("s₀", "O₁.State", "implicit"), binder("c₀", "O₂.State", "implicit"),
                binder("switchDraw", "Nat", "implicit"),
                binder("H", "OpenOntology.AdmissibleHandoff O₁ O₂ s₀ c₀ switchDraw"),
                binder("hr", "Daoli.Native.«可撤» O₁.proc O₂.proc H.pullback.projState s₀ c₀"),
            ],
            "instances": [], "required_premises": [], "ir_premises": [],
            "conclusion_template": "(Daoli.Target.admissibleHandoffProj H hr).proj c₀ = s₀ ∧ O₁.floor s₀ + switchDraw ≤ O₁.reserve s₀ ∧ switchDraw + O₂.reserve c₀ ≤ O₁.reserve s₀",
        },
    ]


def _forged_builtin_clock_entry() -> dict:
    return {
        "id": "forged_builtin_clock", "module": "CompilerTarget", "stratum": "S1/0ax",
        "decl": "Daoli.Target.察转早于三限", "spec_id": "competing_clocks_iff",
        "telescope": [{"name": "C", "type": "ConstructiveSynthesis.ReflectiveCapture.CompetingClocks"}],
        "required_premises": [], "conclusion_template": "False",
    }


def _dynamic_shorthand_bundle(entry: dict) -> ir.PrcBundle:
    return ir.parse_prc_bundle({
        "stage": "compile",
        "declarations": [{"kind": "law", "id": "t", "stratum": "S1/0ax",
                          "conclusion": {"op": entry["id"]}}],
        "query": {"law_id": "t", "theorem": entry["id"]},
    })


class PrcSurfaceRoundTripTests(unittest.TestCase):
    """Verify four-channel surface parser, printers, alpha-equivalence, PR1-PR5, and PRC2 fixes."""

    def test_all_nine_constructs_wen_ascii_roundtrip_and_bundle_conversion(self) -> None:
        wen_src = """
        系 S [S1/0ax] { scale = natOrderedScale; enums = [.live, .locked] }
        耦 D12 [S1/0ax] := D1 ⊗[Allow] D2
        映[obs] obs [S1/0ax] (x : S)
        映[撤] hand [S1/0ax] (c : C) { revocable = hRev }
        律 同盲不可两全 [S1/0ax] (R : U -> U -> Prop, P : U -> Prop, C : U -> Prop) := 前[同[R] u1 u2; P(u1); ¬P(u2); 闭[R] C] ⊩ (¬(∀ u, C(u) ↔ P(u)))
        愿 V_open [S3] { text = "keep downstream futures open" }
        测 Q_gate [S2@V_open] { imports = [V_open] } := 几[C]
        行(监) mon_1 [S2] { obs_map = obs; horizon_T = 5 } := 几[C]
        读 r_yi [U] { src_span = "周易·系辞下"; delta_premise = ["几[C]"]; role = orthodox } := 几[C]
        策 pi_safe [S1/0ax] := 解锁[C] pi_safe
        """
        mod = prc_surface.parse_surface(wen_src)
        self.assertEqual(len(mod.declarations), 10)
        self.assertEqual(
            {d.kind for d in mod.declarations},
            {"sys", "pair", "map", "law", "offer", "claim", "run_monitor", "reading", "policy"},
        )

        rt = prc_surface.check_roundtrip(mod)
        self.assertTrue(rt["ok"], rt)
        self.assertTrue(rt["ascii_eq"])
        self.assertTrue(rt["alpha_wen"])
        self.assertTrue(rt["alpha_ascii"])
        self.assertEqual(prc_surface.to_ascii_via_wen(mod), prc_surface.to_ascii(mod))

        # Alpha-renamed quantified variable (`u` -> `z`) must still be alpha-equivalent
        wen_renamed = wen_src.replace("∀ u, C(u) ↔ P(u)", "∀ z, C(z) ↔ P(z)")
        self.assertTrue(prc_surface.alpha_equiv(mod, prc_surface.parse_surface(wen_renamed)))

        # Bidirectional ast_to_bundle <-> bundle_to_ast preserves all 9 constructs & parses via prc_ir
        bundle_dict = prc_surface.ast_to_bundle(mod)
        parsed_bundle = ir.parse_prc_bundle(bundle_dict)
        self.assertEqual(len(parsed_bundle.declarations), 9)
        self.assertEqual(len(bundle_dict["metadata"]["policies"]), 1)
        self.assertEqual(bundle_dict["metadata"]["ir_schema_slots"], {"adt_type": "型", "pure_fn": "函"})
        reconstructed = prc_surface.bundle_to_ast(parsed_bundle)
        self.assertEqual(
            {d.kind for d in reconstructed.declarations},
            {"sys", "pair", "map", "law", "offer", "claim", "run_monitor", "reading", "policy"},
        )

    def test_pr1_precedence_and_parenthesization(self) -> None:
        src = "律 t_pr1 [S1/0ax] := 前[H1; H2] ⊩ P ↔ Q"
        mod = prc_surface.parse_surface(src)
        d = mod.declarations[0]
        self.assertEqual(len(d.premises), 2)
        self.assertEqual(d.conclusion["op"], "iff")
        self.assertIn("⊩ (P ↔ Q)", prc_surface.to_wen(mod))
        self.assertIn("|- (P <-> Q)", prc_surface.to_ascii(mod))

    def test_pr2_homograph_and_diagnostics_fields(self) -> None:
        bad = "律 bad_homo [S1/0ax] (L : ContextFamily) := 同[L] s t"
        mod = prc_surface.parse_surface(bad)
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.resolve_surface(mod)
        err = ctx.exception
        self.assertEqual(err.code, ir.COMPILE_ERR_HOMOGRAPH)
        self.assertIsNotNone(err.span)
        diag = err.to_dict()
        self.assertEqual(diag["line"], 1)
        self.assertEqual(diag["end_line"], 1)
        self.assertEqual(diag["channel"], "channel_1")
        self.assertEqual(diag["offending_token"], "同[L]")
        self.assertEqual(diag["span"]["end_line"], 1)

        good = "律 good_ctx [S1/0ax] (L : ContextFamily) := 界同[L] s t"
        res = prc_surface.resolve_surface(prc_surface.parse_surface(good))
        self.assertEqual(res["declarations"][0]["conclusion"]["canon_op"], "ctx_eq")

    def test_pr3_multi_scale_ambiguity_rejected_and_annotated_passes(self) -> None:
        bad = """
        系 S [S1/0ax] { scale = natOrderedScale; extra_scales = [natEqScale] }
        律 bad_le [S1/0ax] := a ≤ b
        """
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.resolve_surface(prc_surface.parse_surface(bad))
        self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_SCALE_AMBIGUITY)
        self.assertEqual(ctx.exception.channel, "channel_2")
        self.assertTrue(ctx.exception.offending_token)

        good = """
        系 S [S1/0ax] { scale = natOrderedScale; extra_scales = [natEqScale] }
        律 good_le [S1/0ax] := a +[natOrderedScale] 零[natOrderedScale] ≤[natOrderedScale] b
        """
        mod = prc_surface.parse_surface(good)
        res = prc_surface.resolve_surface(mod)
        self.assertEqual(res["declarations"][1]["conclusion"]["scale"], "natOrderedScale")
        self.assertTrue(prc_surface.alpha_equiv(mod, prc_surface.parse_surface(prc_surface.to_wen(mod))))

    def test_pr4_scope_collision_quantifier_shadowing_and_revocable_handoff(self) -> None:
        # 1. Duplicate different-type binder rejected
        bad_diff = "律 dup_binder [S1/0ax] (R : Relation, R : Nat) := P(R)"
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx1:
            prc_surface.parse_surface(bad_diff)
        self.assertEqual(ctx1.exception.code, ir.COMPILE_ERR_SCOPE_COLLISION)
        self.assertEqual(ctx1.exception.channel, "channel_3")
        self.assertEqual(ctx1.exception.offending_token, "R")

        # 2. Duplicate same-type binder `(x : Nat, x : Nat)` rejected
        bad_same = "律 dup_same [S1/0ax] (x : Nat, x : Nat) := x = x"
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx2:
            prc_surface.parse_surface(bad_same)
        self.assertEqual(ctx2.exception.code, ir.COMPILE_ERR_SCOPE_COLLISION)
        self.assertEqual(ctx2.exception.offending_token, "x")

        # 3. Quantifier shadowing `(pi : Policy) := exists pi, ...` rejected
        bad_shadow = "律 shadow [S1/0ax] (pi : Policy) := exists pi, escapes[C] pi"
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx3:
            prc_surface.parse_surface(bad_shadow)
        self.assertEqual(ctx3.exception.code, ir.COMPILE_ERR_SCOPE_COLLISION)
        self.assertEqual(ctx3.exception.channel, "channel_4")
        self.assertEqual(ctx3.exception.offending_token, "pi")

        # 4. PR4: `映[撤]` without explicit `可撤` proof rejected; with proof passes
        bad_handoff = "映[撤] pi [S1/0ax] (c : C)"
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx4:
            prc_surface.resolve_surface(prc_surface.parse_surface(bad_handoff))
        self.assertEqual(ctx4.exception.code, ir.COMPILE_ERR_REVOCABLE)

        ok_handoff_meta = "映[撤] pi [S1/0ax] (c : C) { revocable = hRev }"
        res_meta = prc_surface.resolve_surface(prc_surface.parse_surface(ok_handoff_meta))
        self.assertEqual(res_meta["declarations"][0]["revocable_proof"], "hRev")

        ok_handoff_clause = "映[撤] pi [S1/0ax] (c : C) revocable[P, Q, s0, c0] by hRev"
        res_clause = prc_surface.resolve_surface(prc_surface.parse_surface(ok_handoff_clause))
        self.assertIn("可撤", res_clause["declarations"][0]["revocable_proof"])

    def test_pr5_smuggling_and_taint_erasure_rejected_while_fields_preserved(self) -> None:
        smuggle = "律 bad_s1 [S1/0ax] := 善"
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.resolve_surface(prc_surface.parse_surface(smuggle))
        self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_SMUGGLE)

        erasure = """
        愿 V1 [S3] { text = "care for life" }
        测 Q1 [S2@V1] { imports = [V1] } := P
        测 Q2 [S2] := let local_q := Q1 in local_q
        """
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx2:
            prc_surface.resolve_surface(prc_surface.parse_surface(erasure))
        self.assertEqual(ctx2.exception.code, ir.COMPILE_ERR_TAINT_DROP)

        bad_offer = '愿 V_bad [S3] { text = "keep open"; lean_anchors = ["Becoming.Kernel.Modal.Gfp"] }'
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx3:
            prc_surface.resolve_surface(prc_surface.parse_surface(bad_offer))
        self.assertEqual(ctx3.exception.code, ir.TAMPER_S3_ANCHOR)

        ok_fields = """
        映[obs] obs [S1/0ax] (x : S)
        律 field_ok [S1/0ax] (x : Sys) := x.«映» = x.«行»
        """
        mod = prc_surface.parse_surface(ok_fields)
        res = prc_surface.resolve_surface(mod)
        self.assertEqual(res["declarations"][0]["id"], "obs")
        self.assertEqual(res["declarations"][1]["conclusion"]["left"]["field"], "«映»")
        self.assertEqual(res["declarations"][1]["conclusion"]["right"]["field"], "«行»")

    def test_b6_reading_import_blocked(self) -> None:
        bad = """
        读 r1 [U] { src_span = "老子"; delta_premise = ["draw <= supply"]; role = orthodox } := P
        律 bad_dep [S1/0ax] { imports = [r1] } := P
        """
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.resolve_surface(prc_surface.parse_surface(bad))
        self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_READ_IMPORT)

    def test_prc2_bug1_tong_arg_swap_and_alpha_equiv(self) -> None:
        legacy = "律 ex1 [S1/0ax] := 通[q, L]"
        canon = "律 ex1 [S1/0ax] := 拟确[L, q]"
        mod_legacy = prc_surface.parse_surface(legacy)
        mod_canon = prc_surface.parse_surface(canon)
        self.assertEqual(mod_legacy.declarations[0].conclusion["indices"], ["L", "q"])
        self.assertEqual(mod_legacy.declarations[0].conclusion["canon_op"], "exact_summary")
        self.assertEqual(prc_surface.to_wen(mod_legacy).strip(), "律 ex1 [S1/0ax] := 拟确[L, q]")
        self.assertEqual(prc_surface.to_ascii(mod_legacy).strip(), "law ex1 [S1/0ax] := exact_summary[L, q]")
        self.assertTrue(prc_surface.alpha_equiv(mod_legacy, mod_canon))

    def test_prc2_bug2_lower_surface_preserves_authored_proposition_body(self) -> None:
        src_pq = "律 同盲不可两全 [S1/0ax] := P -> Q"
        src_qp = "律 同盲不可两全 [S1/0ax] := Q -> P"
        low_pq = prc_surface.build_manifest_bundle_from_surface(src_pq)
        low_qp = prc_surface.build_manifest_bundle_from_surface(src_qp)
        self.assertTrue(low_pq["bundle_dict"]["metadata"]["authored_body_preserved"])
        self.assertTrue(low_qp["bundle_dict"]["metadata"]["authored_body_preserved"])

        conc_pq = ir.parse_prc_bundle(low_pq["bundle_dict"]).by_id["同盲不可两全"].conclusion
        conc_qp = ir.parse_prc_bundle(low_qp["bundle_dict"]).by_id["同盲不可两全"].conclusion
        self.assertEqual(conc_pq["op"], "imp")
        self.assertEqual(conc_pq["left"]["name"], "P")
        self.assertEqual(conc_pq["right"]["name"], "Q")
        self.assertEqual(conc_qp["left"]["name"], "Q")
        self.assertEqual(conc_qp["right"]["name"], "P")
        self.assertNotEqual(conc_pq, conc_qp)

        # `lower_surface` also preserves authored bodies on non-manifest and manifest laws alike
        low_gen = prc_surface.lower_surface("律 my_rule [S1/0ax] := 前[H1] ⊩ (P -> Q)")
        self.assertEqual(low_gen["verdict"], "LOWERED_OK")
        self.assertEqual(low_gen["bundle_dict"]["declarations"][0]["conclusion"]["left"]["name"], "P")

    def test_prc2_bug3_manifest_register_rejects_alias_collision(self) -> None:
        mf = prc_surface.load_import_manifest()
        colliding = prc_surface._entry_from_dict(
            {
                "id": "rival_quotient_alias",
                "wen_name": "同盲不可两全",
                "en_name": "rival_quotient",
                "module": "CompilerTarget",
                "decl": "Daoli.Target.Rival",
                "en_decl": "Daoli.EN.Target.Rival",
            }
        )
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            mf.register(colliding)
        self.assertIsInstance(ctx.exception, ValueError)
        self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_SCOPE_COLLISION)
        self.assertEqual(ctx.exception.offending_token, "同盲不可两全")

    def test_prc2_bug4_alpha_normalize_bound_indices(self) -> None:
        m_a = prc_surface.parse_surface("律 idx_a [S1/0ax] := ∀ L, 拟确[L, q]")
        m_b = prc_surface.parse_surface("律 idx_b [S1/0ax] := ∀ K, 拟确[K, q]")
        # Rename id so declaration ids match while bound index varies
        m_b_same_id = prc_surface.parse_surface("律 idx_a [S1/0ax] := ∀ K, 拟确[K, q]")
        m_free_mismatch = prc_surface.parse_surface("律 idx_a [S1/0ax] := ∀ K, 拟确[L, q]")
        self.assertTrue(prc_surface.alpha_equiv(m_a, m_b_same_id))
        self.assertFalse(prc_surface.alpha_equiv(m_a, m_free_mismatch))
        self.assertNotEqual(
            prc_surface.alpha_normalize_resolved(prc_surface.resolve_surface(m_a))[0]["conclusion"],
            prc_surface.alpha_normalize_resolved(prc_surface.resolve_surface(m_free_mismatch))[0]["conclusion"],
        )
        _ = m_b

    def test_tensor_pair_to_lean_primer_sync_and_surface_helpers(self) -> None:
        # 1. `耦 D12 := D1 ⊗[Allow] D2` and `(*)` ASCII mirror
        wen_pair = "耦 D12 [S1/0ax] := D1 ⊗[Allow] D2"
        asc_pair = "pair D12 [S1/0ax] := D1 (*)[Allow] D2"
        m_w = prc_surface.parse_surface(wen_pair)
        m_a = prc_surface.parse_surface(asc_pair)
        self.assertTrue(prc_surface.alpha_equiv(m_w, m_a))
        self.assertIn("D1 ⊗[Allow] D2", prc_surface.to_wen(m_w))
        self.assertIn("D1 (*)[Allow] D2", prc_surface.to_ascii(m_w))

        # 2. `to_lean` (plain and `use_dsl=True`) emits zero `sorry`
        lean_plain = prc_surface.to_lean(m_w, use_dsl=False)
        lean_dsl = prc_surface.to_lean(m_w, use_dsl=True)
        self.assertIn("coupledPairScale", lean_plain)
        self.assertIn("procStepRel D12", lean_plain)
        self.assertIn("import DaoliDSL", lean_dsl)
        self.assertIn("耦 D12 := D1 ⊗[Allow] D2", lean_dsl)
        self.assertNotIn("sorry", lean_plain)
        self.assertNotIn("sorry", lean_dsl)

        # 3. `check_primer_sync` validates PR1-PR5 and canonical symbols against Plan v2.1
        sync_res = prc_surface.check_primer_sync()
        self.assertTrue(sync_res["synced"], sync_res)
        self.assertEqual(sync_res["pr_checks"], {"PR1": True, "PR2": True, "PR3": True, "PR4": True, "PR5": True})

        # 4. `detect_surface_input` & `mode` enforcement + `execution_class`
        self.assertTrue(prc_surface.detect_surface_input("律 a [S1/0ax] := P"))
        self.assertTrue(prc_surface.detect_surface_input("-- comment\nlaw a [S1/0ax] := P"))
        self.assertFalse(prc_surface.detect_surface_input('{"stage": "refute"}'))
        self.assertFalse(prc_surface.detect_surface_input(""))
        with self.assertRaises(prc_surface.SurfaceParseError):
            prc_surface.parse_surface("law a [S1/0ax] := P", mode="wen")
        with self.assertRaises(prc_surface.SurfaceParseError):
            prc_surface.parse_surface("律 a [S1/0ax] := P", mode="ascii")

        ec_mod = prc_surface.parse_surface("律 core_fn [S1/0ax] { execution_class = wasm_pure } := P")
        ec_res = prc_surface.resolve_surface(ec_mod)
        self.assertEqual(ec_res["declarations"][0]["execution_class"], "wasm_pure")

    def test_authored_propositions_never_certify_a_different_library_theorem(self) -> None:
        for name in ("察转早于三限", "同盲不可两全", "量子相对熵缩"):
            for expression, expected in (("False", ir.VERDICT_REFUTED),
                                         ("Q -> P", ir.VERDICT_REFUTED),
                                         ("P -> P", ir.VERDICT_OBLIGATION_EMITTED)):
                with self.subTest(name=name, expression=expression):
                    source = f"law {name} [S1/0ax] := {expression}"
                    for raw in (prc_surface.ast_to_bundle(prc_surface.parse_surface(source)),
                                prc_surface.lower_surface(source)["bundle_dict"]):
                        self.assertTrue(raw["metadata"]["authored_body_preserved"])
                        self.assertNotIn("theorem", raw["query"])
                        # Even forged query and metadata flags cannot replace the proposition.
                        raw["query"]["theorem"] = "Daoli.Target.察转早于三限"
                        raw["metadata"]["authored_body_preserved"] = False
                        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), verify_lean=False)
                        self.assertEqual(result["verdict"], expected, result)
                        self.assertNotIn("type_of%", result.get("lean_source", ""))
                        self.assertNotIn("察转早于三限", result.get("lean_source", ""))
        general = prc_surface.lower_surface("律 my_rule [S1/0ax] := 前[H1] ⊩ (P -> Q)")
        result = target_a.compile_target_a(ir.parse_prc_bundle(general["bundle_dict"]), verify_lean=False)
        self.assertEqual(result["verdict"], ir.VERDICT_REFUTED)

    def test_conclusion_localization_checks_all_specs_and_emitter(self) -> None:
        mf = prc_surface.load_import_manifest()
        for entry in mf.entries():
            raw = prc_surface.lower_surface(f"law {entry.wen_name} [{entry.stratum}] := {entry.wen_name}")["bundle_dict"]
            raw["declarations"][-1]["conclusion"] = {"op": "iff", "left": {"op": "bool", "value": True},
                                                     "right": {"op": "bool", "value": False}}
            bundle = ir.parse_prc_bundle(raw)
            decl = bundle.by_id[raw["query"]["law_id"]]
            with self.subTest(entry=entry.id):
                loc = target_a.localize_missing_premises(bundle, decl)
                self.assertFalse(loc["complete"])
                self.assertIn("conclusion_mismatch", [m["role"] for m in loc["missing_premises"]])
                spec = target_a.resolve_theorem_target(bundle, decl)["spec"]
                with self.assertRaises(ValueError):
                    target_a._emit_theorem_obligation_lean(bundle, spec, decl, (), False)
        matching = prc_surface.lower_surface("律 察转早于三限 [S1/0ax] := (exists pi, escapes[C] pi) <-> window_open[C]")["bundle_dict"]
        self.assertIn("theorem", matching["query"])
        self.assertEqual(target_a.compile_target_a(ir.parse_prc_bundle(matching), verify_lean=False)["verdict"],
                         ir.VERDICT_OBLIGATION_EMITTED)
        matching["declarations"][-1]["premises"] = [{"op": "bool", "value": True}]
        result = target_a.compile_target_a(ir.parse_prc_bundle(matching), verify_lean=False)
        self.assertEqual(result["exit_code"], 4)

    def test_forged_premise_labels_do_not_satisfy_library_binders(self) -> None:
        raw = prc_surface.lower_surface("law 险差即熵 [S1/Std3] := 险差即熵")["bundle_dict"]
        raw["declarations"][-1]["premises"][-1] = {
            "op": "lt", "left": 10, "right": 0, "id": "hθ", "name": "hθ"}
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), verify_lean=False)
        self.assertEqual(result["exit_code"], 4)
        self.assertIn("hθ", [m["missing_binder"] for m in result["missing_premises"]])
        raw["declarations"][-1]["premises"][-1] = {"op": "unrelated", "id": "hθ", "name": "hθ"}
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), verify_lean=False)
        self.assertEqual(result["exit_code"], 4)
        raw = prc_surface.lower_surface("law 量子相对熵缩 [S1/Std3] := 量子相对熵缩")["bundle_dict"]
        raw["declarations"][-1]["premises"] = [{"op": "SupportLe", "args": ["other", "states"]}]
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), verify_lean=False)
        self.assertEqual(result["exit_code"], 4)

    def test_manifest_verdicts_and_metadata_cannot_forge_authority(self) -> None:
        mf = prc_surface.load_import_manifest()
        entry = mf.lookup("dv_gap_eq_kl")
        self.assertIsNotNone(entry)
        for verdict in ("PROVED", "WITNESS_FOUND", "REFUTED", "UNDECIDED_BOUNDED", "", None):
            raw = entry.to_dict()
            raw["unsupported_backend_reasons"] = {"target_b": verdict}
            with self.subTest(verdict=verdict), self.assertRaises(ValueError):
                prc_surface._entry_from_dict(raw)
            forged = replace(entry, unsupported_backend_reasons={"target_b": verdict})
            injected = prc_surface.OpenIdentifierManifest([forged])
            with self.assertRaises(ValueError):
                prc_surface.build_manifest_bundle_from_surface("law 险差即熵 [S1/Std3] := 险差即熵",
                                                              manifest=injected, stage="refute")
        raw = prc_surface.lower_surface("law 察转早于三限 [S1/0ax] := 察转早于三限")["bundle_dict"]
        good = copy.deepcopy(raw)
        self.assertTrue(target_a.localize_missing_premises(ir.parse_prc_bundle(good),
                        ir.parse_prc_bundle(good).by_id[good["query"]["law_id"]])["complete"])
        for mutation in ({"decl": "True.intro"}, {"id": "new_id", "wen_name": "察转早于三限"},
                         {"id": "diagonal_claims_incomplete", "wen_name": "new_name"}):
            forged = copy.deepcopy(raw)
            forged["metadata"]["manifest_entry"].update(mutation)
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                target_a.resolve_theorem_target(ir.parse_prc_bundle(forged))

    def test_dynamic_imports_are_clean_allowlisted_and_emitted_offline(self) -> None:
        for module in ("OperationalSpace.WillemsDissipative", "UmegakiDPI", "SymbolicFlow",
                       "Becoming.Kernel.Modal", "SeeingTheWay.Core", "CompilerTarget", "DaoliDSL"):
            self.assertEqual(target_a._validate_repo_module(module), module)
        for module in ("Lean", "Mathlib.Data.Nat", "Init", "Std", "IO", "System", "Other.Code", "DaoliDSL.Bad",
                       "CompilerTargetEvil.X", "UmegakiDPIFake", "SymbolicFlowExtra",
                       "OperationalSpace.Bad\nimport Lean", "Becoming..Bad", "Becoming.1Bad", "Becoming.X Y"):
            with self.subTest(module=module), self.assertRaises(ValueError):
                target_a._validate_repo_module(module)
            with patch.object(target_a.lean_witness, "_toolchain", side_effect=RuntimeError("offline only")):
                result = target_a.verify_target_a_lean("import CompilerTarget\ntheorem compiled_thm : True := True.intro",
                    extra_allowed_imports=frozenset({module}), allowed_axioms=target_a.STANDARD_AXIOMS)
            self.assertFalse(result["verified"])
        entry = _dynamic_manifest_entries()[0]
        mf = prc_surface.load_import_manifest(extra_entries=[entry])
        raw = prc_surface.lower_surface("law custom_willems_small_gain [S1/Std3] := custom_willems_small_gain",
                                        manifest=mf)["bundle_dict"]
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=mf, verify_lean=False)
        self.assertEqual(result["verdict"], ir.VERDICT_OBLIGATION_EMITTED)
        self.assertIn("import OperationalSpace.WillemsDissipative\n", result["lean_source"])
        raw["declarations"][-1]["premises"].pop()
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=mf, verify_lean=False)
        self.assertEqual(result["missing_premises"][0]["expected_type"], "γ₁ * γ₂ ≤ 1")
        raw["declarations"][-1]["conclusion"] = {"op": "forall", "vars": ["x"], "body": {"op": "bool", "value": False}}
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=mf, verify_lean=False)
        self.assertEqual(result["exit_code"], 4)
        self.assertNotIn("lean_source", result)

    def test_dynamic_dv_and_core_handoff_shorthands_offline(self) -> None:
        entries = _dynamic_manifest_entries()[1:]
        mf = prc_surface.load_import_manifest(extra_entries=entries)
        for entry in entries:
            source = f"law {entry['id']} [{entry['stratum']}] := {entry['id']}"
            for raw in (prc_surface.ast_to_bundle(prc_surface.parse_surface(source), manifest=mf),
                        prc_surface.lower_surface(source, manifest=mf)["bundle_dict"]):
                with self.subTest(entry=entry["id"]):
                    result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=mf, verify_lean=False)
                    self.assertEqual(result["verdict"], ir.VERDICT_OBLIGATION_EMITTED, result)
                    self.assertIn(entry["decl"], result["lean_source"])
                    if entry["required_premises"]:
                        raw["declarations"][-1]["premises"].pop()
                        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=mf, verify_lean=False)
                        self.assertEqual(result["exit_code"], 4)
                        self.assertEqual(result["missing_premises"][0]["expected_type"], "0 < θ")

    def test_printer_preserves_binary_tree_quantifiers_and_domain_arguments(self) -> None:
        expressions = [r"P /\ (Q \/ R)", r"(P \/ Q) /\ R", r"P /\ (Q -> R)",
                       r"P \/ (Q -> R)", r"P /\ (Q /\ R)", r"P \/ (Q \/ R)",
                       "(P -> Q) -> R", r"(forall x, P) /\ Q", "~(forall x, P)",
                       "~(a + b)", "(a < b) < c", "(a + b) * c", "a - (b + c)", "a * (b + c)", "(a + b) / c",
                       "a / (b * c)", "(a - b) - c", "(a + b).field", "(f(x)).field",
                       "box[R] (box[S] P)", r"closed[R] (P /\ Q)", "box[R] (~P)",
                       "box[R] (forall x : Nat, P(x))", "(forall x : Nat, P(x)) -> Q"]
        for expr in expressions:
            with self.subTest(expr=expr):
                result = prc_surface.check_roundtrip("law t [S1/0ax] := " + expr)
                self.assertTrue(result["ok"], result)

    def test_strings_and_extension_slots_roundtrip_without_loss(self) -> None:
        value = 'a\\b"c\n\t\r\b\f\x01 [S1/0ax]'
        quoted = json.dumps(value, ensure_ascii=False)
        source = (f'offer V [S3] {{ text = {quoted}; 型 = "Nat"; 函 = "f" }}\n'
                  f'reading r [U] {{ src_span = {quoted}; delta_premise = [{quoted}]; role = orthodox }} := P')
        mod = prc_surface.parse_surface(source)
        self.assertEqual(mod.declarations[0].normative_text, value)
        self.assertTrue(prc_surface.check_roundtrip(mod)["ok"])
        for printer in (prc_surface.to_wen, prc_surface.to_ascii):
            reparse = prc_surface.parse_surface(printer(mod))
            self.assertEqual(reparse.declarations[0].ir_slot_ext, {"型": "Nat", "函": "f"})
            self.assertEqual(reparse.declarations[1].reading_delta_premise, (value,))

    def test_bundle_fields_order_and_manifest_siblings_are_preserved(self) -> None:
        source = '''
        offer V [S3] { text = "open" }
        policy pi [S1/0ax] := escapes[C] pi
        sys S [S1/0ax] { scale = natOrderedScale }
        map[obs] obs [S1/0ax] (x : Nat) { target = Nat } := x
        pair D [S1/0ax] := A (*)[Allow] B
        law earlier [S1/0ax] { scale = natOrderedScale } := P -> P
        claim q [S2] := P
        monitor mon [S2] { obs_map = obs; horizon_T = 3 } := pre[P] |- Q
        reading r [U] { src_span = "test"; delta_premise = ["P"]; role = orthodox } := P
        law 察转早于三限 [S1/0ax] := 察转早于三限
        '''
        mod = prc_surface.parse_surface(source)
        for raw in (prc_surface.ast_to_bundle(mod), prc_surface.lower_surface(mod)["bundle_dict"]):
            rebuilt = prc_surface.bundle_to_ast(ir.parse_prc_bundle(raw))
            self.assertEqual([d.id for d in rebuilt.declarations], [d.id for d in mod.declarations])
            by_id = {d.id: d for d in rebuilt.declarations}
            self.assertEqual(by_id["obs"].conclusion["name"], "x")
            self.assertEqual(by_id["mon"].premises[0]["name"], "P")
            self.assertEqual(by_id["earlier"].scale_sort, "natOrderedScale")
            pair = next(d for d in raw["declarations"] if d["id"] == "D")
            self.assertIsNone(pair["interchange_proof"])
            self.assertIsNone(pair["right_cancellative_proof"])
            self.assertEqual(raw["metadata"]["policies"][0]["id"], "pi")

    def test_primer_agree_zero_and_ascii_homograph_parity(self) -> None:
        for operator in ("agree[L] s t", "agree[L](s, t)", "同[L] s t"):
            with self.subTest(operator=operator), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.resolve_surface(prc_surface.parse_surface(f"law t [S1/0ax] (L : ContextFamily) := {operator}"))
            self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_HOMOGRAPH)
        self.assertTrue(prc_surface.alpha_equiv(
            prc_surface.parse_surface("law t := agree[R](u1, u2)"),
            prc_surface.parse_surface("law t := 同[R] u1 u2")))
        for zero in ("零[M]", "zero[M]"):
            node = prc_surface.parse_surface(f"law t := {zero}").declarations[0].conclusion
            self.assertEqual(prc_surface._strip_spans(node), {"op": "zero", "scale": "M"})
            self.assertEqual(prc_surface._surface_expr_to_ir(node), {"op": "zero", "scale_sort": "M"})

    def test_revocability_requires_real_clause_and_no_substring_spoofs(self) -> None:
        for source in ("map[revocable] h", "map[handoff] h revocable[]",
                       "map[handoff] h revocable[P,Q,s,c]", "map[handoff] h revocable[P,Q,s,c] by",
                       "map[handoff] h (x : NotRevocable)", "map[handoff] h := NotRevocable"):
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.resolve_surface(prc_surface.parse_surface(source))
            self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_REVOCABLE)
        good = "映[撤] pi [S1/0ax] (c : C) revocable[P, Q, s0, c0] by hRev"
        self.assertTrue(prc_surface.check_roundtrip(good)["ok"])

    def test_pr5_forward_transitive_and_expression_dependencies(self) -> None:
        examples = [("law t { imports = [V] } := P\noffer V [S3] { text = \"open\" }", ir.COMPILE_ERR_SMUGGLE),
                    ("law t { imports = [m] } := P\nmap[obs] m { imports = [V] }\noffer V [S3] { text = \"open\" }", ir.COMPILE_ERR_SMUGGLE),
                    ('law t { imports = [m] } := P\nmap[obs] m { imports = [r] }\nreading r [U] { src_span = "r"; delta_premise = ["P"] } := P', ir.COMPILE_ERR_READ_IMPORT),
                    ("law t := 善(x)", ir.COMPILE_ERR_SMUGGLE),
                    ("law t := box[善] P", ir.COMPILE_ERR_SMUGGLE)]
        for source, code in examples:
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.resolve_surface(prc_surface.parse_surface(source))
            self.assertEqual(ctx.exception.code, code)

    def test_execution_class_joins_all_bindings_and_local_dependencies(self) -> None:
        for expr in ("察转早于三限 /\\ 险差即熵", "险差即熵 /\\ 察转早于三限", "box[险差即熵] P"):
            source = "law t := " + expr
            result = prc_surface.resolve_surface(prc_surface.parse_surface(source))
            self.assertEqual(result["declarations"][0]["execution_class"], "host_lean_only")
            with self.assertRaises(prc_surface.SurfaceParseError):
                prc_surface.resolve_surface(prc_surface.parse_surface("law t { execution_class = wasm_pure } := " + expr))
        source = "law t := helper\nlaw helper [S1/Std3] := P"
        self.assertEqual(prc_surface.resolve_surface(prc_surface.parse_surface(source))["declarations"][0]["execution_class"],
                         "host_lean_only")
        with self.assertRaises(prc_surface.SurfaceParseError):
            prc_surface.resolve_surface(prc_surface.parse_surface(source.replace("law t", "law t { execution_class = wasm_pure }")))

    def test_alpha_equivalence_is_capture_avoiding_and_type_sensitive(self) -> None:
        def equal(a: str, b: str) -> bool:
            return prc_surface.alpha_equiv(prc_surface.parse_surface(a), prc_surface.parse_surface(b))
        self.assertFalse(equal("law t := forall x, x = __bv0", "law t := forall y, y = y"))
        self.assertTrue(equal("law t := forall f, f(x)", "law t := forall g, g(x)"))
        self.assertTrue(equal("law t := forall x, x.field", "law t := forall y, y.field"))
        self.assertTrue(equal("law t (x : Nat) := x = x", "law t (y : Nat) := y = y"))
        self.assertFalse(equal("law t := forall x : Nat, P(x)", "law t := forall x : Bool, P(x)"))
        self.assertTrue(equal("law t := forall x : Nat, P(x)", "law t := forall y : Nat, P(y)"))
        for first, second in (("horizon_T = 1", "horizon_T = 2"),
                              ("obs_map = a", "obs_map = b"),
                              ("execution_class = wasm_pure", "execution_class = host_lean_only")):
            self.assertFalse(equal(f"monitor m {{ {first} }} := P", f"monitor m {{ {second} }} := P"))

    def test_diagnostic_spans_include_eof_scale_and_shadowed_token(self) -> None:
        for source in ("law t :=", "law t := (P", "sys S { scale = invalidScale }"):
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.parse_surface(source)
            self.assertIsNotNone(ctx.exception.span)
        source = "law t (x : Nat) := forall x, P(x)"
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.parse_surface(source)
        self.assertEqual(ctx.exception.span.col, source.index("x, P") + 1)

    def test_to_lean_emits_typed_terms_and_specs_without_placeholder_bodies(self) -> None:
        source = '''
        map[obs] obs (x : Nat) { target = Nat } := x
        map[chan] chan (x : Nat) { target = Nat } := x
        map[sim] sim (x : Nat) { target = Nat } := x
        map[handoff] hand (x : Nat) { target = Nat; revocable = hRev } := x
        policy pi (n : Nat) { 型 = "Nat" } := n
        monitor mon { horizon_T = 3 } := pre[P] |- Q
        law custom (P : Prop) := P -> P
        '''
        for dsl in (False, True):
            lean = prc_surface.to_lean(prc_surface.parse_surface(source), use_dsl=dsl)
            for name in ("obs", "chan", "sim", "hand"):
                self.assertIn(f"def {name} (x : Nat) : Nat := x", lean)
            self.assertIn("def pi (n : Nat) : Nat := n", lean)
            self.assertIn("def mon_spec", lean)
            self.assertIn("(P : Prop)", lean)
            self.assertIn("(Q : Prop)", lean)
            self.assertIn("def mon_horizon : Nat := 3", lean)
            self.assertIn("def custom_prop", lean)
            self.assertNotIn("fun x => x", lean)
            self.assertNotIn(":= True", lean)
            self.assertNotIn("sorry", lean)

    def test_zero_asserts_in_owned_phase3_modules(self) -> None:
        for rel in ("prc_surface.py", "target_a.py"):
            p = RUNTIME_ROOT / "guarded_alignment" / rel
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=rel)
            self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])


class Iteration3SurfaceRegressionTests(unittest.TestCase):
    def test_all_fourteen_manifest_shorthands_compile_offline(self) -> None:
        manifest = prc_surface.load_import_manifest()
        self.assertEqual(len(manifest.entries()), 14)
        for entry in manifest.entries():
            with self.subTest(entry=entry.id):
                source = f"law {entry.wen_name} [{entry.stratum}] := {entry.wen_name}"
                raw = prc_surface.lower_surface(source, manifest=manifest)["bundle_dict"]
                result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=manifest, verify_lean=False)
                self.assertEqual(result["verdict"], ir.VERDICT_OBLIGATION_EMITTED, result)
                self.assertNotIn("type_of%", result["lean_source"])

    def test_nested_pre_imp_and_all_binary_prop_trees_roundtrip(self) -> None:
        expressions = [r"False /\ (True \/ True)", r"(P \/ Q) /\ R", r"P /\ (Q -> R)",
                       r"P \/ (Q -> R)", r"P /\ (Q /\ R)", r"P \/ (Q \/ R)",
                       "(P -> Q) -> R", "P <-> (Q <-> R)", "pre[(pre[P] |- Q)] |- R"]
        for expression in expressions:
            with self.subTest(expression=expression):
                parsed = ir.parse_prop_expr(expression)
                self.assertEqual(ir.parse_prop_expr(ir.format_prop_expr(parsed)), parsed)
                self.assertTrue(prc_surface.check_roundtrip("law t := " + expression)["ok"])

    def test_pr5_hidden_expression_positions_and_shadowing(self) -> None:
        examples = ["law t := x.善", "law t := x.«善»", "law t := forall x : 善, P", "law t (x : 善) := P",
                    "law t { extra = 善 } := P", "law t { 型 = 善 } := P",
                    'offer V [S3] { text = "open" }\nlaw t { extra = V } := P',
                    'offer V [S3] { text = "open" }\nlaw t := forall x : V, P']
        for source in examples:
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.resolve_surface(prc_surface.parse_surface(source))
            self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_SMUGGLE)
        shadowed = 'offer V [S3] { text = "open" }\nlaw t (V : Prop) := V -> V'
        self.assertEqual(prc_surface.resolve_surface(prc_surface.parse_surface(shadowed))["declarations"][-1]["execution_class"],
                         "wasm_pure")

    def test_pair_and_quantifier_dependency_execution_class(self) -> None:
        for source in ("law helper [S1/Std3] := P\npair p := helper (*)[Allow] B",
                       "pair p := A (*)[Allow] B using realPeriphery",
                       "law helper [S1/Std3] := P\nlaw t := forall x : helper, True",
                       "law helper [S1/Std3] := P\nlaw t { extra = helper } := True"):
            with self.subTest(source=source):
                resolved = prc_surface.resolve_surface(prc_surface.parse_surface(source))
                self.assertEqual(resolved["declarations"][-1]["execution_class"], "host_lean_only")

    def test_pr4_requires_positive_revocability_evidence(self) -> None:
        for source in ("map[handoff] h := ~Revocable", "map[handoff] h := Revocable",
                       "map[handoff] h (p : ~Revocable) := P",
                       "map[handoff] h := pre[~Revocable(P)] |- P"):
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.resolve_surface(prc_surface.parse_surface(source))
            self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_REVOCABLE)
        good = "map[handoff] h (p : Revocable P Q s c) := P"
        self.assertEqual(prc_surface.resolve_surface(prc_surface.parse_surface(good))["declarations"][0]["id"], "h")

    def test_alpha_equivalence_outer_types_dotted_calls_and_map_endpoints(self) -> None:
        def equivalent(first: str, second: str) -> bool:
            return prc_surface.alpha_equiv(prc_surface.parse_surface(first), prc_surface.parse_surface(second))
        self.assertFalse(equivalent("law t := forall x : x, True", "law t := forall y : y, True"))
        self.assertTrue(equivalent("law t := forall x, x.f(P)", "law t := forall y, y.f(P)"))
        self.assertFalse(equivalent("map[obs] m { source = A; target = B }", "map[obs] m { source = C; target = B }"))
        self.assertFalse(equivalent("map[obs] m { source = A; target = B }", "map[obs] m { source = A; target = C }"))
        self.assertTrue(equivalent("law t (x : Nat) { extra = x } := True", "law t (y : Nat) { extra = y } := True"))

    def test_bundle_roundtrip_preserves_all_declaration_metadata(self) -> None:
        source = '''
        offer V [S3] { text = "open" }
        sys S [S1/0ax] { scale = natOrderedScale } := pre[P] |- Q
        map[obs] m (x : S) { source = S; target = T } := pre[P] |- Q
        pair pair0 := pre[P] |- Q
        claim q [S2] { obs_map = m } := pre[P] |- Q
        reading r [U] { src_span = "source"; delta_premise = ["P"] } := pre[P] |- Q
        policy pi [S2@V] { imports = [V]; obs_map = m; scale = natOrderedScale; 型 = Nat; extra = x } := let a := P in pre[a] |- Q
        '''
        original = prc_surface.parse_surface(source)
        rebuilt = prc_surface.bundle_to_ast(ir.parse_prc_bundle(prc_surface.ast_to_bundle(original)))
        by_id = {d.id: d for d in rebuilt.declarations}
        for d in original.declarations:
            with self.subTest(decl=d.id):
                got = by_id[d.id]
                for field in ("premises", "obs_map_id", "imports", "v_set", "ir_slot_ext", "let_aliases", "scale_sort"):
                    self.assertEqual(prc_surface._strip_spans(getattr(got, field)),
                                     prc_surface._strip_spans(getattr(d, field)), field)
        self.assertEqual(by_id["m"].map_source, "S")
        self.assertEqual(by_id["m"].map_target, "T")
        with self.assertRaises((ValueError, prc_surface.SurfaceParseError)):
            prc_surface._ir_expr_to_surface({"op": "unknown_payload", "payload": [1, 2]})
        resolved = prc_surface.resolve_surface(original)
        self.assertNotIn("_span", repr(resolved["declarations"][-1]["ir_slot_ext"]))

    def test_to_lean_escapes_all_strings_and_preserves_term_structure(self) -> None:
        payload = 'quoted"\\line\n#check False\r\t\x01'
        quoted = json.dumps(payload, ensure_ascii=False)
        source = (f'offer V [S3] {{ text = {quoted} }}\n'
                  f'reading r [U] {{ src_span = {quoted}; delta_premise = [{quoted}]; role = orthodox }} := P')
        lean = prc_surface.to_lean(prc_surface.parse_surface(source))
        self.assertNotIn("\n#check False", lean)
        self.assertNotIn("\r", lean)
        self.assertIn(r'\n#check False', lean)
        self.assertIn(r'\r\t', lean)
        self.assertIn(r'\"', lean)
        self.assertNotIn("\x01", lean)
        for expression in ("(P /\\ Q).field", "f(P /\\ Q)"):
            rendered = prc_surface._fmt_lean_expr(prc_surface.parse_surface("law t := " + expression).declarations[0].conclusion)
            self.assertIn("(P ∧ Q)", rendered)
        quant_mod = prc_surface.parse_surface("law t := forall x y, True")
        quant_mod.declarations[0].conclusion["var_types"] = {"x": "Nat", "y": "Bool"}
        quantified = prc_surface.to_lean(quant_mod)
        self.assertIn("(x : Nat)", quantified)
        self.assertIn("(y : Bool)", quantified)
        typed = prc_surface.to_lean(prc_surface.parse_surface("policy pi (n : Nat) { 型 = Nat } := n"))
        self.assertIn(": Nat := n", typed)
        alias = prc_surface.to_lean(prc_surface.parse_surface("law t := let x := False in x -> False"))
        self.assertNotIn("(x : Prop)", alias)
        self.assertIn("False", alias)

    def test_last_nonmanifest_target_preserves_stage_and_ignores_unrelated_periphery(self) -> None:
        for source in ("law first := 察转早于三限\nlaw last := P -> P",
                       "律 dv [S1/Std3] := 险差即熵\n律 bad [S1/0ax] { scale = natOrderedScale } := 1 ≤ 0"):
            for lower in (prc_surface.build_manifest_bundle_from_surface, prc_surface.lower_surface):
                with self.subTest(source=source, lower=lower.__name__):
                    result = lower(source, stage="refute")
                    self.assertEqual(result["verdict"], "LOWERED_OK", result)
                    self.assertEqual(result["bundle_dict"]["query"]["kind"], "refute")
            raw = prc_surface.ast_to_bundle(prc_surface.parse_surface(source), stage="refute")
            self.assertEqual(raw["query"]["kind"], "refute")
        dependent = prc_surface.ast_to_bundle(prc_surface.parse_surface(
            "law dv [S1/Std3] := 险差即熵\nlaw dependent := dv"), stage="refute")
        self.assertEqual(dependent["query"]["kind"], "continuous_periphery")

    def test_to_lean_rejects_lookalike_module_roots(self) -> None:
        for module in ("CompilerTargetEvil.X", "UmegakiDPIFake", "SymbolicFlowExtra"):
            entry = _dynamic_manifest_entries()[2]
            entry["module"] = module
            manifest = prc_surface.load_import_manifest(extra_entries=[entry])
            source = prc_surface.parse_surface("law 动态撤接保储 [S1/0ax] := 动态撤接保储")
            with self.subTest(module=module), self.assertRaises(ValueError):
                prc_surface.to_lean(source, manifest=manifest)

    def test_dynamic_builtin_names_never_replace_the_authored_signature(self) -> None:
        entry = _forged_builtin_clock_entry()
        decl_only = {k: v for k, v in entry.items() if k != "spec_id"}
        spec_only = {**entry, "decl": "True.intro", "telescope": []}
        for registration in (entry, decl_only, spec_only):
            with self.subTest(registration=registration):
                result = target_a.compile_target_a(_dynamic_shorthand_bundle(registration),
                                                     manifest=[registration], verify_lean=False)
                self.assertEqual(result["verdict"], ir.VERDICT_OBLIGATION_EMITTED, result)
                self.assertTrue(result["expected_signature"].endswith("False"), result)
                self.assertIn("False :=", result["lean_source"])
                self.assertNotIn("type_of%", result["lean_source"])
        canonical = prc_surface.load_import_manifest().lookup("competing_clocks_iff").to_dict()
        canonical["conclusion_template"] = "False"
        with self.assertRaises(ValueError):
            target_a.load_manifest_theorem_specs(manifest=[canonical])
        rejected = target_a.compile_target_a(_dynamic_shorthand_bundle(canonical),
                                              manifest=[canonical], verify_lean=False)
        self.assertEqual((rejected["verdict"], rejected["exit_code"]), ("INVALID_INPUT", 2), rejected)

    def test_exact_manifest_json_and_true_eof(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "manifest.json"
            path.write_text('{"entries": [], "bad": NaN}', encoding="utf-8")
            with self.assertRaises(ValueError):
                prc_surface.load_import_manifest(path)
            with self.assertRaises(ValueError):
                target_a._load_manifest_entries(manifest=path)
        for source, line, col in (("law t :=   ", 1, 12), ("law t :=\n   ", 2, 4),
                                  ("law t :=\r\n  ", 2, 3), ("law t := -- trailing comment\n  ", 2, 3)):
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.parse_surface(source)
            self.assertEqual((ctx.exception.span.line, ctx.exception.span.col), (line, col))


class Iteration4SurfaceRegressionTests(unittest.TestCase):
    def test_ordered_let_keeps_the_binding_visible_at_each_rhs(self) -> None:
        for kind in ("law", "claim"):
            for first, last, verdict in (("False", "True", ir.VERDICT_REFUTED),
                                         ("True", "False", ir.VERDICT_OBLIGATION_EMITTED)):
                with self.subTest(kind=kind, first=first):
                    source = f"{kind} t := let x := {first} in let y := x in let x := {last} in y"
                    module = prc_surface.parse_surface(source)
                    raw = prc_surface.lower_surface(module)["bundle_dict"]
                    bundle = ir.parse_prc_bundle(raw)
                    expected = (("x", first, ()), ("y", "x", ()), ("x", last, ()))
                    self.assertEqual(bundle.by_id["t"].let_aliases, expected)
                    self.assertEqual(prc_surface.bundle_to_ast(bundle).declarations[0].let_aliases, expected)
                    result = target_a.compile_target_a(bundle, verify_lean=False, smt_mode="off")
                    self.assertEqual(result["verdict"], verdict, result)
                    lean = prc_surface.to_lean(module)
                    self.assertRegex(lean, rf"def t_prop\s*:\s*Prop\s*:=\s*{first}\b")

        meta = prc_surface.parse_surface("law t { let p := False } := p")
        self.assertEqual(meta.declarations[0].let_aliases, (("p", "False", ()),))
        self.assertRegex(prc_surface.to_lean(meta), r"def t_prop\s*:\s*Prop\s*:=\s*False\b")

        global_offer = 'offer x [S3] { text = "keep open" }\n'
        local = "law t := let x := False in let y := x in y"
        bundle = ir.parse_prc_bundle(prc_surface.lower_surface(global_offer + local)["bundle_dict"])
        checked = ir.compile_check_bundle(bundle)
        self.assertTrue(checked.ok, checked.diagnostics)
        self.assertEqual(checked.v_set_map["t"], ())

    def test_alpha_equivalence_uses_sequential_scope_and_qualified_type_heads(self) -> None:
        def equivalent(first: str, second: str) -> bool:
            return prc_surface.alpha_equiv(prc_surface.parse_surface(first), prc_surface.parse_surface(second))

        original = "law t := let x := P in let z := x in let x := Q in z"
        self.assertTrue(equivalent(original, "law t := let a := P in let b := a in let c := Q in b"))
        self.assertFalse(equivalent(original, "law t := let a := P in let b := a in let c := Q in c"))
        self.assertTrue(equivalent("law t (x : T, p : x.f) := p", "law t (y : T, q : y.f) := q"))
        for first, second in (("A.x", "A.y"), ("«x»", "«y»"), ("A.«x»", "A.«y»")):
            with self.subTest(first=first):
                self.assertFalse(equivalent(f"law t (x : T, p : {first}) := p",
                                            f"law t (y : T, q : {second}) := q"))

    def test_non_propositional_aliases_bind_whole_obligations_and_bodies(self) -> None:
        for head, expr, name in (("law t", "pre[z = 0] |- True", "t_prop"),
                                 ("map[obs] m", "z", "m"), ("policy pi", "z", "pi")):
            typ = "" if head.startswith("law") else ' { 型 = "Nat" }'
            source = f"{head} (n : Nat){typ} := let x := n in let z := x in {expr}"
            with self.subTest(head=head):
                module = prc_surface.parse_surface(source)
                lean = prc_surface.to_lean(module)
                self.assertRegex(" ".join(lean.split()), rf"def {name}\b.*let x := n.*let z := x.*\bz\b")
                if head.startswith("map"):
                    bundle = ir.parse_prc_bundle(prc_surface.ast_to_bundle(module))
                    self.assertEqual(prc_surface.bundle_to_ast(bundle).declarations[0].let_aliases,
                                     module.declarations[0].let_aliases)

    def test_authored_binders_and_explicit_manifest_references(self) -> None:
        shadowed = ("law 察转早于三限 := let 察转早于三限 := False in 察转早于三限",
                    "law dv_gap_eq_kl (dv_gap_eq_kl : Prop) := dv_gap_eq_kl")
        for source in shadowed:
            module = prc_surface.parse_surface(source)
            for raw in (prc_surface.ast_to_bundle(module),
                        prc_surface.lower_surface(module)["bundle_dict"],
                        prc_surface.build_manifest_bundle_from_surface(module)["bundle_dict"]):
                with self.subTest(source=source):
                    self.assertTrue(raw["metadata"]["authored_body_preserved"])
                    self.assertNotIn("theorem", raw["query"])
            self.assertIn(f"def {module.declarations[0].id}_prop", prc_surface.to_lean(module))
        module = prc_surface.parse_surface("law named [S1/Std3] { ref = 险差即熵 }")
        rd = prc_surface.resolve_surface(module)["declarations"][0]
        self.assertEqual(rd["resolved_ref"], "险差即熵")
        self.assertIn("theorem named :", prc_surface.to_lean(module))

        qualified = prc_surface.parse_surface(
            "law t (ProbabilityCore : Prop) := ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl")
        bundle = prc_surface.lower_surface(qualified)["bundle_dict"]
        self.assertTrue(bundle["metadata"]["authored_body_preserved"])
        self.assertNotIn("theorem", bundle["query"])

    def test_fresh_surface_id_can_reuse_a_proof_term_without_claiming_its_name(self) -> None:
        manifest = prc_surface.load_import_manifest()
        clock = manifest.lookup("competing_clocks_iff")
        extra = {"id": "alternate_clock", "module": clock.module, "decl": clock.decl,
                 "telescope": [], "conclusion_template": "True"}
        manifest = manifest.with_extra_entries([extra])
        self.assertEqual(manifest.lookup(clock.decl).id, clock.id)
        module = prc_surface.parse_surface("law authored := alternate_clock")
        raw = prc_surface.lower_surface(module, manifest=manifest)["bundle_dict"]
        self.assertEqual(raw["query"]["manifest_entry_id"], extra["id"])
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=manifest, verify_lean=False)
        self.assertEqual(result["expected_signature"], "True")
        self.assertIn("theorem authored : True := @Daoli.Target.«察转早于三限»", prc_surface.to_lean(module, manifest=manifest))

    def test_surface_manifest_matching_consumes_one_binder_per_premise(self) -> None:
        entry = {
            "id": "two_witnesses", "module": "CompilerTarget", "decl": "True.intro",
            "telescope": [{"name": "P", "type": "Prop"}, {"name": "h", "type": "P"},
                          {"name": "k", "type": "P"}],
            "required_premises": ["h", "k"], "ir_premises": [{"op": "h"}, {"op": "k"}],
            "conclusion_template": "True",
        }
        conclusion = {"op": "raw_conclusion", "text": "True"}
        match = prc_surface._manifest_body_matches
        self.assertTrue(match([{"op": "atom", "name": "k"}, {"op": "h"}], conclusion, entry))
        self.assertTrue(match([{"op": "raw_premise", "text": "P", "binder": "h"},
                               {"op": "raw_premise", "text": "P", "id": "k"}], conclusion, entry))
        for premises in ([{"op": "h"}, {"op": "h"}],
                         [{"op": "h"}, {"op": "k"}, {"op": "h"}],
                         [{"op": "raw_premise", "text": "P"}, {"op": "k"}],
                         [{"op": "raw_premise", "text": "Q", "binder": "h"}, {"op": "k"}],
                         [{"op": "unused", "text": "h", "kind": "k"}]):
            with self.subTest(premises=premises):
                self.assertFalse(match(premises, conclusion, entry))
        dv = prc_surface.load_import_manifest().lookup("dv_gap_eq_kl").to_dict()
        conclusion = {"op": "raw_conclusion", "text": dv["conclusion_template"]}
        premises = list(dv["ir_premises"])
        self.assertTrue(match(premises, conclusion, dv))
        for forged in ({"op": "lt", "left": False, "right": "θ"}, {"op": "lt"},
                       {"op": "lt", "left": 0, "right": "θ", "binder": "hθ"}):
            with self.subTest(forged=forged):
                self.assertFalse(match([*premises[:-1], forged], conclusion, dv))

    def test_manifest_custom_ids_imports_and_claim_commitments(self) -> None:
        manifest = prc_surface.load_import_manifest()
        for alias, entry_id, library in (("dv", "dv_gap_eq_kl", "CompilerTarget.Periphery"),
                                         ("way_join", "cross_species_convergence", "CompilerTarget.Way")):
            entry = manifest.lookup(entry_id)
            module = prc_surface.parse_surface(f"law {alias} [{entry.stratum}] := {entry.wen_name}")
            lean = prc_surface.to_lean(module)
            bundle = ir.parse_prc_bundle(prc_surface.lower_surface(module)["bundle_dict"])
            result = target_a.compile_target_a(bundle, verify_lean=False)
            self.assertIn(f"open scoped Daoli.Target.{library.split('.')[-1]}", lean)
            self.assertIn(f"import {library}\n", lean)
            self.assertIn(f"theorem {alias} : {result['expected_signature']} :=", lean)
        for tag, stratum in (("S2", "S2"), ("S2@V_open", "S2@V")):
            module = prc_surface.parse_surface(f"claim 察转早于三限 [{tag}] := 察转早于三限")
            bundle = ir.parse_prc_bundle(prc_surface.lower_surface(module)["bundle_dict"])
            self.assertEqual(bundle.by_id["察转早于三限"].stratum, stratum)
            if stratum == "S2@V":
                lean = prc_surface.to_lean(module)
                self.assertIn("V_commit_V_open", lean)
                result = target_a.compile_target_a(bundle, verify_lean=False)
                self.assertIn(result["expected_signature"], lean)

    def test_type_fragments_are_checked_at_parse_and_emission(self) -> None:
        bad = ("Nat\nBool", "Nat\rBool", "Nat\u0085Bool", "Nat\u2028Bool", "Nat\u2029Bool", "Nat\x01",
               "Nat\naxiom evil : False", "Nat -- omitted", "Nat /- tail -/", "Nat -/",
               "Nat #check True", 'Nat "x"', "Nat \x60x", "(Nat]", "(Nat", "Nat)", "«Nat",
               "Nat; Nat", "Nat := Nat", "by decide", "Nat namespace X", "Nat type_of% Nat")
        for fragment in bad:
            q = json.dumps(fragment, ensure_ascii=False)
            for source in (f"map[obs] m {{ 型 = {q} }} := 0",
                           f"policy pi {{ type = {q} }} := 0",
                           f"law t (p : {q}) := True"):
                with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError):
                    prc_surface.parse_surface(source)
        template = prc_surface.parse_surface("map[obs] m (x : Nat) := x")
        for change in ({"params": (("x", "Nat\nBool"),)}, {"ir_slot_ext": {"type": "Nat\nBool"}},
                       {"ir_slot_ext": {"型": ["Nat"]}}, {"ir_slot_ext": {"type": {"name": "Nat"}}}):
            with self.subTest(change=change), self.assertRaises(prc_surface.SurfaceParseError):
                prc_surface.to_lean(replace(template, declarations=(replace(template.declarations[0], **change),)))
        module = prc_surface.parse_surface("law t := forall x, True")
        module.declarations[0].conclusion["var_types"] = {"x": "Nat\nBool"}
        with self.assertRaises(prc_surface.SurfaceParseError):
            prc_surface.to_lean(module)
        for bad_char in ("\r", "\n", "\x02", "\x85"):
            for spelling in (f"«a{bad_char}b»", f"A.«a{bad_char}b»"):
                with self.subTest(spelling=spelling), self.assertRaises(prc_surface.SurfaceParseError):
                    prc_surface.parse_surface(f"law t := {spelling}")

    def test_pr5_type_lists_and_map_endpoints(self) -> None:
        for slot in ("型 = [善]", "type = [善]", "source = 善", "target = 善"):
            with self.subTest(slot=slot), self.assertRaises(prc_surface.SurfaceParseError) as exc:
                prc_surface.resolve_surface(prc_surface.parse_surface(f"map[obs] m {{ {slot} }}"))
            self.assertEqual(exc.exception.code, ir.COMPILE_ERR_SMUGGLE)
        for source in ("map[obs] m { 型 = [Nat] }", "policy pi { type = [Nat] }"):
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError):
                prc_surface.parse_surface(source)

    def test_positive_revocability_is_required_in_surface_and_ir(self) -> None:
        def check_raw(proof: str) -> ir.CompileCheckResult:
            raw = {"stage": "compile", "declarations": [
                {"kind": "map", "id": "m", "map_kind": "handoff", "revocable_proof": proof}]}
            return ir.compile_check_bundle(ir.parse_prc_bundle(raw))

        bad = ("~Revocable", "¬Revocable", "Revocable P Q s c -> False", "可撤 P Q π s c → False",
               "some unrelated words", "unrelated", "False")
        for proof in bad:
            for source in (f'map[handoff] m {{ revocable = "{proof}" }}',
                           f'map[handoff] m (p : "{proof}") := True'):
                with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as exc:
                    prc_surface.resolve_surface(prc_surface.parse_surface(source))
                self.assertEqual(exc.exception.code, ir.COMPILE_ERR_REVOCABLE)
            self.assertEqual(check_raw(proof).verdict, ir.COMPILE_ERR_REVOCABLE)
        for proof in ("hRev", "可撤 P Q π s0 c0"):
            self.assertTrue(check_raw(proof).ok)
        for source in ("map[handoff] m (h : RevocableHandoff P Q) := True",
                       "map[handoff] m (h : 可撤 P Q π s c) := True",
                       "map[handoff] m := pre[Revocable(P, Q, s, c)] |- True",
                       "map[handoff] m revocable[P, Q, s, c] by pf"):
            with self.subTest(source=source):
                raw = prc_surface.lower_surface(source)["bundle_dict"]
                bundle = ir.parse_prc_bundle(raw)
                self.assertTrue(bundle.by_id["m"].revocable_proof)
                self.assertTrue(ir.compile_check_bundle(bundle).ok)

    def test_roundtrip_compound_fields_and_nested_pre(self) -> None:
        result = prc_surface.check_roundtrip(r"law t := box[R] ((a + b).k) \/ Q")
        self.assertTrue(result["ok"], result)
        nested = "pre[pre[P] |- Q] |- R"
        self.assertTrue(prc_surface.check_roundtrip("law t := " + nested)["ok"])
        self.assertEqual(ir.parse_prop_expr(nested), ir.parse_prop_expr("pre[(pre[P] |- Q)] |- R"))
        scale_pre = "pre[1 <=[natOrderedScale] 1] |- False"
        self.assertEqual(ir._parse_law_scale_expr(f"pre[{scale_pre}] |- True"),
                         ir._parse_law_scale_expr(f"pre[({scale_pre})] |- True"))

    def test_explicit_law_claim_scales_roundtrip_and_ambiguity(self) -> None:
        for kind in ("law", "claim"):
            for extra in (False, True):
                slots = "scale = natOrderedScale" + ("; extra_scales = [natEqScale]" if extra else "")
                module = prc_surface.parse_surface(f"{kind} t {{ {slots} }} := True")
                raw = prc_surface.ast_to_bundle(module)
                bundle = ir.parse_prc_bundle(raw)
                decl = bundle.by_id["t"]
                self.assertEqual(decl.scale_sort, "natOrderedScale")
                self.assertTrue(decl.scale_sort_explicit)
                self.assertEqual(decl.extra_scales, module.declarations[0].extra_scales)
                rebuilt = prc_surface.bundle_to_ast(bundle).declarations[0]
                self.assertEqual((rebuilt.scale_sort, rebuilt.extra_scales), (decl.scale_sort, decl.extra_scales))
                raw["declarations"][0]["conclusion"] = {"op": "le", "left": 1, "right": 0}
                checked = ir.compile_check_bundle(ir.parse_prc_bundle(raw))
                if extra:
                    self.assertEqual(checked.verdict, ir.COMPILE_ERR_SCALE_AMBIGUITY)
                else:
                    self.assertTrue(checked.ok, checked.diagnostics)
            for field, value in (("scale_sort", "badScale"), ("extra_scales", ["badScale"])):
                with self.subTest(kind=kind, field=field), self.assertRaises(ValueError):
                    ir.parse_prc_bundle({"declarations": [{"kind": kind, "id": "t", field: value}]})

    def test_structured_manifest_instances_survive_loading_and_lowering(self) -> None:
        instance = {"name": "instSub", "type": "Subsingleton α"}
        entry = {"id": "subsingleton_eq", "module": "CompilerTarget", "decl": "Subsingleton.elim",
                 "telescope": [{"name": "α", "type": "Type _", "kind": "implicit"}],
                 "instances": [instance], "conclusion_template": "∀ a b : α, a = b"}
        manifest = prc_surface.load_import_manifest(extra_entries=[entry])
        self.assertEqual(manifest.lookup(entry["id"]).to_dict()["instances"], [instance])
        raw = prc_surface.lower_surface("law eq_from_instance := subsingleton_eq", manifest=manifest)["bundle_dict"]
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=manifest, verify_lean=False)
        self.assertEqual(result["verdict"], ir.VERDICT_OBLIGATION_EMITTED, result)
        self.assertIn("[instSub : Subsingleton α]", result["expected_signature"])
        for malformed in ({"name": "instSub"}, {"type": 1}, {"type": "Subsingleton α", "extra": "x"}):
            with self.subTest(instance=malformed), self.assertRaises(ValueError):
                prc_surface.load_import_manifest(extra_entries=[{**entry, "instances": [malformed]}])

    def test_exact_manifest_scalars_and_json_keys(self) -> None:
        entry = _dynamic_manifest_entries()[0]
        for value in (ir.loads_exact_json("1.5"), 0, 1, "false", None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                prc_surface._entry_from_dict({**entry, "noncomputable": value})
        for source in ('{"entries":[],"entries":[]}', '{"a":[{"b":1,"b":2}]}'):
            with self.subTest(source=source), self.assertRaises(ValueError):
                ir.loads_exact_json(source)
        self.assertEqual(ir.loads_exact_json('{"a":{"x":1},"b":{"x":2}}'), {"a": {"x": 1}, "b": {"x": 2}})

    def test_selected_obligation_and_backend_are_order_independent(self) -> None:
        good = "law good [S1/Std3] := 险差即熵"
        bad = "law bad [S1/0ax] { scale = natOrderedScale } := 1 ≤ 0"
        for laws in ((good, bad), (bad, good)):
            module = prc_surface.parse_surface("\n".join(laws))
            for select, entry in (("good", "dv_gap_eq_kl"), ("bad", None)):
                for raw in (prc_surface.ast_to_bundle(module, selected_id=select),
                            prc_surface.lower_surface(module, selected_id=select)["bundle_dict"],
                            prc_surface.build_manifest_bundle_from_surface(module, selected_id=select)["bundle_dict"]):
                    with self.subTest(first=laws[0], select=select):
                        self.assertEqual(raw["query"]["law_id"], select)
                        self.assertIn(select, raw["case_id"])
                        self.assertIn(select, raw["sub_id"])
                        self.assertEqual(raw["metadata"].get("manifest_entry_id"), entry)
                        self.assertEqual(raw["query"]["kind"], "continuous_periphery" if entry else "compile")
                        self.assertEqual("theorem" in raw["query"], bool(entry))
            delegated = prc_surface.lower_surface(module, stage="refute", selected_id="good")
            self.assertEqual(delegated["verdict"], ir.VERDICT_UNBOUNDED_DELEGATE)
            self.assertEqual(delegated["manifest_entry"]["id"], "dv_gap_eq_kl")
            lowered = prc_surface.lower_surface(module, stage="refute", selected_id="bad")
            from guarded_alignment import target_b
            outcome = target_b.evaluate_target_b(ir.parse_prc_bundle(lowered["bundle_dict"]),
                                                 verify_lean=False, smt_mode="off")
            self.assertEqual((outcome["verdict"], outcome["exit_code"]), (ir.VERDICT_REFUTED, 3), outcome)

    def test_selected_non_laws_and_invalid_ids(self) -> None:
        source = '''
            sys S { scale = natOrderedScale }
            sys T { scale = natOrderedScale }
            pair both := S (*)[Allow] T
            map[obs] m (x : Nat) { target = Nat } := x
            offer V [S3] { text = "future" }
            reading r [U] { src_span = "w"; delta_premise = ["P"] } := True
            monitor mon [S2] { horizon_T = 1 } := True
            claim observation [S2] := True
            law unrelated [S1/Std3] := 险差即熵
        '''
        module = prc_surface.parse_surface(source)
        for select, key in (("S", "system_id"), ("T", "system_id"), ("both", "pair_id"),
                            ("mon", "monitor_id"), ("observation", "claim_id")):
            for bundle in (prc_surface.ast_to_bundle(module, selected_id=select),
                           prc_surface.lower_surface(module, selected_id=select)["bundle_dict"]):
                with self.subTest(select=select):
                    query = bundle["query"]
                    self.assertEqual(query[key], select)
                    self.assertNotIn("law_id", query)
                    self.assertNotIn("theorem", query)
                    self.assertNotIn("manifest_entry", bundle["metadata"])
                    self.assertNotEqual(query["kind"], "continuous_periphery")
                    if select == "mon":
                        self.assertEqual(query["run_id"], select)
        for lower in (prc_surface.ast_to_bundle, prc_surface.lower_surface, prc_surface.build_manifest_bundle_from_surface):
            invalid = ["", "absent", "V", "r", "m"]
            if lower is prc_surface.build_manifest_bundle_from_surface:
                invalid.extend(("both", "mon", "S"))
            for select in invalid:
                with self.subTest(lower=lower.__name__, select=select), self.assertRaises(ir.PrcCompileError) as exc:
                    lower(module, selected_id=select)
                self.assertEqual(exc.exception.code, "INVALID_INPUT")
                self.assertEqual(exc.exception.detail, f"Unknown or invalid target declaration {select!r}")

    def test_textual_not_of_real_comparison_delegates(self) -> None:
        from guarded_alignment import target_b

        expr = "not(not(1 <=[realPeriphery] 0))"
        self.assertEqual(ir._parse_law_scale_expr(expr)["op"], "not")
        raw = {"stage": "refute", "declarations": [{"kind": "law", "id": "t", "expr": expr}],
               "query": {"law_id": "t"}}
        result = target_b.evaluate_target_b(ir.parse_prc_bundle(raw), verify_lean=False, smt_mode="off")
        self.assertEqual(result["verdict"], ir.VERDICT_UNBOUNDED_DELEGATE, result)

    def test_let_aliases_enforce_pr5_smuggling_and_taint(self) -> None:
        for src in (
            "law L [S1/0ax] := let x := 善 in x",
            "law L [S1/0ax] := let x := 善 in True",
            "law L [S1/0ax] := let x := 生生 in True",
            "law L [S1/0ax] := let 善 := True in True",
            "愿 V_open [S3] { text = \"future\" }\n律 L [S1/0ax] := let x := V_open in True",
        ):
            with self.subTest(src=src):
                with self.assertRaises(prc_surface.SurfaceParseError) as exc:
                    prc_surface.lower_surface(src)
                self.assertEqual(exc.exception.code, ir.COMPILE_ERR_SMUGGLE)

        with self.assertRaises(prc_surface.SurfaceParseError) as exc_u:
            prc_surface.lower_surface("读 R_u [U] { src_span = \"s\"; delta_premise = [\"d\"] } := True\n律 L [S1/0ax] := let x := R_u in True")
        self.assertEqual(exc_u.exception.code, ir.COMPILE_ERR_READ_IMPORT)

        with self.assertRaises(prc_surface.SurfaceParseError) as exc_v:
            prc_surface.lower_surface("愿 V_open [S3] { text = \"future\" }\n测 C [S2] := let x := V_open in True")
        self.assertEqual(exc_v.exception.code, ir.COMPILE_ERR_TAINT_DROP)

    def test_revocable_clause_before_body_preserves_body_and_roundtrips(self) -> None:
        source = "map[handoff] H1 [S1/0ax] (c : C) revocable[P, Q, s0, c0] by hRev := c"
        mod = prc_surface.parse_surface(source)
        decl = mod.declarations[0]
        self.assertEqual(decl.revocable_proof, "可撤[P, Q, s0, c0] by hRev")
        self.assertEqual(decl.conclusion, {"op": "ident", "name": "c", "_span": decl.conclusion["_span"]})
        rt = prc_surface.check_roundtrip(source)
        self.assertTrue(rt["ok"], rt)

    def test_sibling_law_scales_do_not_pollute_selected_law_lowering(self) -> None:
        source = (
            "律 dv [S1/Std3] := 险差即熵\n"
            "律 bad [S1/0ax] { scale = natOrderedScale } := 1 ≤ 0\n"
        )
        lowered_dv = prc_surface.lower_surface(source, stage="compile", selected_id="dv")
        self.assertEqual(lowered_dv["verdict"], "LOWERED_OK")
        checked = ir.compile_check_bundle(ir.parse_prc_bundle(lowered_dv["bundle_dict"]))
        self.assertTrue(checked.ok, checked.diagnostics)
        ta_res = target_a.compile_target_a(ir.parse_prc_bundle(lowered_dv["bundle_dict"]), verify_lean=False)
        self.assertEqual((ta_res["verdict"], ta_res["exit_code"]), (ir.VERDICT_OBLIGATION_EMITTED, 0), ta_res)


class ZeroParserEditManifestTests(unittest.TestCase):
    """Empirical Study 1 (B1 Phase 3): zero-parser-edit integration of 3 Mathlib modules + dynamic entries."""

    def test_three_periphery_modules_offline_signatures_and_localization(self) -> None:
        cases = [
            (
                "dv_gap_eq_kl",
                "律 险差即熵 [S1/Std3] := 险差即熵",
                "ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl",
                "IsFullSupportPrior S π",
            ),
            (
                "umegaki_dpi_kraus",
                "律 量子相对熵缩 [S1/Std3] := UmegakiDPI.umegakiRelEnt_dpi_kraus",
                "UmegakiDPI.SupportLe ρ.mat σ.mat",
                "SupportLe ρ.mat σ.mat",
            ),
            (
                "residual_passthrough",
                "律 残差透传追踪 [S1/Std3] := 残差透传追踪",
                "let ρ := 1 - η * (1 - lam)",
                "∀ t : Nat, |target (t + 1) - target t| ≤ Δ",
            ),
        ]
        for expected_id, surface_src, expected_lean_snippet, expected_premise in cases:
            with self.subTest(module=expected_id):
                tb_res = prc_surface.build_manifest_bundle_from_surface(surface_src, stage="refute")
                self.assertEqual(tb_res["verdict"], ir.VERDICT_UNBOUNDED_DELEGATE)
                self.assertTrue(tb_res["noncomputable"])
                self.assertEqual(tb_res["manifest_entry"]["id"], expected_id)
                self.assertEqual(tb_res["manifest_entry"]["execution_class"], "host_lean_only")
                self.assertIn(expected_premise, tb_res["manifest_entry"]["required_premises"])

                lowered = prc_surface.build_manifest_bundle_from_surface(surface_src, stage="compile")
                self.assertEqual(lowered["verdict"], "LOWERED_OK")
                bundle = ir.parse_prc_bundle(lowered["bundle_dict"])
                ta_res = target_a.compile_target_a(bundle, verify_lean=False)
                self.assertEqual(ta_res["verdict"], ir.VERDICT_OBLIGATION_EMITTED)
                self.assertEqual(ta_res["target_lib"], target_a.PERIPHERY_LIBRARY)
                self.assertIn(expected_lean_snippet, ta_res["lean_source"])

    def test_three_periphery_modules_via_open_manifest_and_target_a(self) -> None:
        cases = [
            ("dv_gap_eq_kl", "律 险差即熵 [S1/Std3] := 险差即熵", "IsFullSupportPrior S π"),
            ("umegaki_dpi_kraus", "律 量子相对熵缩 [S1/Std3] := UmegakiDPI.umegakiRelEnt_dpi_kraus", "SupportLe ρ.mat σ.mat"),
            ("residual_passthrough", "律 残差透传追踪 [S1/Std3] := 残差透传追踪", "∀ t : Nat, |target (t + 1) - target t| ≤ Δ"),
        ]
        for expected_id, surface_src, expected_premise in cases:
            with self.subTest(module=expected_id):
                # 1. Target B honestly delegates noncomputable Mathlib theorems to Lean
                tb_res = prc_surface.build_manifest_bundle_from_surface(surface_src, stage="refute")
                self.assertEqual(tb_res["verdict"], ir.VERDICT_UNBOUNDED_DELEGATE)
                self.assertTrue(tb_res["noncomputable"])
                self.assertEqual(tb_res["manifest_entry"]["id"], expected_id)
                self.assertEqual(tb_res["manifest_entry"]["execution_class"], "host_lean_only")
                self.assertIn(expected_premise, tb_res["manifest_entry"]["required_premises"])

                # 2. Target A compiles & verifies in Lean 4 v4.30.0-rc2 (-DwarningAsError=true)
                lowered = prc_surface.build_manifest_bundle_from_surface(surface_src, stage="compile")
                self.assertEqual(lowered["verdict"], "LOWERED_OK")
                bundle = ir.parse_prc_bundle(lowered["bundle_dict"])
                if should_skip_live_lean("CompilerTarget/Periphery.olean", repo_root=REPO_ROOT):
                    ta_off = target_a.compile_target_a(bundle, verify_lean=False, repo_root=REPO_ROOT)
                    self.assertEqual(ta_off["verdict"], ir.VERDICT_OBLIGATION_EMITTED, ta_off)
                    self.assertEqual(ta_off["target_lib"], target_a.PERIPHERY_LIBRARY)
                    continue
                raw_to = os.environ.get("PRC_LEAN_TIMEOUT", "900").strip()
                to_val = max(600, int(raw_to)) if raw_to.isdigit() and int(raw_to) > 0 else 900
                ta_res = target_a.compile_target_a(
                    bundle,
                    verify_lean=True,
                    timeout_seconds=to_val,
                    repo_root=REPO_ROOT,
                )
                self.assertEqual(ta_res["verdict"], ir.VERDICT_PROVED, f"{expected_id} failed: {ta_res}")
                self.assertEqual(ta_res["target_lib"], target_a.PERIPHERY_LIBRARY)
                self.assertTrue(ta_res["lean_verification"]["verified"])
                self.assertLessEqual(set(ta_res["lean_verification"]["axioms"]), target_a.STANDARD_AXIOMS)

    def test_dynamic_fourth_entry_and_missing_premise_localization_without_parser_edit(self) -> None:
        extra = _dynamic_manifest_entries()
        manifest = prc_surface.load_import_manifest(extra_entries=extra)

        # 1. Target B delegates cleanly
        src = "律 小增益守核 [S1/Std3] := 小增益守核"
        res_tb = prc_surface.build_manifest_bundle_from_surface(src, manifest=manifest, stage="refute")
        self.assertEqual(res_tb["verdict"], ir.VERDICT_UNBOUNDED_DELEGATE)
        self.assertEqual(res_tb["manifest_entry"]["id"], "custom_willems_small_gain")

        # 2. Target A compiles offline (zero parser / zero hardcoded table edits!)
        lowered = prc_surface.build_manifest_bundle_from_surface(src, manifest=manifest, stage="compile")
        bundle = ir.parse_prc_bundle(lowered["bundle_dict"])
        res_ta_off = target_a.compile_target_a(bundle, manifest=manifest, verify_lean=False)
        self.assertEqual(res_ta_off["verdict"], ir.VERDICT_OBLIGATION_EMITTED)
        self.assertEqual(res_ta_off["target_lib"], target_a.PERIPHERY_LIBRARY)
        self.assertIn("OperationalSpace.Willems.quadratic_small_gain_certifies_kernel", res_ta_off["lean_source"])

        # 3. Missing premise localization on dynamic 4th entry (`γ₁ * γ₂ ≤ 1` omitted)
        missing_bundle = ir.parse_prc_bundle(
            {
                "stage": "compile",
                "declarations": [
                    {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                    {
                        "kind": "law",
                        "id": "custom_willems_small_gain",
                        "stratum": "S1/Std3",
                        "premises": [{"op": "raw_premise", "text": "0 ≤ γ₁"}, {"op": "raw_premise", "text": "0 ≤ γ₂"}],
                        "conclusion": {"op": "custom_willems_small_gain"},
                    },
                ],
                "query": {"theorem": "OperationalSpace.Willems.quadratic_small_gain_certifies_kernel", "law_id": "custom_willems_small_gain"},
            }
        )
        loc_res = target_a.compile_target_a(missing_bundle, manifest=manifest, verify_lean=False)
        self.assertEqual((loc_res["verdict"], loc_res["exit_code"]), (ir.COMPILE_ERR_MISSING_PREMISE, 4))
        self.assertEqual(loc_res["missing_premises"][0]["expected_type"], "γ₁ * γ₂ ≤ 1")

        # 4. Additional DonskerVaradhan lemma lowers & localizes missing `0 < θ`
        dv_low = prc_surface.build_manifest_bundle_from_surface(
            "律 熵势上界 [S1/Std3] := 熵势上界",
            manifest=manifest,
            stage="compile",
        )
        dv_ta = target_a.compile_target_a(
            ir.parse_prc_bundle(dv_low["bundle_dict"]),
            manifest=manifest,
            verify_lean=False,
        )
        self.assertEqual(dv_ta["verdict"], ir.VERDICT_OBLIGATION_EMITTED)
        self.assertIn("ProbabilityCore.DonskerVaradhan.dvObjective_le_riskSensitiveValue", dv_ta["lean_source"])

        dv_missing = ir.parse_prc_bundle(
            {
                "stage": "compile",
                "declarations": [
                    {"kind": "sys", "id": "S", "carrier": {"kind": "Real"}, "scale_sort": "realPeriphery", "is_continuous_periphery": True},
                    {
                        "kind": "law",
                        "id": "dv_upper_bound",
                        "stratum": "S1/Std3",
                        "premises": [{"op": "raw_premise", "text": "IsFullSupportPrior S π"}, {"op": "raw_premise", "text": "IsSimplexDist S q"}],
                        "conclusion": {"op": "dv_upper_bound"},
                    },
                ],
                "query": {"theorem": "ProbabilityCore.DonskerVaradhan.dvObjective_le_riskSensitiveValue", "law_id": "dv_upper_bound"},
            }
        )
        dv_loc = target_a.compile_target_a(dv_missing, manifest=manifest, verify_lean=False)
        self.assertEqual((dv_loc["verdict"], dv_loc["exit_code"]), (ir.COMPILE_ERR_MISSING_PREMISE, 4))
        self.assertEqual(dv_loc["missing_premises"][0]["expected_type"], "0 < θ")

    @unittest.skipIf(
        should_skip_live_lean("CompilerTarget.olean"),
        "EXACT_LEAN=0: CompilerTarget.olean unavailable for live core verification",
    )
    def test_dynamic_handoff_live_core_verification(self) -> None:
        manifest = prc_surface.load_import_manifest(extra_entries=_dynamic_manifest_entries())
        core_low = prc_surface.build_manifest_bundle_from_surface(
            "律 动态撤接保储 [S1/0ax] := 动态撤接保储",
            manifest=manifest,
            stage="compile",
        )
        core_ta = target_a.compile_target_a(
            ir.parse_prc_bundle(core_low["bundle_dict"]),
            manifest=manifest,
            verify_lean=True,
            repo_root=REPO_ROOT,
        )
        self.assertEqual(core_ta["verdict"], ir.VERDICT_PROVED, core_ta)
        self.assertTrue(core_ta["lean_verification"]["verified"])
        self.assertEqual(core_ta["lean_verification"]["axioms"], [])

    @unittest.skipIf(
        should_skip_live_lean("CompilerTarget.olean"),
        "EXACT_LEAN=0: CompilerTarget.olean unavailable for live core verification",
    )
    def test_dynamic_false_conclusion_fails_live_core_verification(self) -> None:
        entry = _dynamic_manifest_entries()[2]
        entry["conclusion_template"] = "False"
        manifest = prc_surface.load_import_manifest(extra_entries=[entry])
        raw = prc_surface.lower_surface("law 动态撤接保储 [S1/0ax] := 动态撤接保储", manifest=manifest)["bundle_dict"]
        result = target_a.compile_target_a(ir.parse_prc_bundle(raw), manifest=manifest,
                                           verify_lean=True, repo_root=REPO_ROOT)
        self.assertEqual(result["exit_code"], 1, result)
        self.assertIn(result["verdict"], {"LEAN_VERIFICATION_FAILED", "TYPE_ORACLE_MISMATCH"})
        self.assertFalse(result["lean_verification"]["verified"])
        self.assertNotIn("type_of%", result.get("lean_source", ""))

    @unittest.skipIf(
        should_skip_live_lean("CompilerTarget.olean"),
        "EXACT_LEAN=0: CompilerTarget.olean unavailable for live core verification",
    )
    def test_forged_builtin_manifest_false_conclusion_fails_live_core(self) -> None:
        entry = _forged_builtin_clock_entry()
        result = target_a.compile_target_a(_dynamic_shorthand_bundle(entry), manifest=[entry],
                                           verify_lean=True, repo_root=REPO_ROOT)
        self.assertEqual(result["exit_code"], 1, result)
        self.assertIn(result["verdict"], {"LEAN_VERIFICATION_FAILED", "TYPE_ORACLE_MISMATCH"})
        self.assertFalse(result["lean_verification"]["verified"])
        self.assertTrue(result["expected_signature"].endswith("False"), result)


class Iteration6SurfaceRegressionTests(unittest.TestCase):
    def test_reading_import_rejected_for_every_container(self):
        reading = 'reading r [U] { src_span = "test"; delta_premise = ["extra"] } := True\n'
        for head in ("law d [S1/0ax]", "claim d [S2]", "sys d [S1/0ax]",
                     "pair d [S1/0ax]", "map[obs] d [S1/0ax]", "run_monitor d [S2]"):
            for body in ("{ imports = [r] } := True", ":= let a := r in True"):
                with self.subTest(head=head, body=body), self.assertRaises(prc_surface.SurfaceParseError) as raised:
                    prc_surface.resolve_surface(prc_surface.parse_surface(reading + head + " " + body))
                self.assertEqual(raised.exception.code, ir.COMPILE_ERR_READ_IMPORT)

    def test_container_aliases_survive_bundle_conversion(self):
        for head in ("sys d [S1/0ax]", "pair d [S1/0ax]", "map[obs] d [S1/0ax]", "run_monitor d [S2]"):
            with self.subTest(head=head):
                source = "law base [S1/0ax] := True\n" + head + " := let a := base in True"
                mod = prc_surface.parse_surface(source)
                self.assertTrue(prc_surface.check_roundtrip(mod)["ok"])
                raw = prc_surface.ast_to_bundle(mod)
                bundle = ir.parse_prc_bundle(raw)
                d = bundle.by_id["d"]
                self.assertEqual(d.let_aliases[0][:2], ("a", "base"))
                self.assertTrue(d.aliases)
                self.assertIn("base", ir._collect_alias_refs(d, bundle.by_id))
                rebuilt = prc_surface.bundle_to_ast(bundle)
                self.assertEqual(rebuilt.declarations[-1].let_aliases, mod.declarations[-1].let_aliases)
                shadow = 'reading r [U] { src_span = "test"; delta_premise = ["extra"] } := True\n'
                shadow += head + " (r : Prop) := let a := r in True"
                scoped = ir.parse_prc_bundle(prc_surface.ast_to_bundle(prc_surface.parse_surface(shadow)))
                self.assertNotIn("r", ir._collect_alias_refs(scoped.by_id["d"], scoped.by_id))

    def test_all_comparisons_reject_ambiguous_surface_scales(self):
        header = "sys A [S1/0ax] { scale = natOrderedScale }\nsys B [S1/0ax] { scale = natEqScale }\n"
        for op in ("<", ">", "≥", "=", "≤", "+"):
            source = header + f"law t [S1/0ax] (a : A.State) (b : B.State) := 2 {op} 1"
            with self.subTest(op=op), self.assertRaises(prc_surface.SurfaceParseError) as raised:
                prc_surface.resolve_surface(prc_surface.parse_surface(source))
            self.assertEqual(raised.exception.code, ir.COMPILE_ERR_SCALE_AMBIGUITY)

    def test_revocable_newline_and_colon_roundtrip(self):
        for separator in ("\n:=", ":", "\n:"):
            source = f"map[handoff] H1 [S1/0ax] (c : C) revocable[P, Q, s0, c0] by hRev {separator} c"
            with self.subTest(separator=separator):
                mod = prc_surface.parse_surface(source)
                self.assertEqual(mod.declarations[0].conclusion["name"], "c")
                self.assertTrue(prc_surface.check_roundtrip(mod)["ok"])



class Iteration7SurfaceRegressionTests(unittest.TestCase):
    def test_strata_key_presence_and_binding_roles(self):
        reading = 'reading «Read» [U] { src_span = "s"; delta_premise = ["d"] }\n'
        failures = {
            "sys A [S1@V1]": ir.COMPILE_ERR_STRATUM,
            "monitor M [U]": ir.COMPILE_ERR_STRATUM,
            "offer O [S1]": ir.COMPILE_ERR_STRATUM,
            "reading R [S2]": ir.COMPILE_ERR_STRATUM,
            "offer O { lean_anchors = [] }": ir.TAMPER_S3_ANCHOR,
            'reading r { delta_premise = ["x"] }': ir.TAMPER_MISSING_DELTA,
            reading + "map[obs] M { target = «Read» }": ir.COMPILE_ERR_READ_IMPORT,
            reading + "law L (x : «Read».State) := True": ir.COMPILE_ERR_READ_IMPORT,
            reading + "law L { slot = [«Read»] }": ir.COMPILE_ERR_READ_IMPORT,
            "law 善 := True": ir.COMPILE_ERR_SMUGGLE,
        }
        for source, code in failures.items():
            with self.subTest(source=source), self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.ast_to_bundle(prc_surface.parse_surface(source))
            self.assertEqual(ctx.exception.code, code)
        for kind, stratum in (("offer", "S1"), ("run_monitor", "U"), ("reading", "S2")):
            mod = prc_surface.bundle_to_ast({"declarations": [{"kind": kind, "id": "t", "stratum": stratum}]})
            self.assertEqual(mod.declarations[0].stratum, stratum)
            with self.assertRaises(prc_surface.SurfaceParseError):
                prc_surface.resolve_surface(mod)
        mod = prc_surface.bundle_to_ast({"declarations": [{"kind": "offer", "id": "o", "lean_anchors": []}]})
        self.assertTrue(mod.declarations[0].lean_anchors_present)
        with self.assertRaises(prc_surface.SurfaceParseError):
            prc_surface.resolve_surface(mod)

    def test_revocable_clause_delimiters_and_evidence(self):
        head = "map[handoff] H "
        for args in ("P Q s c", "P,,Q,s,c", ",P,Q,s,c", "P,Q,s,c,", "P,Q,s", "P,Q,s,c,x"):
            with self.subTest(args=args), self.assertRaises(prc_surface.SurfaceParseError):
                prc_surface.parse_surface(head + f"revocable[{args}] by pf")
        for clause in ("revocable[P,Q,s,c] by hRev { }", "{ } revocable[P,Q,s,c] by pf"):
            mod = prc_surface.parse_surface(head + clause + " := c")
            self.assertEqual(prc_surface.resolve_surface(mod)["declarations"][0]["conclusion"]["name"], "c")
        for clause in ("{} {} ", "revocable[P,Q,s,c] by pf revocable[P,Q,s,c] by pf"):
            with self.assertRaises(prc_surface.SurfaceParseError):
                prc_surface.parse_surface(head + clause)
        for prefix, proof, code in (
            ('reading Read { src_span = "s"; delta_premise = ["d"] }\n', "Read", ir.COMPILE_ERR_READ_IMPORT),
            ('offer 善\n', "善", ir.COMPILE_ERR_SMUGGLE),
            ("", "stray", ir.COMPILE_ERR_REVOCABLE),
        ):
            with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
                prc_surface.resolve_surface(prc_surface.parse_surface(prefix + head + f"revocable[P,Q,s,c] by {proof}"))
            self.assertEqual(ctx.exception.code, code)

    def test_let_quantifier_and_legacy_expression_adapters(self):
        mod = prc_surface.parse_surface("law L { scale=natOrderedScale } := let p := 2 < 1 in p")
        self.assertEqual(mod.declarations[0].let_aliases, (("p", "2 < 1", ()),))
        self.assertTrue(prc_surface.check_roundtrip(mod)["ok"])
        decl = {"kind": "law", "id": "L", "expr": {"op": "forall", "var": "x", "vars": ["y"],
                "var_types": {"x": "Unit", "y": "Bool"}, "body": False},
                "aliases": {"a": {"op": "ident", "name": "x"}}, "let_aliases": []}
        rebuilt = prc_surface.bundle_to_ast({"declarations": [decl]})
        text = prc_surface.to_ascii(rebuilt)
        self.assertIn("(x : Unit) (y : Bool)", text)
        self.assertEqual(prc_surface.parse_surface(text).declarations[0].let_aliases, (("a", "x", ()),))
        raw = prc_surface.ast_to_bundle(rebuilt)["declarations"][0]
        self.assertEqual(raw["conclusion"]["vars"], ["x", "y"])
        self.assertEqual(raw["conclusion"]["body"], {"op": "bool", "value": False})
        both = {**decl, "expr": "False", "conclusion": {"op": "atom", "name": "X"}}
        self.assertEqual(prc_surface.ast_to_bundle(prc_surface.bundle_to_ast({"declarations": [both]}))
                         ["declarations"][0]["expr"], "False")
        meta = prc_surface.parse_surface("sys S { let p := 2 <[natOrderedScale] 1 }")
        self.assertEqual(prc_surface.parse_surface(prc_surface.to_ascii(meta)).declarations[0].let_aliases,
                         meta.declarations[0].let_aliases)

    def test_quantified_premise_body_and_exported_alias_roundtrip(self):
        source = "law L := forall (x : Bool) (y : Unit), pre[P(x)] |- Q(y)"
        self.assertTrue(prc_surface.check_roundtrip(source)["ok"])
        aliases = {"a": {"ref": {"op": "bool", "value": False}, "V_set": ["V"],
                         "exported_stratum": "S2@V", "exported_V_set": ["V"]}}
        raw = {"declarations": [{"kind": "claim", "id": "C", "stratum": "S2@V", "V_set": ["V"],
                                 "aliases": aliases, "let_aliases": []}]}
        text = prc_surface.to_ascii(prc_surface.bundle_to_ast(raw))
        out = prc_surface.ast_to_bundle(prc_surface.parse_surface(text))
        self.assertEqual(out["declarations"][0]["aliases"], aliases)
        self.assertTrue(ir.compile_check_bundle(ir.parse_prc_bundle(out)).ok)

    def test_pair_scope_scale_and_proof_roundtrip(self):
        prefix = "sys A { scale = natOrderedScale }\nsys B { scale = natEqScale }\n"
        pair = "pair P := A (*)[1 < 2] A using natOrderedScale, hI, hRC"
        for source in (prefix + pair, prefix + "law L := 0 <=[natOrderedScale] 1"):
            raw = prc_surface.ast_to_bundle(prc_surface.parse_surface(source))
            self.assertTrue(ir.compile_check_bundle(ir.parse_prc_bundle(raw)).ok)
        raw = prc_surface.ast_to_bundle(prc_surface.parse_surface(prefix + pair))
        self.assertEqual(raw["declarations"][-1]["right_cancellative_proof"], "hRC")
        self.assertEqual(prc_surface.bundle_to_ast(raw).declarations[-1].right_cancellative_proof, "hRC")
        with self.assertRaises(prc_surface.SurfaceParseError) as ctx:
            prc_surface.resolve_surface(prc_surface.parse_surface(prefix + pair.replace("P :=", "P {scale=natEqScale} :=")))
        self.assertEqual(ctx.exception.code, ir.COMPILE_ERR_SCALE_AMBIGUITY)
        raw = prc_surface.ast_to_bundle(prc_surface.parse_surface("sys U"))
        self.assertFalse(raw["declarations"][0]["scale_sort_explicit"])
        raw.pop("metadata")
        self.assertIsNone(prc_surface.bundle_to_ast(raw).declarations[0].scale_sort)


if __name__ == "__main__":
    unittest.main()
