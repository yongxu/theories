#!/usr/bin/env python3
"""Adversarial tamper suite for unified `DaoliGrammar` (Row LU1, `-B -O`-safe)."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
BECOMING_DIR = LEAN_ROOT / "becoming"
for _p in (HERE, LEAN_ROOT, BECOMING_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
import check_becoming as core  # noqa: E402
import check_daoli_grammar as cdg  # noqa: E402
import module_checker as mc  # noqa: E402


class DaoliGrammarTamperTests(unittest.TestCase):
    def test_rejects_sorry_token(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "BadSorry.lean"
            bad.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                mc.strict_scan(bad.read_text(encoding="utf-8"), target="BadSorry")

    def test_rejects_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "BadMathlib.lean"
            bad.write_text("import Mathlib.Data.Real.Basic\ntheorem t : True := trivial\n", encoding="utf-8")
            with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                cdg.audit_source_hygiene(bad)

    def test_rejects_meta_escape_token(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "BadMeta.lean"
            bad.write_text("import Init\npartial def loop : Nat := loop\n", encoding="utf-8")
            with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                cdg.audit_source_hygiene(bad)

    def test_rejects_propext_axiom_in_init_only_package(self) -> None:
        with self.assertRaises((SystemExit, ValueError, RuntimeError)):
            mc.require(
                set(["propext"]).issubset(mc.ZERO_AXIOMS),
                "Expected 0-axiom violation for propext",
            )

    def test_rejects_axiom_declaration_and_classical_choice(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "BadAxiom.lean"
            bad.write_text("axiom fake_erasure_ok : True\n", encoding="utf-8")
            with self.assertRaises((SystemExit, ValueError, RuntimeError)):
                mc.strict_scan(bad.read_text(encoding="utf-8"), target="BadAxiom")
        with self.assertRaises((SystemExit, ValueError, RuntimeError)):
            mc.require(
                set(["Classical.choice"]).issubset(mc.ZERO_AXIOMS),
                "Expected 0-axiom violation for Classical.choice",
            )

    def test_plural_classical_grammar_source_hygiene_and_decls(self) -> None:
        src_path = HERE / "DaoliGrammar" / "Empirical" / "PluralClassicalGrammar.lean"
        cdg.audit_source_hygiene(src_path)
        reg, priv = mc.strict_scan_split(
            src_path.read_text(encoding="utf-8"),
            target="DaoliGrammar.Empirical.PluralClassicalGrammar",
        )
        self.assertEqual(priv, [])
        names = {item["name"] for item in reg}
        for req in (
            "CognitiveEmpiricalFoundations.StructuralRelator",
            "CognitiveEmpiricalFoundations.RelatorRole",
            "CognitiveEmpiricalFoundations.slotDisjoint_iff_exactSummary",
            "CognitiveEmpiricalFoundations.relator_erasure_breaks_lossless",
            "CognitiveEmpiricalFoundations.wei_fw2_conflation_leaks",
            "CognitiveEmpiricalFoundations.wei_fw2_split_restores_isolation",
        ):
            self.assertIn(req, names)
        for item in reg:
            bad = sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
            self.assertEqual(bad, [], f"Market words in {item['name']}: {bad}")

    def test_lean_negative_substrate_tamper(self) -> None:
        olean_root = (
            Path(os.environ["BECOMING_OLEAN_ROOT"])
            if os.environ.get("BECOMING_OLEAN_ROOT")
            else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
        )
        if not olean_root.is_dir():
            return
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root)}
        with tempfile.TemporaryDirectory(prefix="dg-lean-tamper-") as td:
            tdir = Path(td)
            pos = tdir / "Pos.lean"
            pos.write_text(
                "import DaoliGrammar.SemiringFieldFiber\n"
                "example : ¬ CognitiveSubstrate.Idempotent CognitiveSubstrate.gf2Field.toValueBase :=\n"
                "  CognitiveSubstrate.idempotent_base_cannot_be_field CognitiveSubstrate.gf2Field\n",
                encoding="utf-8",
            )
            p_pos = subprocess.run([*command, str(pos)], cwd=str(tdir), env=env, text=True, capture_output=True, timeout=120)
            self.assertEqual(p_pos.returncode, 0, p_pos.stdout + p_pos.stderr)

            neg = tdir / "Neg.lean"
            neg.write_text(
                "import DaoliGrammar.SemiringFieldFiber\n"
                "example : CognitiveSubstrate.Idempotent CognitiveSubstrate.gf2Field.toValueBase :=\n"
                "  CognitiveSubstrate.idempotent_base_cannot_be_field CognitiveSubstrate.gf2Field\n",
                encoding="utf-8",
            )
            p_neg = subprocess.run([*command, str(neg)], cwd=str(tdir), env=env, text=True, capture_output=True, timeout=120)
            self.assertNotEqual(p_neg.returncode, 0)
            low = (p_neg.stdout + p_neg.stderr).lower()
            self.assertNotIn("unknown identifier", low)
            self.assertNotIn("unknown constant", low)

    def test_lean_positive_structural_relator_zero_axioms(self) -> None:
        olean_root = (
            Path(os.environ["BECOMING_OLEAN_ROOT"])
            if os.environ.get("BECOMING_OLEAN_ROOT")
            else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
        )
        if not olean_root.is_dir():
            return
        if not (olean_root / "DaoliGrammar" / "Empirical" / "PluralClassicalGrammar.olean").is_file():
            return
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root), "LEAN_NUM_THREADS": "1"}
        with tempfile.TemporaryDirectory(prefix="dg-relator-pos-") as td:
            pos = Path(td) / "PosRelator.lean"
            pos.write_text(
                "import DaoliGrammar.Empirical.PluralClassicalGrammar\n"
                "#print axioms CognitiveEmpiricalFoundations.slotDisjoint_iff_exactSummary\n"
                "#print axioms CognitiveEmpiricalFoundations.relator_erasure_breaks_lossless\n"
                "#print axioms CognitiveEmpiricalFoundations.wei_fw2_conflation_leaks\n"
                "#print axioms CognitiveEmpiricalFoundations.wei_fw2_split_restores_isolation\n",
                encoding="utf-8",
            )
            proc = subprocess.run(
                [*command, "-j1", "-DwarningAsError=true", str(pos)],
                cwd=str(td),
                env=env,
                text=True,
                capture_output=True,
                timeout=120,
            )
            out = proc.stdout + proc.stderr
            self.assertEqual(proc.returncode, 0, out)
            for line in out.splitlines():
                if "depends on axioms:" in line:
                    self.fail(f"Unexpected axiom dependency in PluralClassicalGrammar: {line}")
            matches = re.findall(r"does not depend on any axioms", out)
            self.assertEqual(len(matches), 4, out)

    def test_lean_negative_relator_erasure_and_fw2_tampers(self) -> None:
        olean_root = (
            Path(os.environ["BECOMING_OLEAN_ROOT"])
            if os.environ.get("BECOMING_OLEAN_ROOT")
            else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
        )
        if not olean_root.is_dir():
            return
        if not (olean_root / "DaoliGrammar" / "Empirical" / "PluralClassicalGrammar.olean").is_file():
            return
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root), "LEAN_NUM_THREADS": "1"}
        tampers = {
            "erasure_breaks_lossless_tamper": (
                "import DaoliGrammar.Empirical.PluralClassicalGrammar\n"
                "open CognitiveEmpiricalFoundations\n"
                "example : SlotDisjoint relatorLive erasedRelatorSurface :=\n"
                "  relator_erasure_breaks_lossless.1\n"
            ),
            "wei_conflated_exact_tamper": (
                "import DaoliGrammar.Empirical.PluralClassicalGrammar\n"
                "open CognitiveEmpiricalFoundations\n"
                "example : Becoming.Kernel.Modal.ExactSummary weiLive weiConflatedSummary :=\n"
                "  wei_fw2_conflation_leaks.2.2.2.1\n"
            ),
            "wei_conflated_fw2_entail_tamper": (
                "import DaoliGrammar.Empirical.PluralClassicalGrammar\n"
                "open CognitiveEmpiricalFoundations\n"
                "example (law : WeiSurfaceGlyph × WeiSlot → Bool → Prop)\n"
                "    (hInd : Becoming.Kernel.Modal.ParamIndep law)\n"
                "    (hHold : law (.weiBare, .legacyFiller) true) :\n"
                "    ∀ d' v', law d' v' → v' = true :=\n"
                "  wei_fw2_conflation_leaks.2.2.2.2.2.2 law hInd hHold\n"
            ),
        }
        with tempfile.TemporaryDirectory(prefix="dg-relator-neg-") as td:
            tdir = Path(td)
            for name, src in tampers.items():
                with self.subTest(tamper=name):
                    neg = tdir / f"Tamper_{name}.lean"
                    neg.write_text(src, encoding="utf-8")
                    proc = subprocess.run(
                        [*command, "-j1", str(neg)],
                        cwd=str(tdir),
                        env=env,
                        text=True,
                        capture_output=True,
                        timeout=120,
                    )
                    out = proc.stdout + proc.stderr
                    self.assertNotEqual(proc.returncode, 0, f"Tamper unexpectedly compiled: {name}\n{out}")
                    low = out.lower()
                    self.assertNotIn("unknown identifier", low, out)
                    self.assertNotIn("unknown constant", low, out)
                    self.assertNotIn("does not exist", low, out)
                    self.assertNotIn("object file", low, out)
                    self.assertNotIn("bad import", low, out)
                    self.assertIn("type mismatch", low, out)

    def test_receipt_sha256_integrity_and_zero_axioms(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
        receipt_path = HERE / "daoli-grammar-verification.json"
        if not receipt_path.is_file():
            self.fail(f"Missing DaoliGrammar receipt: {receipt_path}")
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(data.get("status"), "passed")
        self.assertEqual(data.get("axiom_profile"), [])
        self.assertTrue(data.get("python_optimize"))
        src_paths = data.get("source_paths") or {}
        src_hashes = data.get("source_sha256") or {}
        self.assertIn("DaoliGrammar", src_paths)
        for mod, rel in src_paths.items():
            f = LEAN_ROOT / rel
            self.assertTrue(f.is_file(), f"Missing receipt file for {mod}: {rel}")
            actual = hashlib.sha256(f.read_bytes()).hexdigest()
            self.assertEqual(actual, src_hashes.get(mod), f"SHA mismatch on {mod}")
        mods_by_name = {m["module"]: m for m in data.get("modules") or [] if isinstance(m, dict)}
        exec_mod = mods_by_name["DaoliGrammar.FormalChinese.ExecutableContract"]
        ax_deps = exec_mod.get("axiom_dependencies") or {}
        for req_thm in (
            "FormalChineseContract.metaLift_self_ref_rejected",
            "FormalChineseContract.metaLift_inversion_rejected",
            "FormalChineseContract.metaLift_strict_descent_admitted",
        ):
            self.assertIn(req_thm, ax_deps)
            self.assertEqual(ax_deps[req_thm], [], req_thm)
        pcg_mod = mods_by_name["DaoliGrammar.Empirical.PluralClassicalGrammar"]
        pcg_deps = pcg_mod.get("axiom_dependencies") or {}
        for req_thm in (
            "CognitiveEmpiricalFoundations.slotDisjoint_iff_exactSummary",
            "CognitiveEmpiricalFoundations.relator_erasure_breaks_lossless",
            "CognitiveEmpiricalFoundations.wei_fw2_conflation_leaks",
            "CognitiveEmpiricalFoundations.wei_fw2_split_restores_isolation",
        ):
            self.assertIn(req_thm, pcg_deps)
            self.assertEqual(pcg_deps[req_thm], [], req_thm)
        fbr_mod = mods_by_name["DaoliGrammar.FiniteBasisRefinement"]
        fbr_deps = fbr_mod.get("axiom_dependencies") or {}
        for req_thm in (
            "DaoliGrammar.FiniteBasisRefinement.b0_spans_wall3_and_mingen11",
            "DaoliGrammar.FiniteBasisRefinement.translateWall3AST_preserves_evalWall3",
            "DaoliGrammar.FiniteBasisRefinement.b0_pairwise_padoa_minimal",
            "DaoliGrammar.FiniteBasisRefinement.b0_open_world_incompleteness_boundary",
            "DaoliGrammar.FiniteBasisRefinement.false_specificity_detects_empty_meet",
            "DaoliGrammar.FiniteBasisRefinement.no_emergent_split_under_shared_scope",
            "DaoliGrammar.FiniteBasisRefinement.composition_requires_scope_join",
            "DaoliGrammar.FiniteBasisRefinement.safe_omission_sound_and_compresses",
            "DaoliGrammar.FiniteBasisRefinement.binary_collapse_loses_soundness_compression_or_certainty",
            "DaoliGrammar.FiniteBasisRefinement.fiberSplit_refutes_sound_safelyOmitted",
            "DaoliGrammar.FiniteBasisRefinement.underspecified_known_glyphs_require_guidance",
            "DaoliGrammar.FiniteBasisRefinement.situation_shift_elevates_omitted_to_guidance",
            "DaoliGrammar.FiniteBasisRefinement.monotone_guidance_resolution_respects_fw1",
            "DaoliGrammar.FiniteBasisRefinement.unmapped_yet_routes_strictly_to_open_locus",
            "DaoliGrammar.FiniteBasisRefinement.idiom_drift_atomic_rejects_compositional_split",
            "DaoliGrammar.FiniteBasisRefinement.exemplar_tokens_routing_spec",
            "DaoliGrammar.FiniteBasisRefinement.b0_dynamics_never_entails_s3_stance",
        ):
            self.assertIn(req_thm, fbr_deps)
            self.assertEqual(fbr_deps[req_thm], [], req_thm)

    def test_finite_basis_refinement_source_hygiene_and_decls(self) -> None:
        src_path = HERE / "DaoliGrammar" / "FiniteBasisRefinement.lean"
        cdg.audit_source_hygiene(src_path)
        reg, priv = mc.strict_scan_split(
            src_path.read_text(encoding="utf-8"),
            target="DaoliGrammar.FiniteBasisRefinement",
        )
        self.assertEqual(priv, [])
        names = {item["name"] for item in reg}
        for req in (
            "DaoliGrammar.FiniteBasisRefinement.Basis34",
            "DaoliGrammar.FiniteBasisRefinement.B0Term",
            "DaoliGrammar.FiniteBasisRefinement.SpanB0",
            "DaoliGrammar.FiniteBasisRefinement.TriState",
            "DaoliGrammar.FiniteBasisRefinement.SoundState",
            "DaoliGrammar.FiniteBasisRefinement.TriOrder",
            "DaoliGrammar.FiniteBasisRefinement.applyProbe",
            "DaoliGrammar.FiniteBasisRefinement.ScopeGuard",
            "DaoliGrammar.FiniteBasisRefinement.LexRouting",
            "DaoliGrammar.FiniteBasisRefinement.spanB0_rejects_ill_typed_arity",
            "DaoliGrammar.FiniteBasisRefinement.b0_spans_wall3_and_mingen11",
            "DaoliGrammar.FiniteBasisRefinement.translateWall3AST_preserves_evalWall3",
            "DaoliGrammar.FiniteBasisRefinement.b0_pairwise_padoa_minimal",
            "DaoliGrammar.FiniteBasisRefinement.b0_open_world_incompleteness_boundary",
            "DaoliGrammar.FiniteBasisRefinement.no_emergent_split_under_shared_scope",
            "DaoliGrammar.FiniteBasisRefinement.composition_requires_scope_join",
            "DaoliGrammar.FiniteBasisRefinement.safe_omission_sound_and_compresses",
            "DaoliGrammar.FiniteBasisRefinement.binary_collapse_loses_soundness_compression_or_certainty",
            "DaoliGrammar.FiniteBasisRefinement.fiberSplit_refutes_sound_safelyOmitted",
            "DaoliGrammar.FiniteBasisRefinement.underspecified_known_glyphs_require_guidance",
            "DaoliGrammar.FiniteBasisRefinement.situation_shift_elevates_omitted_to_guidance",
            "DaoliGrammar.FiniteBasisRefinement.monotone_guidance_resolution_respects_fw1",
            "DaoliGrammar.FiniteBasisRefinement.unmapped_yet_routes_strictly_to_open_locus",
            "DaoliGrammar.FiniteBasisRefinement.idiom_drift_atomic_rejects_compositional_split",
            "DaoliGrammar.FiniteBasisRefinement.exemplar_tokens_routing_spec",
            "DaoliGrammar.FiniteBasisRefinement.b0_dynamics_never_entails_s3_stance",
        ):
            self.assertIn(req, names)
        for item in reg:
            bad = sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
            self.assertEqual(bad, [], f"Market words in {item['name']}: {bad}")

    def test_lean_positive_finite_basis_refinement_zero_axioms(self) -> None:
        olean_root = (
            Path(os.environ["BECOMING_OLEAN_ROOT"])
            if os.environ.get("BECOMING_OLEAN_ROOT")
            else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
        )
        if not olean_root.is_dir():
            return
        if not (olean_root / "DaoliGrammar" / "FiniteBasisRefinement.olean").is_file():
            return
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root), "LEAN_NUM_THREADS": "1"}
        pos_theorems = (
            "DaoliGrammar.FiniteBasisRefinement.spanB0_rejects_ill_typed_arity",
            "DaoliGrammar.FiniteBasisRefinement.b0_spans_wall3_and_mingen11",
            "DaoliGrammar.FiniteBasisRefinement.translateWall3AST_preserves_evalWall3",
            "DaoliGrammar.FiniteBasisRefinement.b0_pairwise_padoa_minimal",
            "DaoliGrammar.FiniteBasisRefinement.b0_open_world_incompleteness_boundary",
            "DaoliGrammar.FiniteBasisRefinement.no_emergent_split_under_shared_scope",
            "DaoliGrammar.FiniteBasisRefinement.composition_requires_scope_join",
            "DaoliGrammar.FiniteBasisRefinement.safe_omission_sound_and_compresses",
            "DaoliGrammar.FiniteBasisRefinement.binary_collapse_loses_soundness_compression_or_certainty",
            "DaoliGrammar.FiniteBasisRefinement.fiberSplit_refutes_sound_safelyOmitted",
            "DaoliGrammar.FiniteBasisRefinement.underspecified_known_glyphs_require_guidance",
            "DaoliGrammar.FiniteBasisRefinement.situation_shift_elevates_omitted_to_guidance",
            "DaoliGrammar.FiniteBasisRefinement.monotone_guidance_resolution_respects_fw1",
            "DaoliGrammar.FiniteBasisRefinement.unmapped_yet_routes_strictly_to_open_locus",
            "DaoliGrammar.FiniteBasisRefinement.idiom_drift_atomic_rejects_compositional_split",
            "DaoliGrammar.FiniteBasisRefinement.exemplar_tokens_routing_spec",
            "DaoliGrammar.FiniteBasisRefinement.b0_dynamics_never_entails_s3_stance",
        )
        with tempfile.TemporaryDirectory(prefix="dg-fbr-pos-") as td:
            pos = Path(td) / "PosFBR.lean"
            pos.write_text(
                "import DaoliGrammar.FiniteBasisRefinement\n"
                + "".join(f"#print axioms {t}\n" for t in pos_theorems),
                encoding="utf-8",
            )
            proc = subprocess.run(
                [*command, "-j1", "-DwarningAsError=true", str(pos)],
                cwd=str(td),
                env=env,
                text=True,
                capture_output=True,
                timeout=120,
            )
            out = proc.stdout + proc.stderr
            self.assertEqual(proc.returncode, 0, out)
            for line in out.splitlines():
                if "depends on axioms:" in line:
                    self.fail(f"Unexpected axiom dependency in FiniteBasisRefinement: {line}")
            matches = re.findall(r"does not depend on any axioms", out)
            self.assertEqual(len(matches), len(pos_theorems), out)

    def test_lean_negative_finite_basis_refinement_tampers(self) -> None:
        olean_root = (
            Path(os.environ["BECOMING_OLEAN_ROOT"])
            if os.environ.get("BECOMING_OLEAN_ROOT")
            else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
        )
        if not olean_root.is_dir():
            return
        if not (olean_root / "DaoliGrammar" / "FiniteBasisRefinement.olean").is_file():
            return
        command, _, _ = core.resolve_lean(HERE, cdg.TOOLCHAIN, cdg.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root), "LEAN_NUM_THREADS": "1"}
        tampers = {
            "ill_typed_arity_tamper": (
                "import DaoliGrammar.FiniteBasisRefinement\n"
                "open DaoliGrammar.FiniteBasisRefinement\n"
                "example : SpanB0 (.app2 .bBu (.var 0) (.var 1)) :=\n"
                "  spanB0_rejects_ill_typed_arity\n"
            ),
            "single_channel_cert_tamper": (
                "import DaoliGrammar.FiniteBasisRefinement\n"
                "open DaoliGrammar.FiniteBasisRefinement\n"
                "example (cert : (Bool × Bool) → Prop)\n"
                "    (hClosed : Becoming.Kernel.Modal.Closed (fun x y => obsFirstChan x = obsFirstChan y) cert) :\n"
                "    (∀ x, sitRefine clauseGraspFixed clauseMotionSafe x → cert x) ∧\n"
                "    (∀ x, cert x → sitRefine clauseGraspFixed clauseMotionSafe x) :=\n"
                "  composition_requires_scope_join.2.2.2.2.2.1 cert hClosed\n"
            ),
            "tri_zhua_omitted_tamper": (
                "import DaoliGrammar.FiniteBasisRefinement\n"
                "open DaoliGrammar.FiniteBasisRefinement\n"
                "example : SoundState zhuaBareSurface zhuaStable .safelyOmitted :=\n"
                "  underspecified_known_glyphs_require_guidance.2.2.2.2.2.1\n"
            ),
            "unmapped_ru_omitted_tamper": (
                "import DaoliGrammar.FiniteBasisRefinement\n"
                "open DaoliGrammar.FiniteBasisRefinement\n"
                "example : routingToTriState (routeToken ruGlyphClass) = .safelyOmitted :=\n"
                "  (unmapped_yet_routes_strictly_to_open_locus ruGlyphClass rfl).2.1\n"
            ),
            "idiom_split_bypass_tamper": (
                "import DaoliGrammar.FiniteBasisRefinement\n"
                "open DaoliGrammar.FiniteBasisRefinement\n"
                "example : splitCompositeToken dongxiIdiomClass (.prim .bCi 0) (.prim .bBi 0) =\n"
                "    .ok (.prim .bCi 0) (.prim .bBi 0) :=\n"
                "  (idiom_drift_atomic_rejects_compositional_split false (.prim .bCi 0) (.prim .bBi 0)).2.2\n"
            ),
            "s3_entailment_tamper": (
                "import DaoliGrammar.FiniteBasisRefinement\n"
                "open DaoliGrammar.FiniteBasisRefinement\n"
                "example : ∀ d v, b0DynamicalLaw d v → s3TargetOpenFuture d v :=\n"
                "  b0_dynamics_never_entails_s3_stance.2.2\n"
            ),
        }
        with tempfile.TemporaryDirectory(prefix="dg-fbr-neg-") as td:
            tdir = Path(td)
            for name, src in tampers.items():
                with self.subTest(tamper=name):
                    neg = tdir / f"Tamper_{name}.lean"
                    neg.write_text(src, encoding="utf-8")
                    proc = subprocess.run(
                        [*command, "-j1", str(neg)],
                        cwd=str(tdir),
                        env=env,
                        text=True,
                        capture_output=True,
                        timeout=120,
                    )
                    out = proc.stdout + proc.stderr
                    self.assertNotEqual(proc.returncode, 0, f"Tamper unexpectedly compiled: {name}\n{out}")
                    low = out.lower()
                    self.assertNotIn("unknown identifier", low, out)
                    self.assertNotIn("unknown constant", low, out)
                    self.assertNotIn("does not exist", low, out)
                    self.assertNotIn("object file", low, out)
                    self.assertNotIn("bad import", low, out)
                    self.assertIn("type mismatch", low, out)


if __name__ == "__main__":
    unittest.main()
