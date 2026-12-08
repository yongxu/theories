#!/usr/bin/env python3
"""Unit and integration tests for `mdl_compressor.py`.

Strictly EXACT_LEAN=0, PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error safe:
- ZERO bare `assert` statements (uses `unittest.TestCase` assertions only)
- ZERO `float` literals
- Includes negative tests for MDL-increasing, ill-typed, and S3-tainted candidates.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import pathlib
import sys
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import mdl_compressor as mc  # noqa: E402


class TestHardInvariants(unittest.TestCase):
    def test_pure_python_no_assert_no_float_no_users_path(self) -> None:
        forbidden_prefix = "/Us" + "ers/"
        for fname in ("mdl_compressor.py", "test_mdl_compressor.py", "MDL-COMPRESSION-REPORT.md"):
            fpath = THIS_DIR / fname
            if fpath.is_file():
                self.assertNotIn(forbidden_prefix, fpath.read_text(encoding="utf-8"))
        src_path = THIS_DIR / "mdl_compressor.py"
        src_text = src_path.read_text(encoding="utf-8")
        tree = ast.parse(src_text)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [
            n
            for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, float)
        ]
        self.assertEqual(asserts, [])
        self.assertEqual(floats, [])

    def test_basis_table_and_frozen_kernel_pinned(self) -> None:
        basis = mc.load_basis_table()
        self.assertEqual(basis.b0_count, 34)
        self.assertEqual(len(basis.glyphs), 34)
        elab, rust_k, stage2, bundle = mc.resolve_wasm_artifacts()
        self.assertTrue(elab.is_file())
        self.assertTrue(rust_k.is_file())
        self.assertTrue(stage2.is_file())
        self.assertTrue(bundle.is_file())
        self.assertEqual(rust_k.stat().st_size, mc.FROZEN_KERNEL_SIZE)


class TestParserAndStructuralMetrics(unittest.TestCase):
    def test_alpha_equivalence_sugar_normalization(self) -> None:
        src_a = "序。\n律 eq_test (A:Type 0) (P:A->命) (x y:A) (q:x=y) (h:P x):P y 证 确 (@同之归.{1,0} A x (函 z _=>P z) h y q)。\n"
        src_b = "序。\n律 eq_alt (B 为 Type 0) (Q 为 由 B 至 命) (a b 为 B) (eq 为 a 同于 b) (ha 为 Q a) 为 Q b 证 确 (@DEq.rec.{1,0} B a (函 w _=>Q w) ha b eq)。\n"
        decls_a, _ = mc.parse_wen_source(src_a)
        decls_b, _ = mc.parse_wen_source(src_b)
        norm_a = [mc.alpha_normalize(d) for d in mc.flatten_module_decls(decls_a)]
        norm_b = [mc.alpha_normalize(d) for d in mc.flatten_module_decls(decls_b)]
        self.assertEqual(len(norm_a), 1)
        self.assertEqual(len(norm_b), 1)
        self.assertEqual(mc.strip_decl_name(norm_a[0]), mc.strip_decl_name(norm_b[0]))

    def test_parse_full_l0_m4_and_salvage_corpus(self) -> None:
        mods = mc.load_corpus_modules()
        self.assertEqual(len(mods), 19)
        l0 = [m for m in mods if m.group == "L0_wen_becoming"]
        m4 = [m for m in mods if m.group == "M4_wen_meta"]
        self.assertEqual(len(l0), 13)
        self.assertEqual(len(m4), 6)
        self.assertGreater(sum(m.metrics.ast_nodes for m in l0), 100000)
        self.assertGreater(sum(m.metrics.ast_nodes for m in m4), 40000)

        l0_dag = mc.count_dag_unique_nodes(d for m in l0 for d in m.norm_decls)
        m4_dag = mc.count_dag_unique_nodes(d for m in m4 for d in m.norm_decls)
        comb_dag = mc.count_dag_unique_nodes(d for m in mods for d in m.norm_decls)
        self.assertLess(comb_dag, l0_dag + m4_dag)

        salvage = mc.load_salvage_wen_core()
        if "w2_素序.wen" in salvage:
            pm = mc.parse_and_measure_file("素序.wen", "WEN7_salvage", salvage["w2_素序.wen"])
            self.assertGreater(pm.metrics.decl_count, 20)
            self.assertGreater(pm.metrics.ast_nodes, pm.metrics.dag_unique_nodes)


class TestStitchAntiUnifier(unittest.TestCase):
    def test_anti_unify_shared_variable_hole(self) -> None:
        t1 = mc.n_node(
            "App",
            "",
            mc.n_node("App", "", mc.n_node("Ident", "R"), mc.n_node("Ident", "x")),
            mc.n_node("Ident", "x"),
        )
        t2 = mc.n_node(
            "App",
            "",
            mc.n_node("App", "", mc.n_node("Ident", "R"), mc.n_node("Ident", "y")),
            mc.n_node("Ident", "y"),
        )
        res = mc.anti_unify(t1, t2, max_holes=4)
        self.assertIsNotNone(res)
        if res is not None:
            tmpl, args_a, args_b = res
            _tot, _non_hole, nholes = mc.template_stats(tmpl)
            self.assertEqual(nholes, 1)
            self.assertEqual(len(args_a), 1)
            self.assertEqual(len(args_b), 1)
            b1 = mc.match_template(tmpl, t1)
            b2 = mc.match_template(tmpl, t2)
            self.assertIsNotNone(b1)
            self.assertIsNotNone(b2)

    def test_free_de_bruijn_var_accounting(self) -> None:
        open_node = mc.n_node(
            "App",
            "",
            mc.n_node("App", "", mc.n_node("PatternHole", "0"), mc.n_node("Var", "#1")),
            mc.n_node("Var", "#0"),
        )
        self.assertEqual(mc.count_free_vars(open_node), 2)
        closed_node = mc.n_node(
            "Lam",
            "E",
            mc.n_node("Ident", "DNat"),
            mc.n_node("Var", "#0"),
        )
        self.assertEqual(mc.count_free_vars(closed_node), 0)


class TestVerifiedLibraryLearner(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.verifier = mc.DualKernelVerifier()

    def test_rejects_mdl_increasing_candidate(self) -> None:
        learner = mc.VerifiedLibraryLearner(self.verifier, b0_count=34)
        dummy_tree = mc.n_node(
            "Def",
            "d|u=0|total",
            mc.n_node("Ident", "DNat"),
            mc.n_node("NatLit", "0"),
        )
        # Valid Wen source, but delta_mdl >= 0 MUST be rejected before or at MDL gate
        cand = mc.CandidateAbstraction(
            cand_id="neg_mdl_non_reducing",
            kind="subexpr_comb",
            source_names=("d",),
            template=dummy_tree,
            num_holes=0,
            match_count=1,
            dict_cost=10,
            corpus_before_nodes=20,
            corpus_after_nodes=15,
            delta_mdl=5,
            wen_def_source="",
            wen_test_source="序。\n律 neg_ok:0 = 0 证 自反。\n",
            convergence_tag="Novel",
        )
        ok, new_roots, dec = learner.evaluate_candidate(cand, [dummy_tree])
        self.assertFalse(ok)
        self.assertIn("MDL gate rejected", dec.reason)
        self.assertEqual(new_roots, [dummy_tree])
        self.assertEqual(len(learner.accepted), 0)

    def test_rejects_kernel_ill_typed_candidate(self) -> None:
        learner = mc.VerifiedLibraryLearner(self.verifier, b0_count=34)
        dummy_tree = mc.n_node(
            "Def",
            "d|u=0|total",
            mc.n_node("Ident", "DNat"),
            mc.n_node("NatLit", "0"),
        )
        # Strictly negative delta_mdl, but proof is ill-typed (0 = 1 by rfl)
        cand = mc.CandidateAbstraction(
            cand_id="neg_ill_typed",
            kind="subexpr_comb",
            source_names=("bad",),
            template=dummy_tree,
            num_holes=0,
            match_count=5,
            dict_cost=4,
            corpus_before_nodes=40,
            corpus_after_nodes=20,
            delta_mdl=-16,
            wen_def_source="",
            wen_test_source="序。\n律 bad_eq:0 = 继 0 证 自反。\n",
            convergence_tag="Novel",
        )
        ok, new_roots, dec = learner.evaluate_candidate(cand, [dummy_tree])
        self.assertFalse(ok)
        self.assertIn("Kernel gate rejected", dec.reason)
        self.assertEqual(new_roots, [dummy_tree])
        self.assertEqual(len(learner.accepted), 0)

    def test_rejects_s3_tainted_candidate(self) -> None:
        learner = mc.VerifiedLibraryLearner(self.verifier, b0_count=34)
        dummy_tree = mc.n_node(
            "Def",
            "d|u=0|total",
            mc.n_node("Ident", "DNat"),
            mc.n_node("NatLit", "0"),
        )
        # Strictly negative delta_mdl, but tries to smuggle S3 offer into S1 theorem
        s3_src = (
            "序。\n"
            "愿 bad_norm : \"normative stance\"。\n"
            "定 @[S3] bad_s3 : 命 曰 固。\n"
            "律 bad_use : bad_s3 证 确 固然。\n"
        )
        cand = mc.CandidateAbstraction(
            cand_id="neg_s3_taint",
            kind="subexpr_comb",
            source_names=("bad_s3",),
            template=dummy_tree,
            num_holes=0,
            match_count=4,
            dict_cost=4,
            corpus_before_nodes=40,
            corpus_after_nodes=20,
            delta_mdl=-16,
            wen_def_source="",
            wen_test_source=s3_src,
            convergence_tag="Novel",
        )
        ok, new_roots, dec = learner.evaluate_candidate(cand, [dummy_tree])
        self.assertFalse(ok)
        self.assertIn("Kernel gate rejected", dec.reason)
        self.assertEqual(len(learner.accepted), 0)

    def test_online_learner_subset_end_to_end(self) -> None:
        root = mc.resolve_repo_root()
        subset_specs = [
            ("验界.wen", "L0_wen_becoming", root / "daoli-wasm" / "wen-becoming" / "验界.wen"),
            ("观盲.wen", "L0_wen_becoming", root / "daoli-wasm" / "wen-becoming" / "观盲.wen"),
            ("对角.wen", "L0_wen_becoming", root / "daoli-wasm" / "wen-becoming" / "对角.wen"),
            ("层次代数.wen", "M4_wen_meta", root / "daoli-wasm" / "wen-meta" / "层次代数.wen"),
        ]
        mods = [
            mc.parse_and_measure_file(nm, grp, p.read_text(encoding="utf-8"))
            for nm, grp, p in subset_specs
        ]
        learner = mc.VerifiedLibraryLearner(self.verifier, b0_count=34)
        res = learner.learn(mods, max_rounds=4)
        before_mdl = int(res["mdl_before"]["total_mdl"])  # type: ignore[index]
        after_mdl = int(res["mdl_after"]["total_mdl"])  # type: ignore[index]
        self.assertLess(after_mdl, before_mdl)
        self.assertGreater(int(res["accepted_count"]), 0)  # type: ignore[arg-type]
        self.assertEqual(res["wen_kernel_bytes"], 194449)
        ratio = Fraction(str(res["compression_ratio_fraction"]))
        self.assertGreater(ratio, Fraction(1, 1))
        for dec in res["decisions"]:  # type: ignore[attr-defined]
            if dec.accepted:
                self.assertLess(dec.delta_mdl, 0)
                self.assertIsNotNone(dec.receipt)
                if dec.receipt is not None:
                    self.assertEqual(dec.receipt.goal_origin, "daoli-goal")
                    self.assertEqual(dec.receipt.stratum, "S1")
                    self.assertTrue(dec.receipt.op2_identical)


if __name__ == "__main__":
    unittest.main()
