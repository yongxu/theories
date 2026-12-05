"""Unit and integration test suite for CP1 M2 empirical extraction pipeline.

Runs cleanly under `python3 -B -O -m unittest experiments/character-polymorphism/test_character_polymorphism.py -v`
using Python 3.11 stdlib only, zero bare `assert` statements, zero network access,
and zero embedded local absolute paths.
"""

from __future__ import annotations

import ast
import collections
import json
import math
import pathlib
import sys
import unittest

_THIS_DIR = pathlib.Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parent.parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import corpus_loader as cl  # noqa: E402
import extract_polysemy as ep  # noqa: E402


class TestHygieneAndStdlibConstraints(unittest.TestCase):
    """Verify Rule 7 zero local-home path leaks, zero bare asserts, and stdlib-only runtime."""

    def test_zero_bare_asserts_in_python_sources(self) -> None:
        py_files = [
            _THIS_DIR / "corpus_loader.py",
            _THIS_DIR / "extract_polysemy.py",
            _THIS_DIR / "test_character_polymorphism.py",
        ]
        for py_path in py_files:
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=py_path.name)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(
                len(assert_nodes),
                0,
                f"Bare assert found in {py_path.name}; violates -B -O safety rule",
            )

    def test_zero_local_home_path_leaks_across_m2_files(self) -> None:
        forbidden_prefix = "/" + "Users/"
        m2_files = [
            _THIS_DIR / "README.md",
            _THIS_DIR / "corpus_loader.py",
            _THIS_DIR / "sense_annotations.json",
            _THIS_DIR / "extract_polysemy.py",
            _THIS_DIR / "test_character_polymorphism.py",
            _THIS_DIR / "NEON-LOG.md",
            _THIS_DIR / "results" / "polysemy_empirical_results.json",
            _THIS_DIR / "results" / "SUMMARY.md",
        ]
        for path in m2_files:
            if not path.exists():
                continue
            text = path.read_text(encoding="utf-8", errors="ignore")
            self.assertNotIn(forbidden_prefix, text, f"Absolute local-home path leak in {path.name}")

    def test_environment_probe_structure(self) -> None:
        env = cl.probe_environment()
        self.assertIn("python_version", env)
        self.assertIn("third_party_packages", env)
        pkgs = env["third_party_packages"]
        for req in ("numpy", "torch", "transformers", "sklearn", "scipy"):
            self.assertIn(req, pkgs)


class TestCorpusLoaderAndDualScript(unittest.TestCase):
    """Verify cleaning, Traditional->Simplified mapping, and Rule 2 unmapped_yet."""

    def test_clean_mediawiki_and_langconv(self) -> None:
        raw = "{{header|title=傷寒論}}白-{朮}-湯<ref>注釋</ref>[[桂枝|桂枝湯]]==條文=="
        cleaned = cl.clean_mediawiki(raw)
        self.assertIn("白朮湯", cleaned)
        self.assertIn("桂枝湯", cleaned)
        self.assertNotIn("{{", cleaned)
        self.assertNotIn("<ref>", cleaned)

    def test_canonicalize_targets_preserves_mapping(self) -> None:
        raw = "開門見山，別無他念，大哉乾元，貞固幹事。"
        canon = cl.canonicalize_targets(raw)
        self.assertEqual(canon, "开門見山，别無他念，大哉干元，貞固干事。")
        self.assertIn("开", canon)
        self.assertIn("别", canon)
        self.assertEqual(canon.count("干"), 2)
        self.assertNotIn("開", canon)
        self.assertNotIn("別", canon)
        self.assertNotIn("乾", canon)
        self.assertNotIn("幹", canon)

    def test_rule2_unmapped_yet_tagging_on_sparse_stratum(self) -> None:
        docs = [
            cl.CorpusDocument(
                rel_path="synthetic/a.txt",
                domain="classical_philosophy",
                source_group="test",
                raw_text="通通通通通理",
                canonical_text="通通通通通理",
                cjk_count=6,
            ),
            cl.CorpusDocument(
                rel_path="synthetic/b.txt",
                domain="classical_medicine_history",
                source_group="test",
                raw_text="理理",
                canonical_text="理理",
                cjk_count=2,
            ),
        ]
        summary = cl.summarize_corpus(docs, min_domain_count=5)
        st = summary["stratum_status"]
        self.assertEqual(st["通"]["classical_philosophy"]["status"], "eligible")
        self.assertEqual(st["通"]["classical_medicine_history"]["status"], "unmapped_yet")
        self.assertIn("依然未知", str(st["通"]["classical_medicine_history"]["note"]))
        self.assertEqual(st["理"]["classical_medicine_history"]["status"], "unmapped_yet")


class TestMathAndStatsPrimitives(unittest.TestCase):
    """Verify exact pure-stdlib Jacobi SVD, residual geometry, and 330-split stats."""

    def test_jacobi_eigen_symmetric_exactness(self) -> None:
        mat = [
            [4.0, 1.0, -2.0],
            [1.0, 2.0, 0.0],
            [-2.0, 0.0, 3.0],
        ]
        eigvals, eigvecs = ep.jacobi_eigen_symmetric(mat)
        self.assertEqual(len(eigvals), 3)
        self.assertGreaterEqual(eigvals[0], eigvals[1])
        self.assertGreaterEqual(eigvals[1], eigvals[2])
        # Trace invariance
        self.assertAlmostEqual(sum(eigvals), 9.0, places=9)
        # Verify A v = lambda v and orthonormality
        for lam, v in zip(eigvals, eigvecs):
            self.assertAlmostEqual(ep.dense_norm(v), 1.0, places=9)
            av = [sum(mat[i][j] * v[j] for j in range(3)) for i in range(3)]
            for lhs, rhs in zip(av, [lam * x for x in v]):
                self.assertAlmostEqual(lhs, rhs, places=8)
        self.assertAlmostEqual(ep.dense_dot(eigvecs[0], eigvecs[1]), 0.0, places=8)

    def test_residual_geometry_rank1_vs_orthogonal(self) -> None:
        # Perfectly aligned across 4 domains => rho_1 = 1, rho_tilde_1 = 1, pair_cos = 1
        aligned = [{"L1:a": 1.0, "R1:b": 0.5} for _ in range(4)]
        bg = [{"L1:z": 1.0} for _ in range(4)]
        g_align = ep.compute_residual_geometry(aligned, aligned, bg)
        self.assertAlmostEqual(float(g_align["rho_1"]), 1.0, places=6)
        self.assertAlmostEqual(float(g_align["rho_tilde_1"]), 1.0, places=6)
        self.assertAlmostEqual(float(g_align["mean_pairwise_cosine"]), 1.0, places=6)
        self.assertAlmostEqual(float(g_align["lodo_transfer_cosine"]), 1.0, places=6)

        # Mutually orthogonal across 4 domains => rho_1 = 0.25, rho_tilde_1 = 0.0
        ortho = [{f"L1:f{i}": 1.0} for i in range(4)]
        g_ortho = ep.compute_residual_geometry(ortho, ortho, bg)
        self.assertAlmostEqual(float(g_ortho["rho_1"]), 0.25, places=6)
        self.assertAlmostEqual(float(g_ortho["rho_tilde_1"]), 0.0, places=6)
        self.assertAlmostEqual(float(g_ortho["mean_pairwise_cosine"]), 0.0, places=6)

    def test_exact_permutation_330_and_mwu(self) -> None:
        poly = [0.91, 0.88, 0.85, 0.82, 0.80, 0.78, 0.75]
        hom = [0.30, 0.25, 0.20, 0.15]
        res = ep.exact_permutation_and_mwu(poly, hom, direction="greater")
        self.assertEqual(res["exact_splits"], 330)
        self.assertAlmostEqual(float(res["perm_p_one_sided"]), 1.0 / 330.0, places=6)
        self.assertAlmostEqual(float(res["mwu_U"]), 28.0, places=6)
        self.assertAlmostEqual(float(res["mwu_rank_biserial_r"]), 1.0, places=6)
        self.assertAlmostEqual(float(res["mwu_p_one_sided"]), 1.0 / 330.0, places=6)

    def test_spherical_kmeans_determinism(self) -> None:
        vecs = [
            ep.dense_normalize([1.0, 0.1, 0.0]),
            ep.dense_normalize([0.95, 0.05, 0.0]),
            ep.dense_normalize([0.0, 1.0, 0.1]),
            ep.dense_normalize([0.05, 0.95, 0.0]),
            ep.dense_normalize([0.0, 0.05, 1.0]),
            ep.dense_normalize([0.0, 0.1, 0.95]),
        ]
        a1, o1 = ep.spherical_kmeans(vecs, k=3, seed=20261205)
        a2, o2 = ep.spherical_kmeans(vecs, k=3, seed=20261205)
        self.assertEqual(a1, a2)
        self.assertAlmostEqual(o1, o2, places=9)
        self.assertEqual(a1[0], a1[1])
        self.assertEqual(a1[2], a1[3])
        self.assertEqual(a1[4], a1[5])
        self.assertEqual(len(set(a1)), 3)


class TestAnnotationsAndEmpiricalOutputs(unittest.TestCase):
    """Verify grounded sense_annotations.json and produced empirical result files."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.docs, cls.corpus_summary = cl.load_local_corpus(_REPO_ROOT)
        cls.doc_by_rel = {d.rel_path: d for d in cls.docs}
        cls.annotations = json.loads(
            (_THIS_DIR / "sense_annotations.json").read_text(encoding="utf-8")
        )
        cls.results_path = _THIS_DIR / "results" / "polysemy_empirical_results.json"
        cls.summary_path = _THIS_DIR / "results" / "SUMMARY.md"
        cls.results = json.loads(cls.results_path.read_text(encoding="utf-8"))

    def test_annotations_counts_and_verbatim_provenance(self) -> None:
        target_ann = self.annotations["target_characters"]
        self.assertEqual(set(target_ann.keys()), set(cl.TARGET_CHARS))
        total = 0
        for ch in cl.TARGET_CHARS:
            insts = target_ann[ch]["instances"]
            total += len(insts)
            self.assertGreaterEqual(len(insts), 24, f"{ch} has < 24 instances")
            sc = collections.Counter(x["sense_label"] for x in insts)
            self.assertGreaterEqual(len(sc), 3, f"{ch} has < 3 senses")
            for sname, cnt in sc.items():
                self.assertGreaterEqual(cnt, 5, f"{ch}/{sname} has < 5 instances")
            seen_texts = set()
            for inst in insts:
                self.assertNotIn(inst["text"], seen_texts, f"Duplicate snippet in {ch}: {inst['id']}")
                seen_texts.add(inst["text"])
                doc = self.doc_by_rel.get(inst["corpus_file"])
                self.assertIsNotNone(doc, f"Missing corpus file {inst['corpus_file']}")
                self.assertIn(
                    inst["text"],
                    doc.canonical_text,
                    f"Snippet {inst['id']} not verbatim in {inst['corpus_file']}",
                )
        self.assertGreaterEqual(total, 264)

        # Verify 如 boundary probe and failure boundaries
        ru_insts = self.annotations["boundary_probe"]["如"]["instances"]
        self.assertGreaterEqual(len(ru_insts), 24)
        for inst in ru_insts:
            doc = self.doc_by_rel.get(inst["corpus_file"])
            self.assertIsNotNone(doc)
            self.assertIn(inst["text"], doc.canonical_text)

        fbs = self.annotations["failure_boundaries"]
        self.assertGreaterEqual(len(fbs), 10)
        for fb in fbs:
            doc = self.doc_by_rel.get(fb["corpus_file"])
            self.assertIsNotNone(doc)
            self.assertIn(fb["text"], doc.canonical_text)

    def test_results_json_schema_and_all_sections(self) -> None:
        self.assertEqual(self.results["schema"], ep.SCHEMA_VERSION)
        self.assertTrue(self.results["environment"]["stdlib_only_verified"])
        self.assertGreater(self.results["corpus_summary"]["total_cjk_chars"], 3_000_000)

        # Prediction 1 checks
        p1 = self.results["prediction_1"]["targets"]
        self.assertEqual(set(p1.keys()), set(cl.TARGET_CHARS))
        for ch in cl.TARGET_CHARS:
            self.assertEqual(set(p1[ch]["kmeans_by_k"].keys()), {"2", "3", "4", "5"})
            self.assertGreaterEqual(float(p1[ch]["cv5_accuracy"]), 0.0)
            self.assertLessEqual(float(p1[ch]["cv5_accuracy"]), 1.0)
        self.assertEqual(
            set(self.results["prediction_1"]["window_ablation"].keys()),
            {"1", "2", "5", "10"},
        )

        # Prediction 2 checks
        p2 = self.results["prediction_2"]["targets"]
        self.assertEqual(set(p2.keys()), set(cl.TARGET_CHARS))
        for ch in cl.TARGET_CHARS:
            self.assertGreaterEqual(int(p2[ch]["m_domains"]), 3)
            self.assertTrue(math.isfinite(float(p2[ch]["rho_tilde_1"])))
            self.assertTrue(math.isfinite(float(p2[ch]["lodo_transfer_cosine"])))

        # 打 sparse stratum check under Rule 2
        da_unmapped = [d["domain"] for d in p2["打"]["unmapped_yet_domains"]]
        self.assertIn("classical_medicine_history", da_unmapped)
        self.assertIn("classical_poetry_lit", da_unmapped)

        # 干/乾/幹 ablation check
        gan_ab = self.results["confounder_ablations"]["gan_qian_gan_ablation"]
        self.assertEqual(set(gan_ab["raw_variants"].keys()), {"干", "乾", "幹"})

        # Exact 330-split tests check
        for mname, st in self.results["statistical_tests"].items():
            self.assertEqual(st["exact_splits"], 330, f"Wrong splits in {mname}")
            self.assertGreater(float(st["perm_p_one_sided"]), 0.0)
            self.assertLessEqual(float(st["perm_p_one_sided"]), 1.0)

        # SUMMARY.md sanity check
        md = self.summary_path.read_text(encoding="utf-8")
        self.assertIn("Prediction 1", md)
        self.assertIn("Prediction 2", md)
        self.assertIn("unmapped_yet", md)
        self.assertIn("干", md)
        self.assertIn("如", md)
        self.assertNotIn("/" + "Users/", md)


if __name__ == "__main__":
    unittest.main()
