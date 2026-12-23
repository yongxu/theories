"""Unit tests for Q14 Route A (Lenski LTEE Ara-3 Cit+ provenance-frozen study).

Pure Python 3.11+ stdlib only; safe under `python3 -B -O` (no bare asserts).
Verifies:
1. Freeze-lock integrity (`mirror.freeze_locks.verify_freeze_spec` & local `--verify-freeze`)
2. Status manifest integrity (`mirror.empirical_status.verify_status_manifest`, zero floats)
3. Determinism / exact reproducibility of `run_evaluation()` against `RESULTS.json`
4. Zero gene-name cherry-picking, zero floats, zero bare asserts, zero `history/` imports (AST + regex)
5. Zero host user home-directory paths and zero retired wording
6. Exact `Fraction` invariants, strict refinement `qNew ⊇ QOld`, and held-out label blindness
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
from pathlib import Path
import re
import sys
import unittest

EXP_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXP_DIR.parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import run_ltee_route_a as ltee  # noqa: E402
from mirror.empirical_status import verify_status_manifest  # noqa: E402
from mirror.freeze_locks import verify_freeze_spec  # noqa: E402


def _reject_float(raw: str) -> None:
    raise ValueError(f"Float literal forbidden: {raw!r}")


class TestLteeRouteA(unittest.TestCase):
    def test_freeze_spec_verified_both_verifiers(self) -> None:
        ok, mismatches, verified_n = ltee.verify_local_freeze()
        self.assertTrue(ok, f"Local freeze check failed: {mismatches}")
        self.assertEqual(verified_n, 158)

        rep = verify_freeze_spec(EXP_DIR / "FREEZE-SPEC.json", repo_root=REPO_ROOT)
        self.assertTrue(rep.ok, f"mirror.freeze_locks failed: {rep.to_dict()}")
        self.assertTrue(rep.fully_verified)
        self.assertEqual(rep.total_verified, 158)

    def test_status_manifest_verified_and_zero_floats(self) -> None:
        res = verify_status_manifest(EXP_DIR / "status.json", repo_root=REPO_ROOT)
        self.assertTrue(res.valid, f"status.json verification failed: {res.detail} ({res.mismatches})")
        self.assertEqual(res.standing, "external-world")
        self.assertEqual(res.overall_verdict, "INCONCLUSIVE")
        self.assertEqual(res.freeze_files_verified, 158)

        for name in ("FREEZE-SPEC.json", "PROVENANCE.json", "RESULTS.json", "status.json"):
            txt = (EXP_DIR / name).read_text(encoding="utf-8")
            parsed = json.loads(txt, parse_float=_reject_float, parse_constant=_reject_float)
            self.assertIsInstance(parsed, dict, f"{name} root must be dict")

    def test_zero_gene_name_cherry_picking_and_ast_hygiene(self) -> None:
        py_path = EXP_DIR / "run_ltee_route_a.py"
        src = py_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_path))

        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, f"Bare assert at line {getattr(node, 'lineno', '?')}")
            if isinstance(node, ast.Constant):
                self.assertFalse(isinstance(node.value, float), f"Float literal at line {node.lineno}")
            if isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float", f"float builtin referenced at line {node.lineno}")
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                mod = getattr(node, "module", "") or ""
                self.assertNotIn("history", mod.split("."))
                for alias in node.names:
                    self.assertNotIn("history", alias.name.split("."))

        # Zero Ara-3 innovation/potentiation gene names anywhere in evaluator source
        forbidden_genes = (
            "citt",
            "dcta",
            "glta",
            "maea",
            "rnk",
            "arcb",
            "yaah",
            "heme",
            "cspc",
            "leua",
            "tolr",
            "nadr",
            "ybal",
            "citg",
        )
        low = src.lower()
        for gene in forbidden_genes:
            self.assertIsNone(
                re.search(rf"\b{gene}\b", low),
                f"Forbidden gene-name token {gene!r} found in run_ltee_route_a.py",
            )

    def test_gd_parser_discards_gene_annotations(self) -> None:
        import tempfile

        tmp_a = EXP_DIR / "data" / "barrick_gd_ara3" / "Anc-_0gen_REL606.gd"
        self.assertTrue(tmp_a.is_file())
        muts = ltee.parse_gd_mutations(tmp_a)
        for tup in muts:
            for field in tup:
                self.assertNotIn("=", field, "key=value annotation leaked into structural mutation tuple")

        # Two synthetic .gd files with identical structural cores but different gene_name= annotations
        # MUST yield identical mutation sets and zero Jaccard distance.
        with tempfile.TemporaryDirectory() as td:
            p1 = Path(td) / "a.gd"
            p2 = Path(td) / "b.gd"
            p1.write_text("#=GENOME_DIFF\t1.0\nSNP\t1\t.\tREL606\t12345\tA\tgene_name=alpha\n", encoding="utf-8")
            p2.write_text("#=GENOME_DIFF\t1.0\nSNP\t1\t.\tREL606\t12345\tA\tgene_name=beta\tproduct=other\n", encoding="utf-8")
            m1 = ltee.parse_gd_mutations(p1)
            m2 = ltee.parse_gd_mutations(p2)
            self.assertEqual(m1, m2)
            self.assertEqual(ltee.exact_jaccard_distance(m1, m2), Fraction(0, 1))

    def test_no_host_paths_or_retired_stop_line_wording(self) -> None:
        mac_prefix = chr(47) + "Users" + chr(47)
        linux_prefix = chr(47) + "home" + chr(47)
        retired_en_1 = "stop" + "-line"
        retired_en_2 = "stop" + " line"
        retired_zh = "\u505c\u673a\u7ebf"
        check_files = [
            "PROTOCOL.md",
            "PROVENANCE.json",
            "FREEZE-SPEC.json",
            "run_ltee_route_a.py",
            "RESULTS.json",
            "RESULTS.md",
            "status.json",
        ]
        for fn in check_files:
            txt = (EXP_DIR / fn).read_text(encoding="utf-8")
            self.assertNotIn(mac_prefix, txt, f"Host macOS path leaked in {fn}")
            self.assertNotIn(linux_prefix, txt, f"Host Linux path leaked in {fn}")
            low = txt.lower()
            self.assertNotIn(retired_en_1, low, f"Retired wording in {fn}")
            self.assertNotIn(retired_en_2, low, f"Retired wording in {fn}")
            self.assertNotIn(retired_zh, txt, f"Retired wording in {fn}")

    def test_strict_refinement_and_exact_fraction_invariants(self) -> None:
        a_muts = frozenset({("SNP", "REL606", "100", "A"), ("DEL", "REL606", "200", "5")})
        b_muts = frozenset({("SNP", "REL606", "100", "A"), ("INS", "REL606", "300", "G")})
        d = ltee.exact_jaccard_distance(a_muts, b_muts)
        self.assertIsInstance(d, Fraction)
        self.assertEqual(d, Fraction(2, 3))
        self.assertEqual(ltee.exact_jaccard_distance(a_muts, a_muts), Fraction(0, 1))
        self.assertEqual(ltee.exact_jaccard_distance(frozenset(), frozenset()), Fraction(0, 1))

        # qNew strict refinement: equality in qNew implies equality in QOld
        q1 = Fraction(15, 10)
        q2 = Fraction(16, 10)
        self.assertNotEqual(ltee.make_qnew_rep(q1, a_muts), ltee.make_qnew_rep(q2, a_muts))
        self.assertNotEqual(ltee.make_qnew_rep(q1, a_muts), ltee.make_qnew_rep(q1, b_muts))

        # Exact one-sided McNemar sanity check: b=2, c=0 -> p = 1/4; b=3, c=0 -> p = 1/8
        m1 = ltee.exact_mcnemar_one_sided([1, 1, 0], [0, 0, 0], [1, 1, 0])
        self.assertEqual(m1["b_new_wins"], 2)
        self.assertEqual(m1["c_old_wins"], 0)
        self.assertEqual(m1["p_one_sided"], "1/4")
        m2 = ltee.exact_mcnemar_one_sided([1, 1, 1], [0, 0, 0], [1, 1, 1])
        self.assertEqual(m2["p_one_sided"], "1/8")

    def test_loo_predictors_never_read_heldout_query_label(self) -> None:
        items = [
            {"qold": Fraction(1, 1), "mutations": frozenset({("SNP", "R", "1", "A")})},
            {"qold": Fraction(1, 1), "mutations": frozenset({("SNP", "R", "1", "A"), ("SNP", "R", "2", "C")})},
            {"qold": Fraction(1, 1), "mutations": frozenset({("SNP", "R", "9", "T")})},
            {"qold": Fraction(1, 1), "mutations": frozenset({("SNP", "R", "9", "T"), ("SNP", "R", "10", "G")})},
        ]
        labels = [1, 1, 0, 0]
        base_qnew = ltee.predict_loo_1nn(items, labels, ltee.distance_qnew)
        base_maj = ltee.predict_loo_majority(items, labels)
        for i in range(len(items)):
            flipped = list(labels)
            flipped[i] = 1 - flipped[i]
            self.assertEqual(
                ltee.predict_loo_1nn(items, flipped, ltee.distance_qnew)[i],
                base_qnew[i],
                f"LOO 1-NN prediction for index {i} depended on held-out label {i}",
            )
            self.assertEqual(
                ltee.predict_loo_majority(items, flipped)[i],
                base_maj[i],
                f"LOO majority prediction for index {i} depended on held-out label {i}",
            )

    def test_exact_reproducibility_against_committed_results(self) -> None:
        committed = json.loads(
            (EXP_DIR / "RESULTS.json").read_text(encoding="utf-8"),
            parse_float=_reject_float,
            parse_constant=_reject_float,
        )
        recomputed = ltee.run_evaluation()
        c_cmp = json.loads(json.dumps(committed, sort_keys=True))
        r_cmp = json.loads(json.dumps(recomputed, sort_keys=True))
        c_cmp.get("freeze_verification", {}).pop("git_state_at_run", None)
        r_cmp.get("freeze_verification", {}).pop("git_state_at_run", None)
        self.assertEqual(c_cmp, r_cmp)
        self.assertEqual(committed["frozen_rule_verdict"], "SUPPLY_LIMITED")
        self.assertEqual(committed["manifest_overall_verdict"], "INCONCLUSIVE")
        self.assertFalse(committed["q14_positive_half_closed"])
        self.assertTrue(committed["refinement_invariant"]["qnew_refines_qold"])
        self.assertEqual(committed["refinement_invariant"]["violations"], 0)


if __name__ == "__main__":
    unittest.main()
