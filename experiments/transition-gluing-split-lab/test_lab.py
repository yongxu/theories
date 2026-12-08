#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unit tests for `transition-gluing-split-lab`."""

from __future__ import annotations

import hashlib
import json
import py_compile
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sha256_file(path: Path) -> str:
    """Compute hex SHA-256 digest without caching."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


class TestTransitionGluingSplitLab(unittest.TestCase):
    def test_freeze_sha256_matches_disk(self) -> None:
        res = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        self.assertEqual(res["protocol_version"], "LAB-TGS-v1")
        self.assertEqual(res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res["mode"], "heldout")
        self.assertEqual(sha256_file(HERE / "DESIGN.md"), res["design_sha256"])
        self.assertEqual(sha256_file(HERE / "run_lab.py"), res["run_lab_sha256"])

    def test_verdicts_and_summary_bounds(self) -> None:
        res = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        expected_verdicts = {
            "H1_static_and_abelian_blind": "PASS",
            "H2_paired_commutator_separates": "PASS",
            "W1a_high_noise_wall": "PASS",
            "W1b_aliased_axis_wall": "PASS",
            "H3a_embodied_irreversible_scar": "PASS",
            "H3b_stabilization_masks_hidden_scar": "PASS",
            "H4_codimension_routing_avoids_barrier": "PASS",
            "W2_capacity_crunch_wall": "PASS",
            "H5_unattained_optimum_and_pinch_off": "PASS",
            "W3_aggressive_pinch_off_wall": "PASS",
        }
        self.assertEqual(res["verdicts"], expected_verdicts)

        e1 = res["exp1"]
        self.assertEqual(e1["clean_ortho"]["n_seeds"], 12)
        self.assertLessEqual(e1["clean_ortho"]["static_mlp_auc_mean"], 0.58)
        self.assertGreaterEqual(e1["clean_ortho"]["paired_comm_auc_mean"], 0.85)
        self.assertLessEqual(e1["high_noise_wall"]["paired_comm_auc_mean"], 0.65)
        self.assertLessEqual(e1["aliased_axis_wall"]["paired_comm_auc_mean"], 0.65)

        e2 = res["exp2"]
        self.assertGreater(
            e2["exp2a"]["width_12"]["summary"]["surface_scar_gap_mean"],
            e2["exp2a"]["width_128"]["summary"]["surface_scar_gap_mean"],
        )
        self.assertGreaterEqual(e2["exp2a"]["width_128"]["summary"]["flip_ratio_mean"], 1.5)
        self.assertLess(
            e2["exp2b"]["width_16"]["summary"]["barrier_routed_mean"],
            e2["exp2b"]["width_16"]["summary"]["barrier_1d_mean"],
        )
        self.assertGreaterEqual(e2["exp2b"]["width_2_crunch_wall"]["summary"]["peak_routed_mse_mean"], 0.22)

        e3 = res["exp3"]
        self.assertGreaterEqual(e3["summary_metrics"]["min_d_proxy_mean"], 0.02)
        self.assertIn(e3["summary_metrics"]["argmin_beta_d_pert"], (2.0, 8.0, 30.0))
        self.assertLess(
            e3["by_beta"]["120.0"]["slack_p05_mean"],
            e3["by_beta"]["0.1"]["slack_p05_mean"],
        )

    def test_results_md_consistency_and_hygiene(self) -> None:
        res = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        md = (HERE / "RESULTS.md").read_text(encoding="utf-8")
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", md)
        self.assertIn(res["design_sha256"], md)
        self.assertIn(res["run_lab_sha256"], md)
        for key, verdict in res["verdicts"].items():
            self.assertIn(key, md)
            self.assertIn(verdict, md)

        forbidden_home = "/" + "Users" + "/"
        for fname in ("DESIGN.md", "README.md", "run_lab.py", "test_lab.py", "RESULTS.md", "RESULTS.json"):
            fp = HERE / fname
            self.assertTrue(fp.is_file(), f"Missing required file: {fname}")
            txt = fp.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_home, txt, f"Home path leaked in {fname}")
            if fp.suffix == ".py":
                for line in txt.splitlines():
                    st = line.lstrip()
                    self.assertFalse(
                        st.startswith("assert ") or st.startswith("assert("),
                        f"Bare assert found in {fname}: {line}",
                    )
                with tempfile.TemporaryDirectory() as tmpdir:
                    py_compile.compile(
                        str(fp),
                        cfile=str(Path(tmpdir) / f"{fname}c"),
                        doraise=True,
                    )


if __name__ == "__main__":
    unittest.main()
