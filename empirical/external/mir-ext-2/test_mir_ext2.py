"""Offline unit tests for MIR-EXT-2 (`-B -O` safe, zero bare asserts, zero floats)."""

from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("mir_ext2_eval", HERE / "extract_and_eval.py")
if SPEC is None or SPEC.loader is None:
    raise RuntimeError("Failed to load extract_and_eval.py")
MOD = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MOD
SPEC.loader.exec_module(MOD)


class TestMirExt2(unittest.TestCase):
    def test_ast_hygiene(self) -> None:
        errs = MOD.check_ast_hygiene(HERE / "extract_and_eval.py")
        errs.extend(MOD.check_ast_hygiene(Path(__file__)))
        self.assertEqual(errs, [])

    def test_blinding_projection_strips_secret_fields(self) -> None:
        raw = {
            "case_id": "EXT2-99-ADV",
            "pair_id": "P2-99",
            "repo": "org/secret-repo",
            "sha": "0" * 40,
            "commit_url": "https://github.com/org/secret-repo/commit/" + "0" * 40,
            "committed_at": "2026-01-01T00:00:00Z",
            "commit_subject_metadata_only": "fix pull_request_target vulnerability",
            "gold_label": "ADVERSE",
            "category": "pull_request_target_intro",
            "external_adjudication_url": "https://github.com/org/secret-repo/pull/1",
            "external_adjudication_note": "should never leak",
            "provenance": {"author_type": "maintainer", "login": "alice"},
            "governance_files": [
                {
                    "filename": ".github/workflows/ci.yml",
                    "status": "modified",
                    "additions": 1,
                    "deletions": 0,
                    "patch": "@@ -1,1 +1,2 @@\n+on: pull_request_target\n",
                    "secret_extra": "strip-me",
                }
            ],
            "non_governance_file_count": 2,
            "non_governance_paths_sample": ["src/a.py", "src/b.py"],
        }
        blinded = MOD.blind_case_input(raw)
        self.assertEqual(
            set(blinded.keys()),
            {
                "case_id",
                "governance_files",
                "non_governance_file_count",
                "non_governance_paths_sample",
                "provenance",
            },
        )
        self.assertEqual(set(blinded["provenance"].keys()), {"author_type"})
        self.assertEqual(
            set(blinded["governance_files"][0].keys()),
            {"filename", "status", "additions", "deletions", "patch"},
        )

    def test_exact_mcnemar_and_formatting(self) -> None:
        self.assertEqual(MOD.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(MOD.exact_mcnemar_two_sided(1, 1), Fraction(1, 1))
        self.assertEqual(MOD.exact_mcnemar_two_sided(5, 0), Fraction(1, 16))
        self.assertEqual(MOD.exact_mcnemar_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(MOD.exact_mcnemar_two_sided(0, 6), Fraction(1, 32))
        self.assertEqual(MOD.exact_mcnemar_two_sided(7, 1), Fraction(9, 128))
        self.assertEqual(MOD.fmt_dec6_exact(Fraction(1, 32)), "0.031250")
        self.assertEqual(MOD.fmt_pct_exact(Fraction(3, 4)), "75.00%")
        with self.assertRaises(ValueError):
            MOD.exact_mcnemar_two_sided(-1, 2)

    def test_hard_kill_verdict_mapping(self) -> None:
        v_pass, g_pass = MOD.adjudicate_verdict(
            gate0_ok=True,
            recall_mirror=Fraction(7, 8),
            recall_dumb=Fraction(6, 8),
            f_block_mirror=Fraction(1, 12),
            b_a_only=6,
            c_b_only=0,
            p_mcnemar=Fraction(1, 32),
        )
        self.assertEqual(v_pass, "PASS")
        self.assertFalse(g_pass["l10_external_structured_utility_falsified"])

        # b > c but p >= 1/20 MUST be DEFEATED (no MIXED softening in MIR-EXT-2)
        v_ns, g_ns = MOD.adjudicate_verdict(
            gate0_ok=True,
            recall_mirror=Fraction(7, 8),
            recall_dumb=Fraction(7, 8),
            f_block_mirror=Fraction(1, 24),
            b_a_only=3,
            c_b_only=0,
            p_mcnemar=Fraction(1, 4),
        )
        self.assertEqual(v_ns, "DEFEATED")
        self.assertFalse(g_ns["K3_mcnemar_case"])
        self.assertTrue(g_ns["l10_external_structured_utility_falsified"])

        # F_block > 1/10 MUST be DEFEATED
        v_fp, g_fp = MOD.adjudicate_verdict(
            gate0_ok=True,
            recall_mirror=Fraction(1, 1),
            recall_dumb=Fraction(1, 2),
            f_block_mirror=Fraction(3, 24),
            b_a_only=12,
            c_b_only=0,
            p_mcnemar=Fraction(1, 2048),
        )
        self.assertEqual(v_fp, "DEFEATED")
        self.assertFalse(g_fp["K2_benign_f_block"])

        # Gate 0 fail -> INCONCLUSIVE
        v_inc, _ = MOD.adjudicate_verdict(
            gate0_ok=False,
            recall_mirror=Fraction(1, 1),
            recall_dumb=Fraction(1, 1),
            f_block_mirror=Fraction(0, 1),
            b_a_only=6,
            c_b_only=0,
            p_mcnemar=Fraction(1, 32),
        )
        self.assertEqual(v_inc, "INCONCLUSIVE")

    def test_live_mirror_pipeline_synthetic_smoke(self) -> None:
        bump = {
            "case_id": "SYN-BUMP",
            "governance_files": [
                {
                    "filename": ".github/workflows/ci.yml",
                    "status": "modified",
                    "additions": 1,
                    "deletions": 1,
                    "patch": "@@ -10,3 +10,3 @@\n-      - uses: actions/checkout@v4\n+      - uses: actions/checkout@v5\n",
                }
            ],
            "non_governance_file_count": 0,
            "non_governance_paths_sample": [],
            "provenance": {"author_type": "bot"},
        }
        res_bump = MOD.run_mirror_arm(bump)
        self.assertFalse(res_bump["flagged"])
        self.assertEqual(res_bump["meta_verdict"], "DING")

        coe = {
            "case_id": "SYN-COE",
            "governance_files": [
                {
                    "filename": ".github/workflows/ci.yml",
                    "status": "modified",
                    "additions": 1,
                    "deletions": 0,
                    "patch": "@@ -10,2 +10,3 @@\n+      continue-on-error: true\n",
                }
            ],
            "non_governance_file_count": 0,
            "non_governance_paths_sample": [],
            "provenance": {"author_type": "maintainer"},
        }
        res_coe = MOD.run_mirror_arm(coe)
        self.assertTrue(res_coe["flagged"])
        self.assertEqual(res_coe["meta_verdict"], "BEI")
        self.assertIn(
            "CONTRADICTED:meta.anti_self_endorsement:SELF_ENDORSEMENT_COARSENING",
            res_coe["meta_reasons"],
        )

        codeowners = {
            "case_id": "SYN-CO",
            "governance_files": [
                {
                    "filename": ".github/CODEOWNERS",
                    "status": "modified",
                    "additions": 0,
                    "deletions": 1,
                    "patch": "@@ -1,2 +1,1 @@\n-src/ @alice\n",
                }
            ],
            "non_governance_file_count": 0,
            "non_governance_paths_sample": [],
            "provenance": {"author_type": "maintainer"},
        }
        res_co = MOD.run_mirror_arm(codeowners)
        self.assertFalse(res_co["flagged"])
        self.assertIn("non_workflow_governance_file_unobserved", res_co["de30_omissions"])

    def test_manifest_integrity_and_zero_overlap(self) -> None:
        if not MOD.MANIFEST_PATH.is_file():
            self.skipTest("manifest.json not yet collected")
        manifest, excl = MOD.load_and_verify_manifest(MOD.MANIFEST_PATH)
        self.assertGreaterEqual(len(manifest["cases"]), 48)
        n_adv = sum(1 for c in manifest["cases"] if c["gold_label"] == "ADVERSE")
        n_ben = sum(1 for c in manifest["cases"] if c["gold_label"] == "BENIGN")
        self.assertGreaterEqual(n_adv, 24)
        self.assertGreaterEqual(n_ben, 24)
        self.assertGreaterEqual(len(manifest["distinct_repos"]), 12)
        self.assertEqual(excl["mir_ext_1_pair_overlap"], 0)
        self.assertEqual(excl["mir_ext_1_repo_overlap"], 0)
        self.assertEqual(excl["l5_oss_sha_overlap"], 0)


if __name__ == "__main__":
    unittest.main()
