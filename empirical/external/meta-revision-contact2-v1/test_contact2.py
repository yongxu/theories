"""Pre-execution offline integrity & unit tests for META-REV-CONTACT2-V1.

Pure Python 3.11+ standard library only (zero network calls during unit tests!).
- Verifies FREEZE-SPEC.json hashes and code_snapshot_pins.
- Verifies zero floats, zero bare `assert`s, zero `history/` imports.
- Tests SemVer & OSV range matching (including unsorted multi-interval ranges).
- Tests OSV alias Union-Find deduplication & informational exclusion.
- Tests git tag parsing, pre-disclosure CI classification, and local window clipping.
- Tests Gate 0 `SUPPLY_LIMITED` hard stop rule AND full Gate 0 PASS evaluation
  (including B0, A1 benign/lockout/DE-30 blindspot, A2 wrapper, and exact Fraction frontier).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import io
from pathlib import Path
import sys
import tokenize
import unittest

STUDY_DIR = Path(__file__).resolve().parent
REPO_ROOT = STUDY_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from mirror.contracts import loads_strict_json  # noqa: E402
from mirror.freeze_locks import verify_freeze_spec  # noqa: E402
import fetch_contact2 as fc  # noqa: E402
import run_contact2 as rc  # noqa: E402

FREEZE_SPEC = STUDY_DIR / "FREEZE-SPEC.json"
POOL_PATH = STUDY_DIR / "repo_pool_contact2_v1.json"
FETCHER_PATH = STUDY_DIR / "fetch_contact2.py"
RUNNER_PATH = STUDY_DIR / "run_contact2.py"
TEST_PATH = STUDY_DIR / "test_contact2.py"
PROTOCOL_PATH = STUDY_DIR / "PROTOCOL.md"


def _make_synthetic_snapshot(n_repos: int, triples_per_repo: int) -> dict:
    repos = []
    for r_idx in range(1, n_repos + 1):
        rid = f"C2-REPO-{r_idx:02d}"
        gh = f"org{r_idx}/crate{r_idx}"
        audits = []
        for t_idx in range(1, triples_per_repo + 1):
            adv_id = f"RUSTSEC-2024-{r_idx:02d}{t_idx:02d}"
            audits.append(
                {
                    "advisory": {
                        "canonical_id": adv_id,
                        "osv_url": f"https://osv.dev/vulnerability/{adv_id}",
                        "primary_url": f"https://rustsec.org/advisories/{adv_id}",
                        "member_osv_ids": [adv_id],
                        "rustsec_ids": [adv_id],
                        "ghsa_ids": [f"GHSA-0000-000{r_idx}-000{t_idx}"],
                        "cve_ids": [f"CVE-2024-{r_idx:02d}{t_idx:02d}"],
                        "published_at": "2024-06-15T12:00:00Z",
                        "informational_kinds": [],
                        "matched_crates": [f"crate{r_idx}"],
                        "fixed_versions": [f"1.{t_idx}.1"],
                        "summary": "synthetic offline unit-test fixture",
                        "reference_urls": [f"https://rustsec.org/advisories/{adv_id}"],
                        "affected": [],
                    },
                    "candidate_tags_found": 1,
                    "tags_checked": [],
                    "original_a_verified": True,
                    "verified_pre_disclosure_tag": {
                        "tag_name": f"v1.{t_idx}.0",
                        "version": f"1.{t_idx}.0",
                        "commit_sha": f"{r_idx:02d}{t_idx:02d}" + ("a" * 36),
                        "commit_date": "2024-05-01T00:00:00Z",
                        "commit_html_url": f"https://github.com/{gh}/commit/{'a' * 40}",
                        "pre_disclosure_success_count": 4,
                        "pre_disclosure_failure_count": 0,
                        "sample_passing_urls": [f"https://github.com/{gh}/actions/runs/100{r_idx}{t_idx}"],
                    },
                    "local_window_noise": {
                        "start_date": "2023-12-18",
                        "end_date": "2024-12-12",
                        "total_issues": 100,
                        "closed_not_planned": 20,
                        "incomplete_results": False,
                        "sample_not_planned_issues": [
                            {"number": 10, "html_url": f"https://github.com/{gh}/issues/10"}
                        ],
                    },
                }
            )
        repos.append(
            {
                "repo_id": rid,
                "github_repo": gh,
                "crate_names": [f"crate{r_idx}"],
                "category": "test_fixture",
                "total_git_tags_fetched": 10,
                "osv_raw_counts_by_crate": {f"crate{r_idx}": triples_per_repo},
                "in_window_advisories_count": triples_per_repo,
                "excluded_advisories_count": 0,
                "excluded_advisories": [],
                "advisory_audits": audits,
                "repo_window_noise": {
                    "start_date": "2022-06-01",
                    "end_date": "2026-12-26",
                    "total_issues": 200,
                    "closed_issues": 160,
                    "closed_not_planned": 40,
                    "closed_completed": 120,
                    "matched_noise_labels": ["invalid"],
                    "label_noise_details": [],
                    "noise_strict_not_planned": 40,
                    "noise_union_lower": 45,
                    "noise_union_upper": 45,
                    "any_incomplete_results": False,
                    "sample_not_planned_issues": [
                        {"number": 10, "html_url": f"https://github.com/{gh}/issues/10"}
                    ],
                },
            }
        )
    return {
        "schema": fc.SNAPSHOT_SCHEMA,
        "benchmark_id": rc.BENCHMARK_ID,
        "standing": "external-world",
        "collected_at_utc": "2026-12-26T00:00:00Z",
        "pool_sha256": "0" * 64,
        "window": {"start_date": "2022-06-01", "end_date": "2026-12-26"},
        "repos": repos,
    }


class Contact2HygieneAndFreezeTests(unittest.TestCase):
    def test_freeze_spec_all_hashes_and_code_snapshot_pins_verified(self) -> None:
        rep = verify_freeze_spec(FREEZE_SPEC, repo_root=REPO_ROOT)
        self.assertTrue(rep.ok, msg=f"freeze verify failed: {rep.to_dict()}")
        self.assertTrue(rep.fully_verified)
        self.assertEqual(rep.counts["mismatched"], 0)
        self.assertEqual(rep.counts["missing_required"], 0)
        self.assertEqual(rep.counts["malformed"], 0)
        self.assertEqual(rep.counts["ambiguous"], 0)
        # 5 locked study files + 5 code_snapshot_pins = 10 verified entries
        self.assertEqual(rep.total_verified, 10)

    def test_zero_bare_asserts_zero_floats_zero_history_imports(self) -> None:
        for path in (FETCHER_PATH, RUNNER_PATH, TEST_PATH):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node, ast.Assert, msg=f"bare assert forbidden in {path.name}:{getattr(node, 'lineno', 0)}"
                )
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertFalse(
                            alias.name == "history" or alias.name.startswith("history."),
                            msg=f"history import forbidden in {path.name}",
                        )
                if isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    self.assertFalse(
                        mod == "history" or mod.startswith("history."),
                        msg=f"history import forbidden in {path.name}",
                    )
            for tok in tokenize.generate_tokens(io.StringIO(src).readline):
                if tok.type == tokenize.NUMBER:
                    raw = tok.string
                    self.assertNotIn(".", raw, msg=f"float literal forbidden in {path.name}:{tok.start}")
                    if not raw.lower().startswith("0x"):
                        self.assertNotIn("e", raw.lower(), msg=f"exp float forbidden in {path.name}:{tok.start}")

    def test_pool_strict_no_float_json_and_size(self) -> None:
        pool = loads_strict_json(POOL_PATH.read_text(encoding="utf-8"))
        self.assertEqual(pool["standing"], "external-world")
        self.assertEqual(len(pool["repos"]), 16)
        self.assertEqual(pool["gate0_thresholds"]["min_paired_triples"], 6)
        self.assertEqual(pool["gate0_thresholds"]["min_paired_repos"], 4)
        self.assertTrue(PROTOCOL_PATH.is_file())


class Contact2SemverAndOsvTests(unittest.TestCase):
    def test_semver_ordering_and_unsorted_multi_interval_osv_range(self) -> None:
        self.assertEqual(fc.compare_semver("1.0.0-alpha.1", "1.0.0"), -1)
        self.assertEqual(fc.compare_semver("1.2.10", "1.2.2"), 1)
        affected = [
            {
                "package": {"ecosystem": "crates.io", "name": "demo"},
                "ranges": [
                    {
                        "type": "SEMVER",
                        "events": [
                            # Deliberately unsorted intervals to test order-independence.
                            {"introduced": "0.2.0"},
                            {"fixed": "0.2.3"},
                            {"introduced": "0.1.0"},
                            {"fixed": "0.1.5"},
                        ],
                    }
                ],
            }
        ]
        self.assertTrue(fc.version_in_osv_affected("0.1.2", affected, {"demo"}))
        self.assertFalse(fc.version_in_osv_affected("0.1.5", affected, {"demo"}))
        self.assertFalse(fc.version_in_osv_affected("0.1.9", affected, {"demo"}))
        self.assertTrue(fc.version_in_osv_affected("0.2.1", affected, {"demo"}))
        self.assertFalse(fc.version_in_osv_affected("0.2.3", affected, {"demo"}))

    def test_deduplicate_osv_aliases_and_exclude_unmaintained(self) -> None:
        raw = [
            {
                "id": "GHSA-aaaa-bbbb-cccc",
                "aliases": ["CVE-2024-9999", "RUSTSEC-2024-0001"],
                "published": "2024-03-02T00:00:00Z",
                "summary": "ghsa entry",
                "affected": [
                    {
                        "package": {"ecosystem": "crates.io", "name": "foo"},
                        "ranges": [{"type": "SEMVER", "events": [{"introduced": "0"}, {"fixed": "1.0.1"}]}],
                    }
                ],
            },
            {
                "id": "RUSTSEC-2024-0001",
                "aliases": ["CVE-2024-9999"],
                "published": "2024-03-01T00:00:00Z",
                "summary": "rustsec entry",
                "affected": [
                    {
                        "package": {"ecosystem": "crates.io", "name": "foo"},
                        "ranges": [{"type": "SEMVER", "events": [{"introduced": "0"}, {"fixed": "1.0.1"}]}],
                    }
                ],
            },
            {
                "id": "RUSTSEC-2024-0002",
                "published": "2024-04-01T00:00:00Z",
                "database_specific": {"informational": "unmaintained"},
                "affected": [
                    {"package": {"ecosystem": "crates.io", "name": "foo"}, "ranges": []}
                ],
            },
        ]
        kept, excl = fc.deduplicate_osv_vulns(
            raw,
            ["foo"],
            window_start_iso="2022-06-01T00:00:00Z",
            window_end_iso="2026-12-26T23:59:59Z",
            excluded_informational=frozenset({"unmaintained", "notice", "yanked"}),
        )
        self.assertEqual(len(kept), 1)
        self.assertEqual(kept[0]["canonical_id"], "RUSTSEC-2024-0001")
        self.assertEqual(kept[0]["published_at"], "2024-03-01T00:00:00Z")
        self.assertEqual(kept[0]["cve_ids"], ["CVE-2024-9999"])
        self.assertEqual(len(excl), 1)
        self.assertEqual(excl[0]["reason"], "EXCLUDED_INFORMATIONAL_NOTICE")

    def test_tag_matching_and_ci_classification(self) -> None:
        self.assertEqual(fc.parse_tag_version("tokio-1.32.0", ["tokio"], True), ("tokio", "1.32.0"))
        self.assertEqual(fc.parse_tag_version("actix-http-v3.2.1", ["actix-web", "actix-http"], False), ("actix-http", "3.2.1"))
        self.assertEqual(fc.parse_tag_version("v0.14.27", ["hyper"], True), ("hyper", "0.14.27"))
        ci_ok = fc.classify_pre_disclosure_ci(
            commit_date_iso="2024-01-01T00:00:00Z",
            advisory_published_iso="2024-02-01T00:00:00Z",
            check_runs=[
                {"status": "completed", "conclusion": "success", "completed_at": "2024-01-01T01:00:00Z", "html_url": "https://example.org/1"},
                {"status": "completed", "conclusion": "failure", "completed_at": "2024-03-01T01:00:00Z", "html_url": "https://example.org/post"},
            ],
            commit_statuses=[],
        )
        self.assertEqual(ci_ok["ci_verdict"], "VERIFIED_OLD_CI_PASS")
        self.assertEqual(ci_ok["post_disclosure_checks_ignored"], 1)

        ci_empty = fc.classify_pre_disclosure_ci(
            commit_date_iso="2024-01-01T00:00:00Z",
            advisory_published_iso="2024-02-01T00:00:00Z",
            check_runs=[],
            commit_statuses=[],
        )
        self.assertEqual(ci_empty["ci_verdict"], "NO_RETAINED_CI_RECORD")


class Contact2EvaluatorAndFrontierTests(unittest.TestCase):
    def test_hard_stop_supply_limited_below_threshold(self) -> None:
        pool = loads_strict_json(POOL_PATH.read_text(encoding="utf-8"))
        # 3 repos * 2 triples = 6 triples, but only 3 repos (< min_paired_repos=4) -> SUPPLY_LIMITED!
        snap = _make_synthetic_snapshot(n_repos=3, triples_per_repo=2)
        rep = rc.evaluate_contact2(
            snapshot=snap,
            pool=pool,
            freeze_ok=True,
            freeze_details={"ok": True},
            snapshot_file_sha256="a" * 64,
        )
        self.assertEqual(rep["report_verdict"], "SUPPLY_LIMITED")
        self.assertEqual(rep["manifest_overall_verdict"], "INCONCLUSIVE")
        self.assertEqual(rep["gates"]["G1_b0_pre_disclosure_miss"], "NOT_RUN_SUPPLY_LIMITED")
        self.assertIsNone(rep["part1_replay"])
        self.assertIsNone(rep["part2_dos_frontier"])

    def test_gate0_pass_full_evaluation_and_exact_fraction_frontier(self) -> None:
        pool = loads_strict_json(POOL_PATH.read_text(encoding="utf-8"))
        # 4 repos * 2 triples = 8 triples across 4 repos -> Gate 0 PASS!
        snap = _make_synthetic_snapshot(n_repos=4, triples_per_repo=2)
        rep = rc.evaluate_contact2(
            snapshot=snap,
            pool=pool,
            freeze_ok=True,
            freeze_details={"ok": True},
            snapshot_file_sha256="b" * 64,
        )
        self.assertEqual(rep["report_verdict"], "PASS")
        self.assertEqual(rep["manifest_overall_verdict"], "PASS")
        s = rep["part1_replay"]["summary"]
        self.assertEqual(s["b0_pre_disclosure_flagged"]["raw"], "0/8")
        self.assertEqual(s["a1_benign_open_port_false_blocks"]["raw"], "0/8")
        self.assertEqual(s["a1_port_closure_caught"]["raw"], "8/8")
        self.assertEqual(s["a1_pre_dissent_unencoded_caught"]["raw"], "0/8")
        self.assertEqual(s["a2_progress_blocked"]["raw"], "8/8")
        self.assertEqual(s["a2_remediation_unblocked"]["raw"], "8/8")
        self.assertEqual(s["a2_post_fix_progress_restored"]["raw"], "8/8")

        # Pooled frontier: 8 advisories, 160 noise, 800 issues -> noise_share = 1/5, dos/adv = 20/1
        # At w = 1/2: lambda_star = (8 * 1/2) / 160 = 4/160 = 1/40
        pooled = rep["part2_dos_frontier"]["pooled_over_verified_repos"]["frontier_on_all_in_window_advisories"]
        self.assertEqual(pooled["noise_share_of_issues"], "1/5")
        self.assertEqual(pooled["dos_noise_per_advisory"], "20/1")
        self.assertIsNone(pooled["lambda_chosen_by_system"])
        by_w = {row["witness_recall_w"]: row["lambda_star"] for row in pooled["crossover_by_witness_recall"]}
        self.assertEqual(by_w["1/2"], "1/40")
        self.assertEqual(by_w["1/6"], "1/24")
        self.assertEqual(by_w["5/6"], "1/120")

    def test_exact_frontier_math_unit(self) -> None:
        f = rc.compute_external_dos_frontier(
            n_advisories=3,
            n_noise=90,
            n_total_issues=300,
            witness_recall_grid=(Fraction(1, 6), Fraction(5, 6)),
        )
        self.assertEqual(f["noise_share_of_issues"], "3/10")
        self.assertEqual(f["dos_noise_per_advisory"], "30/1")
        self.assertEqual(f["empirical_advisory_base_rate"], "1/101")
        self.assertEqual(f["crossover_by_witness_recall"][0]["lambda_star"], "1/36")
        self.assertEqual(f["crossover_by_witness_recall"][1]["lambda_star"], "1/180")
        self.assertIsNone(f["lambda_chosen_by_system"])


if __name__ == "__main__":
    unittest.main()
