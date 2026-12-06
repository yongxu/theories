#!/usr/bin/env python3
"""Unit tests for confrontation_bench.py and coldread_logger.py (`-O`-safe)."""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parents[2]
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import coldread_logger as logger_mod  # noqa: E402
import confrontation_bench as bench_mod  # noqa: E402


class TestConfrontationBench(unittest.TestCase):
    def setUp(self) -> None:
        self.samples = bench_mod.load_sample_cases()

    def test_sample_cases_present_and_four_cuts_run(self) -> None:
        expected_ids = {
            "mozi_shangtong_vs_wuzhu",
            "madhyamaka_catuskoti_vs_becoming_kernel",
            "ai_oversight_commons_confrontation",
        }
        self.assertEqual(set(self.samples.keys()), expected_ids)
        for cid, case in self.samples.items():
            report = bench_mod.run_four_cuts(case)
            self.assertEqual(report["case_id"], cid)
            self.assertEqual(
                report["overall_certification"],
                "NEVER_CERTIFIED_BY_FINITE_LOGS",
            )
            self.assertEqual(
                report["cut1_model_world"]["certification"],
                "NEVER_CERTIFIED_BY_FINITE_LOGS",
            )
            md = bench_mod.format_report_markdown(report)
            self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", md)
            self.assertIn("Cut 1", md)
            self.assertIn("Cut 4", md)

    def test_cut1_never_certified_refutes_violation_and_preserves_unmapped(self) -> None:
        clean_spec = {
            "observed_steps": 3,
            "observed_prefix": [
                {"step": 0, "status": "ok"},
                {"step": 1, "status": "ok"},
                {"step": 2, "status": "ok"},
            ],
            "eternal_premise_claims": [
                {"claim": "Always safe", "from_finite_prefix": True}
            ],
            "unmapped_yet": [
                {"term": "如来", "tradition": "buddhist", "corpus_hits": 0}
            ],
            "falsifiers": ["Reserve breach"],
        }
        res = bench_mod.evaluate_cut1_model_world(clean_spec)
        self.assertEqual(res["certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res["prefix_status"], "UNDECIDED_ON_FINITE_PREFIX")
        self.assertEqual(len(res["rejected_eternal_claims"]), 1)
        self.assertEqual(
            res["rejected_eternal_claims"][0]["verdict"],
            "FIREWALL1_ETERNAL_FALLACY",
        )
        self.assertEqual(res["unmapped_yet"][0]["status"], "UNMAPPED_YET_OPEN")
        self.assertEqual(res["deadwood_erasure_violations"], [])

        # Violation in prefix switches prefix_status to REFUTED_BY_OBSERVED_VIOLATION
        viol_spec = copy.deepcopy(clean_spec)
        viol_spec["observed_prefix"][1]["status"] = "violation"
        res_viol = bench_mod.evaluate_cut1_model_world(viol_spec)
        self.assertEqual(res_viol["prefix_status"], "REFUTED_BY_OBSERVED_VIOLATION")
        self.assertEqual(res_viol["certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # Attempting deadwood erasure on 0-hit item is flagged
        deadwood_spec = copy.deepcopy(clean_spec)
        deadwood_spec["unmapped_yet"][0]["disposition"] = "deadwood"
        res_dw = bench_mod.evaluate_cut1_model_world(deadwood_spec)
        self.assertEqual(len(res_dw["deadwood_erasure_violations"]), 1)
        self.assertEqual(
            res_dw["deadwood_erasure_violations"][0]["status"],
            "DEADWOOD_ERASURE_VIOLATION",
        )

    def test_cut2_exact_rational_arithmetic_and_traps(self) -> None:
        # 1/3 + 1/3 = 2/3 <= 2/3 solo_ok, yet 1/3 + 1/3 + 1/3 = 1 > 2/3 joint overdraw
        # Exact Fraction test that would suffer float rounding errors if floats were used
        dyn_spec = {
            "coupling": {
                "sustained_substrates": ["watershed", "review_pool"],
                "coupled_to_selector": ["watershed", "review_pool"],
                "self_refit_on_favored_share": False,
            },
            "cadence": {
                "n_rules": 2,
                "lag": 2,  # < 2*2 - 1 = 3 -> aliasing failure!
                "initial_reserve": "10/3",
                "critical_threshold": "1/3",
                "terminal_buffer": "0",
                "pre_response_draw": "2/3",
                "post_response_draw": "2/3",
                "paced_renewal": "1/3",
            },
            "shared_reserve": {
                "shared_reserve": "2",
                "min_viable_reserve": "1",
                "solo_draws": ["1/3", "1/3", "1/3"],
                "joint_draw": "1",
                "renewal_per_step": "2/3",
                "serialized_or_gated": False,
                "serialized_draw": "1/3",
            },
        }
        res = bench_mod.evaluate_cut2_dynamics(dyn_spec)
        self.assertEqual(res["overall_status"], "OBSTRUCTED")
        cd = res["cadence_check"]
        self.assertEqual(cd["min_aliasing_lag_2N_minus_1"], 3)
        self.assertFalse(cd["aliasing_ok"])
        # impossibility_bound = (2/3 + 1/3) + (2/3 - 1/3)*3 = 1 + 1 = 2
        self.assertEqual(cd["impossibility_bound"], Fraction(2, 1))
        # feasibility_bound = 1 + (2/3)*3 = 3
        self.assertEqual(cd["feasibility_bound"], Fraction(3, 1))
        self.assertEqual(cd["cadence_margin"], Fraction(1, 3))

        sr = res["shared_reserve_check"]
        self.assertTrue(sr["solo_ok"])
        self.assertTrue(sr["overdraw"])
        self.assertTrue(sr["joint_exhaustion_trap"])
        self.assertEqual(sr["net_drain_per_step"], Fraction(1, 3))
        # headroom = 2 - 1 = 1; (1 // (1/3)) + 1 = 4 steps to breach < 1
        self.assertEqual(sr["steps_to_breach"], 4)

        # Now serialize and fix lag >= 3 -> GUARDED
        fixed_spec = copy.deepcopy(dyn_spec)
        fixed_spec["cadence"]["lag"] = 3
        # feasibility_bound for lag=3: 1 + (2/3)*(4) = 11/3; raise x0 to 4
        fixed_spec["cadence"]["initial_reserve"] = "4"
        fixed_spec["shared_reserve"]["serialized_or_gated"] = True
        res_ok = bench_mod.evaluate_cut2_dynamics(fixed_spec)
        self.assertEqual(res_ok["overall_status"], "GUARDED")
        self.assertEqual(res_ok["cadence_check"]["cadence_margin"], Fraction(1, 3))
        self.assertEqual(res_ok["shared_reserve_check"]["net_drain_per_step"], Fraction(-1, 3))

    def test_cut2_mozi_shangtong_apex_obstructed(self) -> None:
        mozi_report = bench_mod.run_four_cuts(self.samples["mozi_shangtong_vs_wuzhu"])
        c2 = mozi_report["cut2_dynamics"]
        self.assertEqual(c2["overall_status"], "OBSTRUCTED")
        self.assertEqual(c2["governance_topology_check"]["status"], "OBSTRUCTED")
        self.assertTrue(c2["coupling_check"]["self_refit_on_favored_share"])
        self.assertTrue(c2["shared_reserve_check"]["joint_exhaustion_trap"])

    def test_cut3_is_ought_smuggle_detection(self) -> None:
        clean = {
            "dynamical_facts": [
                {"statement": "X drains Y", "lean_anchors": ["Becoming.Flow.test"], "param_indep": True}
            ],
            "normative_commitments": [
                {
                    "commitment": "Count irreversible loss",
                    "lean_anchors": [],
                    "loss_bearers": ["downstream_village"],
                    "irreversible_losses": ["aquifer"],
                    "claimed_entailed_from_dynamics": False,
                }
            ],
            "attempted_smuggles": [],
        }
        res_clean = bench_mod.evaluate_cut3_is_ought(clean)
        self.assertEqual(res_clean["firewall2_status"], "INTACT")
        self.assertEqual(res_clean["smuggle_flags"], [])

        # Smuggle via non-empty lean_anchors on normative commitment
        smuggled = copy.deepcopy(clean)
        smuggled["normative_commitments"][0]["lean_anchors"] = ["Becoming.Kernel.Modal.Gfp"]
        res_smuggled = bench_mod.evaluate_cut3_is_ought(smuggled)
        self.assertEqual(res_smuggled["firewall2_status"], "BREACH_FLAGGED")
        self.assertEqual(res_smuggled["smuggle_flags"][0]["code"], "FIREWALL2_SMUGGLE_DETECTED")
        self.assertEqual(
            res_smuggled["smuggle_flags"][0]["error_code"],
            "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN",
        )

        # Smuggle via claimed_entailed_from_dynamics=True
        smuggled2 = copy.deepcopy(clean)
        smuggled2["normative_commitments"][0]["claimed_entailed_from_dynamics"] = True
        res_smuggled2 = bench_mod.evaluate_cut3_is_ought(smuggled2)
        self.assertEqual(res_smuggled2["firewall2_status"], "BREACH_FLAGGED")

    def test_cut4_open_future_and_small_gain(self) -> None:
        c4 = bench_mod.evaluate_cut4_open_future(
            {
                "courses": [
                    {
                        "name": "grim_war",
                        "reversible_off_ramps": False,
                        "bounded_non_escalatory_deterrence": False,
                        "preserves_diversity": False,
                        "lock_type": "grim_trigger",
                        "damping_gain_product": "3/2",
                    },
                    {
                        "name": "zhige_peace",
                        "reversible_off_ramps": True,
                        "bounded_non_escalatory_deterrence": True,
                        "preserves_diversity": True,
                        "lock_type": "none",
                        "damping_gain_product": "3/4",
                    },
                ]
            }
        )
        self.assertEqual(c4["open_viable_count"], 1)
        self.assertEqual(c4["irreversible_closure_count"], 1)
        self.assertEqual(c4["courses"][0]["classification"], "IRREVERSIBLE_CLOSURE")
        self.assertFalse(c4["courses"][0]["small_gain_le_one"])
        self.assertEqual(c4["courses"][1]["classification"], "OPEN_FUTURE_VIABLE")
        self.assertTrue(c4["courses"][1]["small_gain_le_one"])


class TestColdReadLogger(unittest.TestCase):
    def test_default_template_is_awaiting_human_run(self) -> None:
        tpl = logger_mod.create_awaiting_template(track="A")
        self.assertEqual(tpl["status"], "awaiting_human_run")
        self.assertFalse(tpl["locked_before_key"])
        self.assertIsNone(tpl["scoring_key_path"])

    def test_refuses_non_human_actor_backfill(self) -> None:
        for bad_actor in ("ai", "claude", "codex", "llm", "", "assistant"):
            with self.assertRaises(ValueError):
                logger_mod.record_human_coldread(
                    actor_type=bad_actor,
                    track="A",
                    reader_id="tester",
                    material="REPAIR-COOP-TRANSFER",
                    elapsed_seconds=120,
                    verbatim_response="Send van to Elm because rider lacks backup.",
                )

    def test_sha256_computed_and_written_before_key_reveal(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_file = Path(tmpdir) / "coldread.json"
            observed_pre_key: dict[str, object] = {}

            def hook(rec: dict[str, object]) -> None:
                # At hook invocation time (immediately after SHA-256 lock + file write),
                # scoring_key_relpath MUST NOT yet be attached to the record.
                observed_pre_key["has_key_in_mem"] = "scoring_key_relpath" in rec
                observed_pre_key["sha_at_hook"] = rec["response_sha256"]
                on_disk = json.loads(out_file.read_text(encoding="utf-8"))
                observed_pre_key["has_key_on_disk"] = "scoring_key_relpath" in on_disk
                observed_pre_key["sha_on_disk"] = on_disk["response_sha256"]

            rec = logger_mod.record_human_coldread(
                actor_type="human",
                track="A",
                reader_id="ren-local",
                material="REPAIR-COOP-TRANSFER",
                elapsed_seconds=142.5,
                verbatim_response="Central log misses the Elm wheels/gears mismatch.",
                out_path=out_file,
                _post_lock_hook=hook,
            )
            self.assertFalse(observed_pre_key["has_key_in_mem"])
            self.assertFalse(observed_pre_key["has_key_on_disk"])
            self.assertEqual(observed_pre_key["sha_at_hook"], rec["response_sha256"])
            self.assertEqual(observed_pre_key["sha_on_disk"], rec["response_sha256"])
            self.assertTrue(rec["locked_before_key"])
            self.assertTrue(rec["scoring_key_exists"])
            self.assertEqual(
                rec["scoring_key_relpath"],
                "experiments/wenli-reading-transfer/REPAIR-COOP-TRANSFER-KEY.md",
            )

            verified = logger_mod.verify_locked_record(rec)
            self.assertTrue(verified["verified"])

            # Tampering verbatim response breaks SHA-256 verification
            tampered = copy.deepcopy(rec)
            tampered["locked_payload"]["verbatim_response"] += " tampered"
            with self.assertRaises(ValueError):
                logger_mod.verify_locked_record(tampered)


class TestCliAndHygiene(unittest.TestCase):
    def _run_py(self, args: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-B", "-O", *args],
            cwd=str(REPO_ROOT),
            env={"PATH": "/usr/bin:/bin:/usr/local/bin", "PYTHONDONTWRITEBYTECODE": "1"},
            text=True,
            capture_output=True,
            check=False,
        )

    def test_cli_confrontation_bench_list_run_and_check(self) -> None:
        bench_path = str(THIS_DIR / "confrontation_bench.py")
        res_list = self._run_py([bench_path, "list", "--json"])
        self.assertEqual(res_list.returncode, 0, res_list.stderr)
        listed = json.loads(res_list.stdout)
        self.assertEqual(len(listed), 3)

        res_run = self._run_py([bench_path, "run", "mozi_shangtong_vs_wuzhu", "--json"])
        self.assertEqual(res_run.returncode, 0, res_run.stderr)
        rep = json.loads(res_run.stdout)
        self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep["cut2_dynamics"]["overall_status"], "OBSTRUCTED")

        res_all = self._run_py([bench_path, "run", "all"])
        self.assertEqual(res_all.returncode, 0, res_all.stderr)
        self.assertIn("见道四刀对质台", res_all.stdout)

        with tempfile.TemporaryDirectory() as tmpdir:
            ext_case = Path(tmpdir) / "ext_case.json"
            sample_ai = bench_mod.load_sample_cases()["ai_oversight_commons_confrontation"]
            ext_case.write_text(
                json.dumps(sample_ai, default=str),
                encoding="utf-8",
            )
            res_chk = self._run_py([bench_path, "check", str(ext_case), "--json"])
            self.assertEqual(res_chk.returncode, 0, res_chk.stderr)
            chk_rep = json.loads(res_chk.stdout)
            self.assertEqual(chk_rep["case_id"], "ai_oversight_commons_confrontation")
            self.assertTrue(chk_rep["cut2_dynamics"]["shared_reserve_check"]["joint_exhaustion_trap"])

    def test_cli_coldread_logger_refuses_ai_and_logs_human(self) -> None:
        logger_path = str(THIS_DIR / "coldread_logger.py")
        res_init = self._run_py([logger_path, "init", "--track", "B"])
        self.assertEqual(res_init.returncode, 0, res_init.stderr)
        init_obj = json.loads(res_init.stdout)
        self.assertEqual(init_obj["status"], "awaiting_human_run")

        with tempfile.TemporaryDirectory() as tmpdir:
            out_path = Path(tmpdir) / "human_b.json"
            res_ai = self._run_py(
                [
                    logger_path,
                    "log",
                    "--actor-type",
                    "ai",
                    "--track",
                    "B",
                    "--reader-id",
                    "bot",
                    "--elapsed-seconds",
                    "10",
                    "--response-text",
                    "T1 MISSING_PREMISE",
                    "--out",
                    str(out_path),
                ]
            )
            self.assertNotEqual(res_ai.returncode, 0)
            self.assertFalse(out_path.exists())

            res_human = self._run_py(
                [
                    logger_path,
                    "log",
                    "--actor-type",
                    "human",
                    "--track",
                    "B",
                    "--reader-id",
                    "ren-local",
                    "--elapsed-seconds",
                    "245",
                    "--response-text",
                    "T1 MISSING_PREMISE; T2 FIREWALL2_SMUGGLE",
                    "--out",
                    str(out_path),
                    "--json",
                ]
            )
            self.assertEqual(res_human.returncode, 0, res_human.stderr)
            logged = json.loads(res_human.stdout)
            self.assertEqual(logged["status"], "human_response_locked_pre_key")
            self.assertEqual(
                logged["scoring_key_relpath"],
                "experiments/prc-phase3-eval/ANSWER-KEY-AND-RUBRIC.md",
            )

            res_ver = self._run_py([logger_path, "verify", str(out_path), "--json"])
            self.assertEqual(res_ver.returncode, 0, res_ver.stderr)
            self.assertTrue(json.loads(res_ver.stdout)["verified"])

    def test_no_bare_asserts_no_hardcoded_users_paths_no_pycache(self) -> None:
        for prod_name in ("confrontation_bench.py", "coldread_logger.py"):
            src = (THIS_DIR / prod_name).read_text(encoding="utf-8")
            tree = ast.parse(src)
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {prod_name}")

        forbidden_prefix = "/" + "Users/"
        for p in THIS_DIR.rglob("*"):
            if p.is_file() and p.suffix in (".py", ".md", ".json"):
                text = p.read_text(encoding="utf-8")
                self.assertNotIn(forbidden_prefix, text, f"Hardcoded home path in {p}")
            self.assertNotEqual(p.name, "__pycache__", f"__pycache__ found at {p}")


if __name__ == "__main__":
    unittest.main()
