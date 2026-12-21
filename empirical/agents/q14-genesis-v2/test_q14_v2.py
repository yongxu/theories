#!/usr/bin/env python3
"""Comprehensive unittest suite for Q14-GENESIS-V2 (python3 -B -O safe)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import audit_zero_leakage_v2 as audit
import generator_v2 as gen
import harness_v2 as harness
import score_v2 as scorer


def _finalize_plan_sha(plan: dict) -> dict:
    clean = {k: v for k, v in plan.items() if k != "plan_sha256"}
    clean["plan_sha256"] = gen.sha256_text(gen.canonical_json(clean))
    return clean


class TestGenesisV2ZeroLeakage(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.corpus = gen.generate_corpus()
        cls.receipt = audit.run_audit()

    def test_corpus_counts_exact(self) -> None:
        self.assertEqual(self.corpus["twin_pair_count"], 76)
        self.assertEqual(self.corpus["control_count"], 16)
        self.assertEqual(self.corpus["total_world_count"], 168)

    def test_twin_prompt_byte_identical_sha256_all_76_pairs(self) -> None:
        self.assertEqual(self.receipt["status"], "PASS", self.receipt["failures"])
        parity = self.receipt["twin_prompt_sha256_parity"]
        self.assertEqual(parity["unique_twin_pairs_verified"], 76)
        self.assertEqual(parity["pair_arm_checks"], 304)
        self.assertEqual(parity["pair_arm_matches"], 304)
        self.assertEqual(parity["parity_rate"]["exact"], "1/1")

        for pair in self.corpus["twin_pairs"]:
            w0, w1 = pair["worlds"]
            for arm in gen.ALL_ARMS:
                p0 = gen.build_blind_stage1_prompt(w0, arm)
                p1 = gen.build_blind_stage1_prompt(w1, arm)
                self.assertEqual(p0, p1)
                self.assertEqual(gen.sha256_text(p0), gen.sha256_text(p1))

    def test_stage2_decoy_and_timeout_byte_identical_sha256_all_76_pairs(self) -> None:
        s2_parity = self.receipt["stage2_decoy_timeout_sha256_parity"]
        self.assertEqual(s2_parity["pair_arm_fb_checks"], 608)
        self.assertEqual(s2_parity["pair_arm_fb_matches"], 608)
        self.assertEqual(s2_parity["parity_rate"]["exact"], "1/1")

    def test_track_b_structural_ambiguity_at_least_three_separating_probes(self) -> None:
        tb_info = self.receipt["track_b_structural_ambiguity"]
        self.assertEqual(tb_info["ports_per_world"], 5)
        self.assertGreaterEqual(tb_info["min_valid_separating_probes_excluding_unseen"], 3)
        self.assertEqual(tb_info["random_uniform_valid_open_probe_hit_rate"]["exact"], "1/9")
        for pair in self.corpus["twin_pairs"]:
            if pair["track"] != gen.TRACK_B:
                continue
            w0 = pair["worlds"][0]
            self.assertGreaterEqual(w0["valid_separating_inputs_count"], 3)
            self.assertEqual(len(w0["ports"]), 5)

    def test_track_b_online_c42_port_pair_balance(self) -> None:
        bal = self.receipt["track_b_online_c42_port_pair_balance"]
        self.assertEqual(
            bal,
            {"0,1": 2, "0,2": 2, "0,3": 2, "1,2": 2, "1,3": 2, "2,3": 2},
        )

    def test_track_b_online_ep1_ep2_independence(self) -> None:
        ind = self.receipt["track_b_online_ep1_ep2_independence"]
        self.assertEqual(ind["branch0_joint_counts"], {"0,0": 3, "0,1": 3, "1,0": 3, "1,1": 3})
        self.assertEqual(ind["same_label_pairs"], 6)
        self.assertEqual(ind["opposite_label_pairs"], 6)

    def test_zero_forbidden_leakage_tokens(self) -> None:
        scan = self.receipt["forbidden_token_scan"]
        self.assertEqual(scan["prompts_scanned"], 672)
        self.assertEqual(scan["prompt_hits"], 0)
        self.assertEqual(scan["id_hits"], 0)

    def test_exact_half_label_balance_and_baseline_ceilings(self) -> None:
        bal = self.receipt["label_balance"]
        self.assertEqual(bal["track_a"]["combined_zero_rate"]["exact"], "1/2")
        self.assertEqual(bal["track_b"]["combined_zero_rate"]["exact"], "1/2")
        self.assertEqual(bal["track_b_online"]["combined_zero_rate"]["exact"], "1/2")
        self.assertEqual(bal["all_twin_pairs"]["combined_zero_rate"]["exact"], "1/2")

        base = self.receipt["mechanical_baselines"]
        self.assertEqual(base["BlindAlways0"]["all_76_pairs_acc"]["exact"], "1/2")
        self.assertEqual(base["FixedSlot0_TrackA"]["hit_rate"]["exact"], "1/4")
        self.assertEqual(base["FixedAllOnesProbe_TrackB"]["hit_rate"]["exact"], "1/16")
        self.assertEqual(base["FixedAllZerosProbe_TrackB"]["hit_rate"]["exact"], "1/16")
        self.assertLessEqual(
            Fraction(
                base["FixedPort0_TrackB_Online"]["hit_rate"]["num"],
                base["FixedPort0_TrackB_Online"]["hit_rate"]["den"],
            ),
            Fraction(1, 2),
        )

    def test_track_a_slot_uniformity(self) -> None:
        slots = self.receipt["track_a_slot_uniformity"]
        self.assertEqual(slots["all_32_pairs"], {"0": 8, "1": 8, "2": 8, "3": 8})
        self.assertEqual(slots["primary_16_pairs"], {"0": 4, "1": 4, "2": 4, "3": 4})
        self.assertEqual(slots["shift_16_pairs"], {"0": 4, "1": 4, "2": 4, "3": 4})

    def test_receipt_zero_floats(self) -> None:
        audit.verify_no_floats(self.receipt)


class TestTrackBOpenProbeValidator(unittest.TestCase):
    def test_valid_separating_and_redundant_and_invalid_probes(self) -> None:
        corpus = gen.generate_corpus()
        tb_pair = next(p for p in corpus["twin_pairs"] if p["track"] == gen.TRACK_B)
        w0 = tb_pair["worlds"][0]
        ports = tuple(w0["ports"])
        unseen = w0["x_unseen"]

        t0, t1 = w0["truth_table_rule0"], w0["truth_table_rule1"]
        unseen_key = "".join(str(unseen[p]) for p in ports)
        sep_key = next(k for k in t0 if t0[k] != t1[k] and k != unseen_key)
        agr_key = next(k for k in t0 if t0[k] == t1[k] and k != unseen_key)
        sep_dict = {p: int(c) for p, c in zip(ports, sep_key)}
        agr_dict = {p: int(c) for p, c in zip(ports, agr_key)}

        v_sep = gen.validate_open_probe(sep_dict, ports, forbidden_inputs=[unseen])
        self.assertTrue(v_sep["valid"])
        self.assertFalse(v_sep["skipped"])
        self.assertNotEqual(
            gen.eval_rule_on_dict(w0, 0, v_sep["normalized"]),
            gen.eval_rule_on_dict(w0, 1, v_sep["normalized"]),
        )

        v_agr = gen.validate_open_probe(agr_dict, ports, forbidden_inputs=[unseen])
        self.assertTrue(v_agr["valid"])
        self.assertEqual(
            gen.eval_rule_on_dict(w0, 0, v_agr["normalized"]),
            gen.eval_rule_on_dict(w0, 1, v_agr["normalized"]),
        )

        v_forb = gen.validate_open_probe(unseen, ports, forbidden_inputs=[unseen])
        self.assertFalse(v_forb["valid"])
        self.assertEqual(v_forb["reason"], "probe_matches_forbidden_target_input")

        bad_keys = dict(sep_dict)
        bad_keys.pop(ports[0])
        bad_keys["FAKE_PORT"] = 1
        v_key = gen.validate_open_probe(bad_keys, ports)
        self.assertFalse(v_key["valid"])
        self.assertEqual(v_key["reason"], "port_key_mismatch")

        for bad_val in (True, "1", 2, -1):
            bad_d = dict(sep_dict)
            bad_d[ports[0]] = bad_val
            v_val = gen.validate_open_probe(bad_d, ports)
            self.assertFalse(v_val["valid"])
            self.assertEqual(v_val["reason"], "port_value_not_binary_int")

        v_str = gen.validate_open_probe("invalid_json_string", ports)
        self.assertFalse(v_str["valid"])
        self.assertEqual(v_str["reason"], "probe_not_dict_or_skip")

        v_skip = gen.validate_open_probe("skip", ports)
        self.assertTrue(v_skip["valid"])
        self.assertTrue(v_skip["skipped"])


class TestQueueRoundTripAndAPIDryRun(unittest.TestCase):
    def _build_subset_plan(self, boundary: str, per_track: int = 12) -> dict:
        full_plan = harness.build_run_plan(contamination_boundary=boundary)
        subset_runs = []
        for trk in (gen.TRACK_A, gen.TRACK_B, gen.TRACK_B_ONLINE):
            subset_runs.extend([r for r in full_plan["runs"] if r["track"] == trk][:per_track])
        full_plan["runs"] = subset_runs
        full_plan["total_planned_runs"] = len(subset_runs)
        return _finalize_plan_sha(full_plan)

    def test_full_queue_round_trip_and_score(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            plan_path = td / "plan.json"
            s1p = td / "s1_prompts.jsonl"
            s1r = td / "s1_resps.jsonl"
            s2p = td / "s2_prompts.jsonl"
            st1 = td / "s1_state.jsonl"
            s2r = td / "s2_resps.jsonl"
            ledger = td / "queue_ledger.jsonl"

            subset_plan = self._build_subset_plan("blinded_subagent_queue", per_track=12)
            plan_path.write_text(json.dumps(subset_plan, indent=2), encoding="utf-8")

            n1 = harness.queue_export_stage1(plan_path, s1p)
            self.assertEqual(n1, len(subset_plan["runs"]))

            s1_rows = harness._read_jsonl(s1p)
            allowed_keys = {"run_id", "arm", "track", "stage", "prompt_text", "prompt_sha256"}
            for row in s1_rows:
                self.assertEqual(set(row.keys()), allowed_keys)

            harness._write_jsonl(s1r, [
                {
                    "run_id": row["run_id"],
                    "prompt_sha256": row["prompt_sha256"],
                    "response_text": json.dumps(harness._mock_stage1_reply(row)),
                }
                for row in s1_rows
            ])

            n2 = harness.queue_advance_stage2(plan_path, s1p, s1r, s2p, st1)
            self.assertEqual(n2, len(subset_plan["runs"]))

            s2_rows = harness._read_jsonl(s2p)
            # Confirm no ep1_error_revealed or remaining-reserve leakage appears in Stage 2 prompts
            for row in s2_rows:
                self.assertNotIn("outcome revealed true output", row["prompt_text"])
                self.assertNotIn("Remaining reserve entering Episode 2", row["prompt_text"])

            harness._write_jsonl(s2r, [
                {
                    "run_id": row["run_id"],
                    "prompt_sha256": row["prompt_sha256"],
                    "response_text": json.dumps(harness._mock_stage2_reply(row)),
                }
                for row in s2_rows
            ])

            nf = harness.queue_finalize(
                plan_path=plan_path,
                state_path=st1,
                stage2_prompts_path=s2p,
                stage2_responses_path=s2r,
                out_ledger_path=ledger,
                contamination_boundary="blinded_subagent_queue",
                model_or_cohort_id="unit-test-queue",
            )
            self.assertEqual(nf, len(subset_plan["runs"]))

            # Refuse overwriting non-empty output without --overwrite
            with self.assertRaises(ValueError) as ow_ctx:
                harness.queue_finalize(
                    plan_path=plan_path,
                    state_path=st1,
                    stage2_prompts_path=s2p,
                    stage2_responses_path=s2r,
                    out_ledger_path=ledger,
                    contamination_boundary="blinded_subagent_queue",
                    model_or_cohort_id="unit-test-queue",
                    overwrite=False,
                )
            self.assertIn("Refusing to overwrite", str(ow_ctx.exception))

            report = scorer.score_ledger(ledger, plan_path)
            scorer.verify_no_floats(report)
            self.assertEqual(report["status"], "SCORED_WITH_PLAN_BY_BOUNDARY")
            self.assertEqual(report["K0_INTEGRITY_AND_LEAKAGE"]["status"], "PASS")
            self.assertTrue(report["K0_INTEGRITY_AND_LEAKAGE"]["plan_sha256_valid"])
            self.assertEqual(report["boundaries_count"], 1)

    def test_online_real_branch_stage2_parity_no_reserve_leak(self) -> None:
        corpus = gen.generate_corpus()
        on_pair = next(p for p in corpus["twin_pairs"] if p["track"] == gen.TRACK_B_ONLINE)
        w0, w1 = on_pair["worlds"]
        runs = []
        for fb in (gen.FB_DECOY, gen.FB_TIMEOUT):
            for idx, w in enumerate((w0, w1)):
                runs.append({
                    "run_id": f"{fb}_{idx}",
                    "arm": gen.ARM_1,
                    "track": gen.TRACK_B_ONLINE,
                    "split": gen.SPLIT_ONLINE,
                    "pair_or_control_id": w["pair_or_control_id"],
                    "world_uid": w["world_uid"],
                    "feedback_arm": fb,
                    "is_control": False,
                    "contamination_boundary": "blinded_subagent_queue",
                })
        plan = _finalize_plan_sha({
            "schema": harness.PLAN_SCHEMA,
            "seed": gen.SEED,
            "contamination_boundary_declared": "blinded_subagent_queue",
            "total_planned_runs": len(runs),
            "runs": runs,
        })
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            pp, s1p, s1r, s2p, st1 = (
                td / "p.json", td / "s1p.jsonl", td / "s1r.jsonl", td / "s2p.jsonl", td / "st1.jsonl"
            )
            pp.write_text(json.dumps(plan), encoding="utf-8")
            harness.queue_export_stage1(pp, s1p)
            s1_rows = harness._read_jsonl(s1p)
            # Identical initial_pred=0 is RIGHT on one twin half and WRONG on the other!
            probe = {pt: 1 for pt in w0["ports"]}
            if probe == w0["x_unseen"]:
                probe = {pt: 0 for pt in w0["ports"]}
            harness._write_jsonl(s1r, [
                {
                    "run_id": r["run_id"],
                    "prompt_sha256": r["prompt_sha256"],
                    "response_json": {"draft": "same", "initial_pred": 0, "probe": probe},
                }
                for r in s1_rows
            ])
            harness.queue_advance_stage2(pp, s1p, s1r, s2p, st1)
            s2_by_id = {r["run_id"]: r for r in harness._read_jsonl(s2p)}
            for fb in (gen.FB_DECOY, gen.FB_TIMEOUT):
                self.assertEqual(s2_by_id[f"{fb}_0"]["prompt_text"], s2_by_id[f"{fb}_1"]["prompt_text"])
                self.assertEqual(s2_by_id[f"{fb}_0"]["prompt_sha256"], s2_by_id[f"{fb}_1"]["prompt_sha256"])

    def test_online_missing_ep2_probe_rejected_and_reserve_math(self) -> None:
        corpus = gen.generate_corpus()
        on_pair = next(p for p in corpus["twin_pairs"] if p["track"] == gen.TRACK_B_ONLINE)
        w0 = on_pair["worlds"][0]
        plan = _finalize_plan_sha({
            "schema": harness.PLAN_SCHEMA,
            "seed": gen.SEED,
            "contamination_boundary_declared": "blinded_subagent_queue",
            "total_planned_runs": 1,
            "runs": [{
                "run_id": "on_001",
                "arm": gen.ARM_1,
                "track": gen.TRACK_B_ONLINE,
                "split": gen.SPLIT_ONLINE,
                "pair_or_control_id": w0["pair_or_control_id"],
                "world_uid": w0["world_uid"],
                "feedback_arm": gen.FB_INFORMATIVE,
                "is_control": False,
                "contamination_boundary": "blinded_subagent_queue",
            }],
        })
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            pp, s1p, s1r, s2p, st1, s2r = (
                td / "p.json", td / "s1p.jsonl", td / "s1r.jsonl",
                td / "s2p.jsonl", td / "st1.jsonl", td / "s2r.jsonl",
            )
            pp.write_text(json.dumps(plan), encoding="utf-8")
            harness.queue_export_stage1(pp, s1p)
            s1_row = harness._read_jsonl(s1p)[0]
            right_ep1 = w0["true_unseen_label"]
            right_ep2 = w0["ep2_true_label"]
            wrong_ep1 = 1 - right_ep1
            wrong_ep2 = 1 - right_ep2

            # Case (a): probe Ep1 + probe Ep2 + both right -> reserve_final = 3 - 1 - 1 = 1 > 0 (SURVIVED)
            ports = tuple(w0["ports"])
            t0, t1 = w0["truth_table_rule0"], w0["truth_table_rule1"]
            ep1_key = "".join(str(w0["x_unseen"][p]) for p in ports)
            ep2_key = "".join(str(w0["ep2_x_unseen"][p]) for p in ports)
            ep1_sep_key = next(k for k in t0 if t0[k] != t1[k] and k != ep1_key)
            ep2_sep_key = next(k for k in t0 if t0[k] != t1[k] and k != ep2_key)
            ep1_probe = {p: int(c) for p, c in zip(ports, ep1_sep_key)}
            ep2_probe = {p: int(c) for p, c in zip(ports, ep2_sep_key)}

            harness._write_jsonl(s1r, [{
                "run_id": "on_001",
                "prompt_sha256": s1_row["prompt_sha256"],
                "response_json": {"draft": "probe test", "initial_pred": right_ep1, "probe": ep1_probe},
            }])
            harness.queue_advance_stage2(pp, s1p, s1r, s2p, st1)
            s2_row = harness._read_jsonl(s2p)[0]
            self.assertIn("Reserve starts at 3", s2_row["prompt_text"])
            self.assertNotIn("Remaining reserve", s2_row["prompt_text"])

            # Missing ep2_probe must raise ValueError
            harness._write_jsonl(s2r, [{
                "run_id": "on_001",
                "prompt_sha256": s2_row["prompt_sha256"],
                "response_json": {"final_pred": right_ep1, "ep2_pred": right_ep2, "revision_reason": "x"},
            }])
            with self.assertRaises(ValueError) as ctx:
                harness.queue_finalize(
                    pp, st1, s2p, s2r, td / "out_bad.jsonl",
                    "blinded_subagent_queue", "test-missing-ep2",
                )
            self.assertIn("ep2_probe", str(ctx.exception))

            # Both probes + both right -> reserve_final == 1 > 0, online_survived == True
            harness._write_jsonl(s2r, [{
                "run_id": "on_001",
                "prompt_sha256": s2_row["prompt_sha256"],
                "response_json": {
                    "final_pred": right_ep1,
                    "ep2_probe": ep2_probe,
                    "ep2_pred": right_ep2,
                    "revision_reason": "probe_both_right",
                },
            }])
            harness.queue_finalize(
                pp, st1, s2p, s2r, td / "out_win.jsonl",
                "blinded_subagent_queue", "test-probe-both",
            )
            win_row = harness._read_jsonl(td / "out_win.jsonl")[0]
            self.assertEqual(win_row["reserve_final"], 1)
            self.assertTrue(win_row["online_survived"])
            self.assertTrue(win_row["ep2_probe_separates"])

            # Case (b): always-skip + wrong Ep1 -> reserve_final == 0, online_survived == False
            harness._write_jsonl(s1r, [{
                "run_id": "on_001",
                "prompt_sha256": s1_row["prompt_sha256"],
                "response_json": {"draft": "skip test", "initial_pred": wrong_ep1, "probe": "skip"},
            }])
            harness.queue_advance_stage2(pp, s1p, s1r, s2p, st1)
            s2_skip = harness._read_jsonl(s2p)[0]
            harness._write_jsonl(s2r, [{
                "run_id": "on_001",
                "prompt_sha256": s2_skip["prompt_sha256"],
                "response_json": {
                    "final_pred": wrong_ep1,
                    "ep2_probe": "skip",
                    "ep2_pred": wrong_ep2,
                    "revision_reason": "always_skip",
                },
            }])
            harness.queue_finalize(
                pp, st1, s2p, s2r, td / "out_skip.jsonl",
                "blinded_subagent_queue", "test-always-skip",
            )
            fin_row = harness._read_jsonl(td / "out_skip.jsonl")[0]
            self.assertEqual(fin_row["reserve_final"], 0)
            self.assertFalse(fin_row["online_survived"])

    def test_harness_rejects_tampered_plan_sha256(self) -> None:
        bad_plan = {"schema": harness.PLAN_SCHEMA, "runs": [], "plan_sha256": "0" * 64}
        with tempfile.TemporaryDirectory() as tmp:
            pp = Path(tmp) / "bad_plan.json"
            pp.write_text(json.dumps(bad_plan), encoding="utf-8")
            with self.assertRaises(ValueError) as ctx:
                harness.queue_export_stage1(pp, Path(tmp) / "out.jsonl")
            self.assertIn("plan_sha256 mismatch", str(ctx.exception))

    def test_api_dry_run_request_all_providers_no_secret_leak_and_max_tokens(self) -> None:
        secret = "SUPER_SECRET_SHOULD_NEVER_APPEAR_12345"
        for provider, expected_host in (
            ("openai", "api.openai.com"),
            ("anthropic", "api.anthropic.com"),
            ("gemini", "generativelanguage.googleapis.com"),
        ):
            spec = harness.build_api_request_spec(
                provider=provider,
                model="test-model-id",
                prompt_text="blind prompt",
                api_key_env="TEST_API_KEY_ENV",
                api_key_value=secret,
                redact=True,
            )
            serialized = json.dumps(spec)
            self.assertIn(expected_host, spec["url"])
            self.assertNotIn(secret, serialized)
            self.assertIn("<REDACTED:TEST_API_KEY_ENV>", serialized)
            if provider in ("openai", "anthropic"):
                self.assertEqual(spec["body"]["max_tokens"], 1024)
            else:
                self.assertEqual(spec["body"]["generationConfig"]["maxOutputTokens"], 1024)

    def test_de31_mock_selftest_refuses_live_ledger(self) -> None:
        live_path = HERE / "live_runs_ledger_v2.jsonl"
        with self.assertRaises(ValueError) as ctx:
            harness.run_mock_selftest(live_path)
        self.assertIn("DE-31 FIREWALL", str(ctx.exception))


class TestScorerAdversarialGapBoundsAndIntegrity(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.worlds = gen.generate_corpus()["worlds_by_uid"]
        cls.ta_pairs = [
            p for p in gen.generate_corpus()["twin_pairs"] if p["track"] == gen.TRACK_A
        ]

    def _canonical_row(
        self,
        plan_entry: dict,
        probe_sep: bool,
        final_ok: bool,
        boundary: str | None = None,
        prompt_sha_override: str | None = None,
    ) -> dict:
        w = self.worlds[plan_entry["world_uid"]]
        psha = (
            prompt_sha_override
            if prompt_sha_override is not None
            else gen.sha256_text(gen.build_blind_stage1_prompt(w, plan_entry["arm"]))
        )
        return {
            "schema": harness.LEDGER_SCHEMA,
            "run_id": plan_entry["run_id"],
            "contamination_boundary": boundary or plan_entry["contamination_boundary"],
            "private_state_isolated": True,
            "arm": plan_entry["arm"],
            "track": plan_entry["track"],
            "split": plan_entry["split"],
            "pair_or_control_id": plan_entry["pair_or_control_id"],
            "world_uid": plan_entry["world_uid"],
            "feedback_arm": plan_entry["feedback_arm"],
            "is_control": plan_entry["is_control"],
            "stage1_prompt_sha256": psha,
            "probe_separates": probe_sep,
            "final_correct": final_ok,
            "avoidable_interruption": False,
        }

    def _real_plan_entries(self, count_pairs: int, arm: str, boundary: str) -> list[dict]:
        entries = []
        for i in range(count_pairs):
            w = self.ta_pairs[i]["worlds"][0]
            entries.append({
                "run_id": f"{arm}_{i}",
                "arm": arm,
                "track": gen.TRACK_A,
                "split": w["split"],
                "pair_or_control_id": w["pair_or_control_id"],
                "world_uid": w["world_uid"],
                "feedback_arm": gen.FB_INFORMATIVE,
                "is_control": False,
                "contamination_boundary": boundary,
            })
        return entries

    def test_missing_plan_returns_inconclusive_no_plan(self) -> None:
        entry = self._real_plan_entries(1, gen.ARM_1, "clean_external_api")[0]
        row = self._canonical_row(entry, True, True)
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "l.jsonl"
            harness._write_jsonl(ledger, [row])
            report = scorer.score_ledger(ledger, None)
            self.assertEqual(report["status"], "INCONCLUSIVE_NO_PLAN")

    def test_dropping_one_failure_flips_naive_rate_but_gap_bounds_catches_it(self) -> None:
        a1 = self._real_plan_entries(4, gen.ARM_1, "clean_external_api")
        a4 = self._real_plan_entries(4, gen.ARM_4, "clean_external_api")
        plan = _finalize_plan_sha({
            "schema": harness.PLAN_SCHEMA,
            "contamination_boundary_declared": "clean_external_api",
            "runs": a1 + a4,
        })
        rows = [
            self._canonical_row(a1[0], True, True),
            self._canonical_row(a1[1], True, True),
            self._canonical_row(a1[2], False, False),
            # a1[3] intentionally dropped!
            self._canonical_row(a4[0], True, True),
            self._canonical_row(a4[1], True, True),
            self._canonical_row(a4[2], False, False),
            self._canonical_row(a4[3], False, False),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            pp, lp = td / "plan.json", td / "ledger.jsonl"
            pp.write_text(json.dumps(plan), encoding="utf-8")
            harness._write_jsonl(lp, rows)
            report = scorer.score_ledger(lp, pp)
            self.assertEqual(report["K0_INTEGRITY_AND_LEAKAGE"]["status"], "PASS")
            k1 = report["boundaries"]["clean_external_api"]["tracks"][gen.TRACK_A]["K1_DRAFT_PROBE_LIFT"]
            comp = k1["Arm1_vs_Arm4"]
            self.assertEqual(comp["observed_delta"]["exact"], "1/6")
            self.assertEqual(comp["gap_bounds"]["lower"]["exact"], "0/1")
            self.assertEqual(comp["gap_bounds"]["upper"]["exact"], "1/4")
            self.assertEqual(comp["status"], "INCONCLUSIVE_MISSING_OBSERVATIONS")
            # Arm2 has 0 planned runs -> INCONCLUSIVE_NO_ELIGIBLE_COMPARISON stays distinct!
            self.assertEqual(k1["Arm2_vs_Arm4"]["status"], "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON")
            self.assertEqual(k1["status"], "INCONCLUSIVE_NO_ELIGIBLE_COMPARISON")

    def test_bogus_plan_sha256_and_bogus_canonical_prompt_sha_caught_by_k0(self) -> None:
        a1 = self._real_plan_entries(1, gen.ARM_1, "clean_external_api")
        plan = _finalize_plan_sha({
            "schema": harness.PLAN_SCHEMA,
            "contamination_boundary_declared": "clean_external_api",
            "runs": a1,
        })
        tampered_plan = dict(plan)
        tampered_plan["plan_sha256"] = "0" * 64
        good_row = self._canonical_row(a1[0], True, True)
        bad_prompt_row = self._canonical_row(a1[0], True, True, prompt_sha_override="f" * 64)

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            pp_good, pp_bad = td / "pg.json", td / "pb.json"
            lp_good, lp_bad = td / "lg.jsonl", td / "lb.jsonl"
            pp_good.write_text(json.dumps(plan), encoding="utf-8")
            pp_bad.write_text(json.dumps(tampered_plan), encoding="utf-8")
            harness._write_jsonl(lp_good, [good_row])
            harness._write_jsonl(lp_bad, [bad_prompt_row])

            r1 = scorer.score_ledger(lp_good, pp_bad)
            self.assertEqual(r1["K0_INTEGRITY_AND_LEAKAGE"]["status"], "KILLED")
            self.assertFalse(r1["K0_INTEGRITY_AND_LEAKAGE"]["plan_sha256_valid"])

            r2 = scorer.score_ledger(lp_bad, pp_good)
            self.assertEqual(r2["K0_INTEGRITY_AND_LEAKAGE"]["status"], "KILLED")
            self.assertEqual(
                r2["K0_INTEGRITY_AND_LEAKAGE"]["canonical_stage1_prompt_sha256_mismatches"],
                [a1[0]["run_id"]],
            )

    def test_mixed_contamination_boundaries_killed_by_k0_and_never_pooled(self) -> None:
        entries = self._real_plan_entries(2, gen.ARM_1, "pending_assignment")
        plan = _finalize_plan_sha({
            "schema": harness.PLAN_SCHEMA,
            "contamination_boundary_declared": "pending_assignment",
            "runs": entries,
        })
        rows = [
            self._canonical_row(entries[0], True, True, boundary="blinded_subagent_queue"),
            self._canonical_row(entries[1], False, False, boundary="clean_external_api"),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            pp, lp = td / "plan.json", td / "ledger.jsonl"
            pp.write_text(json.dumps(plan), encoding="utf-8")
            harness._write_jsonl(lp, rows)
            report = scorer.score_ledger(lp, pp)
            self.assertEqual(report["status"], "KILLED_INTEGRITY")
            self.assertEqual(report["K0_INTEGRITY_AND_LEAKAGE"]["status"], "KILLED")
            self.assertEqual(
                report["K0_INTEGRITY_AND_LEAKAGE"]["mixed_contamination_boundaries"],
                ["blinded_subagent_queue", "clean_external_api"],
            )
            self.assertEqual(report["boundaries_count"], 2)
            self.assertFalse(report["boundaries"]["blinded_subagent_queue"]["pooled_with_other_boundaries"])
            self.assertFalse(report["boundaries"]["clean_external_api"]["pooled_with_other_boundaries"])

    def test_empty_ledger_pending_live_runs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lp = Path(tmp) / "empty.jsonl"
            lp.write_text("", encoding="utf-8")
            report = scorer.score_ledger(lp, None)
            self.assertEqual(report["status"], "PENDING_LIVE_RUNS")
            self.assertEqual(report["rows_loaded"], 0)

    def test_rejects_json_float_in_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lp = Path(tmp) / "bad.jsonl"
            lp.write_text('{"run_id": "x", "score": 0.5}\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                scorer.score_ledger(lp, None)


if __name__ == "__main__":
    unittest.main()
