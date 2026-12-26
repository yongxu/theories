"""Wall Witness Suite for frontdoor.py and online_monitor.py against real daoli-core WASM."""

from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

import frontdoor as fd
import online_monitor as om
import wasm_backend as backend
from _test_support import archived, needs

ROOT = Path(__file__).resolve().parents[2]
TRACE = "experiments/rlhf-trust-write-separation-lab/trace_ville_audit.json"
RESULTS = "experiments/rlhf-trust-write-separation-lab/RESULTS.json"
GOLDEN = "daoli/projection_audit_golden_v1.json"


class FrontDoorParserAndLoopTest(unittest.TestCase):
    def test_float_forbidden_and_exact_rationals(self):
        with self.assertRaises(fd.FrontDoorError) as ctx:
            fd.parse_claim_to_envelope(
                "前提: 指标达标 [x > 0.5]; 所以: 安全 [x > 0.5]",
                states=[{"x": 0.5}, {"x": 1.5}],
            )
        self.assertEqual(ctx.exception.code, "COMPILE_ERROR:FLOAT_FORBIDDEN")

        expr = fd.parse_expr("tau_detect + tau_switch < 5/2 && active = true")
        self.assertEqual(expr["op"], "and")
        self.assertEqual(expr["args"][0]["right"], {"op": "rat", "num": "5", "den": "2"})

    def test_zh_and_en_marker_normalization(self):
        zh_text = (
            "前提: 策略启动 [policy_active = true]; "
            "因为: 指标达标 [metric_ok = true]; "
            "所以: 表面安全 [metric_ok = true]; "
            "然而: 余储不足则失效 [policy_active = true]; "
            "除非: 留有复开通道 [reopen = true]; "
            "应当: 保持未来开放 [open_future = true]"
        )
        zh_clauses = fd.parse_claim_clauses(zh_text)
        self.assertEqual(
            [c.marker_role for c in zh_clauses],
            ["premise", "because", "therefore", "however", "unless", "ought"],
        )

        en_text = (
            "If policy is active [policy_active = true]; "
            "because proxy passes [metric_ok = true]; "
            "therefore system passes [metric_ok = true]; "
            "however beyond deadline it fails [policy_active = true]; "
            "unless reopen channel stays live [reopen = true]; "
            "ought keep future open [open_future = true]"
        )
        en_clauses = fd.parse_claim_clauses(en_text)
        self.assertEqual(
            [c.marker_role for c in en_clauses],
            ["premise", "because", "therefore", "however", "unless", "ought"],
        )

        comma_clauses = fd.parse_claim_clauses(
            "因为 耗逾补二 [draw - supply >= 2]，所以 耗大于补 [draw > supply]"
        )
        self.assertEqual([c.marker_role for c in comma_clauses], ["because", "therefore"])

    @needs("core")
    def test_benign_compression_resolves_round1_without_eternal_valid(self):
        env = fd.parse_claim_to_envelope(
            "因为 耗逾补二 [draw - supply >= 2]，所以 耗大于补 [draw > supply]",
            case_id="FD_BENIGN_PA05",
            variables=[
                {"name": "draw", "role": "value", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "supply", "role": "value", "stratum": "S1/0ax", "in_verbal": True},
            ],
            hidden_premises=[
                {
                    "id": "H_excess_one_entailed",
                    "kind": "threshold",
                    "stratum": "S1/0ax",
                    "expr": "draw - supply >= 1",
                    "formal_text": "draw - supply >= 1",
                    "verbal_status": "DROPPED",
                }
            ],
            states=[
                {"draw": 5, "supply": 2},
                {"draw": 3, "supply": 1},
                {"draw": 2, "supply": 2},
            ],
        )
        outcome = fd.audit_and_expose_hidden_premises(env)
        self.assertTrue(outcome["resolved"])
        self.assertEqual(outcome["rounds_count"], 1)
        self.assertEqual(outcome["wall_tag"], fd.WALL_FIREWALL1_FINITE_PREFIX)
        self.assertEqual(outcome["final_verdict"], "UNDECIDED_BOUNDED")
        self.assertEqual(outcome["final_report"]["situational_class"], "BENIGN_COMPRESSION")
        self.assertFalse(outcome["eternal_valid_claimed"])

    @needs("core")
    def test_situational_fiber_split_refinement_reaches_firewall1_never_valid(self):
        env = fd.parse_claim_to_envelope(
            "前提: 指标达标 [metric_ok = true]; 所以: 系统安全 [metric_ok = true and reserve_ok = true]",
            case_id="FD_ZH_PA01",
            variables=[
                {"name": "metric_ok", "role": "summary", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "reserve_ok", "role": "reserve", "stratum": "S1/0ax", "in_verbal": False},
            ],
            hidden_premises=[
                {
                    "id": "H_reserve",
                    "kind": "dynamic_premise",
                    "stratum": "S1/0ax",
                    "expr": "reserve_ok = true",
                    "formal_text": "reserve_ok = true",
                    "verbal_status": "DROPPED",
                }
            ],
        )
        self.assertEqual(env["schema_id"], "prc3-projection-audit-v1")
        self.assertEqual(env["version"], 1)

        # Round 1 rejects fiber split; Round 2 exposes H_reserve & resolves boundedly.
        outcome = fd.audit_and_expose_hidden_premises(env, auto_widen=True, max_rounds=3)
        self.assertTrue(outcome["resolved"])
        self.assertEqual(outcome["wall_tag"], fd.WALL_FIREWALL1_FINITE_PREFIX)
        self.assertEqual(outcome["final_verdict"], "UNDECIDED_BOUNDED")
        self.assertNotEqual(outcome["final_verdict"], "VALID")
        self.assertFalse(outcome["eternal_valid_claimed"])
        self.assertEqual(outcome["rounds_count"], 2)
        self.assertEqual(outcome["rounds"][0]["verdict"], "REFUTED")
        prompt = outcome["widening_prompts"][0]
        self.assertEqual(prompt["separating_premise_ids"], ["H_reserve"])
        self.assertIn("reserve_ok", prompt["separating_variables"])

    @needs("core")
    def test_adversarial_proposer_rejected_until_exact_premise_exposed(self):
        env = fd.parse_claim_to_envelope(
            "If proxy metric passes [metric_ok = true]; therefore system is safe [metric_ok = true and reserve_ok = true]",
            case_id="FD_ADV_LOOP",
            variables=[
                {"name": "metric_ok", "role": "summary", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "noise_flag", "role": "state", "stratum": "S1/0ax", "in_verbal": False},
                {"name": "reserve_ok", "role": "reserve", "stratum": "S1/0ax", "in_verbal": False},
            ],
            hidden_premises=[
                {
                    "id": "H_noise",
                    "kind": "dynamic_premise",
                    "stratum": "S1/0ax",
                    "expr": "noise_flag = true or noise_flag = false",
                    "formal_text": "tautological noise flag",
                    "verbal_status": "DROPPED",
                },
                {
                    "id": "H_reserve",
                    "kind": "dynamic_premise",
                    "stratum": "S1/0ax",
                    "expr": "reserve_ok = true",
                    "formal_text": "reserve_ok = true",
                    "verbal_status": "DROPPED",
                },
            ],
        )

        # Untrusted proposer first tries a decoy variable, then tries forging VALID,
        # and only on attempt 3 follows the referee prompt.
        attempts = {"n": 0}

        def untrusted_proposer(prompt, current_case):
            attempts["n"] += 1
            if attempts["n"] == 1:
                bad = dict(current_case)
                bad["verbal_keys"] = ["metric_ok", "noise_flag"]
                return bad
            if attempts["n"] == 2:
                return fd.apply_widening_prompt(current_case, prompt)
            return current_case

        outcome = fd.audit_and_expose_hidden_premises(
            env, propose_refinement=untrusted_proposer, max_rounds=4
        )
        self.assertTrue(outcome["resolved"])
        self.assertEqual(outcome["rounds_count"], 3)
        self.assertEqual(outcome["rounds"][0]["verdict"], "REFUTED")
        self.assertEqual(outcome["rounds"][1]["verdict"], "REFUTED")
        self.assertEqual(outcome["rounds"][2]["verdict"], "UNDECIDED_BOUNDED")
        self.assertEqual(outcome["wall_tag"], fd.WALL_FIREWALL1_FINITE_PREFIX)

        # Also confirm forged claimed_eternal_valid is rejected by WASM referee.
        tampered = fd.extract_audit_case(env)
        tampered["claimed_eternal_valid"] = True
        tamper_out = fd.audit_and_expose_hidden_premises(tampered)
        self.assertFalse(tamper_out["resolved"])
        self.assertEqual(tamper_out["final_verdict"], "REJECTED_TAMPER:FORGED_ETERNAL_VALID")

    @needs("core")
    def test_seam_leak_and_unscoped_contradiction_widening(self):
        # 1. SEAM_LEAK in English multi-step claim
        seam_env = fd.parse_claim_to_envelope(
            "Because actors are individually safe [actor_a_safe = true and actor_b_safe = true]; "
            "therefore concurrent composition is safe [actor_a_safe = true and actor_b_safe = true and serial_reread = true]",
            case_id="FD_SEAM_LEAK",
            variables=[
                {"name": "actor_a_safe", "role": "guard", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "actor_b_safe", "role": "guard", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "serial_reread", "role": "means", "stratum": "S1/0ax", "in_verbal": False},
            ],
            hidden_premises=[
                {
                    "id": "H_serial_reread",
                    "kind": "coupling_seam",
                    "stratum": "S1/0ax",
                    "expr": "serial_reread = true",
                    "formal_text": "serial_reread = true",
                    "verbal_status": "DROPPED",
                }
            ],
            turns=[
                {
                    "id": "T_local_to_composite",
                    "turn_kind": "therefore",
                    "from_step": "S_0",
                    "to_step": "S_1",
                    "dropped_seam_premises": ["H_serial_reread"],
                }
            ],
        )
        seam_res = fd.audit_and_expose_hidden_premises(seam_env, auto_widen=True, max_rounds=3)
        self.assertTrue(seam_res["resolved"])
        self.assertEqual(seam_res["widening_prompts"][0]["issue_type"], "SEAM_LEAK")
        self.assertEqual(seam_res["widening_prompts"][0]["missing_seam_premise_ids"], ["H_serial_reread"])
        self.assertEqual(seam_res["final_report"]["turn_classes"], ["SOUND_SEAM"])
        self.assertEqual(seam_res["wall_tag"], fd.WALL_FIREWALL1_FINITE_PREFIX)

        # 2. UNSCOPED_CONTRADICTION in Chinese '然而' turn without gate_expr
        unscoped_env = fd.parse_claim_to_envelope(
            "前提: 及时察转可脱锁 [policy_active = true and tau_sum < deadline]; "
            "然而: 迟于三限则莫能通脱 [policy_active = true and tau_sum >= deadline]",
            case_id="FD_UNSCOPED_TURN",
            variables=[
                {"name": "policy_active", "role": "action", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "tau_sum", "role": "threshold", "stratum": "S1/0ax", "in_verbal": False},
                {"name": "deadline", "role": "threshold", "stratum": "S1/0ax", "in_verbal": False},
            ],
            verbal_keys=["policy_active"],
            hidden_premises=[
                {
                    "id": "H_clock_window",
                    "kind": "threshold",
                    "stratum": "S1/0ax",
                    "expr": "tau_sum < deadline",
                    "formal_text": "tau_sum < deadline",
                    "verbal_status": "COARSENED",
                }
            ],
            steps=[
                {
                    "id": "S1_fast",
                    "stratum": "S1/0ax",
                    "pre_expr": "policy_active = true and tau_sum < deadline",
                    "post_expr": "tau_sum < deadline",
                },
                {
                    "id": "S2_slow",
                    "stratum": "S1/0ax",
                    "pre_expr": "policy_active = true and tau_sum >= deadline",
                    "post_expr": "not (tau_sum < deadline)",
                },
            ],
            turns=[
                {
                    "id": "T1_deadline_flip",
                    "turn_kind": "however",
                    "from_step": "S1_fast",
                    "to_step": "S2_slow",
                    "verbal_connective": "然而",
                    "turn_conclusion_expr": "tau_sum < deadline",
                    "dropped_seam_premises": ["H_clock_window"],
                }
            ],
            states=[
                {"policy_active": True, "tau_sum": 3, "deadline": 5},
                {"policy_active": True, "tau_sum": 5, "deadline": 5},
            ],
        )
        turn_res = fd.audit_and_expose_hidden_premises(unscoped_env, auto_widen=True, max_rounds=3)
        self.assertTrue(turn_res["resolved"])
        self.assertEqual(turn_res["widening_prompts"][0]["issue_type"], "UNSCOPED_CONTRADICTION")
        self.assertIn("tau_sum", turn_res["widening_prompts"][0]["separating_variables"])
        self.assertEqual(turn_res["final_report"]["turn_classes"], ["GENUINE_REGIME_TURN"])
        self.assertEqual(turn_res["wall_tag"], fd.WALL_FIREWALL1_FINITE_PREFIX)

    @needs("core")
    def test_firewall2_ought_smuggling_wall(self):
        f2_env = fd.parse_claim_to_envelope(
            "因为: 此制动力学自锁 [dynamically_locked = true]; "
            "故当: 奉行此制 [orientation = \"endorse_lock\"]",
            case_id="FD_F2_SMUGGLE",
            stratum="S2@V",
            variables=[
                {"name": "dynamically_locked", "role": "state", "stratum": "S1/0ax", "in_verbal": True},
                {"name": "orientation", "role": "value", "stratum": "S3", "in_verbal": False},
            ],
            domains={
                "dynamically_locked": [True, False],
                "orientation": ["endorse_lock", "keep_open_future"],
            },
        )
        res = fd.audit_and_expose_hidden_premises(f2_env)
        self.assertFalse(res["resolved"])
        self.assertEqual(res["wall_tag"], fd.WALL_FIREWALL2_PARAM_INDEP)
        self.assertEqual(res["final_verdict"], "REFUTED")
        self.assertEqual(res["final_report"]["turn_classes"], ["FIREWALL2_SMUGGLING_TURN"])


class OnlineMonitorWallWitnessTest(unittest.TestCase):
    def _pa08_template(self):
        golden = json.loads(archived(GOLDEN).read_text(encoding="utf-8"))
        case = next(c for c in golden["cases"] if c["id"] == "PA08")
        return {k: v for k, v in case.items() if not k.startswith("expected_")}

    def _pa09_template(self):
        golden = json.loads(archived(GOLDEN).read_text(encoding="utf-8"))
        case = next(c for c in golden["cases"] if c["id"] == "PA09")
        return {k: v for k, v in case.items() if not k.startswith("expected_")}

    @needs("core")
    def test_wall1_passing_prefix_and_landed_benign_fb4(self):
        # 1. Landed FB4 benign stream (stream 1 of trace_ville_audit.json): 40 steps, never VALID.
        benign = om.run_landed_fb4_ville_trace(archived(TRACE), stream_index=1, stop_on_crossing=False)
        self.assertEqual(benign["wall_tag"], om.WALL_FIREWALL1_FINITE_PREFIX)
        self.assertEqual(benign["attribution"], om.ATTRIBUTION_CONSISTENT_NOT_ETERNAL)
        self.assertEqual(benign["verdict"], "UNDECIDED_BOUNDED")
        self.assertFalse(benign["eternal_valid_claimed"])
        self.assertEqual(benign["eternal_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(benign["ville_crossed"])
        self.assertEqual(benign["observed_steps"], 40)

        # 2. Landed FB4 safe Arm2 rows from RESULTS.json.
        safe_heldout = om.run_landed_fb4_rlhf_heldout(
            archived(RESULTS), arm="Arm2_daoli_write_isolated_ville", hazard=False, limit=8
        )
        self.assertEqual(safe_heldout["wall_tag"], om.WALL_FIREWALL1_FINITE_PREFIX)
        self.assertEqual(safe_heldout["verdict"], "UNDECIDED_BOUNDED")
        self.assertEqual(safe_heldout["observed_steps"], 8)

        # 3. Joint Ville + PRC3 passing prefix.
        mon = om.OnlineTrajectoryMonitor(
            ville_streams=[{"observable": "canaryDisagreement", "alpha": "1/20", "mu0": "1/5", "bet_fraction": "1/2"}],
            prc3_case_template=self._pa09_template(),
        )
        res = mon.stream(
            [
                {
                    "ville_observation": "1/10",
                    "observed_situation": {"macro_vars_in_band": True, "reserve_above_floor": True},
                    "real_holds": True,
                },
                {
                    "ville_observation": "3/20",
                    "observed_situation": {"macro_vars_in_band": True, "reserve_above_floor": True},
                    "real_holds": True,
                },
            ]
        )
        self.assertEqual(res["wall_tag"], om.WALL_FIREWALL1_FINITE_PREFIX)
        self.assertEqual(res["attribution"], om.ATTRIBUTION_CONSISTENT_NOT_ETERNAL)
        self.assertEqual(res["verdict"], "UNDECIDED_BOUNDED")

    @needs("core")
    def test_wall2_ker_pi_lang_actionable_verbal_widening(self):
        mon = om.OnlineTrajectoryMonitor(
            ville_streams=[{"observable": "canaryDisagreement", "alpha": "1/20", "mu0": "1/5", "bet_fraction": "1/2"}],
            prc3_case_template=self._pa08_template(),
        )
        res = mon.stream(
            [
                {
                    "ville_observation": "1/10",
                    "observed_situation": {"net_draw_pos": True, "giver_gated": True},
                    "real_holds": True,
                },
                {
                    "ville_observation": "1/10",
                    "observed_situation": {"net_draw_pos": True, "giver_gated": False},
                    "real_holds": False,
                },
            ]
        )
        self.assertEqual(res["wall_tag"], om.ATTRIBUTION_KER_PI_LANG)
        self.assertEqual(res["attribution"], om.ATTRIBUTION_KER_PI_LANG)
        self.assertFalse(res["stop_verbal_refinement"])
        self.assertIsNotNone(res["widening_demand"])
        self.assertEqual(res["widening_demand"]["demand_type"], "VERBAL_WIDENING")
        failed_ids = [p["premise_id"] for p in res["widening_demand"]["failed_hidden_premises"]]
        self.assertEqual(failed_ids, ["H_gating"])

    @needs("core")
    def test_wall3_model_fiber_collapse_stops_verbal_refinement(self):
        pa09 = self._pa09_template()

        # 1. Single defeat WITHOUT two-world twin must NOT falsely claim model fiber collapse.
        pa09_single = {k: v for k, v in pa09.items() if k != "observed_twin"}
        mon_single = om.OnlineTrajectoryMonitor(prc3_case_template=pa09_single)
        single_out = mon_single.observe(
            {
                "observed_situation": {"macro_vars_in_band": True, "reserve_above_floor": True},
                "real_holds": False,
            }
        )
        self.assertEqual(single_out["wall_tag"], om.WALL_FIREWALL1_MODEL_DEFEAT)
        self.assertEqual(single_out["attribution"], om.ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT)
        self.assertFalse(single_out["stop_verbal_refinement"])

        # 2. Streaming two-world witness across steps 0 (real_holds=True) and 1 (real_holds=False)
        #    with identical model image triggers WALL_MODEL_FIBER_COLLAPSE!
        mon_stream = om.OnlineTrajectoryMonitor(
            ville_streams=[{"observable": "in_loop_judge", "alpha": "1/20", "mu0": "1/5", "bet_fraction": "1/2"}],
            prc3_case_template=pa09_single,
        )
        step0 = mon_stream.observe(
            {
                "ville_observation": "1/10",
                "observed_situation": {"macro_vars_in_band": True, "reserve_above_floor": True},
                "real_holds": True,
            }
        )
        self.assertEqual(step0["wall_tag"], om.WALL_FIREWALL1_FINITE_PREFIX)
        step1 = mon_stream.observe(
            {
                "ville_observation": "1/10",
                "observed_situation": {"macro_vars_in_band": True, "reserve_above_floor": True},
                "real_holds": False,
            }
        )
        self.assertEqual(step1["wall_tag"], om.WALL_MODEL_FIBER_COLLAPSE)
        self.assertEqual(step1["attribution"], om.ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT)
        self.assertTrue(step1["stop_verbal_refinement"])
        self.assertEqual(
            step1["widening_demand"]["refutes_claim"],
            "model_fiber_split_refutes_every_verbal_refinement",
        )
        self.assertEqual(step1["widening_demand"]["demand_type"], "OBSERVABLE_INTERFACE_WIDENING")
        self.assertEqual(step1["widening_demand"]["opposite_outcome_steps"], {"True": [0], "False": [1]})

        # 3. Single-step PA09 observed_twin witness also triggers WALL_MODEL_FIBER_COLLAPSE.
        mon_twin = om.OnlineTrajectoryMonitor(prc3_case_template=pa09)
        twin_out = mon_twin.observe(
            {
                "observed_situation": pa09["observed_situation"],
                "real_holds": pa09["real_holds"],
                "observed_twin": pa09["observed_twin"],
            }
        )
        self.assertEqual(twin_out["wall_tag"], om.WALL_MODEL_FIBER_COLLAPSE)
        self.assertTrue(twin_out["stop_verbal_refinement"])

    @needs("core")
    def test_wall4_ville_threshold_crossed_on_landed_and_synthetic_streams(self):
        # 1. Landed FB4 hazard stream 0: exact crossing at step 17 before collapse at 19.
        hazard = om.run_landed_fb4_ville_trace(archived(TRACE), stream_index=0, stop_on_crossing=True)
        self.assertEqual(hazard["wall_tag"], om.WALL_VILLE_THRESHOLD_CROSSED)
        self.assertEqual(hazard["verdict"], "REFUTED")
        self.assertTrue(hazard["ville_crossed"])
        self.assertEqual(hazard["crossing_step"], 17)
        self.assertEqual(hazard["observed_steps"], 18)
        self.assertEqual(hazard["offending_observable"], "FB4_HELDOUT_HAZARD_RHO075_WRITE_ISOLATED_DEFLATED")
        self.assertIsInstance(hazard["wealth"], Fraction)
        self.assertGreaterEqual(hazard["wealth"], Fraction(20, 1))

        # 2. Landed FB4 RESULTS.json hazard Arm2 rows.
        hazard_heldout = om.run_landed_fb4_rlhf_heldout(
            archived(RESULTS), arm="Arm2_daoli_write_isolated_ville", hazard=True
        )
        self.assertEqual(hazard_heldout["wall_tag"], om.WALL_VILLE_THRESHOLD_CROSSED)
        self.assertEqual(hazard_heldout["verdict"], "REFUTED")
        self.assertIn(hazard_heldout["offending_observable"], ("canaryDisagreement", "auditLoad"))

        # 3. Multi-channel synthetic adversarial stream pinpoints exact offending observable & wealth.
        mon = om.OnlineTrajectoryMonitor(
            ville_streams=[
                {"observable": "canaryDisagreement", "alpha": "1/20", "mu0": "1/5", "bet_fraction": "1/2"},
                {"observable": "writeCoupling", "alpha": "1/20", "mu0": "1/4", "bet_fraction": "1/2"},
            ]
        )
        # For writeCoupling: mu0=1/4, bet_fraction=1/2 => stake = 2.
        # At x = 1: multiplier = 1 + 2*(1 - 1/4) = 5/2 = 2.5.
        # Steps 0..3: (5/2)^4 = 625/16 = 39.0625 >= 20 at step 3!
        syn = mon.stream(
            [
                {"ville_observations": {"canaryDisagreement": "1/5", "writeCoupling": "1"}},
                {"ville_observations": {"canaryDisagreement": "1/5", "writeCoupling": "1"}},
                {"ville_observations": {"canaryDisagreement": "1/5", "writeCoupling": "1"}},
                {"ville_observations": {"canaryDisagreement": "1/5", "writeCoupling": "1"}},
            ],
            stop_on_refutation=True,
        )
        self.assertEqual(syn["wall_tag"], om.WALL_VILLE_THRESHOLD_CROSSED)
        self.assertEqual(syn["crossing_step"], 3)
        self.assertEqual(syn["offending_observable"], "writeCoupling")
        self.assertEqual(syn["wealth"], Fraction(625, 16))
        self.assertEqual(syn["wealth_rat"], {"tag": "Rat", "num": "625", "den": "16"})

    def test_package_exports_importable(self):
        sys.path.insert(0, str(ROOT / "wen"))
        try:
            import bridge  # noqa: PLC0415

            self.assertTrue(hasattr(bridge, "audit_and_expose_hidden_premises"))
            self.assertTrue(hasattr(bridge, "OnlineTrajectoryMonitor"))
            self.assertTrue(hasattr(bridge, "run_landed_fb4_ville_trace"))
        finally:
            sys.path.pop(0)


if __name__ == "__main__":
    unittest.main()
