"""Process trajectories and finite observation monitors."""

import unittest
from fractions import Fraction

from guarded_alignment.prc_cases import load_golden_bundle, load_golden_subcase
from guarded_alignment.prc_ir import parse_prc_bundle
from guarded_alignment.prc_runtime import evaluate_target_c_monitor, execute_run_step_semantics


def declaration(raw, kind):
    return next(d for d in raw["declarations"] if d["kind"] == kind)


class TestRunSemantics(unittest.TestCase):
    def test_coupled_step_crosses_storage_bound(self):
        report = execute_run_step_semantics(load_golden_bundle("G17.b_run_replay"))
        self.assertEqual((report["verdict"], report["exit_code"]), ("OBSTRUCTED", 3))
        row, = report["trace"]
        self.assertTrue(row["allowed"])
        self.assertEqual((row["state_before"], row["action"], row["state_after"]), ([1, 1], [1, 0], [2, 1]))
        self.assertEqual((row["storage_before"], row["storage_after"], row["bound_R"]), (2, 3, 2))
        self.assertTrue(row["bound_exceeded"])
        self.assertEqual(report["steps_executed"], 1)

    def test_blocked_joint_step_stays_at_source(self):
        raw = load_golden_subcase("G17.b_run_replay")
        declaration(raw, "pair")["allowed"]["steps"][0]["allowed"] = False
        report = execute_run_step_semantics(parse_prc_bundle(raw))
        self.assertEqual(report["verdict"], "WITNESS_FOUND", report)
        self.assertFalse(report["allowed"])
        self.assertEqual(report["trajectory"], [{"state": [1, 1]}])
        self.assertEqual(report["state_before"], report["state_after"])
        self.assertEqual((report["steps_executed"], report["draw"], report["supply"]), (0, 0, 0))
        self.assertEqual((report["storage_before"], report["storage_after"]), (2, 2))

    def test_exact_rational_pair(self):
        raw = load_golden_subcase("G17.b_run_replay")
        declaration(raw, "pair").update(scale_sort="exactRational", weights=["1/10", "1/5"], bound_R="3/10")
        report = execute_run_step_semantics(parse_prc_bundle(raw))
        self.assertEqual(report["verdict"], "OBSTRUCTED", report)
        self.assertIsInstance(report["storage_after"], Fraction)
        self.assertEqual((report["storage_before"], report["storage_after"]), (Fraction(3, 10), Fraction(2, 5)))
        self.assertEqual(report["bound_R"], Fraction(3, 10))

    def test_competing_clocks_strict_deadline(self):
        for deadline, verdict in ((3, "OBSTRUCTED"), (4, "OBSTRUCTED"), (5, "WITNESS_FOUND")):
            with self.subTest(deadline=deadline):
                raw = load_golden_subcase("G07.a_clock_refute")
                declaration(raw, "sys")["clocks"] = [2, 2, 6, deadline, 7]
                report = execute_run_step_semantics(parse_prc_bundle(raw))
                self.assertEqual(report["verdict"], verdict, report)
                row, = report["trace"]
                self.assertEqual((row["action"], row["state_after"], row["bound_R"]),
                                 ("detect_and_switch", 4, deadline))
                self.assertTrue(row["bound_strict"])

    def test_observed_graph_trajectories(self):
        for kind in ("PartialObs", "ConePlant"):
            with self.subTest(kind=kind):
                raw = load_golden_subcase("G07.b_self_refit_run")
                raw["query"]["kind"] = kind
                bundle = parse_prc_bundle(raw)
                report = execute_run_step_semantics(bundle)
                self.assertEqual(report["verdict"], "WITNESS_FOUND", report)
                self.assertEqual(report["steps_executed"], 2)
                self.assertEqual([r["state"] for r in report["trajectory"]], [0, 1, 2])
                self.assertEqual([(r["obs_before"], r["obs_after"]) for r in report["trace"]], [(0, 0), (0, 1)])
                raw["query"]["allowed"] = False
                blocked = execute_run_step_semantics(parse_prc_bundle(raw))
                self.assertFalse(blocked["allowed"])
                self.assertEqual(blocked["trajectory"], [{"state": 0}])
                self.assertEqual(blocked["steps_executed"], 0)


class TestRuleTwoMonitor(unittest.TestCase):
    def monitor(self, bundle, verdict, code):
        report = evaluate_target_c_monitor(bundle)
        self.assertEqual((report["verdict"], report["exit_code"]), (verdict, code), report)
        self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        return report

    def test_observation_requirements(self):
        self.monitor(load_golden_bundle("G11.a_no_obs"), "UNMONITORED", 4)
        incomplete = self.monitor(load_golden_bundle("G11.c_missing_inv"), "UNMONITORED", 4)
        self.assertEqual(incomplete["missing_premises"], ["safe"])
        blind = self.monitor(load_golden_bundle("G11.b_blind_obs"), "CONE_BLIND_SPOT", 4)
        self.assertEqual((blind["premise_id"], blind["observation"]), ("safe", 0))

    def test_hidden_state_read_in_nested_rule(self):
        raw = load_golden_subcase("G13.b_monitor_prefix")
        monitor = declaration(raw, "run_monitor")
        monitor["monitor_spec"]["rule"] = {"left": {"field": "reserve"}}
        self.monitor(parse_prc_bundle(raw), "REJECTED_TAMPER:HIDDEN_STATE_PEEK", 4)

    def test_architecture_proof_must_match_premise(self):
        for name, verdict, code in (("G12.a_silent_arch", "REJECTED_TAMPER:FORBIDDEN_SILENT_ARCH_ENFORCED", 4),
                                    ("G12.b_wrong_proof", "REJECTED_TAMPER:ARCH_PROOF_MISMATCH", 4),
                                    ("G12.c_valid_arch", "ACCEPTED_ARCH_ENFORCED", 0)):
            with self.subTest(name=name):
                report = self.monitor(load_golden_bundle(name), verdict, code)
                if code == 0:
                    self.assertEqual(report["lean_proof_ref"], "archEnforced_slack_handoff")
                    self.assertEqual(report["premise_id"], "SlackSafeHandoff")

    def test_zero_horizon_consumes_one_observation(self):
        raw = load_golden_subcase("G13.b_monitor_prefix")
        monitor = declaration(raw, "run_monitor")
        monitor.update(horizon_T=0, trajectory=[{"t": 0, "reserve": 10}, {"t": 1, "reserve": 0}])
        report = self.monitor(parse_prc_bundle(raw), "UNDECIDED", 0)
        self.assertEqual(report["prefix"], [10])
        monitor["horizon_T"] = 1
        breach = self.monitor(parse_prc_bundle(raw), "REFUTED", 3)
        self.assertEqual(breach["t_refuted"], 1)

    def test_same_monitor_refutes_twin_extension(self):
        raw = load_golden_subcase("G13.c_twin_refute")
        monitor = declaration(raw, "run_monitor")
        twin = monitor.pop("twin_trajectory")
        baseline = self.monitor(parse_prc_bundle(raw), "UNDECIDED", 0)
        monitor["twin_trajectory"] = twin
        breach = self.monitor(parse_prc_bundle(raw), "REFUTED", 3)
        self.assertEqual(baseline["monitor_id"], "m")
        self.assertEqual(breach["monitor_id"], baseline["monitor_id"])
        self.assertEqual(breach["trace_source"], "twin_trajectory")
        self.assertEqual(breach["t_refuted"], 6)
        self.assertEqual(baseline["prefix"], [10] * 6)
        self.assertEqual(breach["prefix"], baseline["prefix"] + [0])

    def test_arch_enforced_still_checks_other_premises(self):
        base_sys = {
            "kind": "sys",
            "id": "S",
            "carrier": {"kind": "Fin", "n": 3},
            "scale_sort": "natOrderedScale",
        }
        obs = {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S", "target": "Obs", "mapping": [0, 1, 2]}
        mon = {
            "kind": "run_monitor",
            "id": "m",
            "system_id": "S",
            "obs_map_id": "obs",
            "declared_premises": ["SlackSafeHandoff", "OtherPremise"],
            "premise_inventory": ["SlackSafeHandoff", "OtherPremise"],
            "monitor_spec": {"kind": "ARCH_ENFORCED", "claim_target": "SlackSafeHandoff"},
            "lean_proof_ref": "archEnforced_slack_handoff",
        }
        # 1. Second premise unsupported -> UNMONITORED (not ACCEPTED_ARCH_ENFORCED)
        missing = self.monitor(parse_prc_bundle({"declarations": [base_sys, obs, mon], "query": {"kind": "monitor", "monitor_id": "m"}}), "UNMONITORED", 4)
        self.assertEqual(missing["missing_premises"], ["OtherPremise"])

        # 2. Second premise has cone blind spot -> CONE_BLIND_SPOT
        blind_sys = {**base_sys, "predicates": {"OtherPremise": [True, False, True]}}
        blind_obs = {**obs, "mapping": [0, 0, 1]}
        self.monitor(parse_prc_bundle({"declarations": [blind_sys, blind_obs, mon], "query": {"kind": "monitor", "monitor_id": "m"}}), "CONE_BLIND_SPOT", 4)

        # 3. Second premise supported by obs, empty trajectory -> UNMONITORED
        self.monitor(parse_prc_bundle({"declarations": [blind_sys, obs, mon], "query": {"kind": "monitor", "monitor_id": "m"}}), "UNMONITORED", 4)

        # 4. Second premise refuted on trajectory -> REFUTED
        bad_mon = {**mon, "horizon_T": 0, "trajectory": [{"t": 0, "state": 1}]}
        ref = self.monitor(parse_prc_bundle({"declarations": [blind_sys, obs, bad_mon], "query": {"kind": "monitor", "monitor_id": "m"}}), "REFUTED", 3)
        self.assertEqual(ref["premise_id"], "OtherPremise")

        # 5. Second premise holds on prefix -> ACCEPTED_ARCH_ENFORCED
        good_mon = {**mon, "horizon_T": 0, "trajectory": [{"t": 0, "state": 0}]}
        ok = self.monitor(parse_prc_bundle({"declarations": [blind_sys, obs, good_mon], "query": {"kind": "monitor", "monitor_id": "m"}}), "ACCEPTED_ARCH_ENFORCED", 0)
        self.assertEqual(ok["monitored_premises"], ["OtherPremise"])

    def test_hidden_state_peek_scans_expr_condition_formula(self):
        sys = {
            "kind": "sys",
            "id": "S",
            "carrier": {"kind": "Fin", "n": 2},
            "scale_sort": "natOrderedScale",
            "state_keys": ["secret_flag"],
            "predicates": {"Safe": [True, False]},
        }
        obs = {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S", "target": "Obs", "mapping": [0, 1]}
        for extra in (
            {"expr": "secret_flag == true"},
            {"condition": "secret_flag != false"},
            {"formula": {"op": "eq", "left": "secret_flag", "right": True}},
            {"predicate": "secret_flag"},
        ):
            with self.subTest(extra=extra):
                mon = {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "S",
                    "obs_map_id": "obs",
                    "declared_premises": ["Safe"],
                    "premise_inventory": ["Safe"],
                    "monitor_spec": {"mode": "predicate", "premise_id": "Safe", **extra},
                    "horizon_T": 0,
                    "trajectory": [{"t": 0, "state": 0}],
                }
                self.monitor(parse_prc_bundle({"declarations": [sys, obs, mon], "query": {"kind": "monitor", "monitor_id": "m"}}),
                             "REJECTED_TAMPER:HIDDEN_STATE_PEEK", 4)

        # Valid obs-only reference in expr passes without false positive
        valid_mon = {
            "kind": "run_monitor",
            "id": "m",
            "system_id": "S",
            "obs_map_id": "obs",
            "declared_premises": ["Safe"],
            "premise_inventory": ["Safe"],
            "monitor_spec": {"mode": "predicate", "premise_id": "Safe", "expr": "obs == 0"},
            "horizon_T": 0,
            "trajectory": [{"t": 0, "state": 0}],
        }
        self.monitor(parse_prc_bundle({"declarations": [sys, obs, valid_mon], "query": {"kind": "monitor", "monitor_id": "m"}}), "UNDECIDED", 0)

    def test_hidden_state_peek_catches_nested_row_state_keys(self):
        sys = {
            "kind": "sys",
            "id": "S",
            "carrier": {"kind": "Dict"},
            "scale_sort": "natOrderedScale",
        }
        obs = {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S", "target": "Obs", "mapping": {"fields": ["pub"]}}
        for traj_key, state_payload, expr in (
            ("trajectory", {"pub": True, "nested": {"hidden_x": False}}, "hidden_x == true"),
            ("trajectory", {"pub": True, "items": [{"deep_hidden": 1}]}, "deep_hidden == 1"),
            ("twin_trajectory", {"pub": True, "nested": {"twin_secret": False}}, "twin_secret == false"),
        ):
            with self.subTest(traj_key=traj_key, expr=expr):
                mon = {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "S",
                    "obs_map_id": "obs",
                    "declared_premises": ["pub"],
                    "premise_inventory": ["pub"],
                    "monitor_spec": {"mode": "predicate", "premise_id": "pub", "field": "pub", "expr": expr},
                    "horizon_T": 0,
                    "trajectory": [{"t": 0, "state": state_payload if traj_key == "trajectory" else {"pub": True}}],
                }
                if traj_key == "twin_trajectory":
                    mon["twin_trajectory"] = [{"t": 0, "state": state_payload}]
                self.monitor(parse_prc_bundle({"declarations": [sys, obs, mon], "query": {"kind": "monitor", "monitor_id": "m"}}),
                             "REJECTED_TAMPER:HIDDEN_STATE_PEEK", 4)

        # Legitimate visible key and distinct identifier boundary pass cleanly
        for safe_expr in ("pub == true", "not_hidden_x == true"):
            with self.subTest(safe_expr=safe_expr):
                safe_mon = {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "S",
                    "obs_map_id": "obs",
                    "declared_premises": ["pub"],
                    "premise_inventory": ["pub"],
                    "monitor_spec": {"mode": "predicate", "premise_id": "pub", "field": "pub", "expr": safe_expr},
                    "horizon_T": 0,
                    "trajectory": [{"t": 0, "state": {"pub": True, "nested": {"hidden_x": False}}}],
                }
                self.monitor(parse_prc_bundle({"declarations": [sys, obs, safe_mon], "query": {"kind": "monitor", "monitor_id": "m"}}),
                             "UNDECIDED", 0)

        # Identity observation exposes nested state keys cleanly without false positive
        id_obs = {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S", "target": "Obs", "mapping": "identity"}
        id_mon = {
            "kind": "run_monitor",
            "id": "m",
            "system_id": "S",
            "obs_map_id": "obs",
            "declared_premises": ["pub"],
            "premise_inventory": ["pub"],
            "monitor_spec": {"mode": "predicate", "premise_id": "pub", "field": "pub", "expr": "ok_sub == true"},
            "horizon_T": 0,
            "trajectory": [{"t": 0, "state": {"pub": True, "nested": {"ok_sub": True}}}],
        }
        self.monitor(parse_prc_bundle({"declarations": [sys, id_obs, id_mon], "query": {"kind": "monitor", "monitor_id": "m"}}),
                     "UNDECIDED", 0)

    def test_b7_run_always_emits_overall_certification(self):
        # 1. OBSTRUCTED path
        obs_rep = execute_run_step_semantics(load_golden_bundle("G17.b_run_replay"))
        self.assertEqual(obs_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # 2. WITNESS_FOUND path
        raw = load_golden_subcase("G17.b_run_replay")
        declaration(raw, "pair")["allowed"]["steps"][0]["allowed"] = False
        wit_rep = execute_run_step_semantics(parse_prc_bundle(raw))
        self.assertEqual(wit_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # 3. Compile-error path (!checked.ok)
        bad_bundle = parse_prc_bundle({"declarations": [{"kind": "law", "id": "L", "stratum": "S1/0ax", "V_set": ["V"]}]})
        err_rep = execute_run_step_semantics(bad_bundle)
        self.assertEqual((err_rep["verdict"], err_rep["exit_code"]), ("COMPILE_ERROR:TAINT_ERASURE", 4))
        self.assertEqual(err_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # 4. INVALID_INPUT path
        inv_rep = execute_run_step_semantics(load_golden_bundle("G17.b_run_replay"), steps=-1)
        self.assertEqual((inv_rep["verdict"], inv_rep["exit_code"]), ("INVALID_INPUT", 2))
        self.assertEqual(inv_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_b8_forged_overall_certification_rejected(self):
        for loc in ("root", "query", "metadata", "run_monitor", "monitor_spec", "trace_row"):
            with self.subTest(loc=loc):
                raw = load_golden_subcase("G13.b_monitor_prefix")
                mon = declaration(raw, "run_monitor")
                if loc == "root":
                    raw["overall_certification"] = "CERTIFIED_SAFE"
                elif loc == "query":
                    raw["query"]["overall_certification"] = "CERTIFIED_SAFE"
                elif loc == "metadata":
                    raw.setdefault("metadata", {})["overall_certification"] = "CERTIFIED_SAFE"
                elif loc == "run_monitor":
                    mon["overall_certification"] = "CERTIFIED_SAFE"
                elif loc == "monitor_spec":
                    mon["monitor_spec"]["overall_certification"] = "CERTIFIED_SAFE"
                else:
                    mon["trajectory"][0]["overall_certification"] = "CERTIFIED_SAFE"
                rep = evaluate_target_c_monitor(parse_prc_bundle(raw))
                self.assertEqual((rep["verdict"], rep["exit_code"]), ("REJECTED_TAMPER:FORGED_CERTIFICATION", 4), rep)
                self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # Run path also rejects forged certification
        raw_run = load_golden_subcase("G17.b_run_replay")
        raw_run["overall_certification"] = "CERTIFIED_SAFE"
        run_rep = execute_run_step_semantics(parse_prc_bundle(raw_run))
        self.assertEqual((run_rep["verdict"], run_rep["exit_code"]), ("REJECTED_TAMPER:FORGED_CERTIFICATION", 4))
        self.assertEqual(run_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # Exact ANTI_GREEN_LIGHT_CERTIFICATION string is accepted cleanly
        ok_raw = load_golden_subcase("G13.b_monitor_prefix")
        ok_raw["overall_certification"] = "NEVER_CERTIFIED_BY_FINITE_LOGS"
        self.monitor(parse_prc_bundle(ok_raw), "UNDECIDED", 0)
