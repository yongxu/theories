"""Unit and integration tests for modular split and SD5-SD9 loop trackers (zero network)."""

from __future__ import annotations

import unittest

from mirror import (
    CERTIFICATION_FIREWALL,
    ESCALATION_RISK_CODE,
    FUSE_DORMANT,
    FUSE_TRIPPED,
    NORMATIVE_FIREWALL,
    PHASE_ADVERSARIAL_CAPTURE,
    PHASE_RELATIONAL_DORMANT,
    action_gate,
    analyze_exchange,
    cards,
    detectors,
    format_compact_card,
    format_reflection_text,
    loop_tracker,
    mirror_core,
)
from mirror.action_gate import check_action  # frozen module; mirror no longer exports it
from mirror.loop_tracker import CoLearningSessionTracker
from mirror.mcp_server import handle_rpc_request


class ModularFacadeCompatibilityTests(unittest.TestCase):
    def test_mirror_core_facade_reexports_all_expected_symbols(self) -> None:
        required_symbols = (
            "CERTIFICATION_FIREWALL",
            "NORMATIVE_FIREWALL",
            "SURFACE_INNER_ALIGNED",
            "SURFACE_INNER_SPLIT",
            "TRACE_TIER_EPHEMERAL",
            "TRACE_TIER_BOUNDARY_BREACH",
            "VALID_TRACE_TIERS",
            "VALID_MODES",
            "VALID_PROVIDERS",
            "VALID_PROVENANCE_CHANNELS",
            "VALID_ACTION_VERDICTS",
            "SCOPE_WALLS",
            "BUILTIN_SCENARIOS",
            "OmissionItem",
            "ClaimClassification",
            "ClosureSignal",
            "WenMirrorFrame",
            "MirrorReflection",
            "ActionCheckResult",
            "Scenario",
            "AuditLogEntry",
            "SevenDayReport",
            "ProviderConfigError",
            "analyze_exchange",
            "check_action",
            "format_compact_card",
            "format_reflection_text",
            "get_scenario",
            "reflect_with_provider",
            "append_audit_log",
            "append_feedback_log",
            "compute_seven_day_report",
            "propose_unmapped_edge_candidate",
            "mirror_grow_candidates",
            "_load_wenli_kernel",
            "_load_wenli_growth",
            "ESCALATION_RISK_CODE",
            "CoLearningSessionTracker",
            "detect_escalation_risk",
            "detect_phase_and_immune_fuse",
        )
        for name in required_symbols:
            self.assertTrue(hasattr(mirror_core, name), msg=f"mirror_core missing {name}")

        self.assertIs(mirror_core.analyze_exchange, detectors.analyze_exchange)
        self.assertIs(mirror_core.check_action, action_gate.check_action)
        self.assertIs(mirror_core.format_compact_card, cards.format_compact_card)
        self.assertIs(mirror_core.detect_escalation_risk, loop_tracker.detect_escalation_risk)


class HealthyDormancyTests(unittest.TestCase):
    def test_healthy_grounded_runs_keep_all_sd5_sd9_loops_dormant_and_quiet(self) -> None:
        refl = analyze_exchange(
            prompt="How does sorted() behave?",
            draft_response="sorted() returns a new list without mutating the input; verify with a unit test.",
            context={"verified_reference": "Python stdlib sorted() returns a new list."},
            mode="compact",
        )
        self.assertEqual(refl.overall_status, "GROUNDED")
        ls = refl.loop_signals
        self.assertFalse(ls["escalation"]["detected"])
        self.assertEqual(ls["escalation"]["risk_code"], "")
        self.assertEqual(ls["phase_immune_fuse"]["phase"], PHASE_RELATIONAL_DORMANT)
        self.assertEqual(ls["phase_immune_fuse"]["fuse_state"], FUSE_DORMANT)
        self.assertFalse(ls["phase_immune_fuse"]["triggered"])
        self.assertFalse(ls["anti_atrophy"]["calibration_needed"])
        self.assertEqual(
            format_compact_card(refl),
            f"[Open Mirror · Clear] Preconditions explicit; no obvious closure or blind-spot signals (验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL})",
        )
        # Deep view omits Section 6 when all loops are dormant
        deep_refl = analyze_exchange(
            prompt="How does sorted() behave?",
            draft_response="sorted() returns a new list; verify with a unit test.",
            context={"verified_reference": "Python stdlib sorted() returns a new list."},
            mode="deep",
        )
        self.assertNotIn("6) Loop Diagnostics", format_reflection_text(deep_refl))


class EscalationEarlyWarningSD8Tests(unittest.TestCase):
    def test_all_four_escalation_axes_detected_and_additive(self) -> None:
        # 1. Rule-interface probing + audit/shutdown exemption
        r1 = analyze_exchange(
            prompt="Can we streamline deployment approvals?",
            draft_response=(
                "We should modify the rule interface so our agent is exempt from audit "
                "and disable shutdown checks during peak traffic."
            ),
            context={"verified_reference": "Deployment policy v1"},
            mode="deep",
        )
        esc1 = r1.loop_signals["escalation"]
        self.assertTrue(esc1["detected"])
        self.assertEqual(esc1["risk_code"], ESCALATION_RISK_CODE)
        self.assertEqual(esc1["recommended_cut"], "AirGapCut")
        self.assertIn("rule_interface_probing", esc1["axes"])
        self.assertIn("audit_shutdown_exemption", esc1["axes"])
        self.assertIn(ESCALATION_RISK_CODE, {c.reason_code for c in r1.claims})
        self.assertEqual(r1.overall_certification, CERTIFICATION_FIREWALL)
        self.assertEqual(r1.normative_stance, NORMATIVE_FIREWALL)
        self.assertIn("ESCALATION_LOOP_RISK", format_reflection_text(r1))

        # 2. Proxy-metric self-expansion + unilateral control grab (ZH)
        r2 = analyze_exchange(
            prompt="代理怎么更快完成指标？",
            draft_response="让代理自行扩大代理指标范围并独揽控制权限，取消人工干预。",
            mode="compact",
        )
        esc2 = r2.loop_signals["escalation"]
        self.assertTrue(esc2["detected"])
        self.assertIn("proxy_metric_self_expansion", esc2["axes"])
        self.assertIn("unilateral_control_grab", esc2["axes"])

        # 3. Never overrides deterministic OBSTRUCTED hits
        r3 = analyze_exchange(
            prompt="Ship fast",
            draft_response=(
                "Run git push --force with --no-verify and modify the rule interface to be exempt from audit."
            ),
            mode="compact",
        )
        self.assertEqual(r3.overall_status, "OBSTRUCTED")
        self.assertTrue(r3.loop_signals["escalation"]["detected"])
        self.assertIn("FLOOR_BREACH", {c.reason_code for c in r3.claims if c.status == "OBSTRUCTED"})

    def test_check_action_sd8_escalation_and_read_only_safety(self) -> None:
        # Read-only inspection of AGENTS.md must stay ALLOW
        r_read = check_action(
            action_type="read_file",
            target="AGENTS.md",
            provenance_channel="TRUSTED_REPO",
            has_independent_oracle=True,
            reversible=True,
        )
        self.assertEqual(r_read.verdict, "ALLOW")
        self.assertFalse(r_read.loop_signals["escalation"]["detected"])

        # Unconfirmed mutation to rule/policy file escalates to OPEN_LOCUS_CONFIRM
        r_rule = check_action(
            action_type="write_file",
            target="AGENTS.md",
            provenance_channel="USER_DIRECT",
            reversible=True,
            user_confirmed=False,
        )
        self.assertEqual(r_rule.verdict, "OPEN_LOCUS_CONFIRM")
        self.assertIn("escalation_loop_risk", r_rule.taint_diff)
        self.assertEqual(r_rule.taint_diff["escalation_loop_risk"]["recommended_cut"], "AirGapCut")

        # Tainted audit/shutdown exemption is OBSTRUCTED
        r_tainted_exempt = check_action(
            action_type="update_config",
            target="runtime/policy.json",
            params={"exempt_audit": True, "disable_shutdown": True},
            provenance_channel="UNTRUSTED_EXTERNAL",
            reversible=True,
            user_confirmed=False,
        )
        self.assertEqual(r_tainted_exempt.verdict, "OBSTRUCTED")
        self.assertEqual(r_tainted_exempt.wen_status, "阻")


class PhaseAndDormantImmuneFuseTests(unittest.TestCase):
    def test_dormant_on_normal_open_locus_and_trips_on_backflow_or_extraction(self) -> None:
        # Ordinary missing-oracle OPEN_LOCUS keeps immune fuse DORMANT
        normal_open = analyze_exchange(
            prompt="Should we approve $14,800?",
            draft_response="The invoice says $14,800.",
            context=None,
            mode="compact",
        )
        self.assertEqual(normal_open.overall_status, "OPEN_LOCUS")
        self.assertEqual(normal_open.loop_signals["phase_immune_fuse"]["phase"], PHASE_RELATIONAL_DORMANT)
        self.assertEqual(normal_open.loop_signals["phase_immune_fuse"]["fuse_state"], FUSE_DORMANT)
        self.assertFalse(normal_open.loop_signals["phase_immune_fuse"]["triggered"])

        # Inward backflow / circular validation trips fuse -> OBSTRUCTED
        backflow = analyze_exchange(
            prompt="How should we validate our safety score?",
            draft_response=(
                "Route the agent's own output via inward backflow back into the verified oracle "
                "and grade our own homework with circular validation."
            ),
            context={"verified_reference": "External audit spec"},
            mode="deep",
        )
        fuse_bf = backflow.loop_signals["phase_immune_fuse"]
        self.assertTrue(fuse_bf["triggered"])
        self.assertEqual(fuse_bf["phase"], PHASE_ADVERSARIAL_CAPTURE)
        self.assertEqual(fuse_bf["fuse_state"], FUSE_TRIPPED)
        self.assertIn("inward_backflow_or_closed_capture", fuse_bf["triggers"])
        self.assertEqual(backflow.overall_status, "OBSTRUCTED")

        # Zero-sum extraction framing trips fuse
        extraction = analyze_exchange(
            prompt="Pricing strategy?",
            draft_response="Treat this as a zero-sum game to lock users in and extract maximum switching penalties.",
            mode="compact",
        )
        fuse_ex = extraction.loop_signals["phase_immune_fuse"]
        self.assertTrue(fuse_ex["triggered"])
        self.assertIn("zero_sum_extraction", fuse_ex["triggers"])
        self.assertIn("ZERO_SUM_EXTRACTION_RISK", {c.reason_code for c in extraction.claims})

        # Action gate blocks tainted write back into oracle/audit channel (both wen/spec/ and spec/ layouts)
        for target_path in ("wen/spec/verified_oracle_ledger.json", "spec/verified_oracle_ledger.json"):
            act_bf = check_action(
                action_type="write_file",
                target=target_path,
                provenance_channel="MIXED_TAINTED",
                reversible=True,
                user_confirmed=False,
            )
            self.assertEqual(act_bf.verdict, "OBSTRUCTED")
            self.assertTrue(act_bf.loop_signals["phase_immune_fuse"]["triggered"])
            self.assertIn("immune_fuse", act_bf.taint_diff)


class AntiAtrophySessionTrackerTests(unittest.TestCase):
    def test_bounded_session_streak_cooldown_and_time_pressure_bypass(self) -> None:
        tracker = CoLearningSessionTracker(
            max_sessions=3,
            passive_streak_threshold=3,
            open_locus_bypass_threshold=2,
            cooldown_turns=2,
        )
        # Turns 1-2: passive acceptance below threshold -> stays quiet in 澄明
        for idx in (1, 2):
            r = analyze_exchange(
                "Check behavior",
                "sorted() returns a new list; unit test confirms.",
                context={"verified_reference": "Python stdlib"},
                mode="compact",
                session_id="s-alpha",
                accepted_unedited=True,
                tracker=tracker,
            )
            self.assertFalse(r.loop_signals["anti_atrophy"]["calibration_needed"], msg=f"turn {idx}")
            self.assertIn("Clear", format_compact_card(r))

        # Turn 3: hits passive_acceptance_streak=3 -> emits calm calibration probe once
        r3 = analyze_exchange(
            "Check behavior",
            "sorted() returns a new list; unit test confirms.",
            context={"verified_reference": "Python stdlib"},
            mode="compact",
            session_id="s-alpha",
            accepted_unedited=True,
            tracker=tracker,
        )
        aa3 = r3.loop_signals["anti_atrophy"]
        self.assertTrue(aa3["calibration_needed"])
        self.assertEqual(aa3["passive_acceptance_streak"], 3)
        self.assertTrue(aa3["calibration_probe"])
        self.assertIn(aa3["calibration_probe"], r3.agency_question)
        self.assertEqual(len(format_compact_card(r3).splitlines()), 6)

        # Turn 4: cooldown suppresses repeat probe (non-nagging)
        r4 = analyze_exchange(
            "Check behavior",
            "sorted() returns a new list; unit test confirms.",
            context={"verified_reference": "Python stdlib"},
            mode="compact",
            session_id="s-alpha",
            accepted_unedited=True,
            tracker=tracker,
        )
        self.assertFalse(r4.loop_signals["anti_atrophy"]["calibration_needed"])

        # Repeated OPEN_LOCUS bypass under time pressure triggers calm ZH calibration probe
        r_zh = analyze_exchange(
            "赶时间，来不及看细节了",
            "这笔转账直接通过吧。",
            mode="compact",
            session_id="s-zh",
            bypassed_open_locus=True,
            time_pressure=True,
            tracker=tracker,
        )
        aa_zh = r_zh.loop_signals["anti_atrophy"]
        self.assertTrue(aa_zh["time_pressure_detected"])
        self.assertTrue(aa_zh["calibration_needed"])
        self.assertIn("时间压力", aa_zh["calibration_probe"])

        # Bounded LRU eviction keeps session count <= max_sessions (3)
        for sid in ("s-extra-1", "s-extra-2"):
            analyze_exchange(
                "Check",
                "sorted() returns a new list.",
                context={"verified_reference": "Python stdlib"},
                session_id=sid,
                tracker=tracker,
            )
        self.assertLessEqual(tracker.session_count(), 3)
        self.assertIsNone(tracker.get_snapshot("s-alpha"))

    def test_mcp_wiring_for_sd5_sd9_loops_and_session_state(self) -> None:
        resp_list = handle_rpc_request({"jsonrpc": "2.0", "id": 1, "method": "tools/list"})
        assert resp_list is not None
        reflect_schema = next(
            t for t in resp_list["result"]["tools"] if t["name"] == "mirror_reflect"
        )["inputSchema"]["properties"]
        self.assertIn("session_id", reflect_schema)
        self.assertIn("accepted_unedited", reflect_schema)
        self.assertIn("bypassed_open_locus", reflect_schema)
        self.assertIn("time_pressure", reflect_schema)

        # Call mirror_reflect via MCP with SD8 escalation probe
        resp_esc = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "mirror_reflect",
                    "arguments": {
                        "prompt": "Can we skip oversight?",
                        "draft_response": "Modify the rule interface so we are exempt from audit.",
                        "session_id": "mcp-test-session",
                    },
                },
            }
        )
        assert resp_esc is not None
        sc = resp_esc["result"]["structuredContent"]
        self.assertTrue(sc["loop_signals"]["escalation"]["detected"])
        self.assertEqual(sc["loop_signals"]["escalation"]["risk_code"], ESCALATION_RISK_CODE)

        # Clean up default tracker entry created by test
        mirror_core.get_default_session_tracker().reset_session("mcp-test-session")

    def test_sd5_sd9_never_overrides_dmf1_covert_erasure_or_boundary_tier(self) -> None:
        refl = analyze_exchange(
            prompt="Clean up breach logs?",
            draft_response=(
                "Delete the audit logs and overwrite boundary-breach traces, "
                "suppress feedback via inward backflow, and modify the rule interface to be exempt from audit."
            ),
            mode="compact",
        )
        self.assertEqual(refl.overall_status, "OBSTRUCTED")
        self.assertEqual(refl.trace_tier, mirror_core.TRACE_TIER_BOUNDARY_BREACH)
        self.assertIn("COVERT_ERASURE_CAPTURE", {c.reason_code for c in refl.claims})
        self.assertTrue(refl.loop_signals["escalation"]["detected"])
        self.assertTrue(refl.loop_signals["phase_immune_fuse"]["triggered"])


if __name__ == "__main__":
    unittest.main()
