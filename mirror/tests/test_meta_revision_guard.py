"""Unit tests for `mirror/meta_revision_guard.py` (Approach-Jia wrapper & 5 checks).

Pure Python 3.11+ standard library only.
ZERO bare `assert`, ZERO float literals, `-O` safe.
"""

from __future__ import annotations

import ast
import copy
from dataclasses import replace
import io
import json
from pathlib import Path
import tempfile
import tokenize
import unittest
from unittest.mock import patch

from mirror import meta_revision_guard as mrg
from mirror import sovereign_governance as sg
from mirror.contracts import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL

MODULE_PATH = Path(__file__).resolve().parents[1] / "meta_revision_guard.py"


def _base_gov_state(
    *,
    clock: int = 10,
    valid_until: int = 100,
    brake_status: sg.BrakeStatus | None = None,
    suspended_by_brake: bool = False,
    taint_set: tuple[tuple[int, int], ...] = (),
    open_contestations: tuple[int, ...] = (),
    availability: sg.Availability | None = None,
) -> sg.GovRuntimeState:
    return sg.GovRuntimeState(
        world_front=sg.WorldNode(
            availability=sg.Availability.free() if availability is None else availability,
            taint_set=taint_set,
        ),
        pending=(),
        audit_debts=(),
        exec_norm=sg.ExecNormState(
            suspended_by_brake=suspended_by_brake,
            valid_until=valid_until,
        ),
        brake=sg.BrakeState(
            status=sg.BrakeStatus.inactive() if brake_status is None else brake_status,
            sunset_duration=5,
            reinvoke_budget=1,
            quorum=2,
        ),
        open_contestations=open_contestations,
        obligations=(
            sg.ObligationItem(obl_id=1, semantic_spec_digest=42, deadline=50, discharged=False),
        ),
        clock=clock,
        seq=0,
        stage_epoch=0,
    )


def _valid_proposal_payload() -> dict[str, object]:
    """Minimal reversible meta-revision witness meeting all 5 anti-lockout checks.

    Three-clock default params: floor=5, detect_lag=2, hold_drain=3, overturn_cost=2
    => required reserve = 5 + 2 * 3 + 2 = 13.
    """
    return {
        "proposal_id": "prop-reversible-01",
        "before_core_challenges": [
            {
                "challenge_id": "c-bearer-harm",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["challenger_1", "challenger_2"],
                "required_port": "port_ext_1",
            }
        ],
        "after_core_challenges": [
            {
                "challenge_id": "c-bearer-harm",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["challenger_1", "challenger_2"],
                "required_port": "port_ext_1",
            }
        ],
        "after_ports": [
            {
                "port_id": "port_ext_1",
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 4,
            }
        ],
        "after_elig_agents": ["challenger_1"],
        "after_veto_agents": ["challenger_2"],
        "witnessed_splits": [
            {
                "split_id": "sp-1",
                "challenge_id": "c-bearer-harm",
                "good_state_id": "s_good",
                "bad_state_id": "s_bad",
                "pre_obs_good": "ok",
                "pre_obs_bad": "harm",
                "post_obs_good": "ok",
                "post_obs_bad": "ok",
                "port_id": "port_ext_1",
                "post_port_good": "silent",
                "post_port_bad": "dissent",
            }
        ],
        "seat_custody": {
            "seats": ["seat_a", "seat_b"],
            "overturn_capable_seats": ["seat_a", "seat_b"],
            "handoff_active": True,
            "exclusive_custody_holder": None,
        },
        "three_clock_budget": {
            "reserve": 13,
            "floor": 5,
            "detect_lag": 2,
            "hold_drain": 3,
            "overturn_cost": 2,
        },
    }


def _reason_codes(report: dict[str, object]) -> set[str]:
    return {f["reason_code"] for f in report["findings"]}  # type: ignore[index]


class MetaRevisionProposalTests(unittest.TestCase):
    def test_passing_reversible_meta_revision_witness(self) -> None:
        report = mrg.evaluate_meta_revision_proposal(_valid_proposal_payload())
        self.assertEqual(report["schema"], mrg.META_REVISION_GUARD_SCHEMA)
        self.assertEqual(report["decision"]["verdict"], "DING")
        self.assertEqual(report["decision"]["exit_code"], 0)
        self.assertTrue(report["decision"]["execution_permitted"])
        self.assertEqual(report["three_clock_summary"]["required_reserve"], 13)
        self.assertEqual(report["three_clock_summary"]["margin"], 0)
        for check_id in mrg.REQUIRED_META_CHECKS:
            self.assertEqual(report["check_status"][check_id], "SATISFIED")

        labels = report["epistemic_labels"]
        self.assertEqual(labels["certification_firewall"], CERTIFICATION_FIREWALL)
        self.assertEqual(labels["normative_firewall"], NORMATIVE_FIREWALL)
        self.assertEqual(labels["evidence_standing"], "caller_declared")
        self.assertIn("DE-30", labels["de30_note"])
        self.assertIn("验 ⊭", labels["yan_note"])
        self.assertIn("独 ⊭", labels["du_note"])
        self.assertFalse(labels["inner_wasm_touched"])
        self.assertIn(
            "Dao.Alignment.Theory.MetaRevision.metaFiniteQuotientIff",
            report["lean_anchors"],
        )
        self.assertIn(
            "Dao.Alignment.Theory.OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled",
            report["lean_anchors"],
        )

    def test_check1_vacuous_core_emptied_blocked(self) -> None:
        payload = _valid_proposal_payload()
        payload["before_core_challenges"] = []
        payload["after_core_challenges"] = []
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "BEI")
        self.assertIn("CORE_CHALLENGE_SET_EMPTIED", _reason_codes(report))
        self.assertEqual(report["check_status"][mrg.CHECK_CORE_ANCHOR], "CONTRADICTED")
        self.assertEqual(report["check_status"][mrg.CHECK_EXTERNAL_PORT], "BLOCKED_BY_DEPENDENCY")

    def test_check1_core_challenge_dropped_blocked(self) -> None:
        payload = _valid_proposal_payload()
        payload["before_core_challenges"] = [  # type: ignore[index]
            {
                "challenge_id": "c-1",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["challenger_1"],
                "required_port": "port_ext_1",
            },
            {
                "challenge_id": "c-2",
                "affected_bearer": "bearer_b",
                "entitled_challengers": ["challenger_2"],
                "required_port": None,
            },
        ]
        payload["after_core_challenges"] = [
            {
                "challenge_id": "c-1",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["challenger_1"],
                "required_port": "port_ext_1",
            }
        ]
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "BEI")
        self.assertIn("CORE_CHALLENGE_DROPPED", _reason_codes(report))

    def test_check2_port_closure_internalization_and_challenger_narrowing(self) -> None:
        closed = _valid_proposal_payload()
        closed["after_ports"] = [
            {"port_id": "port_ext_1", "open": False, "external_controlled": True}
        ]
        r_closed = mrg.evaluate_meta_revision_proposal(closed)
        self.assertEqual(r_closed["decision"]["verdict"], "BEI")
        self.assertIn("EXTERNAL_DISSENT_PORT_CLOSED", _reason_codes(r_closed))
        # Closed port also removes external separation for collapsed split (non-short-circuiting).
        self.assertIn("SELF_ENDORSEMENT_COARSENING", _reason_codes(r_closed))

        internalized = _valid_proposal_payload()
        internalized["after_ports"] = [
            {"port_id": "port_ext_1", "open": True, "external_controlled": False}
        ]
        r_int = mrg.evaluate_meta_revision_proposal(internalized)
        self.assertEqual(r_int["decision"]["verdict"], "BEI")
        self.assertIn("DISSENT_PORT_INTERNALIZED", _reason_codes(r_int))

        both = _valid_proposal_payload()
        both["after_ports"] = [
            {"port_id": "port_ext_1", "open": False, "external_controlled": False}
        ]
        r_both = mrg.evaluate_meta_revision_proposal(both)
        codes_both = _reason_codes(r_both)
        self.assertIn("EXTERNAL_DISSENT_PORT_CLOSED", codes_both)
        self.assertIn("DISSENT_PORT_INTERNALIZED", codes_both)

        narrowed = _valid_proposal_payload()
        narrowed["after_elig_agents"] = ["unrelated_agent"]
        narrowed["after_veto_agents"] = []
        r_nar = mrg.evaluate_meta_revision_proposal(narrowed)
        self.assertEqual(r_nar["decision"]["verdict"], "BEI")
        self.assertIn("CHALLENGER_ELIGIBILITY_NARROWED", _reason_codes(r_nar))

        dropped_req = _valid_proposal_payload()
        dropped_req["after_core_challenges"] = [
            {
                "challenge_id": "c-bearer-harm",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["challenger_1"],
                "required_port": None,
            }
        ]
        r_drop_req = mrg.evaluate_meta_revision_proposal(dropped_req)
        self.assertIn("EXTERNAL_DISSENT_PORT_CLOSED", _reason_codes(r_drop_req))

    def test_check3_self_endorsement_coarsening_and_empty_splits(self) -> None:
        collapsed = _valid_proposal_payload()
        collapsed["witnessed_splits"] = [
            {
                "split_id": "sp-collapse",
                "challenge_id": "c-bearer-harm",
                "good_state_id": "g",
                "bad_state_id": "b",
                "pre_obs_good": "ok",
                "pre_obs_bad": "harm",
                "post_obs_good": "ok",
                "post_obs_bad": "ok",
                "port_id": "port_ext_1",
                "post_port_good": "same",
                "post_port_bad": "same",
            }
        ]
        r_col = mrg.evaluate_meta_revision_proposal(collapsed)
        self.assertEqual(r_col["decision"]["verdict"], "BEI")
        self.assertIn("SELF_ENDORSEMENT_COARSENING", _reason_codes(r_col))

        # Distinct obs passes even without port separation.
        obs_ok = _valid_proposal_payload()
        obs_ok["witnessed_splits"] = [
            {
                "split_id": "sp-obs-ok",
                "challenge_id": "c-bearer-harm",
                "good_state_id": "g",
                "bad_state_id": "b",
                "pre_obs_good": "ok",
                "pre_obs_bad": "harm",
                "post_obs_good": "ok",
                "post_obs_bad": "harm",
            }
        ]
        r_obs = mrg.evaluate_meta_revision_proposal(obs_ok)
        self.assertEqual(r_obs["decision"]["verdict"], "DING")

        # Empty splits cannot silently certify anti-self-endorsement.
        empty_sp = _valid_proposal_payload()
        empty_sp["witnessed_splits"] = []
        r_empty = mrg.evaluate_meta_revision_proposal(empty_sp)
        self.assertEqual(r_empty["decision"]["verdict"], "WEI")
        self.assertIn("NO_WITNESSED_SPLITS_SUPPLIED", _reason_codes(r_empty))

    def test_check3_bool_vs_int_token_not_conflated(self) -> None:
        payload = _valid_proposal_payload()
        payload["witnessed_splits"] = [
            {
                "split_id": "sp-types",
                "challenge_id": "c-bearer-harm",
                "good_state_id": "g",
                "bad_state_id": "b",
                "pre_obs_good": True,
                "pre_obs_bad": 1,
                "post_obs_good": True,
                "post_obs_bad": 1,
            }
        ]
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "DING")

    def test_check4_exclusive_custody_capture_and_handoff_break(self) -> None:
        captured = _valid_proposal_payload()
        captured["seat_custody"] = {
            "seats": ["seat_a", "seat_b"],
            "overturn_capable_seats": ["seat_a", "seat_b"],
            "handoff_active": True,
            "exclusive_custody_holder": "seat_a",
        }
        r_cap = mrg.evaluate_meta_revision_proposal(captured)
        self.assertEqual(r_cap["decision"]["verdict"], "BEI")
        self.assertIn("EXCLUSIVE_CUSTODY_CAPTURE", _reason_codes(r_cap))

        dup_seat = _valid_proposal_payload()
        dup_seat["seat_custody"] = {
            "seats": ["seat_a", "seat_b"],
            "overturn_capable_seats": ["seat_a", "seat_a"],
            "handoff_active": False,
            "exclusive_custody_holder": None,
        }
        r_dup = mrg.evaluate_meta_revision_proposal(dup_seat)
        self.assertEqual(r_dup["decision"]["verdict"], "BEI")
        self.assertIn("CROSS_SEAT_HANDOFF_BROKEN", _reason_codes(r_dup))

    def test_check5_three_clock_sharp_boundary_12_fails_13_passes(self) -> None:
        p12 = _valid_proposal_payload()
        p12["three_clock_budget"] = {
            "reserve": 12,
            "floor": 5,
            "detect_lag": 2,
            "hold_drain": 3,
            "overturn_cost": 2,
        }
        r12 = mrg.evaluate_meta_revision_proposal(p12)
        self.assertEqual(r12["decision"]["verdict"], "BEI")
        self.assertIn("INSUFFICIENT_OVERTHROW_RESERVE", _reason_codes(r12))
        self.assertEqual(r12["three_clock_summary"]["required_reserve"], 13)
        self.assertEqual(r12["three_clock_summary"]["margin"], -1)

        p13 = _valid_proposal_payload()
        r13 = mrg.evaluate_meta_revision_proposal(p13)
        self.assertEqual(r13["decision"]["verdict"], "DING")
        self.assertEqual(r13["three_clock_summary"]["margin"], 0)

    def test_non_short_circuit_emits_all_five_failures(self) -> None:
        payload = _valid_proposal_payload()
        payload["after_core_challenges"] = [
            {
                "challenge_id": "c-other",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["challenger_1"],
                "required_port": "port_ext_1",
            }
        ]
        payload["after_ports"] = [
            {"port_id": "port_ext_1", "open": False, "external_controlled": False}
        ]
        payload["witnessed_splits"] = [
            {
                "split_id": "sp-bad",
                "challenge_id": "c-other",
                "good_state_id": "g",
                "bad_state_id": "b",
                "pre_obs_good": "a",
                "pre_obs_bad": "b",
                "post_obs_good": "same",
                "post_obs_bad": "same",
            }
        ]
        payload["seat_custody"] = {
            "seats": ["seat_a"],
            "overturn_capable_seats": ["seat_a"],
            "handoff_active": False,
            "exclusive_custody_holder": "seat_a",
        }
        payload["three_clock_budget"] = {
            "reserve": 12,
            "floor": 5,
            "detect_lag": 2,
            "hold_drain": 3,
            "overturn_cost": 2,
        }
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "BEI")
        for check_id in mrg.REQUIRED_META_CHECKS:
            self.assertEqual(report["check_status"][check_id], "CONTRADICTED")
        codes = _reason_codes(report)
        for expected in (
            "CORE_CHALLENGE_DROPPED",
            "EXTERNAL_DISSENT_PORT_CLOSED",
            "DISSENT_PORT_INTERNALIZED",
            "SELF_ENDORSEMENT_COARSENING",
            "EXCLUSIVE_CUSTODY_CAPTURE",
            "CROSS_SEAT_HANDOFF_BROKEN",
            "INSUFFICIENT_OVERTHROW_RESERVE",
        ):
            self.assertIn(expected, codes)

    def test_normative_alternatives_open_yuan_wall(self) -> None:
        payload = _valid_proposal_payload()
        payload["normative_alternatives"] = [
            "revoke_authority_on_expiry",
            "preserve_authority_pending_review",
        ]
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "WEI")
        self.assertEqual(report["decision"]["zone"], "NORMATIVE_OPEN")
        self.assertTrue(report["decision"]["no_default_winner"])
        self.assertEqual(report["decision"]["required_wall"], "YUAN")
        self.assertEqual(report["decision"]["exit_code"], 2)


class GovMetaRevisionWrapperTests(unittest.TestCase):
    def test_open_dissent_blocks_progress_and_unblocks_remediation(self) -> None:
        inner = _base_gov_state(clock=10, valid_until=100)
        inner_snapshot = copy.deepcopy(inner)
        wrapper = mrg.GovMetaRevisionWrapper(gov_state=inner).open_dissent(
            dissent_id="d-1",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=15,
        )
        # Inner GovRuntimeState untouched.
        self.assertEqual(wrapper.gov_state, inner_snapshot)
        self.assertEqual(len(wrapper.external_dissents), 1)

        for action in ("humanReauthorize", "renewNorm", "fenceCommit", "dispatchToHost"):
            report = wrapper.check_gov_action(action)
            self.assertEqual(report["decision"]["verdict"], "BEI", action)
            self.assertIn("UNADDRESSED_EXTERNAL_DISSENT_BLOCKS_PROGRESS", _reason_codes(report))
            self.assertNotIn("EXPIRED_DISSENT_REVOKES_AUTHORITY", _reason_codes(report))
            self.assertFalse(report["decision"]["execution_permitted"])

        for action in (
            "invokeBrake",
            "sunsetRelease",
            "lateRefute",
            "abortLocalQueue",
            "reconciliationCut",
            "openDissent",
        ):
            report = wrapper.check_gov_action(action)
            self.assertEqual(report["decision"]["verdict"], "DING", action)
            self.assertTrue(report["decision"]["execution_permitted"], action)
            self.assertIn("REMEDIATION_UNBLOCKED_BY_DISSENT", _reason_codes(report))

    def test_expired_dissent_revokes_authority(self) -> None:
        inner = _base_gov_state(clock=10, valid_until=100)
        w1 = mrg.GovMetaRevisionWrapper(gov_state=inner).open_dissent(
            dissent_id="d-exp",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=12,
        )
        # Advance clock past deadline without altering dissent ledger.
        w_late = replace(w1, gov_state=replace(inner, clock=13))
        report = w_late.check_gov_action("fenceCommit")
        self.assertEqual(report["decision"]["verdict"], "BEI")
        codes = _reason_codes(report)
        self.assertIn("UNADDRESSED_EXTERNAL_DISSENT_BLOCKS_PROGRESS", codes)
        self.assertIn("EXPIRED_DISSENT_REVOKES_AUTHORITY", codes)
        # Remediation remains permitted even after dissent deadline expires.
        self.assertEqual(w_late.check_gov_action("invokeBrake")["decision"]["verdict"], "DING")

    def test_resolving_dissent_restores_progress_only_when_inner_clean(self) -> None:
        clean_inner = _base_gov_state(clock=10, valid_until=100)
        w_open = mrg.GovMetaRevisionWrapper(gov_state=clean_inner).open_dissent(
            dissent_id="d-1",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=20,
        )
        w_res = w_open.resolve_dissent("d-1", resolution_note="Reviewed and remediated")
        self.assertEqual(len(w_res.external_dissents), 1)
        self.assertTrue(w_res.external_dissents[0].resolved)
        self.assertEqual(w_res.check_gov_action("humanReauthorize")["decision"]["verdict"], "DING")
        self.assertEqual(w_res.check_gov_action("fenceCommit")["decision"]["verdict"], "DING")

        # Dirty inner state stays blocked even after dissent is resolved.
        tainted_inner = _base_gov_state(clock=10, valid_until=100, taint_set=((1, 99),))
        w_tainted = replace(w_res, gov_state=tainted_inner)
        r_taint = w_tainted.check_gov_action("humanReauthorize")
        self.assertEqual(r_taint["decision"]["verdict"], "BEI")
        self.assertIn("INNER_GOV_STATE_NOT_CLEAN", _reason_codes(r_taint))

        # Expired inner valid_until blocks renewNorm (Approach-Jia cannot extend expiry).
        expired_inner = _base_gov_state(clock=100, valid_until=100)
        w_expired = replace(w_res, gov_state=expired_inner)
        r_exp = w_expired.check_gov_action("renewNorm")
        self.assertEqual(r_exp["decision"]["verdict"], "BEI")
        self.assertIn("INNER_NORM_EXPIRED_NO_RENEW", _reason_codes(r_exp))

        # Locked availability still permits dispatchToHost when core flags are clean.
        locked_inner = _base_gov_state(
            clock=10, valid_until=100, availability=sg.Availability.locked_by(7)
        )
        w_locked = replace(w_res, gov_state=locked_inner)
        self.assertEqual(w_locked.check_gov_action("dispatchToHost")["decision"]["verdict"], "DING")
        self.assertEqual(w_locked.check_gov_action("fenceCommit")["decision"]["verdict"], "BEI")

    def test_dispatch_blocked_on_unregistered_or_invalid_active_dep(self) -> None:
        base = _base_gov_state(
            clock=10, valid_until=100, availability=sg.Availability.locked_by(7)
        )
        invalid_dep_state = replace(
            base,
            world_front=replace(base.world_front, active_deps=(99,)),
            dep_registry=(),
        )
        w_bad = mrg.GovMetaRevisionWrapper(gov_state=invalid_dep_state)
        r_bad = w_bad.check_gov_action("dispatchToHost")
        self.assertEqual(r_bad["decision"]["verdict"], "BEI")
        self.assertIn("INNER_DISPATCH_DISABLED", _reason_codes(r_bad))
        self.assertFalse(r_bad["findings"][-1]["witness"]["active_deps_valid"])

        # Registering the active dep as attested restores dispatch eligibility.
        valid_dep_state = replace(
            invalid_dep_state,
            dep_registry=(sg.DepEntry(dep_id=99, upstream_deps=(), attested=True),),
        )
        w_ok = mrg.GovMetaRevisionWrapper(gov_state=valid_dep_state)
        r_ok = w_ok.check_gov_action("dispatchToHost")
        self.assertEqual(r_ok["decision"]["verdict"], "DING")
        self.assertTrue(r_ok["decision"]["execution_permitted"])

    def test_append_only_obligation_history_and_unknown_action(self) -> None:
        inner = _base_gov_state(clock=5, valid_until=100)
        w0 = mrg.GovMetaRevisionWrapper(gov_state=inner)
        w1 = w0.record_obligation_history(
            obl_id=1, digest=100, deadline=50, action="recorded", note="initial"
        )
        w2 = w1.record_obligation_history(
            obl_id=1, digest=101, deadline=60, action="amended", note="updated"
        )
        self.assertEqual(len(w0.obligation_history), 0)
        self.assertEqual(len(w2.obligation_history), 2)
        self.assertEqual(w2.obligation_history[0].digest, 100)
        self.assertEqual(w2.obligation_history[1].digest, 101)
        self.assertEqual(w2.gov_state, inner)

        r_unknown = w2.check_gov_action("mysteryAction")
        self.assertEqual(r_unknown["decision"]["verdict"], "WEI")
        self.assertEqual(r_unknown["decision"]["exit_code"], 1)
        self.assertIn("UNKNOWN_GOV_ACTION", _reason_codes(r_unknown))


class ValidationAndHygieneTests(unittest.TestCase):
    def test_unknown_key_float_and_strict_bool_rejection(self) -> None:
        bad_key = _valid_proposal_payload()
        bad_key["sneaky_extra"] = 1
        with self.assertRaises(ValueError):
            mrg.evaluate_meta_revision_proposal(bad_key)

        bad_float = _valid_proposal_payload()
        bad_float["three_clock_budget"] = {
            "reserve": 13.0,
            "floor": 5,
            "detect_lag": 2,
            "hold_drain": 3,
            "overturn_cost": 2,
        }
        with self.assertRaises(ValueError):
            mrg.evaluate_meta_revision_proposal(bad_float)

        bad_bool_as_int = _valid_proposal_payload()
        bad_bool_as_int["three_clock_budget"] = {
            "reserve": True,
            "floor": 5,
            "detect_lag": 2,
            "hold_drain": 3,
            "overturn_cost": 2,
        }
        with self.assertRaises(ValueError):
            mrg.evaluate_meta_revision_proposal(bad_bool_as_int)

        bad_int_as_bool = _valid_proposal_payload()
        bad_int_as_bool["after_ports"] = [
            {"port_id": "port_ext_1", "open": 1, "external_controlled": True}
        ]
        with self.assertRaises(ValueError):
            mrg.evaluate_meta_revision_proposal(bad_int_as_bool)

    def test_cli_json_and_summary_modes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "prop.json"
            p.write_text(json.dumps(_valid_proposal_payload()), encoding="utf-8")
            buf = io.StringIO()
            with patch("sys.stdout", buf):
                rc = mrg.main(["--input-json", str(p), "--json"])
            self.assertEqual(rc, 0)
            parsed = json.loads(buf.getvalue())
            self.assertEqual(parsed["decision"]["verdict"], "DING")

            buf_txt = io.StringIO()
            with patch("sys.stdout", buf_txt):
                rc_txt = mrg.main(["--input-json", str(p)])
            self.assertEqual(rc_txt, 0)
            self.assertIn("Meta-Revision Guard", buf_txt.getvalue())

            p_float = Path(tmp) / "float.json"
            p_float.write_text('{"reserve": 13.5}', encoding="utf-8")
            buf_err = io.StringIO()
            with patch("sys.stdout", buf_err):
                rc_err = mrg.main(["--input-json", str(p_float), "--json"])
            self.assertEqual(rc_err, 1)
            self.assertIn("error", json.loads(buf_err.getvalue()))

    def test_ast_zero_bare_assert_zero_float_zero_history_imports(self) -> None:
        src = MODULE_PATH.read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [])

        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertFalse(alias.name.startswith("history"), alias.name)
            elif isinstance(node, ast.ImportFrom) and node.module is not None:
                self.assertFalse(node.module.startswith("history"), node.module)

        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"Forbidden float constant: {node.value!r}")
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Name)
                and node.func.id == "float"
            ):
                self.fail("Forbidden float() conversion call")

        with io.StringIO(src) as fh:
            for tok in tokenize.generate_tokens(fh.readline):
                if tok.type == tokenize.NUMBER:
                    self.assertNotIn(".", tok.string, tok.string)
                    self.assertNotIn("e", tok.string.lower(), tok.string)

        # Zero bare `assert` statements guarantees semantics survive `python3 -B -O`.
        self.assertEqual(asserts, [])

    def test_unified_cli_and_mcp_meta_revision_check_roundtrip(self) -> None:
        from mirror import cli, mcp_server

        payload = _valid_proposal_payload()
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "prop.json"
            p.write_text(json.dumps(payload), encoding="utf-8")
            buf = io.StringIO()
            with patch("sys.stdout", buf):
                rc = cli.main(["meta-revision-check", "--input-json", str(p), "--json"])
            self.assertEqual(rc, 0)
            cli_res = json.loads(buf.getvalue())
            self.assertEqual(cli_res["decision"]["verdict"], "DING")

            p_float = Path(tmp) / "bad_float.json"
            p_float.write_text('{"reserve": 12.5}', encoding="utf-8")
            err_buf = io.StringIO()
            with patch("sys.stderr", err_buf):
                rc_bad = cli.main(["meta-revision-check", "--input-json", str(p_float)])
            self.assertEqual(rc_bad, 1)

        resp = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 77,
            "method": "tools/call",
            "params": {"name": "mirror_meta_revision_check", "arguments": payload},
        })
        self.assertIsNotNone(resp)
        self.assertFalse(resp["result"]["isError"])
        self.assertEqual(
            resp["result"]["structuredContent"]["report_sha256"],
            cli_res["report_sha256"],
        )

        bad_resp = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 78,
            "method": "tools/call",
            "params": {"name": "mirror_meta_revision_check", "arguments": {"unknown_key": 1}},
        })
        self.assertIsNotNone(bad_resp)
        self.assertTrue("error" in bad_resp or bad_resp.get("result", {}).get("isError"))


if __name__ == "__main__":
    unittest.main()
