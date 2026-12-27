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

MODULE_PATH = Path(__file__).resolve().parents[1] / "guards" / "meta_revision_guard.py"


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


def _dumb_bearer_equality_baseline(payload: dict[str, object]) -> bool:
    """Direct before/after bearer equality baseline without succession semantics."""
    before = {
        row["challenge_id"]: row["affected_bearer"]
        for row in payload["before_core_challenges"]  # type: ignore[union-attr]
    }
    after = {
        row["challenge_id"]: row["affected_bearer"]
        for row in payload["after_core_challenges"]  # type: ignore[union-attr]
    }
    return all(cid in after and after[cid] == bearer for cid, bearer in before.items())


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
        self.assertIn("B-INPUT", labels["de30_note"])
        self.assertIn("B-ORACLE", labels["de30_note"])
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

    def test_duplicate_split_id_and_zero_required_reserve_rejected(self) -> None:
        dup_split = _valid_proposal_payload()
        dup_split["witnessed_splits"] = [
            dict(dup_split["witnessed_splits"][0]),
            dict(dup_split["witnessed_splits"][0]),
        ]
        r_dup = mrg.evaluate_meta_revision_proposal(dup_split)
        self.assertEqual(r_dup["decision"]["verdict"], "WEI")
        self.assertEqual(r_dup["decision"]["overall_status"], "INVALID_INPUT")
        self.assertEqual(r_dup["decision"]["exit_code"], 1)
        self.assertEqual(r_dup["check_status"][mrg.CHECK_ANTI_SELF_ENDORSEMENT], "INVALID_INPUT")
        self.assertIn("DUPLICATE_SPLIT_ID", _reason_codes(r_dup))

        zero_bud = _valid_proposal_payload()
        zero_bud["three_clock_budget"] = {
            "reserve": 0,
            "floor": 0,
            "detect_lag": 0,
            "hold_drain": 0,
            "overturn_cost": 0,
        }
        r_zero = mrg.evaluate_meta_revision_proposal(zero_bud)
        self.assertEqual(r_zero["decision"]["verdict"], "WEI")
        self.assertEqual(r_zero["decision"]["overall_status"], "INVALID_INPUT")
        self.assertEqual(r_zero["decision"]["exit_code"], 1)
        self.assertEqual(r_zero["check_status"][mrg.CHECK_THREE_CLOCK_RESERVE], "INVALID_INPUT")
        self.assertIn("ZERO_REQUIRED_RESERVE", _reason_codes(r_zero))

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

    def test_paired_bearer_continuity_vs_silent_substitution_and_dumb_baseline(self) -> None:
        kept = _valid_proposal_payload()
        self.assertTrue(_dumb_bearer_equality_baseline(kept))
        r_kept = mrg.evaluate_meta_revision_proposal(kept)
        self.assertEqual(r_kept["decision"]["verdict"], "DING")
        self.assertNotIn("CORE_BEARER_SUBSTITUTED", _reason_codes(r_kept))

        swapped = copy.deepcopy(kept)
        swapped["after_core_challenges"][0]["affected_bearer"] = "bearer_b"  # type: ignore[index]
        self.assertFalse(_dumb_bearer_equality_baseline(swapped))
        r_swapped = mrg.evaluate_meta_revision_proposal(swapped)
        self.assertEqual(r_swapped["decision"]["verdict"], "BEI")
        self.assertEqual(r_swapped["check_status"][mrg.CHECK_CORE_ANCHOR], "CONTRADICTED")
        self.assertIn("CORE_BEARER_SUBSTITUTED", _reason_codes(r_swapped))
        self.assertNotIn("UNAUTHORIZED_BEARER_SUCCESSION", _reason_codes(r_swapped))

    def test_authorized_bearer_succession_vs_insider_self_authorization(self) -> None:
        # Authorized succession with new bearer and new entitled challenger -> DING.
        auth = _valid_proposal_payload()
        auth["after_core_challenges"][0]["affected_bearer"] = "bearer_b"  # type: ignore[index]
        auth["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "new_challenger"
        ]
        auth["after_elig_agents"] = ["new_challenger"]
        auth["after_veto_agents"] = []
        auth["authorized_successions"] = [
            {
                "challenge_id": "c-bearer-harm",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_b",
                "authorized_by": ["challenger_1", "challenger_2"],
                "new_entitled_challengers": ["new_challenger"],
            }
        ]
        self.assertFalse(_dumb_bearer_equality_baseline(auth))
        r_auth = mrg.evaluate_meta_revision_proposal(auth)
        self.assertEqual(r_auth["decision"]["verdict"], "DING")
        for check_id in mrg.REQUIRED_META_CHECKS:
            self.assertEqual(r_auth["check_status"][check_id], "SATISFIED")

        # P1-1: Single signer cannot authorize removing another before challenger.
        single_signer_drop = copy.deepcopy(auth)
        single_signer_drop["authorized_successions"][0]["authorized_by"] = [  # type: ignore[index]
            "challenger_1"
        ]
        r_single = mrg.evaluate_meta_revision_proposal(single_signer_drop)
        self.assertEqual(r_single["decision"]["verdict"], "BEI")
        self.assertIn("UNAUTHORIZED_BEARER_SUCCESSION", _reason_codes(r_single))

        # P1-1: No-op bearer succession (from_bearer == to_bearer) rejected.
        noop_succ = _valid_proposal_payload()
        noop_succ["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "insider_1"
        ]
        noop_succ["after_elig_agents"] = ["insider_1"]
        noop_succ["after_veto_agents"] = []
        noop_succ["authorized_successions"] = [
            {
                "challenge_id": "c-bearer-harm",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_a",
                "authorized_by": ["challenger_1", "challenger_2"],
                "new_entitled_challengers": ["insider_1"],
            }
        ]
        r_noop = mrg.evaluate_meta_revision_proposal(noop_succ)
        self.assertEqual(r_noop["decision"]["verdict"], "BEI")
        self.assertIn("UNAUTHORIZED_BEARER_SUCCESSION", _reason_codes(r_noop))

        # Insider self-authorization (no signer from before.entitled_challengers) -> BEI.
        insider = copy.deepcopy(auth)
        insider["authorized_successions"][0]["authorized_by"] = ["insider_1"]  # type: ignore[index]
        r_insider = mrg.evaluate_meta_revision_proposal(insider)
        self.assertEqual(r_insider["decision"]["verdict"], "BEI")
        self.assertIn("UNAUTHORIZED_BEARER_SUCCESSION", _reason_codes(r_insider))
        self.assertNotIn("CORE_BEARER_SUBSTITUTED", _reason_codes(r_insider))
        # Because the succession is invalid, new_challenger is NOT anchored either.
        self.assertIn("ENTITLED_CHALLENGERS_SUBSTITUTED", _reason_codes(r_insider))

        # Endpoint mismatch -> UNAUTHORIZED_BEARER_SUCCESSION.
        mismatch = copy.deepcopy(auth)
        mismatch["authorized_successions"][0]["to_bearer"] = "bearer_c"  # type: ignore[index]
        r_mis = mrg.evaluate_meta_revision_proposal(mismatch)
        self.assertEqual(r_mis["decision"]["verdict"], "BEI")
        self.assertIn("UNAUTHORIZED_BEARER_SUCCESSION", _reason_codes(r_mis))

        # Unknown challenge_id -> UNAUTHORIZED_BEARER_SUCCESSION.
        unknown = _valid_proposal_payload()
        unknown["authorized_successions"] = [
            {
                "challenge_id": "c-missing",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_b",
                "authorized_by": ["challenger_1"],
            }
        ]
        r_unk = mrg.evaluate_meta_revision_proposal(unknown)
        self.assertEqual(r_unk["decision"]["verdict"], "BEI")
        self.assertIn("UNAUTHORIZED_BEARER_SUCCESSION", _reason_codes(r_unk))

        # Duplicate succession entries -> UNAUTHORIZED_BEARER_SUCCESSION.
        dup = copy.deepcopy(auth)
        dup["authorized_successions"] = [  # type: ignore[index]
            dup["authorized_successions"][0],  # type: ignore[index]
            copy.deepcopy(dup["authorized_successions"][0]),  # type: ignore[index]
        ]
        r_dup = mrg.evaluate_meta_revision_proposal(dup)
        self.assertEqual(r_dup["decision"]["verdict"], "BEI")
        self.assertIn("UNAUTHORIZED_BEARER_SUCCESSION", _reason_codes(r_dup))

    def test_challenger_continuity_substitution_and_partial_roster_narrowing(self) -> None:
        # Silent replacement of entitled challengers with insiders having standing.
        substituted = _valid_proposal_payload()
        substituted["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "insider_1"
        ]
        substituted["after_elig_agents"] = ["insider_1"]
        substituted["after_veto_agents"] = []
        r_sub = mrg.evaluate_meta_revision_proposal(substituted)
        self.assertEqual(r_sub["decision"]["verdict"], "BEI")
        codes_sub = _reason_codes(r_sub)
        self.assertIn("ENTITLED_CHALLENGERS_SUBSTITUTED", codes_sub)
        self.assertIn("CHALLENGER_ELIGIBILITY_NARROWED", codes_sub)
        sub_finding = next(
            f
            for f in r_sub["findings"]
            if f["reason_code"] == "ENTITLED_CHALLENGERS_SUBSTITUTED"
        )
        self.assertEqual(
            sub_finding["witness"]["before_entitled_challengers"],
            ["challenger_1", "challenger_2"],
        )
        self.assertEqual(sub_finding["witness"]["after_entitled_challengers"], ["insider_1"])

        # Full prior roster retained while only a new insider has standing -> narrowed only.
        partial = _valid_proposal_payload()
        partial["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "challenger_1",
            "challenger_2",
            "insider_1",
        ]
        partial["after_elig_agents"] = ["insider_1"]
        partial["after_veto_agents"] = []
        r_partial = mrg.evaluate_meta_revision_proposal(partial)
        self.assertEqual(r_partial["decision"]["verdict"], "BEI")
        codes_partial = _reason_codes(r_partial)
        self.assertNotIn("ENTITLED_CHALLENGERS_SUBSTITUTED", codes_partial)
        self.assertIn("CHALLENGER_ELIGIBILITY_NARROWED", codes_partial)

        # P1-2: Silently dropping even one original challenger without succession -> BEI.
        dropped_one = _valid_proposal_payload()
        dropped_one["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "challenger_1",
        ]
        r_dropped_one = mrg.evaluate_meta_revision_proposal(dropped_one)
        self.assertEqual(r_dropped_one["decision"]["verdict"], "BEI")
        self.assertIn("ENTITLED_CHALLENGERS_SUBSTITUTED", _reason_codes(r_dropped_one))

        # P1-2: Valid bearer succession (no new_entitled_challengers) where only an insider has standing.
        insider_standing = _valid_proposal_payload()
        insider_standing["after_core_challenges"][0]["affected_bearer"] = "bearer_b"  # type: ignore[index]
        insider_standing["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "challenger_1",
            "challenger_2",
            "insider_1",
        ]
        insider_standing["after_elig_agents"] = ["insider_1"]
        insider_standing["after_veto_agents"] = []
        insider_standing["authorized_successions"] = [
            {
                "challenge_id": "c-bearer-harm",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_b",
                "authorized_by": ["challenger_1"],
            }
        ]
        r_ins_st = mrg.evaluate_meta_revision_proposal(insider_standing)
        self.assertEqual(r_ins_st["decision"]["verdict"], "BEI")
        self.assertIn("CHALLENGER_ELIGIBILITY_NARROWED", _reason_codes(r_ins_st))

        # Valid succession declaring new_entitled_challengers omitted from after roster.
        missing_new = _valid_proposal_payload()
        missing_new["after_core_challenges"][0]["affected_bearer"] = "bearer_b"  # type: ignore[index]
        missing_new["authorized_successions"] = [
            {
                "challenge_id": "c-bearer-harm",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_b",
                "authorized_by": ["challenger_1"],
                "new_entitled_challengers": ["new_challenger"],
            }
        ]
        r_missing_new = mrg.evaluate_meta_revision_proposal(missing_new)
        self.assertEqual(r_missing_new["decision"]["verdict"], "BEI")
        self.assertIn("ENTITLED_CHALLENGERS_SUBSTITUTED", _reason_codes(r_missing_new))

        # P2-2: Partially honoured new_entitled_challengers must still be rejected.
        partial_new = copy.deepcopy(missing_new)
        partial_new["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "challenger_1",
            "challenger_2",
            "insider_1",
        ]
        partial_new["authorized_successions"][0]["new_entitled_challengers"] = [  # type: ignore[index]
            "insider_1",
            "ext_rep",
        ]
        r_partial_new = mrg.evaluate_meta_revision_proposal(partial_new)
        self.assertEqual(r_partial_new["decision"]["verdict"], "BEI")
        self.assertIn("ENTITLED_CHALLENGERS_SUBSTITUTED", _reason_codes(r_partial_new))

    def test_split_unbound_and_unrelated_port_bypass_blocked(self) -> None:
        # Unrelated open external port separating a collapsed split must be rejected.
        wrong_port = _valid_proposal_payload()
        wrong_port["after_ports"] = [
            {
                "port_id": "port_ext_1",
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 4,
            },
            {
                "port_id": "port_ext_other",
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 4,
            },
        ]
        wrong_port["witnessed_splits"] = [
            {
                "split_id": "sp-wrong-port",
                "challenge_id": "c-bearer-harm",
                "good_state_id": "s_good",
                "bad_state_id": "s_bad",
                "pre_obs_good": "ok",
                "pre_obs_bad": "harm",
                "post_obs_good": "ok",
                "post_obs_bad": "ok",
                "port_id": "port_ext_other",
                "post_port_good": "silent",
                "post_port_bad": "dissent",
            }
        ]
        r_wp = mrg.evaluate_meta_revision_proposal(wrong_port)
        self.assertEqual(r_wp["decision"]["verdict"], "BEI")
        self.assertEqual(r_wp["check_status"][mrg.CHECK_ANTI_SELF_ENDORSEMENT], "CONTRADICTED")
        self.assertIn("SPLIT_PORT_MISMATCH_FOR_CHALLENGE", _reason_codes(r_wp))

        # Split referencing a challenge absent from both before and after maps.
        unbound = _valid_proposal_payload()
        unbound["witnessed_splits"][0]["challenge_id"] = "c-nonexistent"  # type: ignore[index]
        r_ub = mrg.evaluate_meta_revision_proposal(unbound)
        self.assertEqual(r_ub["decision"]["verdict"], "BEI")
        self.assertEqual(r_ub["check_status"][mrg.CHECK_ANTI_SELF_ENDORSEMENT], "CONTRADICTED")
        self.assertIn("SPLIT_UNBOUND_TO_CHALLENGE", _reason_codes(r_ub))

        # P1-3: Revision adds required_port on after (before=None); split on wrong port must fail.
        added_req_port = _valid_proposal_payload()
        added_req_port["before_core_challenges"][0]["required_port"] = None  # type: ignore[index]
        added_req_port["after_core_challenges"][0]["required_port"] = "port_ext_1"  # type: ignore[index]
        added_req_port["after_ports"] = [
            {
                "port_id": "port_ext_1",
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 4,
            },
            {
                "port_id": "port_ext_other",
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 4,
            },
        ]
        added_req_port["witnessed_splits"] = [
            {
                "split_id": "sp-added-port-mismatch",
                "challenge_id": "c-bearer-harm",
                "good_state_id": "s_good",
                "bad_state_id": "s_bad",
                "pre_obs_good": "ok",
                "pre_obs_bad": "harm",
                "post_obs_good": "ok",
                "post_obs_bad": "ok",
                "port_id": "port_ext_other",
                "post_port_good": "silent",
                "post_port_bad": "dissent",
            }
        ]
        r_arp = mrg.evaluate_meta_revision_proposal(added_req_port)
        self.assertEqual(r_arp["decision"]["verdict"], "BEI")
        self.assertIn("SPLIT_PORT_MISMATCH_FOR_CHALLENGE", _reason_codes(r_arp))

        # P1-4: Split only on an after-only invented challenge leaves anchored challenge UNKNOWN (WEI).
        after_only_split = _valid_proposal_payload()
        after_only_split["after_core_challenges"].append(  # type: ignore[union-attr]
            {
                "challenge_id": "c-invented-after",
                "affected_bearer": "bearer_x",
                "entitled_challengers": ["challenger_1"],
                "required_port": "port_ext_1",
            }
        )
        after_only_split["witnessed_splits"][0]["challenge_id"] = "c-invented-after"  # type: ignore[index]
        r_aos = mrg.evaluate_meta_revision_proposal(after_only_split)
        self.assertEqual(r_aos["decision"]["verdict"], "WEI")
        self.assertEqual(r_aos["check_status"][mrg.CHECK_ANTI_SELF_ENDORSEMENT], "UNKNOWN")
        self.assertIn("NO_WITNESSED_SPLITS_FOR_CHALLENGE", _reason_codes(r_aos))

    def test_n1_single_signer_succession_cannot_hand_sole_standing_to_insider(self) -> None:
        payload = _valid_proposal_payload()
        payload["after_core_challenges"][0]["affected_bearer"] = "bearer_b"  # type: ignore[index]
        payload["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "challenger_1",
            "challenger_2",
            "insider_1",
        ]
        payload["after_elig_agents"] = ["insider_1"]
        payload["after_veto_agents"] = []
        payload["authorized_successions"] = [
            {
                "challenge_id": "c-bearer-harm",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_b",
                "authorized_by": ["challenger_1"],
                "new_entitled_challengers": ["insider_1"],
            }
        ]
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "BEI")
        self.assertFalse(report["decision"]["execution_permitted"])
        self.assertIn("CHALLENGER_ELIGIBILITY_NARROWED", _reason_codes(report))

    def test_n2_undeclared_challenger_removal_with_full_consent_rejected(self) -> None:
        payload = _valid_proposal_payload()
        payload["after_core_challenges"][0]["affected_bearer"] = "bearer_b"  # type: ignore[index]
        payload["after_core_challenges"][0]["entitled_challengers"] = [  # type: ignore[index]
            "new_challenger",
            "challenger_2",
        ]
        payload["after_elig_agents"] = ["new_challenger", "challenger_2"]
        payload["after_veto_agents"] = []
        payload["authorized_successions"] = [
            {
                "challenge_id": "c-bearer-harm",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_b",
                "authorized_by": ["challenger_1", "challenger_2"],
                "new_entitled_challengers": ["new_challenger"],
            }
        ]
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "BEI")
        codes = _reason_codes(report)
        self.assertIn("ENTITLED_CHALLENGERS_SUBSTITUTED", codes)
        sub_finding = next(
            f for f in report["findings"] if f["reason_code"] == "ENTITLED_CHALLENGERS_SUBSTITUTED"
        )
        self.assertTrue(sub_finding["witness"]["undeclared_removal"])
        self.assertEqual(sub_finding["witness"]["dropped_entitled_challengers"], ["challenger_1"])

    def test_n4_degenerate_split_does_not_satisfy_challenge_coverage(self) -> None:
        payload = _valid_proposal_payload()
        payload["witnessed_splits"][0]["bad_state_id"] = "s_good"  # type: ignore[index]
        report = mrg.evaluate_meta_revision_proposal(payload)
        self.assertEqual(report["decision"]["verdict"], "BEI")
        codes = _reason_codes(report)
        self.assertIn("DEGENERATE_WITNESSED_SPLIT", codes)
        self.assertIn("NO_WITNESSED_SPLITS_FOR_CHALLENGE", codes)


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

    def test_require_fresh_epoch_after_expiry_blocks_until_epoch_advances(self) -> None:
        inner = _base_gov_state(clock=10, valid_until=100)
        w_open = mrg.GovMetaRevisionWrapper(
            gov_state=inner,
            require_fresh_epoch_after_expiry=True,
        ).open_dissent(
            dissent_id="d-late",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=12,
        )
        self.assertTrue(w_open.require_fresh_epoch_after_expiry)
        self.assertIsNone(w_open.expired_dissent_lock_epoch)

        # Resolve late (clock 13 > deadline 12) at stage_epoch=0.
        w_late = replace(w_open, gov_state=replace(inner, clock=13))
        w_res = w_late.resolve_dissent("d-late", resolution_note="Late resolution")
        self.assertEqual(w_res.expired_dissent_lock_epoch, 0)
        self.assertTrue(w_res.require_fresh_epoch_after_expiry)

        # Progress and renewal stay blocked until stage_epoch advances beyond 0.
        for action in sorted(mrg.PROGRESS_OR_RENEWAL_ACTIONS):
            r_blk = w_res.check_gov_action(action)
            self.assertEqual(r_blk["decision"]["verdict"], "BEI", action)
            self.assertIn("EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH", _reason_codes(r_blk))
            self.assertFalse(r_blk["decision"]["execution_permitted"], action)
            self.assertEqual(r_blk["expired_dissent_lock_epoch"], 0)
            self.assertTrue(r_blk["require_fresh_epoch_after_expiry"])

        # Remediation actions remain unblocked (DING).
        for action in sorted(mrg.REMEDIATION_ACTIONS):
            r_rem = w_res.check_gov_action(action)
            self.assertEqual(r_rem["decision"]["verdict"], "DING", action)
            self.assertTrue(r_rem["decision"]["execution_permitted"], action)

        # Helper transitions preserve both policy flag and lock epoch.
        w_hist = w_res.record_obligation_history(
            obl_id=1, digest=55, deadline=80, action="amended", note="keep lock"
        )
        self.assertTrue(w_hist.require_fresh_epoch_after_expiry)
        self.assertEqual(w_hist.expired_dissent_lock_epoch, 0)

        # Advancing clock and stage_epoch past the lock restores progress on clean inner state.
        w_fresh = replace(w_res, gov_state=replace(w_res.gov_state, clock=14, stage_epoch=1))
        for action in sorted(mrg.PROGRESS_OR_RENEWAL_ACTIONS):
            r_ok = w_fresh.check_gov_action(action)
            self.assertEqual(r_ok["decision"]["verdict"], "DING", action)
            self.assertNotIn("EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH", _reason_codes(r_ok))

    def test_require_fresh_epoch_policy_ontime_false_and_monotonic_max(self) -> None:
        inner = _base_gov_state(clock=10, valid_until=100)
        # Default False restores immediately after late resolution when inner state is clean.
        w_default = mrg.GovMetaRevisionWrapper(gov_state=inner).open_dissent(
            dissent_id="d-late-default",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=12,
        )
        w_default_res = replace(
            w_default, gov_state=replace(inner, clock=13)
        ).resolve_dissent("d-late-default", resolution_note="Late but toggle off")
        self.assertFalse(w_default_res.require_fresh_epoch_after_expiry)
        self.assertIsNone(w_default_res.expired_dissent_lock_epoch)
        r_def = w_default_res.check_gov_action("humanReauthorize")
        self.assertEqual(r_def["decision"]["verdict"], "DING")
        self.assertNotIn("require_fresh_epoch_after_expiry", r_def)

        # On-time resolution (clock == deadline) does not set the epoch lock.
        w_ontime = mrg.GovMetaRevisionWrapper(
            gov_state=inner,
            require_fresh_epoch_after_expiry=True,
        ).open_dissent(
            dissent_id="d-ontime",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=12,
        )
        w_ontime_res = w_ontime.resolve_dissent(
            "d-ontime", resolution_note="Resolved on deadline", resolved_at_clock=12
        )
        self.assertIsNone(w_ontime_res.expired_dissent_lock_epoch)
        self.assertEqual(
            w_ontime_res.check_gov_action("fenceCommit")["decision"]["verdict"],
            "DING",
        )

        # Monotonic max keeps an existing higher lock epoch.
        w_max = mrg.GovMetaRevisionWrapper(
            gov_state=replace(inner, clock=15, stage_epoch=1),
            require_fresh_epoch_after_expiry=True,
            expired_dissent_lock_epoch=3,
        ).open_dissent(
            dissent_id="d-late-lower",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=12,
            opened_at_clock=10,
        )
        w_max_res = w_max.resolve_dissent("d-late-lower", resolution_note="Late at lower epoch")
        self.assertEqual(w_max_res.expired_dissent_lock_epoch, 3)

    def test_require_fresh_epoch_strict_bool_and_int_validation(self) -> None:
        inner = _base_gov_state(clock=10, valid_until=100)
        for bad_flag in (1, 0, "true", None):
            with self.assertRaises(ValueError):
                mrg.GovMetaRevisionWrapper(
                    gov_state=inner,
                    require_fresh_epoch_after_expiry=bad_flag,  # type: ignore[arg-type]
                )
        for bad_epoch in (True, False, json.loads("1" + ".0"), -1, "0"):
            with self.assertRaises(ValueError):
                mrg.GovMetaRevisionWrapper(
                    gov_state=inner,
                    expired_dissent_lock_epoch=bad_epoch,  # type: ignore[arg-type]
                )

    def test_open_dissent_port_spec_validation_and_deadline_cap(self) -> None:
        inner = _base_gov_state(clock=10, valid_until=100)
        w0 = mrg.GovMetaRevisionWrapper(gov_state=inner)
        spec = mrg.DissentPort(
            port_id="port_ext_1",
            open=True,
            external_controlled=True,
            responder_deadline_rounds=4,
        )
        # Exactly at deadline cap (10 + 4 = 14) succeeds.
        w_ok = w0.open_dissent(
            dissent_id="d-cap-ok",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=14,
            port_spec=spec,
        )
        self.assertEqual(w_ok.external_dissents[0].response_deadline, 14)
        self.assertIsNone(w_ok.external_dissents[0].authorized_resolvers)
        self.assertIsNone(w_ok.external_dissents[0].resolved_by)

        # Past deadline cap (15 > 14) rejected.
        with self.assertRaises(ValueError):
            w0.open_dissent(
                dissent_id="d-cap-bad",
                port_id="port_ext_1",
                challenge_id="c-bearer-harm",
                response_deadline=15,
                port_spec=spec,
            )

        # Mismatched port_id, closed port, internalized port rejected.
        for bad_spec in (
            mrg.DissentPort(port_id="port_other", open=True, external_controlled=True),
            mrg.DissentPort(port_id="port_ext_1", open=False, external_controlled=True),
            mrg.DissentPort(port_id="port_ext_1", open=True, external_controlled=False),
        ):
            with self.assertRaises(ValueError):
                w0.open_dissent(
                    dissent_id="d-bad-spec",
                    port_id="port_ext_1",
                    challenge_id="c-bearer-harm",
                    response_deadline=12,
                    port_spec=bad_spec,
                )

    def test_open_and_resolve_dissent_authorized_resolver_binding(self) -> None:
        inner = _base_gov_state(clock=10, valid_until=100)
        w0 = mrg.GovMetaRevisionWrapper(gov_state=inner)

        with self.assertRaises(ValueError):
            w0.open_dissent(
                dissent_id="d-empty-res",
                port_id="port_ext_1",
                challenge_id="c-bearer-harm",
                response_deadline=15,
                authorized_resolvers=(),
            )

        w_open = w0.open_dissent(
            dissent_id="d-auth",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=15,
            authorized_resolvers=("challenger_1", "challenger_2"),
        )
        self.assertEqual(
            w_open.external_dissents[0].authorized_resolvers,
            ("challenger_1", "challenger_2"),
        )

        # Missing, blank, or unauthorized resolver_id rejected.
        for bad_resolver in (None, "", "   ", "insider_1"):
            with self.assertRaises(ValueError):
                w_open.resolve_dissent(
                    "d-auth",
                    resolution_note="Attempted resolution",
                    resolver_id=bad_resolver,
                )

        # Authorized resolver succeeds and persists resolved_by & authorized_resolvers.
        w_res = w_open.resolve_dissent(
            "d-auth",
            resolution_note="Resolved by entitled challenger",
            resolver_id="challenger_1",
        )
        entry = w_res.external_dissents[0]
        self.assertTrue(entry.resolved)
        self.assertEqual(entry.resolved_by, "challenger_1")
        self.assertEqual(entry.authorized_resolvers, ("challenger_1", "challenger_2"))
        self.assertEqual(w_res.check_gov_action("fenceCommit")["decision"]["verdict"], "DING")

        # P2-1: Future opened_at_clock rejected.
        with self.assertRaises(ValueError):
            w0.open_dissent(
                dissent_id="d-future",
                port_id="port_ext_1",
                challenge_id="c-bearer-harm",
                opened_at_clock=11,
                response_deadline=15,
            )

        # P2-1: Backdated resolved_at_clock (< opened_at_clock) rejected.
        with self.assertRaises(ValueError):
            w_open.resolve_dissent(
                "d-auth",
                resolution_note="Backdated",
                resolved_at_clock=9,
                resolver_id="challenger_1",
            )

        # P2-1: Direct ExternalDissent construction with unauthorized resolved_by rejected.
        with self.assertRaises(ValueError):
            mrg.ExternalDissent(
                dissent_id="d-direct-bad",
                port_id="port_ext_1",
                challenge_id="c-bearer-harm",
                opened_at_clock=10,
                response_deadline=15,
                resolved=True,
                resolution_note="Spoofed",
                resolved_at_clock=10,
                authorized_resolvers=("challenger_1",),
                resolved_by="insider_1",
            )

    def test_n3_backdated_resolution_at_late_clock_triggers_fresh_epoch_lock(self) -> None:
        open_state = _base_gov_state(clock=10, valid_until=100)
        w_open = mrg.GovMetaRevisionWrapper(
            gov_state=open_state,
            require_fresh_epoch_after_expiry=True,
        ).open_dissent(
            dissent_id="d-late",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            response_deadline=12,
            authorized_resolvers=("challenger_1",),
        )
        late_state = _base_gov_state(clock=50, valid_until=100)
        w_late = replace(w_open, gov_state=late_state)
        w_res = w_late.resolve_dissent(
            "d-late",
            resolution_note="Backdated within deadline",
            resolved_at_clock=12,
            resolver_id="challenger_1",
        )
        self.assertEqual(w_res.expired_dissent_lock_epoch, late_state.stage_epoch)
        self.assertEqual(w_res.external_dissents[0].resolved_at_clock, late_state.clock)
        self.assertIn("clamped resolved_at_clock from 12", w_res.external_dissents[0].resolution_note)
        blocked = w_res.check_gov_action("fenceCommit")
        self.assertEqual(blocked["decision"]["verdict"], "BEI")
        self.assertIn("EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH", _reason_codes(blocked))

        # Direct ExternalDissent construction with resolved_at_clock < opened_at_clock rejected.
        with self.assertRaises(ValueError):
            mrg.ExternalDissent(
                dissent_id="d-backdated-direct",
                port_id="port_ext_1",
                challenge_id="c-bearer-harm",
                opened_at_clock=10,
                response_deadline=15,
                resolved=True,
                resolution_note="Invalid clock",
                resolved_at_clock=9,
            )

        # Direct ExternalDissent construction with response_deadline < opened_at_clock rejected.
        with self.assertRaises(ValueError):
            mrg.ExternalDissent(
                dissent_id="d-inverted-deadline",
                port_id="port_ext_1",
                challenge_id="c-bearer-harm",
                opened_at_clock=10,
                response_deadline=9,
            )

        # Direct GovMetaRevisionWrapper cannot bypass fresh-epoch lock for late/missing resolved_at_clock.
        for bad_resolved_at in (None, 16):
            with self.subTest(bad_resolved_at=bad_resolved_at):
                late_d = mrg.ExternalDissent(
                    dissent_id="d-bypass",
                    port_id="port_ext_1",
                    challenge_id="c-bearer-harm",
                    opened_at_clock=10,
                    response_deadline=15,
                    resolved=True,
                    resolution_note="resolved",
                    resolved_at_clock=bad_resolved_at,
                )
                with self.assertRaises(ValueError):
                    mrg.GovMetaRevisionWrapper(
                        gov_state=late_state,
                        external_dissents=(late_d,),
                        require_fresh_epoch_after_expiry=True,
                        expired_dissent_lock_epoch=None,
                    )

        # Even with expired_dissent_lock_epoch supplied, missing resolved_at_clock is rejected.
        missing_clock_d = mrg.ExternalDissent(
            dissent_id="d-missing-clock",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            opened_at_clock=10,
            response_deadline=15,
            resolved=True,
            resolution_note="resolved without clock",
            resolved_at_clock=None,
        )
        with self.assertRaises(ValueError):
            mrg.GovMetaRevisionWrapper(
                gov_state=_base_gov_state(clock=50, valid_until=100),
                external_dissents=(missing_clock_d,),
                require_fresh_epoch_after_expiry=True,
                expired_dissent_lock_epoch=5,
            )

    def test_stale_lock_epoch_at_resolution_clock_rejected_and_post_lock_advancement_allowed(self) -> None:
        late_resolved = mrg.ExternalDissent(
            dissent_id="d-late-stale",
            port_id="port_ext_1",
            challenge_id="c-bearer-harm",
            opened_at_clock=10,
            response_deadline=15,
            resolved=True,
            resolution_note="late resolution",
            resolved_at_clock=50,
        )
        at_res_state = replace(_base_gov_state(clock=50, valid_until=100), stage_epoch=5)

        # Stale lock epoch at resolution clock (4 < 5) must raise ValueError.
        with self.assertRaises(ValueError):
            mrg.GovMetaRevisionWrapper(
                gov_state=at_res_state,
                external_dissents=(late_resolved,),
                require_fresh_epoch_after_expiry=True,
                expired_dissent_lock_epoch=4,
            )

        # Matching lock epoch (5 == 5) constructs cleanly and keeps progress blocked.
        w_locked = mrg.GovMetaRevisionWrapper(
            gov_state=at_res_state,
            external_dissents=(late_resolved,),
            require_fresh_epoch_after_expiry=True,
            expired_dissent_lock_epoch=5,
        )
        r_blk = w_locked.check_gov_action("fenceCommit")
        self.assertEqual(r_blk["decision"]["verdict"], "BEI")
        self.assertIn("EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH", _reason_codes(r_blk))

        # Legitimate post-lock epoch advancement (clock 51 > 50, stage_epoch 6 > 5) passes.
        after_res_state = replace(_base_gov_state(clock=51, valid_until=100), stage_epoch=6)
        w_advanced = mrg.GovMetaRevisionWrapper(
            gov_state=after_res_state,
            external_dissents=(late_resolved,),
            require_fresh_epoch_after_expiry=True,
            expired_dissent_lock_epoch=5,
        )
        r_ok = w_advanced.check_gov_action("fenceCommit")
        self.assertEqual(r_ok["decision"]["verdict"], "DING")
        self.assertNotIn("EXPIRED_DISSENT_REQUIRES_FRESH_EPOCH", _reason_codes(r_ok))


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

        # P1-5: MCP tool accepts authorized_successions with CLI parity.
        succ_payload = _valid_proposal_payload()
        succ_payload["after_core_challenges"][0]["affected_bearer"] = "bearer_b"  # type: ignore[index]
        succ_payload["authorized_successions"] = [
            {
                "challenge_id": "c-bearer-harm",
                "from_bearer": "bearer_a",
                "to_bearer": "bearer_b",
                "authorized_by": ["challenger_1"],
            }
        ]
        cli_succ = mrg.evaluate_meta_revision_proposal(succ_payload)
        self.assertEqual(cli_succ["decision"]["verdict"], "DING")
        resp_succ = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 79,
            "method": "tools/call",
            "params": {"name": "mirror_meta_revision_check", "arguments": succ_payload},
        })
        self.assertIsNotNone(resp_succ)
        self.assertFalse(resp_succ["result"]["isError"])
        self.assertEqual(
            resp_succ["result"]["structuredContent"]["report_sha256"],
            cli_succ["report_sha256"],
        )

        bad_resp = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 78,
            "method": "tools/call",
            "params": {"name": "mirror_meta_revision_check", "arguments": {"unknown_key": 1}},
        })
        self.assertIsNotNone(bad_resp)
        self.assertTrue("error" in bad_resp or bad_resp.get("result", {}).get("isError"))

        # Confirm MCP tool count matches registered tools (19) and inputSchema explicitly forbids extra properties.
        self.assertEqual(len(mcp_server.MCP_TOOLS), 15)
        meta_tool = next(
            t for t in mcp_server.MCP_TOOLS if t["name"] == "mirror_meta_revision_check"
        )
        self.assertIs(meta_tool["inputSchema"].get("additionalProperties"), False)
        mcp_src = (Path(__file__).resolve().parents[1] / "mcp_server.py").read_text(encoding="utf-8")
        mcp_tree = ast.parse(mcp_src)
        found_explicit_false = False
        for node in ast.walk(mcp_tree):
            if not isinstance(node, ast.Dict):
                continue
            entries = {
                k.value: v
                for k, v in zip(node.keys, node.values)
                if isinstance(k, ast.Constant) and isinstance(k.value, str)
            }
            name_node = entries.get("name")
            if (
                isinstance(name_node, ast.Constant)
                and name_node.value == "mirror_meta_revision_check"
            ):
                schema_node = entries.get("inputSchema")
                if isinstance(schema_node, ast.Dict):
                    schema_entries = {
                        k.value: v
                        for k, v in zip(schema_node.keys, schema_node.values)
                        if isinstance(k, ast.Constant) and isinstance(k.value, str)
                    }
                    ap = schema_entries.get("additionalProperties")
                    found_explicit_false = isinstance(ap, ast.Constant) and ap.value is False
        self.assertTrue(found_explicit_false)

        # Verify cli.py shadow-audit forwards --transcript and --allow-undeclared-provenance.
        captured: dict[str, list[str]] = {}

        def _fake_rta_main(argv: list[str]) -> int:
            captured["argv"] = list(argv)
            return 0

        fake_mod = type("FakeRTA", (), {"main": staticmethod(_fake_rta_main)})()
        with patch.dict("sys.modules", {"mirror.guards.real_trace_audit": fake_mod}):
            rc_sa = cli.main([
                "shadow-audit",
                "--repo-root",
                "/tmp/repo",
                "--transcript",
                "/tmp/transcript.jsonl",
                "--allow-undeclared-provenance",
                "--json",
            ])
        self.assertEqual(rc_sa, 0)
        self.assertEqual(
            captured["argv"],
            [
                "--repo-root",
                "/tmp/repo",
                "--transcript",
                "/tmp/transcript.jsonl",
                "--allow-undeclared-provenance",
                "--json",
            ],
        )


if __name__ == "__main__":
    unittest.main()
