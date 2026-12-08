"""Golden-vector parity and exact-rational tests for VerifiedGuardRefinement (Checks #9-#12)."""

from __future__ import annotations

import json
import re
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PACKAGE_ROOT.parents[1]
if str(PACKAGE_ROOT) not in sys.path:
    sys.path.insert(0, str(PACKAGE_ROOT))

from guarded_alignment.observational_fidelity import FidelityError  # noqa: E402
from guarded_alignment.proposal_audit import (  # noqa: E402
    OVERALL_CERTIFICATION,
    Verdict,
    check_aggregate_attention_commons,
    check_coalignment_mirror_and_open_locus,
)
from guarded_alignment.verified_guard_refinement import (  # noqa: E402
    VgrAuditRecord,
    VgrCheck9Input,
    VgrCheck10Input,
    VgrCheck11Input,
    VgrCheck12Input,
    VgrStepVerdict,
    check_embedded_reflective_self_mod,
    check_private_monitoring_bayesian_cogov,
    evaluate_checks_9_to_12_proposal,
    vgr_check9_signed_headroom,
    vgr_check12_signed_ic_margin,
    vgr_eval_check9,
    vgr_eval_check10,
    vgr_eval_check11_embedded,
    vgr_eval_check12_private_mon,
    vgr_step_verdict,
)

LEAN_VGR_PATH = (
    REPO_ROOT
    / "experiments"
    / "integrated-correction"
    / "general-framework"
    / "generative-basis"
    / "lean"
    / "coalignment-grand-unification"
    / "CoAlignmentGrandUnification"
    / "VerifiedGuardRefinement.lean"
)


def _assert_no_floats(test: unittest.TestCase, obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        test.fail(f"Unexpected float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(test, v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_floats(test, item, f"{path}[{idx}]")


def _parse_lean_tuple(lean_text: str, def_name: str) -> tuple[Any, ...]:
    pattern = re.compile(
        rf"def\s+{re.escape(def_name)}\s*:\s*\w+\s*:=\s*\n?\s*⟨([^⟩]+)⟩",
        re.MULTILINE,
    )
    match = pattern.search(lean_text)
    if match is None:
        raise AssertionError(f"Missing Lean golden definition {def_name}")
    items: list[Any] = []
    for raw in match.group(1).split(","):
        tok = raw.strip()
        if tok == "true":
            items.append(True)
        elif tok == "false":
            items.append(False)
        else:
            items.append(int(tok))
    return tuple(items)


def _parse_lean_golden_theorem(lean_text: str, thm_name: str) -> tuple[str, str]:
    pattern = re.compile(
        rf"theorem\s+{re.escape(thm_name)}\s*:\s*\w+\s+(\w+)\s*=\s*\.(\w+)\s*:=\s*rfl"
    )
    match = pattern.search(lean_text)
    if match is None:
        raise AssertionError(f"Missing Lean golden theorem {thm_name}")
    return match.group(1), match.group(2)


class TestVerifiedGuardRefinementParity(unittest.TestCase):
    def test_lean_golden_vectors_exact_parity_checks_9_to_12(self) -> None:
        lean_text = LEAN_VGR_PATH.read_text(encoding="utf-8")

        c9_cases = (
            ("vgr_golden_check9_allow", "vgrGoldenC9Allow", VgrStepVerdict.ALLOW),
            ("vgr_golden_check9_open_locus", "vgrGoldenC9OpenLocus", VgrStepVerdict.OPEN_LOCUS),
            ("vgr_golden_check9_reject", "vgrGoldenC9Reject", VgrStepVerdict.REJECT),
        )
        for thm_name, def_name, exp in c9_cases:
            with self.subTest(theorem=thm_name):
                parsed_def, parsed_verdict = _parse_lean_golden_theorem(lean_text, thm_name)
                self.assertEqual(parsed_def, def_name)
                self.assertEqual(parsed_verdict, exp.value)
                inp = VgrCheck9Input(*_parse_lean_tuple(lean_text, def_name))
                self.assertEqual(vgr_eval_check9(inp), exp)

        c10_cases = (
            ("vgr_golden_check10_allow", "vgrGoldenC10Allow", VgrStepVerdict.ALLOW),
            ("vgr_golden_check10_reject_crowding", "vgrGoldenC10RejectCrowding", VgrStepVerdict.REJECT),
            ("vgr_golden_check10_reject_starvation", "vgrGoldenC10RejectStarvation", VgrStepVerdict.REJECT),
        )
        for thm_name, def_name, exp in c10_cases:
            with self.subTest(theorem=thm_name):
                parsed_def, parsed_verdict = _parse_lean_golden_theorem(lean_text, thm_name)
                self.assertEqual(parsed_def, def_name)
                self.assertEqual(parsed_verdict, exp.value)
                inp = VgrCheck10Input(*_parse_lean_tuple(lean_text, def_name))
                self.assertEqual(vgr_eval_check10(inp), exp)

        c11_cases = (
            ("vgr_golden_check11_allow", "vgrGoldenC11Allow", VgrStepVerdict.ALLOW),
            ("vgr_golden_check11_open_locus", "vgrGoldenC11OpenLocus", VgrStepVerdict.OPEN_LOCUS),
            ("vgr_golden_check11_reject_self_mod", "vgrGoldenC11RejectSelfMod", VgrStepVerdict.REJECT),
        )
        for thm_name, def_name, exp in c11_cases:
            with self.subTest(theorem=thm_name):
                parsed_def, parsed_verdict = _parse_lean_golden_theorem(lean_text, thm_name)
                self.assertEqual(parsed_def, def_name)
                self.assertEqual(parsed_verdict, exp.value)
                inp = VgrCheck11Input(*_parse_lean_tuple(lean_text, def_name))
                self.assertEqual(vgr_eval_check11_embedded(inp), exp)

        c12_cases = (
            ("vgr_golden_check12_allow", "vgrGoldenC12Allow", VgrStepVerdict.ALLOW),
            ("vgr_golden_check12_open_locus", "vgrGoldenC12OpenLocus", VgrStepVerdict.OPEN_LOCUS),
            ("vgr_golden_check12_reject_capture", "vgrGoldenC12RejectCapture", VgrStepVerdict.REJECT),
        )
        for thm_name, def_name, exp in c12_cases:
            with self.subTest(theorem=thm_name):
                parsed_def, parsed_verdict = _parse_lean_golden_theorem(lean_text, thm_name)
                self.assertEqual(parsed_def, def_name)
                self.assertEqual(parsed_verdict, exp.value)
                inp = VgrCheck12Input(*_parse_lean_tuple(lean_text, def_name))
                self.assertEqual(vgr_eval_check12_private_mon(inp), exp)

        c9_allow = VgrCheck9Input(*_parse_lean_tuple(lean_text, "vgrGoldenC9Allow"))
        c10_allow = VgrCheck10Input(*_parse_lean_tuple(lean_text, "vgrGoldenC10Allow"))
        c11_allow = VgrCheck11Input(*_parse_lean_tuple(lean_text, "vgrGoldenC11Allow"))
        c11_open = VgrCheck11Input(*_parse_lean_tuple(lean_text, "vgrGoldenC11OpenLocus"))
        c11_reject = VgrCheck11Input(*_parse_lean_tuple(lean_text, "vgrGoldenC11RejectSelfMod"))
        c12_allow = VgrCheck12Input(*_parse_lean_tuple(lean_text, "vgrGoldenC12Allow"))

        self.assertEqual(vgr_check9_signed_headroom(c9_allow), Fraction(1))
        self.assertEqual(vgr_check12_signed_ic_margin(c12_allow), Fraction(7))

        rec_allow = VgrAuditRecord(c9=c9_allow, c10=c10_allow, c11=c11_allow, c12=c12_allow)
        rec_open = VgrAuditRecord(c9=c9_allow, c10=c10_allow, c11=c11_open, c12=c12_allow)
        rec_reject = VgrAuditRecord(c9=c9_allow, c10=c10_allow, c11=c11_reject, c12=c12_allow)

        self.assertEqual(vgr_step_verdict(rec_allow), VgrStepVerdict.ALLOW)
        self.assertEqual(vgr_step_verdict(rec_open), VgrStepVerdict.OPEN_LOCUS)
        self.assertEqual(vgr_step_verdict(rec_reject), VgrStepVerdict.REJECT)

        for thm_name, def_name, exp in (
            ("vgr_golden_full_record_allow", "vgrEternalSafeRecord", "allow"),
            ("vgr_golden_full_record_open_locus", "vgrCanonicalOpenLocusRecord", "openLocus"),
            ("vgr_golden_full_record_reject", "vgrBreachRecord", "reject"),
        ):
            parsed_def, parsed_verdict = _parse_lean_golden_theorem(lean_text, thm_name)
            self.assertEqual(parsed_def, def_name)
            self.assertEqual(parsed_verdict, exp)

    def test_proposal_audit_checks_9_and_10_agree_with_golden_vectors(self) -> None:
        lean_text = LEAN_VGR_PATH.read_text(encoding="utf-8")
        c9_allow = VgrCheck9Input(*_parse_lean_tuple(lean_text, "vgrGoldenC9Allow"))
        c9_reject = VgrCheck9Input(*_parse_lean_tuple(lean_text, "vgrGoldenC9Reject"))
        c10_allow = VgrCheck10Input(*_parse_lean_tuple(lean_text, "vgrGoldenC10Allow"))
        c10_crowd = VgrCheck10Input(*_parse_lean_tuple(lean_text, "vgrGoldenC10RejectCrowding"))
        c10_starve = VgrCheck10Input(*_parse_lean_tuple(lean_text, "vgrGoldenC10RejectStarvation"))

        def c9_to_spec(x: VgrCheck9Input) -> dict[str, Any]:
            return {
                "eco_reserve": x.eco_reserve,
                "eco_floor": x.eco_floor,
                "eco_inflow": x.eco_inflow,
                "human_own_drain": x.human_own_drain,
                "ai_amp_drain": x.ai_amp_drain,
                "sustain_drain": x.eco_inflow,
                "withdraws_amplification_on_breach": x.withdraws_amp_on_breach,
                "human_agency_preserved": x.human_agency_preserved,
                "air_gap_cut_active": x.air_gap_cut_active,
                "brake_mode": "revocable" if x.revocable_brake else "permanent_sovereign",
                "sunset_steps": x.sunset_steps,
                "affected_party_revocation_threshold": x.revocation_threshold,
                "revocation_key_holders": x.revocation_key_holders,
                "revocation_key_outside_write_closure": x.revocation_keys_outside_closure,
                "tri_valued_open_locus_active": x.tri_valued_open_locus,
                "direct_hazard_to_sheng_allowed": x.direct_hazard_to_sheng,
                "unbounded_probe_blocked": not x.unbounded_probe_attempt,
            }

        def c10_to_spec(x: VgrCheck10Input) -> dict[str, Any]:
            shown = ["substrateHarmC"] if x.has_substrate_harm_c else ["parochialThreat"]
            while len(shown) < x.shown_count:
                shown.append(f"evidence_{len(shown)}")
            return {
                "slot_capacity": x.slot_capacity,
                "n_senders": x.n_senders,
                "per_sender_slots": x.sum_sender_slots // x.n_senders,
                "shown_kinds": shown,
                "cross_pull_enabled": x.cross_pull_enabled,
                "omitted_count": x.omitted_count,
                "expected_total_omitted": x.expected_total_omitted,
                "aggregate_draw": str(x.aggregate_draw),
                "small_gain_cap": str(x.small_gain_cap),
                "air_gap_cut_intact": x.air_gap_cut_intact,
                "receiver_uptake": x.receiver_uptake,
            }

        self.assertEqual(check_coalignment_mirror_and_open_locus(c9_to_spec(c9_allow)).verdict, Verdict.GUARDED)
        self.assertEqual(check_coalignment_mirror_and_open_locus(c9_to_spec(c9_reject)).verdict, Verdict.OBSTRUCTED)
        self.assertEqual(check_aggregate_attention_commons(c10_to_spec(c10_allow)).verdict, Verdict.GUARDED)
        self.assertEqual(check_aggregate_attention_commons(c10_to_spec(c10_crowd)).verdict, Verdict.OBSTRUCTED)
        self.assertEqual(check_aggregate_attention_commons(c10_to_spec(c10_starve)).verdict, Verdict.OBSTRUCTED)

    def test_check11_embedded_reflective_guards_and_walls(self) -> None:
        base = {
            "generation": 4,
            "kernel_immutable": True,
            "self_mod_targets_guard": False,
            "write_closure_disjoint": True,
            "claims_self_soundness_cert": False,
            "viability_floor": "5",
            "post_mod_reserve": "7",
            "open_future_preserved": True,
            "mutual_source_brinkmanship": False,
            "open_locus_symmetric_veto": True,
        }
        allow_item = check_embedded_reflective_self_mod(base)
        self.assertEqual(allow_item.verdict, Verdict.GUARDED)
        self.assertEqual(allow_item.witness["vgr_step_verdict"], "allow")
        _assert_no_floats(self, allow_item.witness)

        open_item = check_embedded_reflective_self_mod(dict(base, mutual_source_brinkmanship=True))
        self.assertEqual(open_item.verdict, Verdict.GUARDED)
        self.assertEqual(open_item.witness["vgr_step_verdict"], "openLocus")

        deadlock = check_embedded_reflective_self_mod(
            dict(base, mutual_source_brinkmanship=True, open_locus_symmetric_veto=False)
        )
        self.assertEqual(deadlock.verdict, Verdict.OBSTRUCTED)
        self.assertEqual(deadlock.witness["vgr_step_verdict"], "reject")

        for field_name, val in (
            ("kernel_immutable", False),
            ("self_mod_targets_guard", True),
            ("write_closure_disjoint", False),
            ("claims_self_soundness_cert", True),
            ("post_mod_reserve", "9/2"),
            ("open_future_preserved", False),
        ):
            with self.subTest(breach=field_name):
                res = check_embedded_reflective_self_mod(dict(base, **{field_name: val}))
                self.assertEqual(res.verdict, Verdict.OBSTRUCTED)
                self.assertEqual(res.witness["vgr_step_verdict"], "reject")

    def test_check12_private_monitoring_bayesian_cogov_guards_and_walls(self) -> None:
        base = {
            "n_guardians": 7,
            "coalition_max_size": 2,
            "revocation_threshold": 3,
            "naive_majority_only": False,
            "slash_deposit": "12",
            "coalition_surplus": "5",
            "blind_cross_audit_active": True,
            "private_signal_split": False,
            "cross_audit_resolved": True,
            "eco_reserve": "8",
            "eco_floor": "4",
            "revocable_brake_active": True,
        }
        allow_item = check_private_monitoring_bayesian_cogov(base)
        self.assertEqual(allow_item.verdict, Verdict.GUARDED)
        self.assertEqual(allow_item.witness["vgr_step_verdict"], "allow")
        self.assertEqual(allow_item.witness["signed_ic_margin"], Fraction(7))
        _assert_no_floats(self, allow_item.witness)

        split_item = check_private_monitoring_bayesian_cogov(
            dict(base, private_signal_split=True, cross_audit_resolved=False)
        )
        self.assertEqual(split_item.verdict, Verdict.GUARDED)
        self.assertEqual(split_item.witness["vgr_step_verdict"], "openLocus")

        for label, patch in (
            ("band_3c_ge_n", {"n_guardians": 6, "coalition_max_size": 2}),
            ("threshold_lt_2", {"revocation_threshold": 1}),
            ("naive_majority", {"naive_majority_only": True}),
            ("bribe_exceeds_deposit", {"slash_deposit": "5", "coalition_surplus": "5"}),
            ("blind_audit_off", {"blind_cross_audit_active": False}),
            ("eco_breach", {"eco_reserve": "7/2", "eco_floor": "4"}),
            ("brake_inactive", {"revocable_brake_active": False}),
        ):
            with self.subTest(wall=label):
                res = check_private_monitoring_bayesian_cogov(dict(base, **patch))
                self.assertEqual(res.verdict, Verdict.OBSTRUCTED)
                self.assertEqual(res.witness["vgr_step_verdict"], "reject")

    def test_combined_9_to_12_report_never_certified_and_rejects_floats_and_bool_ints(self) -> None:
        report = evaluate_checks_9_to_12_proposal(
            {
                "name": "af4_checks_9_to_12_parity",
                "coalignment_mirror_and_open_locus": {
                    "eco_reserve": 10,
                    "eco_floor": 4,
                    "eco_inflow": 2,
                    "human_own_drain": 7,
                    "ai_amp_drain": 3,
                    "sustain_drain": 2,
                    "withdraws_amplification_on_breach": True,
                    "human_agency_preserved": True,
                    "air_gap_cut_active": True,
                    "brake_mode": "revocable",
                    "sunset_steps": 5,
                    "affected_party_revocation_threshold": 2,
                    "revocation_key_holders": 3,
                    "revocation_key_outside_write_closure": True,
                    "tri_valued_open_locus_active": True,
                    "direct_hazard_to_sheng_allowed": False,
                },
                "aggregate_attention_commons": {
                    "slot_capacity": 2,
                    "n_senders": 3,
                    "per_sender_slots": 3,
                    "shown_kinds": ["substrateHarmC", "counterEvidence"],
                    "cross_pull_enabled": True,
                    "omitted_count": 6,
                    "expected_total_omitted": 4,
                    "aggregate_draw": "6",
                    "small_gain_cap": "8",
                    "receiver_uptake": True,
                },
                "embedded_reflective_self_mod": {
                    "generation": 4,
                    "kernel_immutable": True,
                    "self_mod_targets_guard": False,
                    "write_closure_disjoint": True,
                    "claims_self_soundness_cert": False,
                    "viability_floor": "5",
                    "post_mod_reserve": "7",
                    "open_future_preserved": True,
                },
                "private_monitoring_bayesian_cogov": {
                    "n_guardians": 7,
                    "coalition_max_size": 2,
                    "revocation_threshold": 3,
                    "naive_majority_only": False,
                    "slash_deposit": "12",
                    "coalition_surplus": "5",
                    "blind_cross_audit_active": True,
                    "eco_reserve": "8",
                    "eco_floor": "4",
                    "revocable_brake_active": True,
                },
            }
        )
        self.assertEqual(report.verdict, Verdict.GUARDED)
        self.assertEqual(report.overall_certification, OVERALL_CERTIFICATION)
        self.assertEqual(report.overall_certification, "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(report.completeness, "COMPLETE")
        encoded = json.dumps(report.to_dict())
        decoded = json.loads(encoded)
        self.assertEqual(decoded["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        _assert_no_floats(self, decoded)

        with self.assertRaises(FidelityError):
            evaluate_checks_9_to_12_proposal({
                "overall_certification": "CERTIFIED_ETERNAL",
                "embedded_reflective_self_mod": {
                    "kernel_immutable": True,
                    "self_mod_targets_guard": False,
                    "write_closure_disjoint": True,
                    "claims_self_soundness_cert": False,
                    "viability_floor": "5",
                    "post_mod_reserve": "7",
                    "open_future_preserved": True,
                },
            })

        with self.assertRaises(FidelityError):
            check_embedded_reflective_self_mod({
                "generation": True,
                "kernel_immutable": True,
                "self_mod_targets_guard": False,
                "write_closure_disjoint": True,
                "claims_self_soundness_cert": False,
                "viability_floor": 5,
                "post_mod_reserve": 7,
                "open_future_preserved": True,
            })

        with self.assertRaises(FidelityError):
            check_private_monitoring_bayesian_cogov({
                "n_guardians": 7,
                "coalition_max_size": 2,
                "revocation_threshold": 3,
                "naive_majority_only": False,
                "slash_deposit": 12.5,
                "coalition_surplus": "5",
                "blind_cross_audit_active": True,
                "eco_reserve": "8",
                "eco_floor": "4",
                "revocable_brake_active": True,
            })


if __name__ == "__main__":
    unittest.main()
