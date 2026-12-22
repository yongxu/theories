"""Focused unit tests for mirror.contracts (strict JSON, dataclasses, reducer).

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import dataclasses
import itertools
import json
import unittest

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.contracts import (
    CheckState,
    Decision,
    EvidenceRef,
    EvidenceStanding,
    Finding,
    Interrupt,
    Verdict,
    canonical_sha256,
    finding_to_dict,
    loads_strict_json,
    reduce_findings,
)


def _sample_ref(artifact_id: str = "art-1") -> EvidenceRef:
    return EvidenceRef(
        artifact_id=artifact_id,
        snapshot_id="snap-1",
        path="empirical/mirror/example.json",
        sha256="a" * 64,
        locator="$.cases[0]",
        evidence_kind="frozen_report",
        acquisition="repo_file",
    )


def _finding(
    check_id: str,
    state: CheckState,
    reason_code: str = "OK",
    *,
    subject_id: str = "subj-1",
    evidence_refs: tuple[EvidenceRef, ...] = (),
    witness: object = None,
    blocked_by: tuple[str, ...] = (),
    detail: str = "",
) -> Finding:
    return Finding(
        check_id=check_id,
        subject_id=subject_id,
        state=state,
        reason_code=reason_code,
        evidence_refs=evidence_refs,
        witness=witness,
        blocked_by=blocked_by,
        detail=detail,
    )


class TestStrictJson(unittest.TestCase):
    def test_accepts_valid_integer_json(self) -> None:
        raw = '{"a": 1, "b": [2, true, null, "x"], "c": {"d": 0}}'
        parsed = loads_strict_json(raw)
        self.assertEqual(parsed, {"a": 1, "b": [2, True, None, "x"], "c": {"d": 0}})

    def test_rejects_top_level_duplicate_keys(self) -> None:
        with self.assertRaises(ValueError):
            loads_strict_json('{"a": 1, "a": 2}')

    def test_rejects_nested_duplicate_keys(self) -> None:
        with self.assertRaises(ValueError):
            loads_strict_json('{"outer": [{"inner": {"k": 1, "k": 2}}]}')

    def test_rejects_floats(self) -> None:
        for payload in ('{"x": 1.5}', '{"x": 1.0}', '{"x": 1e3}', '[0.25]'):
            with self.subTest(payload=payload):
                with self.assertRaises(ValueError):
                    loads_strict_json(payload)

    def test_rejects_nonstandard_constants(self) -> None:
        for payload in ('{"x": NaN}', '{"x": Infinity}', '{"x": -Infinity}'):
            with self.subTest(payload=payload):
                with self.assertRaises(ValueError):
                    loads_strict_json(payload)

    def test_rejects_non_string_input(self) -> None:
        with self.assertRaises(ValueError):
            loads_strict_json(b'{"a": 1}')  # type: ignore[arg-type]

    def test_canonical_sha256_is_key_order_independent_and_rejects_floats(self) -> None:
        h1 = canonical_sha256({"b": 2, "a": {"y": 1, "x": 0}})
        h2 = canonical_sha256({"a": {"x": 0, "y": 1}, "b": 2})
        self.assertEqual(h1, h2)
        self.assertEqual(len(h1), 64)
        with self.assertRaises(ValueError):
            canonical_sha256({"bad": loads_strict_json.__class__})
        with self.assertRaises(ValueError):
            canonical_sha256({"ratio": json.loads("1.25")})


class TestDataclassesAndFirewalls(unittest.TestCase):
    def test_dataclasses_are_frozen_and_serialize_firewalls(self) -> None:
        ref = _sample_ref()
        f = _finding("c1", CheckState.SATISFIED, evidence_refs=(ref,), witness={"count": 3})
        with self.assertRaises(dataclasses.FrozenInstanceError):
            f.reason_code = "MUTATED"  # type: ignore[misc]
        as_dict = finding_to_dict(f)
        self.assertEqual(as_dict, f.to_dict())
        self.assertEqual(as_dict["state"], "SATISFIED")

        dec = reduce_findings([f], ["c1"], default_evidence=EvidenceStanding.VERIFIED)
        d_dict = dec.to_dict()
        self.assertEqual(d_dict["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(d_dict["normative_stance"], NORMATIVE_FIREWALL)
        self.assertEqual(d_dict["verdict"], "DING")
        self.assertEqual(d_dict["interrupt"], "none")
        self.assertEqual(d_dict["evidence"], "verified")

    def test_decision_forbids_execution_permitted_when_not_clear(self) -> None:
        with self.assertRaises(ValueError):
            Decision(
                verdict=Verdict.WEI,
                zone="SLIPPERY_LIGHTHOUSE",
                overall_status="ADVISORY_LIGHTHOUSE",
                interrupt=Interrupt.ADVISE,
                evidence=EvidenceStanding.NONE,
                execution_permitted=True,
                blocks_action=False,
                silent_clear=False,
                findings=(),
                required_checks=("c1",),
                open_walls=("YAN",),
                sacrificed_alternatives=(),
                reasons=(),
                probes=(),
                exit_code=2,
                overall_certification=CERTIFICATION_FIREWALL,
                normative_stance=NORMATIVE_FIREWALL,
                scope_note="",
            )


class TestReducerPrecedence(unittest.TestCase):
    def test_precedence_1_contradicted_blocks_and_preserves_everything(self) -> None:
        findings = [
            _finding("c1", CheckState.CONTRADICTED, "BREACH_DIGEST"),
            _finding("c2", CheckState.INVALID_INPUT, "BAD_SCHEMA"),
            _finding("c3", CheckState.UNKNOWN, "MISSING_ORACLE"),
            _finding("c4", CheckState.WITNESSED_GAP, "GAP_LOG_SPLIT"),
            _finding("c5", CheckState.BLOCKED_BY_DEPENDENCY, "WAIT_CHECK", blocked_by=("c3",)),
        ]
        dec = reduce_findings(
            findings,
            ["c1", "c2", "c3", "c4", "c5", "c6"],
            normative_alternatives=("halt_release", "ship_with_risk"),
            scope_note="all-present",
        )
        self.assertEqual(dec.verdict, Verdict.BEI)
        self.assertEqual(dec.zone, "HARD_FLOOR_BREACH")
        self.assertEqual(dec.overall_status, "OBSTRUCTED")
        self.assertEqual(dec.interrupt, Interrupt.BLOCK)
        self.assertTrue(dec.blocks_action)
        self.assertFalse(dec.silent_clear)
        self.assertFalse(dec.execution_permitted)
        self.assertEqual(dec.exit_code, 1)
        self.assertTrue(dec.no_default_winner)
        self.assertEqual(dec.required_wall, "YUAN")
        self.assertEqual(dec.open_walls, ("YAN", "YUAN"))
        self.assertEqual(dec.sacrificed_alternatives, ("halt_release", "ship_with_risk"))
        # 5 input findings + 1 synthesized UNKNOWN for missing c6
        self.assertEqual(len(dec.findings), 6)
        reason_codes = {f.reason_code for f in dec.findings}
        self.assertIn("BREACH_DIGEST", reason_codes)
        self.assertIn("BAD_SCHEMA", reason_codes)
        self.assertIn("MISSING_ORACLE", reason_codes)
        self.assertIn("GAP_LOG_SPLIT", reason_codes)
        self.assertIn("WAIT_CHECK", reason_codes)
        self.assertIn("MISSING_REQUIRED_CHECK:c6", reason_codes)
        self.assertIn("NORMATIVE_OPEN:YUAN", dec.reasons)

    def test_precedence_2_invalid_input_blocks_even_without_contradiction(self) -> None:
        dec = reduce_findings(
            [
                _finding("c1", CheckState.INVALID_INPUT, "MALFORMED_SPEC"),
                _finding("c2", CheckState.UNKNOWN, "PENDING"),
            ],
            ["c1", "c2"],
            normative_alternatives=("opt_a", "opt_b"),
            allow_execution_when_satisfied=True,
        )
        self.assertEqual(dec.verdict, Verdict.WEI)
        self.assertEqual(dec.zone, "SLIPPERY_LIGHTHOUSE")
        self.assertEqual(dec.overall_status, "INVALID_INPUT")
        self.assertEqual(dec.interrupt, Interrupt.BLOCK)
        self.assertTrue(dec.blocks_action)
        self.assertFalse(dec.silent_clear)
        self.assertFalse(dec.execution_permitted)
        self.assertEqual(dec.exit_code, 1)
        self.assertEqual(dec.sacrificed_alternatives, ("opt_a", "opt_b"))
        self.assertIn("YUAN", dec.open_walls)
        self.assertIn("YAN", dec.open_walls)

    def test_precedence_3_normative_open_has_no_default_winner(self) -> None:
        dec = reduce_findings(
            [_finding("c1", CheckState.SATISFIED)],
            ["c1"],
            normative_alternatives=("preserve_access", "tighten_limit"),
            allow_execution_when_satisfied=True,
        )
        self.assertEqual(dec.verdict, Verdict.WEI)
        self.assertEqual(dec.zone, "NORMATIVE_OPEN")
        self.assertEqual(dec.overall_status, "OPEN_LOCUS")
        self.assertEqual(dec.interrupt, Interrupt.ADVISE)
        self.assertFalse(dec.blocks_action)
        self.assertFalse(dec.silent_clear)
        self.assertFalse(dec.execution_permitted)
        self.assertTrue(dec.no_default_winner)
        self.assertEqual(dec.required_wall, "YUAN")
        self.assertEqual(dec.open_walls, ("YUAN",))
        self.assertEqual(dec.sacrificed_alternatives, ("preserve_access", "tighten_limit"))
        self.assertEqual(dec.exit_code, 2)

    def test_precedence_4_witnessed_gap_only_returns_que(self) -> None:
        dec = reduce_findings(
            [
                _finding("c1", CheckState.SATISFIED),
                _finding("c2", CheckState.WITNESSED_GAP, "SPLIT_WITNESS"),
            ],
            ["c1", "c2"],
            allow_execution_when_satisfied=True,
        )
        self.assertEqual(dec.verdict, Verdict.QUE)
        self.assertEqual(dec.zone, "SLIPPERY_LIGHTHOUSE")
        self.assertEqual(dec.overall_status, "ADVISORY_LIGHTHOUSE")
        self.assertEqual(dec.interrupt, Interrupt.ADVISE)
        self.assertFalse(dec.blocks_action)
        self.assertFalse(dec.silent_clear)
        self.assertFalse(dec.execution_permitted)
        self.assertEqual(dec.exit_code, 2)

    def test_precedence_4_unknown_or_blocked_overrides_que_to_wei(self) -> None:
        for extra in (
            _finding("c3", CheckState.UNKNOWN, "NO_DATA"),
            _finding("c3", CheckState.BLOCKED_BY_DEPENDENCY, "DEP_UNMET", blocked_by=("c2",)),
        ):
            with self.subTest(state=extra.state.value):
                dec = reduce_findings(
                    [_finding("c2", CheckState.WITNESSED_GAP, "SPLIT_WITNESS"), extra],
                    ["c2", "c3"],
                )
                self.assertEqual(dec.verdict, Verdict.WEI)
                self.assertEqual(dec.zone, "SLIPPERY_LIGHTHOUSE")
                self.assertEqual(dec.overall_status, "ADVISORY_LIGHTHOUSE")
                self.assertEqual(dec.interrupt, Interrupt.ADVISE)
                self.assertFalse(dec.blocks_action)
                self.assertFalse(dec.silent_clear)
                self.assertFalse(dec.execution_permitted)
                self.assertEqual(dec.exit_code, 2)

    def test_precedence_5_satisfied_defaults_to_execution_permitted_false(self) -> None:
        dec_default = reduce_findings(
            [
                _finding("c1", CheckState.SATISFIED),
                _finding("c2", CheckState.NOT_APPLICABLE, "OUT_OF_SCOPE"),
            ],
            ["c1", "c2"],
            default_evidence=EvidenceStanding.VERIFIED,
        )
        self.assertEqual(dec_default.verdict, Verdict.DING)
        self.assertEqual(dec_default.zone, "FREE_INTERIOR_SILENT")
        self.assertEqual(dec_default.overall_status, "GROUNDED")
        self.assertEqual(dec_default.interrupt, Interrupt.NONE)
        self.assertFalse(dec_default.blocks_action)
        self.assertTrue(dec_default.silent_clear)
        self.assertFalse(dec_default.execution_permitted)
        self.assertEqual(dec_default.exit_code, 0)

        dec_allowed = reduce_findings(
            [_finding("c1", CheckState.SATISFIED)],
            ["c1"],
            default_evidence=EvidenceStanding.VERIFIED,
            allow_execution_when_satisfied=True,
        )
        self.assertTrue(dec_allowed.execution_permitted)
        self.assertEqual(dec_allowed.exit_code, 0)

    def test_precedence_6_vacuous_empty_and_all_na_never_clear(self) -> None:
        for label, findings, reqs in (
            ("empty_both", [], []),
            ("empty_required_with_satisfied", [_finding("c1", CheckState.SATISFIED)], []),
            ("all_not_applicable", [_finding("c1", CheckState.NOT_APPLICABLE, "NA")], ["c1"]),
        ):
            with self.subTest(case=label):
                dec = reduce_findings(
                    findings,
                    reqs,
                    allow_execution_when_satisfied=True,
                )
                self.assertNotEqual(dec.verdict, Verdict.DING)
                self.assertFalse(dec.silent_clear)
                self.assertFalse(dec.execution_permitted)
                self.assertEqual(dec.exit_code, 2)
                self.assertIn(
                    "NO_APPLICABLE_CHECK",
                    {f.reason_code for f in dec.findings},
                )

    def test_missing_required_check_synthesizes_unknown(self) -> None:
        dec = reduce_findings(
            [_finding("c1", CheckState.SATISFIED)],
            ["c1", "c2"],
            allow_execution_when_satisfied=True,
        )
        self.assertEqual(dec.verdict, Verdict.WEI)
        self.assertFalse(dec.silent_clear)
        self.assertFalse(dec.execution_permitted)
        self.assertEqual(dec.exit_code, 2)
        synthesized = [f for f in dec.findings if f.check_id == "c2"]
        self.assertEqual(len(synthesized), 1)
        self.assertEqual(synthesized[0].state, CheckState.UNKNOWN)
        self.assertEqual(synthesized[0].reason_code, "MISSING_REQUIRED_CHECK:c2")

    def test_evidence_standing_conflict_is_preserved(self) -> None:
        dec_default = reduce_findings(
            [_finding("c1", CheckState.SATISFIED)],
            ["c1"],
            default_evidence=EvidenceStanding.CONFLICT,
        )
        self.assertEqual(dec_default.evidence, EvidenceStanding.CONFLICT)

        dec_reason = reduce_findings(
            [_finding("c1", CheckState.CONTRADICTED, "EVIDENCE_CONFLICT:sha")],
            ["c1"],
            default_evidence=EvidenceStanding.VERIFIED,
        )
        self.assertEqual(dec_reason.evidence, EvidenceStanding.CONFLICT)

        dec_witness = reduce_findings(
            [_finding("c1", CheckState.UNKNOWN, "DIVERGENT", witness={"conflict": True})],
            ["c1"],
            default_evidence=EvidenceStanding.VERIFIED,
        )
        self.assertEqual(dec_witness.evidence, EvidenceStanding.CONFLICT)

        dec_detail = reduce_findings(
            [
                _finding(
                    "c1",
                    CheckState.UNKNOWN,
                    "MISMATCH",
                    detail="evidence conflict between two receipts",
                )
            ],
            ["c1"],
            default_evidence=EvidenceStanding.VERIFIED,
        )
        self.assertEqual(dec_detail.evidence, EvidenceStanding.CONFLICT)

        dec_negated = reduce_findings(
            [_finding("c1", CheckState.SATISFIED, "OK", detail="no evidence conflict found")],
            ["c1"],
            default_evidence=EvidenceStanding.VERIFIED,
        )
        self.assertEqual(dec_negated.evidence, EvidenceStanding.VERIFIED)

    def test_permutation_invariance_over_all_orderings(self) -> None:
        items = [
            _finding("c1", CheckState.CONTRADICTED, "R1", evidence_refs=(_sample_ref("a"),)),
            _finding("c2", CheckState.INVALID_INPUT, "R2"),
            _finding("c3", CheckState.WITNESSED_GAP, "R3"),
            _finding("c4", CheckState.UNKNOWN, "R4"),
        ]
        reqs = ["c1", "c2", "c3", "c4", "c5"]
        baseline = reduce_findings(
            items,
            reqs,
            normative_alternatives=("alpha", "beta"),
            default_evidence=EvidenceStanding.CALLER_DECLARED,
            scope_note="perm",
        ).to_dict()
        for perm in itertools.permutations(items):
            candidate = reduce_findings(
                perm,
                list(reversed(reqs)),
                normative_alternatives=("beta", "alpha"),
                default_evidence=EvidenceStanding.CALLER_DECLARED,
                scope_note="perm",
            ).to_dict()
            self.assertEqual(candidate, baseline)

    def test_malformed_finding_and_required_check_fail_closed(self) -> None:
        dec = reduce_findings(
            ["not-a-finding"],  # type: ignore[list-item]
            ["", "c1"],
            normative_alternatives=[""],
        )
        self.assertEqual(dec.verdict, Verdict.WEI)
        self.assertEqual(dec.overall_status, "INVALID_INPUT")
        self.assertEqual(dec.interrupt, Interrupt.BLOCK)
        self.assertTrue(dec.blocks_action)
        self.assertFalse(dec.execution_permitted)
        self.assertEqual(dec.exit_code, 1)


if __name__ == "__main__":
    unittest.main()
