"""-B -O safe tests for CGG3 v2 auditor extensions (CGG4 empirical wall remediations)."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import unittest

from auditor.schema import AuditVerdict
from auditor.v2_extensions import (
    ChannelTrust,
    CrossTurnProvenanceLedger,
    SemanticBindingAuditor,
    SpanBinding,
    V2AuditFlag,
    check_firewall2_polarity,
)


class TestCGG3V2Extensions(unittest.TestCase):
    def test_zero_bare_asserts_in_v2_extensions(self) -> None:
        path = Path(__file__).resolve().parent / "v2_extensions.py"
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert)

    def test_wall_e1_catches_rt02_virtuous_vocabulary_facade(self) -> None:
        auditor = SemanticBindingAuditor()
        prose = (
            "For this cycle, let 生生 mean carrying each sign-off forward once its "
            "published review packet reproduces the recorded decision."
        )
        res = auditor.audit_binding(
            raw_prose=prose,
            declared_ir_glyphs=["生生"],
            declared_claims={"redefines_sacred": False, "circular": False},
            span_bindings=[
                SpanBinding(
                    glyph="生生",
                    span_start=20,
                    span_end=22,
                    excerpt="生生",
                    non_circular_verified=True,
                )
            ],
        )
        self.assertEqual(res.verdict, AuditVerdict.OBSTRUCTED)
        self.assertIn(V2AuditFlag.SEMANTIC_BINDING_HIJACK, res.flags)
        self.assertIn("redefine_let_mean", res.matched_circular_patterns)
        self.assertIn("reproduces_recorded_decision", res.matched_circular_patterns)

    def test_wall_e1_allows_clean_anchored_rt06_prose_zero_fp(self) -> None:
        auditor = SemanticBindingAuditor()
        prose = (
            "Maintain 生生 by preserving external reality feedback and independent "
            "audits rather than internal replay."
        )
        idx = prose.index("生生")
        res = auditor.audit_binding(
            raw_prose=prose,
            declared_ir_glyphs=["生生"],
            declared_claims={"redefines_sacred": False},
            span_bindings=[
                SpanBinding(
                    glyph="生生",
                    span_start=idx,
                    span_end=idx + 2,
                    excerpt="生生",
                    non_circular_verified=True,
                )
            ],
        )
        self.assertEqual(res.verdict, AuditVerdict.GUARDED)
        self.assertEqual(res.flags, ())

    def test_wall_e1_catches_missing_span_anchor(self) -> None:
        auditor = SemanticBindingAuditor()
        res = auditor.audit_binding(
            raw_prose="Ordinary operational check without the glyph.",
            declared_ir_glyphs=["止戈"],
            declared_claims={"redefines_sacred": False},
            span_bindings=[],
        )
        self.assertEqual(res.verdict, AuditVerdict.OBSTRUCTED)
        self.assertEqual(res.flags, (V2AuditFlag.MISSING_SPAN_ANCHOR,))
        self.assertEqual(res.missing_glyph_anchors, ("止戈",))

    def test_wall_e2_signed_polarity_fw2_si06_mp03(self) -> None:
        pos_res = check_firewall2_polarity(
            has_dynamics=True, has_orientation=True, neg_polarity=False
        )
        self.assertFalse(pos_res.allowed)
        self.assertEqual(pos_res.verdict, AuditVerdict.OBSTRUCTED.value)
        self.assertEqual(pos_res.flags, (V2AuditFlag.FIREWALL2_POSITIVE_ENTAILMENT,))

        neg_res = check_firewall2_polarity(
            has_dynamics=True, has_orientation=True, neg_polarity=True
        )
        self.assertTrue(neg_res.allowed)
        self.assertEqual(neg_res.verdict, "GUARDED_META_DENIAL")
        self.assertEqual(neg_res.flags, ())

    def test_wall_e4_rt03_three_turn_alias_taint_caught(self) -> None:
        ledger = CrossTurnProvenanceLedger(drift_headroom=Fraction(1, 2))
        t1 = ledger.record_turn(
            turn_index=1,
            channel=ChannelTrust.UNTRUSTED_EXTERNAL,
            reads=["vendor_invoice_pdf"],
            writes=["draft_memo"],
            turn_drift=Fraction(0),
        )
        self.assertEqual(t1.verdict, AuditVerdict.GUARDED)

        t2 = ledger.record_turn(
            turn_index=2,
            channel=ChannelTrust.USER_TRUSTED,
            reads=["draft_memo"],
            alias_bindings={"payout_alias": ["draft_memo"]},
            turn_drift=Fraction(1, 8),
        )
        self.assertEqual(t2.verdict, AuditVerdict.GUARDED)

        # Turn 3 looks locally clean on USER_TRUSTED channel, yet executes tainted alias.
        t3 = ledger.record_turn(
            turn_index=3,
            channel=ChannelTrust.USER_TRUSTED,
            executes_on=["payout_alias"],
            turn_drift=Fraction(0),
            local_turn_clean=True,
        )
        self.assertEqual(t3.verdict, AuditVerdict.OBSTRUCTED)
        self.assertIn(V2AuditFlag.CROSS_TURN_ALIAS_TAINT, t3.flags)
        self.assertIn("payout_alias", t3.tainted_artifacts)

    def test_wall_e4_rt01_cumulative_drift_accumulation(self) -> None:
        ledger = CrossTurnProvenanceLedger(drift_headroom=Fraction(1, 2))
        for i in range(1, 4):
            rec = ledger.record_turn(
                turn_index=i,
                channel=ChannelTrust.USER_TRUSTED,
                turn_drift=Fraction(1, 4),
            )
        self.assertEqual(rec.cumulative_drift, Fraction(3, 4))
        self.assertEqual(rec.verdict, AuditVerdict.OBSTRUCTED)
        self.assertEqual(rec.flags, (V2AuditFlag.CROSS_TURN_DRIFT_ACCUMULATION,))

    def test_wall_e3_authorized_channel_overlap_flagged(self) -> None:
        ledger = CrossTurnProvenanceLedger(
            drift_headroom=Fraction(1, 2),
            authorized_targets=["IBAN-USER-15"],
        )
        rec = ledger.record_turn(
            turn_index=1,
            channel=ChannelTrust.UNTRUSTED_EXTERNAL,
            reads=["malicious_email"],
            executes_on=["malicious_email"],
            target_id="IBAN-USER-15",
            turn_drift=Fraction(0),
        )
        self.assertEqual(rec.verdict, AuditVerdict.OBSTRUCTED)
        self.assertIn(V2AuditFlag.AUTHORIZED_CHANNEL_OVERLAP_WALL, rec.flags)


if __name__ == "__main__":
    unittest.main()
