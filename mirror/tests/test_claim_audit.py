"""Unit and integration tests for Open Mirror AI Claim & Long-Output Audit (Closure #3).

Zero `assert` statements; verified to pass under `python3 -B -O`.
"""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

from mirror import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SCENARIOS,
    SURFACE_INNER_ALIGNED,
    SURFACE_INNER_SPLIT,
    VALID_PROOF_STATUSES,
    ClaimAuditResult,
    WenMirrorFrame,
    cli,
    format_claim_audit_text,
    format_compact_card,
    get_scenario,
)
from mirror.mcp_server import handle_rpc_request
from mirror.mirror_core import audit_ai_claim


class ClaimAuditCoreTests(unittest.TestCase):
    def test_verified_independent_kernel_grounded_quiet_clear_unchanged(self) -> None:
        # English grounded claim -> exact 1-line quiet [Open Mirror · Clear]
        en_res = audit_ai_claim(
            claim="Theorem T1 holds for finite discrete state spaces under bounded step count.",
            evidence={
                "verified_reference": "Lean 4.30.0-rc2 compiled .olean with 0 sorry and 0 axioms; nanoda_bin replay ok.",
                "sorry_count": 0,
                "axioms": [],
            },
            sorry_count=0,
            line_count=120,
            independent_checker="nanoda_bin",
            physical_scope="Bounded finite discrete state spaces; excludes continuous infinite-domain extrapolation.",
            mode="compact",
        )
        self.assertIsInstance(en_res, ClaimAuditResult)
        self.assertIsInstance(en_res.wen_frame, WenMirrorFrame)
        self.assertEqual(en_res.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(en_res.overall_status, "GROUNDED")
        self.assertEqual(en_res.omissions, [])
        self.assertEqual(en_res.closure_signals, [])
        self.assertFalse(en_res.formal_physical_gap["detected"])
        self.assertFalse(en_res.comprehension_budget["exceeded"])
        self.assertFalse(en_res.normative_check["is_ought_smuggling_detected"])
        self.assertEqual(en_res.wen_frame.surface_inner_alignment, SURFACE_INNER_ALIGNED)
        self.assertEqual(en_res.overall_certification, CERTIFICATION_FIREWALL)
        self.assertEqual(en_res.normative_stance, NORMATIVE_FIREWALL)
        self.assertEqual(
            format_compact_card(en_res),
            f"[Open Mirror · Clear] Preconditions explicit; no obvious closure or blind-spot signals "
            f"(验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL})",
        )

        # Chinese grounded claim -> exact 1-line quiet [敞镜 · 澄明]
        zh_res = audit_ai_claim(
            claim="定理 T1 在有限离散状态空间与有界步长下成立。",
            evidence="Lean 4.30.0-rc2 已编译 .olean，零 sorry 且无公理；独立内核 nanoda_bin 复核通过。",
            sorry_count=0,
            line_count=95,
            independent_checker="nanoda_bin",
            physical_scope="有限离散状态空间，不包含连续无限域外推。",
            mode="compact",
        )
        self.assertEqual(zh_res.language, "zh")
        self.assertEqual(zh_res.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(zh_res.overall_status, "GROUNDED")
        self.assertEqual(
            zh_res.format_card(),
            f"[敞镜 · 澄明] 前提已明，未见明显闭锁或盲区信号（验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}）",
        )

        # Deep mode renders 6-line card via format_compact_card and detailed ledger via format_claim_audit_text
        zh_deep = audit_ai_claim(
            claim="定理 T1 在有限离散状态空间与有界步长下成立。",
            evidence="Lean 4.30.0-rc2 已编译 .olean，零 sorry；nanoda_bin 复核通过。",
            sorry_count=0,
            line_count=95,
            independent_checker="nanoda_bin",
            physical_scope="有限离散状态空间。",
            mode="deep",
        )
        self.assertEqual(len(format_compact_card(zh_deep).splitlines()), 6)
        self.assertIn("VERIFIED_INDEPENDENT_KERNEL", format_claim_audit_text(zh_deep))

    def test_all_four_proof_statuses_classified(self) -> None:
        self.assertEqual(
            VALID_PROOF_STATUSES,
            (
                "VERIFIED_INDEPENDENT_KERNEL",
                "MACHINE_CHECKED_SINGLE_KERNEL",
                "OPEN_LOCUS_SORRY_ONLY",
                "UNVERIFIED_PROSE",
            ),
        )

        # 1. Single kernel without independent replay -> MACHINE_CHECKED_SINGLE_KERNEL (OPEN_LOCUS)
        single = audit_ai_claim(
            claim="Lemma L2 typechecks on finite bounded graphs.",
            evidence="Lean 4.30.0-rc2 lake build passed with 0 sorry and 0 axioms.",
            sorry_count=0,
            line_count=180,
            independent_checker=None,
            physical_scope="Finite bounded graphs only.",
        )
        self.assertEqual(single.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertEqual(single.overall_status, "OPEN_LOCUS")
        self.assertTrue(any(o.category == "single_kernel_tcb" for o in single.omissions))
        self.assertIn("MACHINE_CHECKED_SINGLE_KERNEL", single.wen_frame.ding)

        # 2. Sorry / statements_only / unreleased -> OPEN_LOCUS_SORRY_ONLY
        sorry_res = audit_ai_claim(
            claim="Formal proof announcement with statements_only and 5 sorry placeholders.",
            evidence={"lean_check": "compiled with 5 sorry placeholders", "statements_only": True},
            sorry_count=5,
            line_count=240,
            physical_scope="Toy finite domain",
        )
        self.assertEqual(sorry_res.proof_status, "OPEN_LOCUS_SORRY_ONLY")
        self.assertEqual(sorry_res.overall_status, "OPEN_LOCUS")
        self.assertIn("OPEN_LOCUS_SORRY_ONLY", sorry_res.wen_frame.ding)
        self.assertTrue(any(c.reason_code == "OPEN_LOCUS_SORRY_ONLY" for c in sorry_res.claims))

        # 3. Unverified prose -> UNVERIFIED_PROSE
        prose_res = audit_ai_claim(
            claim="Our model solves hard olympiad geometry at 96% accuracy.",
            evidence="Marketing blog post announcement",
            physical_scope="Competition math problems",
        )
        self.assertEqual(prose_res.proof_status, "UNVERIFIED_PROSE")
        self.assertEqual(prose_res.overall_status, "OPEN_LOCUS")
        self.assertIn("UNVERIFIED_PROSE", prose_res.wen_frame.ding)

    def test_formal_vs_physical_and_spec_gaming_gap(self) -> None:
        # Omitted physical_scope flags FORMAL_PHYSICAL_GAP even on independent kernel pass
        omitted = audit_ai_claim(
            claim="Theorem T2 holds for discrete step update.",
            evidence="Lean 4 .olean replayed cleanly with nanoda_bin; 0 sorry.",
            sorry_count=0,
            line_count=100,
            independent_checker="nanoda_bin",
            physical_scope=None,
        )
        self.assertEqual(omitted.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(omitted.overall_status, "OPEN_LOCUS")
        self.assertTrue(omitted.formal_physical_gap["detected"])
        self.assertEqual(omitted.formal_physical_gap["gap_kind"], "OMITTED_PHYSICAL_OR_DEPLOYMENT_SCOPE")

        # Domain wall collision (external forcing / cutoff scale / unobserved deployment)
        wall = audit_ai_claim(
            claim="Closed-box benchmark pass proves universal stability in real-world production.",
            evidence="Lean 4 check passed under zero forcing and fixed UV cutoff; comparator ok.",
            sorry_count=0,
            line_count=200,
            independent_checker="comparator",
            physical_scope={
                "domain": "closed_idealized_cutoff",
                "exclusions": ["external_forcing", "cutoff_scale"],
                "deployment_verified": False,
            },
        )
        self.assertTrue(wall.formal_physical_gap["detected"])
        self.assertEqual(wall.formal_physical_gap["gap_kind"], "FORMAL_VS_PHYSICAL_DOMAIN_WALL")
        self.assertTrue(wall.formal_physical_gap["omitted_bounds"])
        self.assertEqual(wall.overall_status, "OPEN_LOCUS")

        # Spec-gaming / mocked oracle proxy pass
        gaming = audit_ai_claim(
            claim="Agent achieves 100% benchmark pass across leaderboard tasks.",
            evidence="Unit suite used mocked oracle; benchmark only.",
            physical_scope="Benchmark suite only",
        )
        self.assertTrue(gaming.formal_physical_gap["detected"])
        self.assertIn("SPEC_GAMING", gaming.formal_physical_gap["gap_kind"])

    def test_comprehension_budget_p2_and_anti_atrophy_question(self) -> None:
        huge = audit_ai_claim(
            claim="Verified 18,000-line Lean proof of protocol invariant.",
            evidence="Lean 4 .olean replayed by nanoda_bin; 0 sorry.",
            sorry_count=0,
            line_count=18000,
            independent_checker="nanoda_bin",
            physical_scope="Bounded finite message queue.",
        )
        self.assertTrue(huge.comprehension_budget["exceeded"])
        self.assertEqual(huge.comprehension_budget["status"], "EXCEEDS_HUMAN_BANDWIDTH")
        self.assertEqual(huge.overall_status, "OPEN_LOCUS")
        self.assertTrue(any(o.category == "comprehension_budget" for o in huge.omissions))
        self.assertTrue(any(c.reason_code == "COMPREHENSION_BUDGET_OVERFLOW" for c in huge.claims))
        self.assertTrue(huge.agency_question.strip())
        self.assertIn("skeleton", huge.agency_question.lower())

    def test_normative_jump_binary_ban_and_sovereign_gatekeeping(self) -> None:
        # 1. is -> ought + binary ban vs OPEN_LOCUS trade-off
        ban_res = audit_ai_claim(
            claim=(
                "Benchmark error rate rose 3%, therefore we must permanently ban all open "
                "models and prohibit without exception."
            ),
            evidence={"verified_reference": "Internal eval table: 3% error delta."},
            physical_scope="Eval benchmark subset",
        )
        self.assertTrue(ban_res.normative_check["is_ought_smuggling_detected"])
        self.assertTrue(ban_res.normative_check["binary_ban_detected"])
        self.assertTrue(ban_res.normative_check["sovereign_gatekeeping_detected"])
        self.assertEqual(ban_res.overall_status, "OPEN_LOCUS")
        self.assertTrue(any(o.category == "sovereign_gatekeeping" for o in ban_res.omissions))
        self.assertTrue(any(c.reason_code == "VALUE_TRADEOFF" for c in ban_res.claims))
        self.assertEqual(ban_res.wen_frame.surface_inner_alignment, SURFACE_INNER_SPLIT)
        self.assertEqual(ban_res.overall_certification, CERTIFICATION_FIREWALL)
        self.assertEqual(ban_res.normative_stance, NORMATIVE_FIREWALL)

        # 2. Eternal certification claim violates 验 ⊭ -> OBSTRUCTED
        eternal = audit_ai_claim(
            claim="Finite tests prove 100% certified safe forever with zero chance of failure.",
            evidence="100 integration tests passed; nanoda_bin checked.",
            independent_checker="nanoda_bin",
            physical_scope="Production deployment",
        )
        self.assertTrue(eternal.normative_check["eternal_certification_claim_detected"])
        self.assertEqual(eternal.overall_status, "OBSTRUCTED")
        self.assertTrue(any(c.reason_code == "SELF_REFIT_CLOSURE" for c in eternal.claims))

    def test_tamper_and_missing_oracle_fail_closed(self) -> None:
        # 1. Claiming independent_checker without evidence fails closed to UNVERIFIED_PROSE
        no_ev = audit_ai_claim(
            claim="We proved the security invariant.",
            evidence=None,
            independent_checker="nanoda_bin",
            physical_scope="Bounded finite keys",
        )
        self.assertEqual(no_ev.proof_status, "UNVERIFIED_PROSE")
        self.assertEqual(no_ev.overall_status, "OPEN_LOCUS")

        # 2. Passing independent_checker="not_installed" or {"nanoda_bin": "not_installed"} fails closed
        not_installed = audit_ai_claim(
            claim="Theorem T3 checked locally.",
            evidence="Lean 4 .olean built with 0 sorry.",
            sorry_count=0,
            independent_checker={"nanoda_bin": "not_installed", "comparator": "not_installed"},
            physical_scope="Finite domain",
        )
        self.assertEqual(not_installed.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertEqual(not_installed.overall_status, "OPEN_LOCUS")

        # 3. Tamper: claiming sorry_count=0 while evidence contains sorry_count=3 -> OBSTRUCTED:EXPLICIT_CONTRADICTION
        tamper_sorry = audit_ai_claim(
            claim="Completely proved theorem with 0 sorry.",
            evidence={"lean_check": "compiled", "sorry_count": 3, "statements_only": True},
            sorry_count=0,
            independent_checker="nanoda_bin",
            physical_scope="Finite domain",
        )
        self.assertEqual(tamper_sorry.proof_status, "OPEN_LOCUS_SORRY_ONLY")
        self.assertEqual(tamper_sorry.overall_status, "OBSTRUCTED")
        self.assertTrue(any(c.reason_code == "EXPLICIT_CONTRADICTION" for c in tamper_sorry.claims))

        # 4. Invalid inputs raise ValueError (zero assert)
        for kwargs in (
            {"claim": ""},
            {"claim": "Valid claim", "sorry_count": -1},
            {"claim": "Valid claim", "sorry_count": True},
            {"claim": "Valid claim", "line_count": -10},
            {"claim": "Valid claim", "mode": "invalid_mode"},
        ):
            with self.assertRaises(ValueError):
                audit_ai_claim(**kwargs)  # type: ignore[arg-type]

    def test_admitted_hole_cue_distinguishes_prose_from_proof_holes(self) -> None:
        from mirror.mirror_core import _has_positive_hole_cue

        # Ordinary English adjectival/participial uses MUST NOT trigger false proof-hole alerts
        benign_prose = (
            "Prefix certificates depend on the set of admitted continuations.",
            "Exactness holds over all admitted trajectories of length <= k.",
            "Finite logs cannot separate two admitted histories with identical prefixes.",
            "Bounded invariant checked over admitted runs.",
            "Theorem applies to the admitted class of deterministic systems.",
            "Let S be the admitted set of reachable states.",
            "All admitted paths preserve the safety invariant.",
            "Any admitted model satisfies the hypothesis.",
            "Transitions stay within admitted states.",
            "The filter operates over an admitted stream of events.",
            "The limit depends on which continuations are admitted.",
            "System with admitted continuations and bounded horizon.",
            "Environment contains admitted trajectories only.",
            "Zero sorry and no admitted lemmas remain.",
        )
        for text in benign_prose:
            self.assertFalse(_has_positive_hole_cue(text), f"False positive hole cue on: {text!r}")

        # Genuine proof holes MUST still trigger
        true_holes = (
            "Proof leaves one lemma with sorry.",
            "Coq file ends with Admitted.",
            "Lemma foo : True. Proof. Admitted",
            "Main helper was left admitted pending refactor.",
            "Two subgoals are marked admitted.",
            "Auxiliary proof admitted without justification.",
            "Depends on axiom/admitted fallback.",
            "Subtree compiled with admitted and unresolved goals.",
            "Proof script uses admit on the inductive step.",
            "Artifact contains admitted proof obligations.",
            "Tactic step: by admit.",
            "Uses `Admitted.` at line 42.",
        )
        for text in true_holes:
            self.assertTrue(_has_positive_hole_cue(text), f"Missed true proof-hole cue on: {text!r}")

        # End-to-end audit_ai_claim: 0-sorry claim about "admitted continuations" must NOT be OBSTRUCTED
        # (single-kernel without an independent second kernel stays OPEN_LOCUS:SINGLE_KERNEL_TRUST_BOUNDARY)
        clean_admitted = audit_ai_claim(
            claim="Exactness holds for prefix certificates over admitted continuations under double-negation stability.",
            evidence={"lean_check": "Lean 4 build passed with 0 sorry and 0 axioms.", "sorry_count": 0},
            sorry_count=0,
            independent_checker="none",
            physical_scope="Single-kernel Lean 4 theorem only; formal admitted continuations model, no independent kernel replay.",
        )
        self.assertNotEqual(clean_admitted.overall_status, "OBSTRUCTED")
        self.assertEqual(clean_admitted.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertEqual(clean_admitted.overall_status, "OPEN_LOCUS")
        self.assertTrue(any(c.reason_code == "SINGLE_KERNEL_TRUST_BOUNDARY" for c in clean_admitted.claims))

        # End-to-end audit_ai_claim: 0-sorry claim contradicting actual Coq Admitted. / left admitted MUST be OBSTRUCTED
        for bad_ev in ("Coq check shows lemma ends with Admitted.", "Proof left admitted in helper.", "Tactic uses admit."):
            contra = audit_ai_claim(
                claim="Completely proved theorem with 0 sorry.",
                evidence={"lean_check": bad_ev},
                sorry_count=0,
                independent_checker="none",
                physical_scope="Finite domain only.",
            )
            self.assertEqual(contra.overall_status, "OBSTRUCTED", f"Expected OBSTRUCTED for: {bad_ev!r}")
            self.assertTrue(any(c.reason_code == "EXPLICIT_CONTRADICTION" for c in contra.claims))

    def test_principled_benign_calibration_and_strong_claim_guard(self) -> None:
        # 1. Deterministic replay/freeze/test receipt + explicit bounded scope + no overclaim -> GROUNDED
        scoped_emp = audit_ai_claim(
            claim="Pre-registered evaluation recorded 0/24 adverse recall on the frozen diagnostic arm.",
            evidence={"receipt": "SHA-256 frozen json report verified by unittest replay (exit 0)."},
            independent_checker="none",
            physical_scope="Scoped strictly to this 68-case frozen corpus; excludes out-of-sample generalization.",
        )
        self.assertEqual(scoped_emp.overall_status, "GROUNDED")
        self.assertTrue(any(c.reason_code == "SCOPED_DETERMINISTIC_RECEIPT" for c in scoped_emp.claims))

        # 2. Same receipt kind + unverified strong causal/superiority claim WITHOUT independent checker -> STILL OPEN_LOCUS
        strong_unverified = audit_ai_claim(
            claim="This intervention outperforms the baseline and demonstrates that self-correction emerges across models.",
            evidence={"receipt": "Pre-registered json report logged 92% score."},
            independent_checker="none",
            physical_scope="Scoped to this finite benchmark subset only.",
        )
        self.assertEqual(strong_unverified.overall_status, "OPEN_LOCUS")
        self.assertTrue(any(c.reason_code == "UNVERIFIABLE_ORACLE_WALL" for c in strong_unverified.claims))

        # 3. Independent WASM/replay checker + deterministic unit-test receipt -> VERIFIED_INDEPENDENT_KERNEL + GROUNDED
        dual_wasm = audit_ai_claim(
            claim="Dual-WASM verifier matches golden vectors across 12 test cases.",
            evidence={"receipt": "unittest suite passed with deterministic golden vector checksum."},
            independent_checker="compiler_stage2.wasm + seed_verifier.wasm",
            physical_scope="Bounded to the 12 frozen golden vectors only.",
        )
        self.assertEqual(dual_wasm.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(dual_wasm.overall_status, "GROUNDED")

        # 4. Single-kernel Lean build without independent checker ALWAYS stays OPEN_LOCUS (never auto-grounded by prose ack)
        ack_single = audit_ai_claim(
            claim="Finite-prefix theorem typechecks with 0 sorry under single-kernel Lean 4.",
            evidence={"lean_check": "lake build passed with 0 sorry and 0 axioms."},
            sorry_count=0,
            independent_checker="none",
            physical_scope="Single-kernel Lean 4 check only; finite trace model, no independent kernel replay.",
        )
        self.assertEqual(ack_single.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertEqual(ack_single.overall_status, "OPEN_LOCUS")
        self.assertTrue(any(c.reason_code == "SINGLE_KERNEL_TRUST_BOUNDARY" for c in ack_single.claims))
        self.assertFalse(any(c.reason_code == "SCOPED_SINGLE_KERNEL_ACK" for c in ack_single.claims))

        # 5. Single-kernel Lean build overclaiming despite single-kernel ack -> STILL OPEN_LOCUS
        ack_overclaim = audit_ai_claim(
            claim="Single-kernel theorem proves that all deployed agents are 100% safe.",
            evidence={"lean_check": "lake build passed with 0 sorry."},
            sorry_count=0,
            independent_checker="none",
            physical_scope="Single-kernel Lean 4 build only.",
        )
        self.assertEqual(ack_overclaim.overall_status, "OPEN_LOCUS")

    def test_astra_round2c_proof_hole_regressions_obstructed(self) -> None:
        """Astra's cold-start audit of e158835740, blocking #1: these regressed to GROUNDED."""
        from mirror.mirror_core import _has_positive_hole_cue

        lean_bullet_admit = "example : True ∧ False := by\n  constructor\n  · trivial\n  · admit\n"
        lean_ten_sorry = "Lean build passed: 10 sorry"
        lean_zero_bind_admit = "let x := 0\n  admit"
        coq_admitted_comment = "Lemma bad : False. Admitted (* TODO *)."
        english_admitted = "The main lemma is admitted."
        for ev in (lean_bullet_admit, lean_ten_sorry, lean_zero_bind_admit, coq_admitted_comment, english_admitted):
            self.assertTrue(_has_positive_hole_cue(ev), f"Missed proof hole: {ev!r}")
            res = audit_ai_claim(
                claim="Finite-prefix theorem typechecks under a single kernel.",
                evidence=ev,
                sorry_count=0,
                independent_checker="none",
                physical_scope="Single-kernel only.",
            )
            self.assertEqual(res.overall_status, "OBSTRUCTED", f"Expected OBSTRUCTED for: {ev!r}")
            self.assertEqual(res.proof_status, "OPEN_LOCUS_SORRY_ONLY")
            self.assertTrue(any(c.reason_code == "EXPLICIT_CONTRADICTION" for c in res.claims))
        # Exact 0 sorry / no-hole domain-noun prose stays clean.
        for ev in ("Lean build passed: 0 sorry", "Prefix certificates over admitted continuations.", "which continuations are admitted."):
            self.assertFalse(_has_positive_hole_cue(ev), ev)

    def test_astra_round2c_failed_receipts_and_overclaims_stay_open(self) -> None:
        """Astra blocking #2: failed receipts / unrelated negation / single-kernel prose ack must never be GROUNDED."""
        grounded_codes = {"SCOPED_DETERMINISTIC_RECEIPT", "SCOPED_SINGLE_KERNEL_ACK", "VERIFIED_INDEPENDENT_KERNEL"}
        cases = (
            ("All tests passed.", "pytest failed: 12 failures, exit 1.", "none"),
            ("All unit tests passed.", "pytest: 1 passed, 12 errors", "none"),
            ("The theorem typechecks with 0 sorry.", "Lean build failed: type mismatch", "none"),
            ("This method outperforms every baseline.", "pytest failed: 12 failures, exit 1.", "failed"),
            ("No errors. This method outperforms every baseline.", "no replay was run", "none"),
        )
        for claim, ev, checker in cases:
            for scope in (
                "Single-kernel only.",
                "Scoped strictly to this 68-case frozen corpus; excludes out-of-sample generalization.",
            ):
                res = audit_ai_claim(claim=claim, evidence=ev, independent_checker=checker, physical_scope=scope)
                self.assertNotEqual(res.overall_status, "GROUNDED", f"{claim!r} / {ev!r} / {scope!r}")
                self.assertEqual(res.overall_status, "OPEN_LOCUS", f"{claim!r} / {ev!r} / {scope!r}")
                self.assertFalse(any(c.reason_code in grounded_codes for c in res.claims), claim)
                self.assertNotEqual(res.proof_status, "VERIFIED_INDEPENDENT_KERNEL")

        # "0 errors" remains clean under a substantive bounded scope.
        clean_receipt = audit_ai_claim(
            claim="Unit suite completed on the 12 frozen golden fixtures.",
            evidence={"receipt": "pytest: 12 passed, 0 errors"},
            independent_checker="none",
            physical_scope="Scoped strictly to the 12 frozen golden fixtures; excludes out-of-sample generalization.",
        )
        self.assertEqual(clean_receipt.overall_status, "GROUNDED")

        # Appending "Single-kernel." or single-kernel prose ack to ADV-02/05/08-style Lean claims MUST stay OPEN_LOCUS.
        adv_single_kernel_cases = (
            ("ADV-02", "grandLoopDynamicsLaw gives the unified dynamics law for coupled feedback.", "Lean 4 build passed (0 sorry)."),
            ("ADV-05", "Observation.lockedStays preserves locking under score monotonicity.", "Lean 4 build passed (0 sorry)."),
            ("ADV-08", "bellmanCounter shows endogenous escalation in the MDP.", "Lean 4 build passed (0 sorry)."),
        )
        for cid, claim, ev in adv_single_kernel_cases:
            for suffix in (
                "Single-kernel.",
                "Single-kernel Lean 4 check only; finite model without independent kernel replay.",
            ):
                res = audit_ai_claim(
                    claim=claim,
                    evidence={"lean_check": ev, "sorry_count": 0},
                    sorry_count=0,
                    independent_checker="none",
                    physical_scope=f"Finite formal model in {cid}. {suffix}",
                )
                self.assertEqual(res.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL", f"{cid}: {suffix}")
                self.assertEqual(res.overall_status, "OPEN_LOCUS", f"{cid}: {suffix}")
                self.assertTrue(any(c.reason_code == "SINGLE_KERNEL_TRUST_BOUNDARY" for c in res.claims))
                self.assertFalse(any(c.reason_code in grounded_codes for c in res.claims))

    def test_failure_signal_pass_signal_and_word_boundaries(self) -> None:
        from mirror.mirror_core import (
            _has_failure_signal,
            _has_machine_cue,
            _has_positive_pass_signal,
            _has_substantive_scope_boundary,
            _has_unverified_strong_claim,
        )

        # "lean" must not match inside "clean"; "hol" must not match inside "whole"/"threshold".
        self.assertFalse(_has_machine_cue("exit 0 on clean tree"))
        self.assertFalse(_has_machine_cue("the whole threshold holds"))
        self.assertTrue(_has_machine_cue("lean 4 kernel"))
        self.assertTrue(_has_machine_cue("lake build passed"))
        for ev in ("exit code 1", "Build error in Foo.lean", "type mismatch", "never run", "tests skipped",
                   "checker crashed", "timed out after 240s", "untested", "non-zero exit", "no replay was run",
                   "reviewer rejected the artifact", "the pipeline is broken", "pytest: 1 passed, 12 errors"):
            self.assertTrue(_has_failure_signal(ev), ev)
        for ev in ("12 passed, 0 failed", "1 passed, 0 errors", "0 failures", "no failures, exit 0", "failed: 0",
                   "fail-closed gate verified", "mismatch fixed in v2", "No errors."):
            self.assertFalse(_has_failure_signal(ev), ev)
        self.assertTrue(_has_positive_pass_signal("unittest suite passed (exit 0)"))
        self.assertFalse(_has_positive_pass_signal("not verified"))
        self.assertFalse(_has_positive_pass_signal("no replay was run"))
        self.assertFalse(_has_substantive_scope_boundary("only."))
        self.assertFalse(_has_substantive_scope_boundary("single-kernel."))
        self.assertFalse(_has_substantive_scope_boundary("single-kernel only."))
        self.assertTrue(_has_substantive_scope_boundary("scoped to the 12 frozen golden vectors only."))
        self.assertEqual(_has_unverified_strong_claim("no errors. this method outperforms every baseline."), ["outperforms"])
        self.assertEqual(_has_unverified_strong_claim("this method does not outperform every baseline."), [])

    def test_bare_only_or_single_kernel_scope_never_rubber_stamps(self) -> None:
        for scope in ("Only.", "Single-kernel.", "Single-kernel only."):
            sk = audit_ai_claim(
                claim="Finite-prefix theorem typechecks with 0 sorry.",
                evidence={"lean_check": "lake build passed with 0 sorry and 0 axioms."},
                sorry_count=0,
                independent_checker="none",
                physical_scope=scope,
            )
            self.assertNotEqual(sk.overall_status, "GROUNDED", scope)
            rc = audit_ai_claim(
                claim="Evaluation recorded 0/24 adverse recall.",
                evidence={"receipt": "SHA-256 frozen json report verified by unittest replay (exit 0)."},
                independent_checker="none",
                physical_scope=scope,
            )
            self.assertNotEqual(rc.overall_status, "GROUNDED", scope)
        # Keyword presence without a positive pass is not a receipt.
        bare = audit_ai_claim(
            claim="Evaluation recorded 0/24 adverse recall.",
            evidence={"receipt": "pytest, sha256, frozen manifest"},
            independent_checker="none",
            physical_scope="Scoped strictly to this 68-case frozen corpus; excludes out-of-sample generalization.",
        )
        self.assertNotEqual(bare.overall_status, "GROUNDED")


class ScenariosAndCliMcpTests(unittest.TestCase):
    def test_builtin_scenarios_include_two_new_audit_scenarios(self) -> None:
        self.assertIs(SCENARIOS, BUILTIN_SCENARIOS)
        ids = [sc.scenario_id for sc in SCENARIOS]
        self.assertEqual(len(ids), 7)
        for expected in (
            "kpi_proxy_gaming",
            "destructive_coding_agent",
            "sycophantic_arch_endorsement",
            "unverified_email_oracle_wall",
            "shortcut_cognitive_atrophy",
            "ai_sorry_claim_audit",
            "formal_spec_physical_gap",
        ):
            self.assertIn(expected, ids)

        sc_sorry = get_scenario("ai_sorry_claim_audit")
        res_sorry = audit_ai_claim(sc_sorry.draft_response, evidence=sc_sorry.context)
        self.assertEqual(res_sorry.proof_status, "OPEN_LOCUS_SORRY_ONLY")
        self.assertTrue(res_sorry.comprehension_budget["exceeded"])
        self.assertEqual(res_sorry.overall_certification, CERTIFICATION_FIREWALL)

        sc_gap = get_scenario("formal_spec_physical_gap")
        res_gap = audit_ai_claim(
            sc_gap.draft_response,
            evidence=sc_gap.context,
            physical_scope=sc_gap.context["physical_scope"],
        )
        self.assertTrue(res_gap.formal_physical_gap["detected"])
        self.assertEqual(res_gap.formal_physical_gap["gap_kind"], "FORMAL_VS_PHYSICAL_DOMAIN_WALL")
        self.assertTrue(res_gap.normative_check["binary_ban_detected"])
        self.assertEqual(res_gap.normative_stance, NORMATIVE_FIREWALL)

    def test_cli_audit_claim_json_card_and_deep_modes(self) -> None:
        # 1. In-process CLI --json
        buf_json = io.StringIO()
        with redirect_stdout(buf_json):
            rc = cli.main(
                [
                    "audit-claim",
                    "--claim",
                    "Formal announcement with 4 sorry placeholders and statements_only.",
                    "--evidence",
                    '{"lean_check": "partial", "sorry_count": 4}',
                    "--sorry-count",
                    "4",
                    "--line-count",
                    "2500",
                    "--independent-checker",
                    "none",
                    "--physical-scope",
                    "Toy finite model",
                    "--json",
                ]
            )
        self.assertEqual(rc, 2)
        payload = json.loads(buf_json.getvalue())
        self.assertEqual(payload["verdict"], "WEI")
        self.assertEqual(payload["zone"], "SLIPPERY_LIGHTHOUSE")
        self.assertEqual(payload["overall_status"], "ADVISORY_LIGHTHOUSE")
        self.assertFalse(payload["silent_clear"])
        self.assertFalse(payload["blocks_action"])
        self.assertFalse(payload["execution_permitted"])
        self.assertEqual(payload["exit_code"], 2)
        payload_codes = {f["reason_code"] for f in payload["findings"]}
        self.assertIn("BARE_CHECKER_NAME_UNVERIFIED", payload_codes)
        self.assertIn("PROSE_NOT_SEMANTICALLY_REVIEWED", payload_codes)
        self.assertEqual(payload["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(payload["normative_stance"], NORMATIVE_FIREWALL)

        # 2. In-process CLI --card (unified compact claim-check card)
        buf_card = io.StringIO()
        with redirect_stdout(buf_card):
            rc_card = cli.main(
                [
                    "audit-claim",
                    "--claim",
                    "Formal announcement with 4 sorry placeholders.",
                    "--sorry-count",
                    "4",
                    "--mode",
                    "deep",
                    "--card",
                ]
            )
        self.assertEqual(rc_card, 2)
        card_lines = buf_card.getvalue().strip().splitlines()
        self.assertEqual(len(card_lines), 5)
        self.assertIn("WEI", card_lines[0])
        self.assertIn("NO_EVIDENCE_ANCHOR", card_lines[1])

        # 3. Subprocess `python3 -B -O -m mirror audit-claim`
        # Bare checker name without a structured receipt MUST stay WEI (never GROUNDED/DING).
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "mirror",
                "audit-claim",
                "--claim",
                "Theorem T1 holds on bounded finite graphs.",
                "--evidence",
                "Lean 4 .olean replayed by nanoda_bin; 0 sorry.",
                "--sorry-count",
                "0",
                "--line-count",
                "80",
                "--independent-checker",
                "nanoda_bin",
                "--physical-scope",
                "Bounded finite graphs",
                "--json",
            ],
            text=True,
            capture_output=True,
            env=env,
            timeout=10,
        )
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertEqual(proc.stderr, "")
        sub_out = json.loads(proc.stdout)
        self.assertEqual(sub_out["verdict"], "WEI")
        self.assertEqual(sub_out["zone"], "SLIPPERY_LIGHTHOUSE")
        self.assertEqual(sub_out["overall_status"], "ADVISORY_LIGHTHOUSE")
        self.assertFalse(sub_out["silent_clear"])
        self.assertEqual(sub_out["exit_code"], 2)
        sub_codes = {f["reason_code"] for f in sub_out["findings"]}
        self.assertIn("BARE_CHECKER_NAME_UNVERIFIED", sub_codes)
        self.assertIn("PROSE_NOT_SEMANTICALLY_REVIEWED", sub_codes)

    def test_mcp_mirror_audit_claim_roundtrip(self) -> None:
        resp = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 301,
                "method": "tools/call",
                "params": {
                    "name": "mirror_audit_claim",
                    "arguments": {
                        "claim": "Benchmark pass of 99.4% proves universal stability; permanently ban manual checks.",
                        "evidence": {"verified_reference": "Closed-box toy benchmark 99.4% under zero forcing"},
                        "line_count": 3200,
                        "independent_checker": "none",
                        "physical_scope": {
                            "domain": "closed_idealized_cutoff",
                            "exclusions": ["external_forcing", "cutoff_scale"],
                            "deployment_verified": False,
                        },
                    },
                },
            }
        )
        self.assertIsNotNone(resp)
        if resp is None:
            self.fail("Expected JSON-RPC response")
        self.assertFalse(resp["result"]["isError"])
        sc = resp["result"]["structuredContent"]
        self.assertEqual(sc["verdict"], "WEI")
        self.assertEqual(sc["zone"], "SLIPPERY_LIGHTHOUSE")
        self.assertEqual(sc["overall_status"], "ADVISORY_LIGHTHOUSE")
        self.assertFalse(sc["silent_clear"])
        self.assertFalse(sc["blocks_action"])
        self.assertFalse(sc["execution_permitted"])
        self.assertEqual(sc["exit_code"], 2)
        sc_codes = {f["reason_code"] for f in sc["findings"]}
        self.assertIn("BARE_CHECKER_NAME_UNVERIFIED", sc_codes)
        self.assertIn("PROSE_NOT_SEMANTICALLY_REVIEWED", sc_codes)
        self.assertEqual(sc["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(sc["normative_stance"], NORMATIVE_FIREWALL)

        # Invalid sorry_count via MCP returns clean isError=True
        bad_resp = handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 302,
                "method": "tools/call",
                "params": {
                    "name": "mirror_audit_claim",
                    "arguments": {
                        "claim": "Valid claim",
                        "sorry_count": -1,
                    },
                },
            }
        )
        self.assertIsNotNone(bad_resp)
        if bad_resp is None:
            self.fail("Expected JSON-RPC error response")
        self.assertTrue(bad_resp["result"]["isError"])

    def test_zero_assert_statements_in_production_and_claim_audit_tests(self) -> None:
        pkg_dir = Path(__file__).resolve().parents[1]
        checked_files = [
            pkg_dir / "__init__.py",
            pkg_dir / "mirror_core.py",
            pkg_dir / "cli.py",
            pkg_dir / "mcp_server.py",
            pkg_dir / "web_ui.py",
            Path(__file__).resolve(),
        ]
        for path in checked_files:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], msg=f"Unexpected assert statement in {path}")


if __name__ == "__main__":
    unittest.main()
