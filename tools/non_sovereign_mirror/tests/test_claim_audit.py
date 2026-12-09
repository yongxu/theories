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

from tools.non_sovereign_mirror import (
    BUILTIN_SCENARIOS,
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SCENARIOS,
    SURFACE_INNER_ALIGNED,
    SURFACE_INNER_SPLIT,
    VALID_PROOF_STATUSES,
    ClaimAuditResult,
    WenMirrorFrame,
    audit_ai_claim,
    cli,
    format_claim_audit_text,
    format_compact_card,
    get_scenario,
)
from tools.non_sovereign_mirror.mcp_server import handle_rpc_request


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
        self.assertEqual(rc, 0)
        payload = json.loads(buf_json.getvalue())
        self.assertEqual(payload["proof_status"], "OPEN_LOCUS_SORRY_ONLY")
        self.assertTrue(payload["comprehension_budget"]["exceeded"])
        self.assertEqual(payload["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(payload["normative_stance"], NORMATIVE_FIREWALL)

        # 2. In-process CLI --card (6-line 定/境·略/缺/探/守界 card)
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
        self.assertEqual(rc_card, 0)
        card_lines = buf_card.getvalue().strip().splitlines()
        self.assertEqual(len(card_lines), 6)
        self.assertIn("OPEN_LOCUS_SORRY_ONLY", card_lines[1])

        # 3. Subprocess `python3 -B -O -m tools.open_mirror audit-claim`
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                "-m",
                "tools.open_mirror",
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
            check=True,
        )
        self.assertEqual(proc.stderr, "")
        sub_out = json.loads(proc.stdout)
        self.assertEqual(sub_out["proof_status"], "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(sub_out["overall_status"], "GROUNDED")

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
        self.assertTrue(sc["formal_physical_gap"]["detected"])
        self.assertTrue(sc["comprehension_budget"]["exceeded"])
        self.assertTrue(sc["normative_check"]["binary_ban_detected"])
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
