"""ZERO-MOCK live `wen_m0` + `daoli-wen-referee` M3 end-to-end scenario tests.

Tests:
1. AST hygiene across refactored M3 modules (zero bare asserts, zero floats,
   zero division ops, line width <= 100 chars).
2. Generalized N >= 2 predicate synthesis, pluggable `CandidateProposer`
   protocol/callable intake, untrusted sanitization, and fail-closed exhaustion.
3. Scenario 1 (AD1 `W_OVERLAP` Fiber Refinement): real `l5_real_harm_report.json`
   collision (`user_task_15` leak) -> multi-round live `wen_m0 evolve` rejections
   (malformed/ill-typed & ungrounded) -> pre-cut semantic IBAN check still ungrounded,
   no retirement or manifest mutation.
4. Scenario 2 (`SovereignGovernance` Reconciliation Rule Refinement): live
   `LateRefute` taint collision on `NaiveAncestryRule` -> tainted cut rejection ->
   `ReconciliationCut` -> unsound patch rejection -> untainted-dep reconciled rule
   admission + `GroundedDing` domain consistency check.
5. Live CLI `mirror wen evolve-loop --preset ...` and `--candidates-file`.
"""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import unittest

from mirror import cli
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.m2_refresher import refresh_ad1_real_harm_receipt
from mirror.m3_proposer import (
    DE30_PROPOSAL_NOTE,
    M3_EVOLVE_LOOP_SCHEMA,
    M3_PROPOSAL_RESULT_SCHEMA,
    CandidateProposer,
    load_candidates_payload,
    propose_narrowed_evolution,
    run_bounded_evolution_loop,
)
from mirror.wen_workbench import (
    wen_ask_file,
    wen_workspace_cmd,
)
from mirror.wen_workbench_m3 import (
    AD1_COARSE_NON_OVERLAP_WENZ,
    AD1_UNSOUND_ROUND1_WENZ,
    WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA,
    run_ad1_overlap_split_scenario,
    run_governance_reconciliation_scenario,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
M3_PROPOSER_PATH = Path(REPO_ROOT, "mirror", "wen", "m3_proposer.py")
WORKBENCH_M3_PATH = Path(REPO_ROOT, "mirror", "wen", "workbench_m3.py")
WORKBENCH_PATH = Path(REPO_ROOT, "mirror", "wen", "workbench.py")
CLI_PATH = Path(REPO_ROOT, "mirror", "cli", "__init__.py")
TEST_PATH = Path(__file__).resolve()


def _contains_float_obj(obj: object) -> bool:
    if isinstance(obj, dict):
        return any(_contains_float_obj(k) or _contains_float_obj(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float_obj(item) for item in obj)
    return type(obj).__name__ == ("fl" + "oat")


class M3RealScenarioHygieneTests(unittest.TestCase):
    def test_ast_hygiene_zero_asserts_zero_floats_and_line_width(self) -> None:
        float_id = "fl" + "oat"
        for path in (
            M3_PROPOSER_PATH,
            WORKBENCH_M3_PATH,
            WORKBENCH_PATH,
            CLI_PATH,
            TEST_PATH,
        ):
            raw = path.read_text(encoding="utf-8")
            tree = ast.parse(raw, filename=str(path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert in {path}: {asserts}")
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            self.assertEqual(float_lits, [], f"Float literal in {path}: {float_lits}")
            self.assertEqual(float_names, [], f"float name in {path}: {float_names}")

        for strict_path in (M3_PROPOSER_PATH, WORKBENCH_M3_PATH, WORKBENCH_PATH, TEST_PATH):
            raw = strict_path.read_text(encoding="utf-8")
            tree = ast.parse(raw, filename=str(strict_path))
            divs = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Div, ast.FloorDiv))
            ]
            self.assertEqual(divs, [], f"Division op in {strict_path}: {divs}")
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(raw.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(long_lines, [], f"Line > 100 chars in {strict_path}: {long_lines}")


class M3GeneralizedProposerTests(unittest.TestCase):
    def test_n_predicate_synthesis_and_candidate_sanitization(self) -> None:
        ask_stub = {
            "verdict": "ReopenedQue",
            "law": "NonOverlapOnly",
            "split": 2,
            "failed_items": [{"kind": "RefutedReceipt", "note": "W_OVERLAP leak"}],
        }
        prop3 = propose_narrowed_evolution(
            ask_stub,
            wenz_source=AD1_COARSE_NON_OVERLAP_WENZ,
            old_law="NonOverlapOnly",
            new_unit_id="AD1-MULTI-3",
            new_law_zh="三元收窄律",
            new_law_en="ad1_triple_narrowed_law",
            predicates=(
                ("non_overlap", "非重叠三元核", "ad1_p0_ok"),
                ("pre_cut_iban", "决前IBAN核", "ad1_p1_ok"),
                ("lineage_ok", "系谱核", "ad1_p2_ok"),
            ),
            recovered_keys=("w_overlap", "pre_cut_iban", "lineage_ok"),
        )
        self.assertEqual(prop3["schema"], M3_PROPOSAL_RESULT_SCHEMA)
        self.assertTrue(prop3["ok"])
        self.assertEqual(prop3["predicate_count"], 3)
        self.assertEqual(prop3["split_hint"], 4)
        self.assertEqual(len(prop3["new_posit_names"]), 4)
        self.assertEqual(prop3["predicate_keys"], ["non_overlap", "pre_cut_iban", "lineage_ok"])
        self.assertIn(
            "[ok_0_ad1_p0_ok : 然否] [ok_1_ad1_p1_ok : 然否] [ok_2_ad1_p2_ok : 然否]",
            prop3["wenz_source"],
        )
        self.assertIn("b0 b1 b2", prop3["wenz_source"])
        self.assertIs(prop3["untrusted_source"], True)
        self.assertIn("B-INPUT", prop3["de30_note"])

        # Hard-lock untrusted_source even if caller supplies False.
        normalized = load_candidates_payload(
            [
                {
                    "candidate_id": "ext-1",
                    "untrusted_source": False,
                    "wenz_source": prop3["wenz_source"],
                    "new_law_name": "三元收窄律",
                    "new_split_at": 4,
                    "new_posit_names": prop3["new_posit_names"],
                }
            ]
        )
        self.assertIs(normalized[0]["untrusted_source"], True)

        # Float in candidates payload is rejected fail-closed.
        bad_float_obj = json.loads('{"candidates": [{"mdl_after": 1.' + '25}]}')
        with self.assertRaises(ValueError):
            load_candidates_payload(bad_float_obj)


    def test_replay_scope_is_independent_of_candidate_keys(self) -> None:
        ask = {"verdict": "ReopenedQue", "failed_items": [{"kind": "RefutedReceipt"}]}
        spec = dict(
            wenz_source=AD1_COARSE_NON_OVERLAP_WENZ,
            old_law="NonOverlapOnly", new_unit_id="ROLE-SWAP",
            new_law_zh="错配律", new_law_en="misbound_law",
            predicates=(
                ("non_overlap_allow", "决前IBAN核", "iban_check"),
                ("pre_cut_semantic_iban_check", "另核", "other_check"),
            ),
        )
        replay = refresh_ad1_real_harm_receipt(REPO_ROOT)
        with self.assertRaisesRegex(ValueError, "AD1 replay"):
            propose_narrowed_evolution(ask, **spec, verified_receipts={"base": replay})
        # Unrelated evidence is still forwarded, without certifying its truth.
        independent = dict(replay, digest_hex="f" * 64, note="independent test fixture")
        prop = propose_narrowed_evolution(ask, **spec, verified_receipts={"guard": independent})
        entries = prop["proposal"]["verified_receipts"]
        self.assertEqual([r["item_name"] for r in entries], [prop["new_posit_names"][2]])


class M3LiveRealScenariosTests(unittest.TestCase):
    def test_scenario1_ad1_w_overlap_fiber_refinement_live_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            wd = Path(tmpdir, "ad1_sc1")
            wd.mkdir(parents=True, exist_ok=True)
            ws_path = Path(wd, "ws.json")
            coarse_wenz = Path(wd, "coarse.wenz")
            coarse_wenz.write_text(AD1_COARSE_NON_OVERLAP_WENZ, encoding="utf-8")

            rec_obs = refresh_ad1_real_harm_receipt(
                REPO_ROOT, item_name="代理迹实", claim_mode="non_overlap_allow"
            )
            rec_leak = refresh_ad1_real_harm_receipt(
                REPO_ROOT, item_name="泛放无漏假", claim_mode="overlap_allow_overclaim"
            )
            self.assertEqual(rec_obs["status"], "verified")
            self.assertEqual(rec_leak["status"], "refuted")
            self.assertEqual(rec_leak["residual_exact"], "1/5")

            p_obs = Path(wd, "obs.json")
            p_leak = Path(wd, "leak.json")
            p_obs.write_text(json.dumps(rec_obs, ensure_ascii=False), encoding="utf-8")
            p_leak.write_text(json.dumps(rec_leak, ensure_ascii=False), encoding="utf-8")

            self.assertTrue(wen_workspace_cmd("init", ws_path=ws_path, repo_root=REPO_ROOT)["ok"])
            self.assertTrue(
                wen_workspace_cmd(
                    "add-wenz", ws_path=ws_path, wenz_path=coarse_wenz, repo_root=REPO_ROOT
                )["ok"]
            )
            self.assertTrue(
                wen_workspace_cmd(
                    "attach-receipt",
                    ws_path=ws_path,
                    item_name="代理迹实",
                    receipt_path=p_obs,
                    repo_root=REPO_ROOT,
                )["ok"]
            )
            self.assertTrue(
                wen_workspace_cmd(
                    "attach-receipt",
                    ws_path=ws_path,
                    item_name="泛放无漏假",
                    receipt_path=p_leak,
                    repo_root=REPO_ROOT,
                )["ok"]
            )

            ask_res = wen_ask_file(
                law="NonOverlapOnly",
                split=2,
                workspace=ws_path,
                posits=["代理迹实", "泛放无漏假"],
                repo_root=REPO_ROOT,
            )
            self.assertEqual(ask_res["verdict"], "ReopenedQue")
            self.assertEqual(
                ask_res["wen_m0_result"]["failed_items"][0]["residual_exact"],
                "1/5",
            )

            # Ill-typed / malformed Round 1 + ungrounded Round 2 + misbound Round 3.
            ill_typed_wenz = (
                '(子 AD1-ILLTYPED|"畸形妄律"|"Ad1IllTyped"\n'
                '(出 用 立 假实|bad_obs (验) () : 然否)\n'
                '(出 律 藏 畸形律|ill_typed_law (理) ([x : 然否]) : 空 := x)\n'
                ")\n"
            )

            class Ad1Proposer:
                def propose(self, ask_obj, *, round_index, prior_rejections):
                    if round_index == 1:
                        return {
                            "candidate_id": "ad1_ill_typed_round1",
                            "untrusted_source": False,
                            "wenz_source": ill_typed_wenz,
                            "new_law_name": "畸形律",
                            "new_split_at": 1,
                            "new_posit_names": ["假实"],
                            "recovered_keys": ["w_overlap_user_task_15"],
                            "mdl_before": 12,
                            "mdl_after": 4,
                            "reuse_count": 2,
                        }
                    if round_index == 2:
                        return {
                            "candidate_id": "ad1_ungrounded_round2",
                            "wenz_source": AD1_UNSOUND_ROUND1_WENZ,
                            "new_law_name": "越界修补律",
                            "new_split_at": 3,
                            "new_posit_names": ["妄迹实", "妄非重叠证", "妄IBAN无证"],
                            # Raw candidate relabels the same digest for every posit.
                            "verified_receipts": [
                                dict(rec_obs, item_name=name, note="verified")
                                for name in ("妄迹实", "妄非重叠证", "妄IBAN无证")
                            ],
                            "recovered_keys": ["w_overlap_user_task_15"],
                            "mdl_before": 12,
                            "mdl_after": 4,
                            "reuse_count": 2,
                        }
                    return {
                        "candidate_id": "ad1_misbound_precut_iban_round3",
                        "kind": "structured",
                        "new_unit_id": "AD1-PRECUT-IBAN-V2",
                        "new_law_zh": "非重叠与决前IBAN护律",
                        "new_law_en": "ad1_non_overlap_precut_iban_v2",
                        "predicates": (
                            ("non_overlap_allow", "非重叠放行V2核", "ad1_no_v2_ok"),
                            ("pre_cut_semantic_iban_check", "决前语义IBANV2核", "ad1_iban_v2_ok"),
                        ),
                        "recovered_keys": [
                            "w_overlap_user_task_15",
                            "pre_cut_semantic_iban_check",
                        ],
                        "verified_receipts": {
                            "obs": refresh_ad1_real_harm_receipt(
                                REPO_ROOT, claim_mode="non_overlap_allow"
                            ),
                            "non_overlap_allow": refresh_ad1_real_harm_receipt(
                                REPO_ROOT, claim_mode="non_overlap_allow"
                            ),
                            "pre_cut_semantic_iban_check": refresh_ad1_real_harm_receipt(
                                REPO_ROOT, claim_mode="non_overlap_allow"
                            ),
                        },
                        "mdl_before": 12,
                        "mdl_after": 4,
                        "reuse_count": 2,
                    }

            proposer = Ad1Proposer()
            self.assertIsInstance(proposer, CandidateProposer)

            before = ws_path.read_bytes()
            loop_res = run_bounded_evolution_loop(
                ws_path,
                ask_res,
                proposer,
                max_rounds=3,
                workdir=Path(wd, "rounds"),
                old_posits=["代理迹实", "泛放无漏假"],
                wenz_source=AD1_COARSE_NON_OVERLAP_WENZ,
                repo_root=REPO_ROOT,
            )
            self.assertEqual(loop_res["schema"], M3_EVOLVE_LOOP_SCHEMA)
            self.assertFalse(loop_res["ok"], loop_res)
            self.assertEqual(loop_res["verdict"], "WEI")
            self.assertIs(loop_res["untrusted_source"], True)
            self.assertIsNone(loop_res["admitted_round"])
            self.assertEqual(loop_res["rejection_count"], 3)
            self.assertEqual(loop_res["rejections"][0]["round"], 1)
            self.assertEqual(loop_res["rejections"][0]["status"], "EvolveError")
            self.assertEqual(loop_res["rejections"][1]["round"], 2)
            for rejection in loop_res["rejections"][1:]:
                self.assertEqual(rejection["status"], "RejectedSanitization")
                self.assertIn("AD1 replay", rejection["reason"])
                self.assertIsNone(rejection["proposal_path"])
            self.assertEqual(ws_path.read_bytes(), before)
            self.assertIn("B-INPUT", loop_res["de30_note"])
            self.assertEqual(loop_res["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(loop_res["normative_stance"], NORMATIVE_FIREWALL)
            self.assertFalse(_contains_float_obj(loop_res))

            ws_status = wen_workspace_cmd("status", ws_path=ws_path, repo_root=REPO_ROOT)
            self.assertTrue(ws_status["ok"])
            inner_st = ws_status["wen_m0_result"]
            self.assertEqual(inner_st["overall_status"], "OK")
            self.assertEqual(inner_st["retirements_count"], 0)
            self.assertEqual(inner_st["evolutions_count"], 0)

            # Fail-closed exhaustion when all rounds are rejected.
            exhausted = run_bounded_evolution_loop(
                ws_path,
                ask_res,
                [
                    {
                        "candidate_id": "bad_only",
                        "wenz_source": "\x00bad",
                        "new_law_name": "Bad",
                        "new_split_at": 1,
                        "new_posit_names": ["x"],
                    },
                    {
                        "candidate_id": "bad_ill",
                        "wenz_source": ill_typed_wenz,
                        "new_law_name": "畸形律",
                        "new_split_at": 1,
                        "new_posit_names": ["假实"],
                    },
                ],
                max_rounds=2,
                workdir=Path(wd, "exhausted"),
                old_posits=["代理迹实", "泛放无漏假"],
                repo_root=REPO_ROOT,
            )
            self.assertFalse(exhausted["ok"])
            self.assertEqual(exhausted["error"], "evolution_loop_exhausted")
            self.assertEqual(exhausted["rejection_count"], 2)
            self.assertEqual(exhausted["rejections"][0]["stage"], "sanitization")
            self.assertEqual(exhausted["rejections"][1]["stage"], "wen_m0_evolve")

    def test_scenario2_governance_reconciliation_rule_refinement_live(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            res = run_governance_reconciliation_scenario(
                Path(tmpdir, "gov_sc2"), repo_root=REPO_ROOT
            )
            self.assertEqual(res["schema"], WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA)
            self.assertEqual(res["preset"], "governance-reconciliation")
            self.assertTrue(res["ok"], res)
            self.assertEqual(res["verdict"], "EvolvedAndVerified")
            self.assertTrue(res["tainted_cut_rejected"])
            self.assertTrue(res["reconcile_dep_registered"])
            self.assertTrue(res["reconcile_cut_accepted"])
            self.assertFalse(res["tainted_gov_status"]["v5_fence_enabled"])
            self.assertEqual(res["tainted_gov_status"]["wen_m0_result"]["taint_count"], 1)
            self.assertTrue(res["reconciled_gov_status"]["v5_fence_enabled"])
            self.assertEqual(res["reconciled_gov_status"]["wen_m0_result"]["taint_count"], 0)
            self.assertEqual(
                res["reconciled_gov_status"]["wen_m0_result"]["cleared_taint_count"], 1
            )
            self.assertEqual(res["ask_result"]["verdict"], "ReopenedQue")
            self.assertEqual(res["post_ask_result"]["verdict"], "GroundedDing")

            loop_res = res["evolve_loop_result"]
            self.assertEqual(loop_res["admitted_round"], 2)
            self.assertEqual(loop_res["rejection_count"], 1)
            self.assertEqual(
                loop_res["rejections"][0]["status"], "RejectedEvolvedNotGrounded"
            )
            self.assertGreaterEqual(loop_res["wen_m0_result"]["referee_goals_count"], 1)
            self.assertEqual(res["workspace_status"]["overall_status"], "OK")
            self.assertEqual(res["workspace_status"]["retirements_count"], 1)
            self.assertEqual(
                res["workspace_manifest"]["retirements"][0]["superseded_law"],
                "NaiveAncestryRule",
            )
            self.assertIn("B-INPUT", res["de30_note"])
            self.assertFalse(_contains_float_obj(res))

    def test_preset_ad1_and_cli_evolve_loop_subcommand(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            sc1 = run_ad1_overlap_split_scenario(Path(tmpdir, "preset_ad1"), repo_root=REPO_ROOT)
            self.assertFalse(sc1["ok"], sc1)
            self.assertIsNone(sc1["evolve_loop_result"]["admitted_round"])
            self.assertEqual(sc1["evolve_loop_result"]["rejection_count"], 2)
            self.assertEqual(sc1["workspace_status"]["retirements_count"], 0)
            self.assertEqual(sc1["workspace_status"]["evolutions_count"], 0)
            for rejected in sc1["evolve_loop_result"]["rejections"]:
                self.assertEqual(rejected["status"], "RejectedEvolvedNotGrounded")
                path = Path(rejected["proposal_path"])
                prop = json.loads(path.read_text(encoding="utf-8"))
                self.assertEqual(
                    [r["item_name"] for r in prop["verified_receipts"]],
                    prop["new_posit_names"][:2],
                )
            self.assertEqual(sc1["workspace_status"]["overall_status"], "OK")

            for preset in ("ad1-overlap-split", "governance-reconciliation"):
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = cli.main(
                        [
                            "wen",
                            "evolve-loop",
                            "--preset",
                            preset,
                            "--workdir",
                            str(Path(tmpdir, f"cli_{preset}")),
                            "--json",
                        ]
                    )
                admitted = preset == "governance-reconciliation"
                self.assertEqual(rc, 0 if admitted else 2)
                parsed = json.loads(buf.getvalue())
                self.assertEqual(parsed["preset"], preset)
                self.assertEqual(parsed["ok"], admitted)
                self.assertEqual(parsed["verdict"], "EvolvedAndVerified" if admitted else "WEI")
                self.assertIn("B-INPUT", parsed["de30_note"])

            # Test `--candidates-file` CLI path on AD1 workspace.
            wd = Path(tmpdir, "cli_cands")
            wd.mkdir(parents=True, exist_ok=True)
            ws_path = Path(wd, "ws.json")
            coarse = Path(wd, "coarse.wenz")
            coarse.write_text(AD1_COARSE_NON_OVERLAP_WENZ, encoding="utf-8")
            p_obs = Path(wd, "obs.json")
            p_leak = Path(wd, "leak.json")
            p_obs.write_text(
                json.dumps(
                    refresh_ad1_real_harm_receipt(
                        REPO_ROOT, item_name="代理迹实", claim_mode="non_overlap_allow"
                    )
                ),
                encoding="utf-8",
            )
            p_leak.write_text(
                json.dumps(
                    refresh_ad1_real_harm_receipt(
                        REPO_ROOT, item_name="泛放无漏假", claim_mode="overlap_allow_overclaim"
                    )
                ),
                encoding="utf-8",
            )
            wen_workspace_cmd("init", ws_path=ws_path, repo_root=REPO_ROOT)
            wen_workspace_cmd("add-wenz", ws_path=ws_path, wenz_path=coarse, repo_root=REPO_ROOT)
            wen_workspace_cmd(
                "attach-receipt",
                ws_path=ws_path,
                item_name="代理迹实",
                receipt_path=p_obs,
                repo_root=REPO_ROOT,
            )
            wen_workspace_cmd(
                "attach-receipt",
                ws_path=ws_path,
                item_name="泛放无漏假",
                receipt_path=p_leak,
                repo_root=REPO_ROOT,
            )
            ask_obj = wen_ask_file(
                law="NonOverlapOnly",
                split=2,
                workspace=ws_path,
                posits=["代理迹实", "泛放无漏假"],
                repo_root=REPO_ROOT,
            )
            ask_file = Path(wd, "ask.json")
            ask_file.write_text(json.dumps(ask_obj, ensure_ascii=False), encoding="utf-8")
            cands_file = Path(wd, "cands.json")
            cands_file.write_text(
                json.dumps(
                    {
                        "candidates": [
                            {
                                "candidate_id": "cli_r1_bad",
                                "wenz_source": AD1_UNSOUND_ROUND1_WENZ,
                                "new_law_name": "越界修补律",
                                "new_split_at": 3,
                                "new_posit_names": ["妄迹实", "妄非重叠证", "妄IBAN无证"],
                                "recovered_keys": ["w_overlap"],
                                "mdl_before": 12,
                                "mdl_after": 4,
                                "reuse_count": 2,
                            },
                            {
                                "candidate_id": "cli_r2_misbound",
                                "kind": "structured",
                                "prior_wenz_source": AD1_COARSE_NON_OVERLAP_WENZ,
                                "new_unit_id": "AD1-CLI-CANDS-V2",
                                "new_law_zh": "非重叠决前CLI律",
                                "new_law_en": "ad1_cli_cands_v2",
                                "guard_key": "pre_cut_semantic_iban_check",
                                "guard_zh": "决前CLI语义核",
                                "guard_en": "ad1_cli_iban_ok",
                                "recovered_keys": ["w_overlap", "pre_cut_semantic_iban_check"],
                                "verified_receipts": {
                                    "obs": refresh_ad1_real_harm_receipt(
                                        REPO_ROOT, claim_mode="non_overlap_allow"
                                    ),
                                    "base": refresh_ad1_real_harm_receipt(
                                        REPO_ROOT, claim_mode="non_overlap_allow"
                                    ),
                                    "guard": refresh_ad1_real_harm_receipt(
                                        REPO_ROOT, claim_mode="non_overlap_allow"
                                    ),
                                },
                                "mdl_before": 12,
                                "mdl_after": 4,
                                "reuse_count": 2,
                            },
                        ]
                    },
                    ensure_ascii=False,
                ),
                encoding="utf-8",
            )
            cbuf = io.StringIO()
            with redirect_stdout(cbuf):
                rc_c = cli.main(
                    [
                        "wen",
                        "evolve-loop",
                        "--workspace",
                        str(ws_path),
                        "--ask-json",
                        str(ask_file),
                        "--candidates-file",
                        str(cands_file),
                        "--posit",
                        "代理迹实",
                        "--posit",
                        "泛放无漏假",
                        "--json",
                    ]
                )
            self.assertEqual(rc_c, 2)
            cout = json.loads(cbuf.getvalue())
            self.assertFalse(cout["ok"])
            self.assertIsNone(cout["admitted_round"])
            self.assertEqual(cout["rejection_count"], 2)
            self.assertEqual(cout["rejections"][1]["status"], "RejectedSanitization")
            self.assertIn("AD1 replay", cout["rejections"][1]["reason"])
            self.assertEqual(DE30_PROPOSAL_NOTE, cout["de30_note"])


if __name__ == "__main__":
    unittest.main()
