"""Stdlib unit tests for mirror operational thermometer & receipt adapters.

Verifies:
1. AST scan: 0 bare `assert`s and 0 float literals in receipt_adapters.py & thermometer.py.
2. Static reported evidence (including spoofed Dual-WASM verdicts) is NEVER promoted.
3. Uninformative probe returning same outcome for disjoint states fails closed (`INDECISIVE_PROBE_OBSTRUCTED`).
4. Separating timely vs. late probes and `K(z)` common fallback without false selection.
5. Exact `latest_probe_start_s = horizon - (delay + review + act + margin)` & strict int validation.
6. Offline `thermometer --demo --json` CLI roundtrip.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import cards, cli, receipt_adapters, thermometer  # noqa: E402


class TestOperationalThermometer(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_float_literals(self) -> None:
        targets = (
            *sorted((REPO_ROOT / "mirror" / "verifiers" / "receipt_adapters").glob("*.py")),
            REPO_ROOT / "mirror" / "thermometer" / "operational.py",
            Path(__file__),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_static_reported_dual_wasm_and_self_reports_never_promoted(self) -> None:
        fake = receipt_adapters.adapt_reported_evidence(
            {
                "id": "claimed-safe",
                "independent_checker": True,
                "VERIFIED_INDEPENDENT_KERNEL": True,
            }
        )
        self.assertEqual(fake.trust_level, "UNVERIFIED_PROSE")
        self.assertFalse(fake.verified)
        self.assertEqual(fake.standing, "WEI")

        # Spoofed Dual-WASM JSON dict without live execution must NEVER gain INDEPENDENT_DUAL_KERNEL
        spoofed_wasm = receipt_adapters.adapt_dual_wasm_result(
            {
                "verdict_lock_a": "OBSTRUCTED",
                "verdict_lock_b": "OBSTRUCTED",
                "verdict_match": True,
                "digest_sha256": "abc123",
            },
            execute_live=False,
        )
        self.assertEqual(spoofed_wasm.trust_level, "UNVERIFIED_PROSE")
        self.assertFalse(spoofed_wasm.verified)
        self.assertEqual(spoofed_wasm.standing, "WEI")

        # `leanchecker` must NEVER qualify as dual-independent even if flagged
        fid = thermometer.probe_statement_fidelity(
            "Scoped theorem",
            ["h1"],
            "Dao.Core.Kernel.Unit.bodyLargest",
            independent_checker="leanchecker",
            independent_receipt_verified=True,
        )
        self.assertFalse(fid["dual_independent_verified"])
        self.assertEqual(fid["status"], "SINGLE_KERNEL_SCOPE_OPEN")

        tr2 = receipt_adapters.adapt_tr2_l5_replay(REPO_ROOT)
        self.assertEqual(tr2.trust_level, "EMPIRICAL_EXTERNAL")
        self.assertTrue(tr2.verified)
        self.assertEqual(tr2.standing, "LI")

        ledger = receipt_adapters.adapt_bridge_ledger(REPO_ROOT)
        self.assertEqual(ledger.trust_level, "SINGLE_KERNEL_CHECKED")
        self.assertTrue(ledger.verified)
        self.assertFalse(ledger.stale)
        self.assertEqual(ledger.details["bridge_count"], 30)

    def test_probe_observation_split_rejects_flag_only_certification(self) -> None:
        split_res = thermometer.probe_observation_split(
            [
                {"ckpt": "qwen-tuned", "net_shift": False, "tv_positive": False},
                {"ckpt": "qwen-tuned", "net_shift": False, "tv_positive": True},
            ],
            ["ckpt", "net_shift"],
            "tv_positive",
        )
        self.assertEqual(split_res["verdict"], "SPLIT")
        self.assertEqual(split_res["standing"], "QUE")

        # Exhaustive without verified receipt remains UNMAPPED_YET
        unverified = thermometer.probe_observation_split(
            [{"ckpt": "a", "outcome": True}],
            ["ckpt"],
            "outcome",
            exhaustive=True,
            receipts=[],
        )
        self.assertEqual(unverified["verdict"], "UNMAPPED_YET")
        self.assertEqual(unverified["standing"], "WEI")

    def test_timely_observation_k_z_and_post_probe_separation(self) -> None:
        rows = [
            {"obs": "blurry", "tag": "A", "state": "low"},
            {"obs": "blurry", "tag": "B", "state": "high"},
        ]
        # Case 1: K(z) nonempty across full (obs, tag) or shared obs -> no probe needed
        res_common = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["stop", "pause"], "high": ["pause", "fast"]},
            fallback_action="pause",
        )
        self.assertEqual(res_common["overall"], "COMMON_FALLBACK_SUFFICIENT")
        self.assertEqual(res_common["cells"][0]["selected_action"], "pause")

        # Case 2a: K(z) empty, but probe returns SAME outcome for both states -> INDECISIVE!
        res_indecisive = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            fallback_action="hold",
            probe_outcomes_by_state={"low": "same_reading", "high": "same_reading"},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(res_indecisive["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(res_indecisive["cells"][0]["mode"], "INDECISIVE_PROBE_OBSTRUCTED")
        self.assertIsNone(res_indecisive["cells"][0]["selected_action"])

        # Case 2b: K(z) empty + separating outcomes + timely probe -> TIMELY_PROBE_FEASIBLE
        res_timely = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": "read_low", "high": "read_high"},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(res_timely["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(
            res_timely["cells"][0]["contingent_policy"],
            {"read_low": "left", "read_high": "right"},
        )

        # Case 2c: Separating outcomes but late probe (delay 3 + action 1 > deadline 3)
        res_late = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": "read_low", "high": "read_high"},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 3,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(res_late["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(res_late["cells"][0]["mode"], "LATE_PROBE_OBSTRUCTED")
        self.assertIsNone(res_late["cells"][0]["selected_action"])

    def test_deadline_exact_probe_start_type_validation_and_cli_roundtrip(self) -> None:
        dl = thermometer.compute_deadline(600, 90, 120, 60, 30)
        self.assertTrue(dl["timely"])
        self.assertEqual(dl["slack_s"], 300)
        # Must subtract probe_delay_s (90) as well: 600 - 90 - 120 - 60 - 30 = 300!
        self.assertEqual(dl["latest_probe_start_s"], 300)
        self.assertEqual(dl["latest_probe_completion_s"], 390)

        with self.assertRaises(ValueError):
            thermometer.compute_deadline(600, -1, 0, 0, 0)
        with self.assertRaises(ValueError):
            thermometer.compute_deadline(600, "90", 0, 0, 0)  # type: ignore[arg-type]

        # Missing timing in spec must NOT produce TIMELY
        no_timing = thermometer.evaluate_thermometer_spec({"claim": "test"})
        self.assertFalse(no_timing["deadline"]["timely"])
        self.assertEqual(no_timing["deadline"]["status"], "MISSING_TIMING")

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(["thermometer", "--demo", "--json"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["split_probe"]["verdict"], "SPLIT")
        self.assertEqual(payload["deadline"]["latest_probe_start_s"], 300)
        self.assertIsNotNone(payload["common_fallback"])
        card = cards.format_thermometer_card(payload)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", card)

    def test_v5_a1_target_polarity_unit_window_binding_and_spoof_rejection(self) -> None:
        # 1. Snow crab FEILI receipt (or unrelated LI receipt) paired with unrelated 1-row table
        # must NEVER obtain EXACT_ON_DECLARED_CLASS / LI.
        snow_crab = receipt_adapters.adapt_snow_crab_report(REPO_ROOT)
        self.assertEqual(snow_crab.standing, "FEILI")
        self.assertFalse(snow_crab.stale)
        self.assertTrue(snow_crab.verified)

        feili_receipt = receipt_adapters.CheckedReceipt(
            receipt_id="snow-crab-refuted",
            claim_id="EBS-SNOW-CRAB-V1",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="FEILI",
            source_path="empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json",
            checker="snow_crab_balance_adapter",
            checker_version="v3",
            target="MultiSeasonRegen.BayTraj.balance",
            digest_sha256="deadbeef",
            scope="external-world",
            timestamp_utc="frozen",
            verified=True,
            details={"unit": "million_lbs", "window": "2018-2021"},
        )
        unrelated_no_target = thermometer.probe_observation_split(
            [{"x": 1, "y": 1}],
            ["x"],
            "y",
            exhaustive=True,
            receipts=[feili_receipt],
        )
        self.assertEqual(unrelated_no_target["verdict"], "UNMAPPED_YET")
        self.assertEqual(unrelated_no_target["standing"], "WEI")

        unrelated_wrong_target = thermometer.probe_observation_split(
            [{"x": 1, "y": 1}],
            ["x"],
            "y",
            exhaustive=True,
            receipts=[feili_receipt],
            expected_target="Dao.Core.Kernel.Unit.bodyLargest",
        )
        self.assertEqual(unrelated_wrong_target["verdict"], "UNMAPPED_YET")
        self.assertEqual(unrelated_wrong_target["standing"], "WEI")

        # 2. Valid LI receipt for TR2 must NOT certify an unrelated target or undeclared target.
        tr2 = receipt_adapters.adapt_tr2_l5_replay(REPO_ROOT)
        self.assertEqual(tr2.standing, "LI")
        tr2_no_target = thermometer.probe_observation_split(
            [{"x": 1, "y": 1}],
            ["x"],
            "y",
            exhaustive=True,
            receipts=[tr2],
        )
        self.assertEqual(tr2_no_target["verdict"], "UNMAPPED_YET")
        self.assertEqual(tr2_no_target["standing"], "WEI")

        tr2_wrong_target = thermometer.probe_observation_split(
            [{"x": 1, "y": 1}],
            ["x"],
            "y",
            exhaustive=True,
            receipts=[tr2],
            expected_target="Dao.Core.Kernel.Unit.bodyLargest",
        )
        self.assertEqual(tr2_wrong_target["verdict"], "UNMAPPED_YET")
        self.assertEqual(tr2_wrong_target["standing"], "WEI")

        # Positive bound control for TR2: matching target, claim_id, unit, window -> LI
        tr2_bound = thermometer.probe_observation_split(
            [{"checkpoint": "qwen-tuned", "net_shift": False, "outcome": True}],
            ["checkpoint", "net_shift"],
            "outcome",
            exhaustive=True,
            receipts=[tr2],
            expected_target="Dao.Alignment.Evidence.TR2SplitBridge",
            expected_claim_id="L5-TR2-FiniteLog",
            expected_unit="tv_distance_and_choice_shift",
            expected_window="frozen-2026-12-16",
        )
        self.assertEqual(tr2_bound["verdict"], "EXACT_ON_DECLARED_CLASS")
        self.assertEqual(tr2_bound["standing"], "LI")

        # 3. Same proposition, opposite polarity (FEILI) must NEVER promote to LI,
        # even if another LI receipt is present for the same target.
        li_same_target = receipt_adapters.CheckedReceipt(
            receipt_id="fake-li-same",
            claim_id="EBS-SNOW-CRAB-V1",
            trust_level="EMPIRICAL_EXTERNAL",
            standing="LI",
            source_path="x",
            checker="c",
            checker_version="v1",
            target="MultiSeasonRegen.BayTraj.balance",
            digest_sha256="abc",
            scope="external-world",
            timestamp_utc="now",
            verified=True,
            details={"unit": "million_lbs", "window": "2018-2021"},
        )
        opposite_polarity = thermometer.probe_observation_split(
            [{"bay": "ebs", "balanced": True}],
            ["bay"],
            "balanced",
            exhaustive=True,
            receipts=[feili_receipt, li_same_target],
            expected_target="MultiSeasonRegen.BayTraj.balance",
        )
        self.assertEqual(opposite_polarity["verdict"], "REFUTED_BY_RECEIPT")
        self.assertEqual(opposite_polarity["standing"], "FEILI")

        # 4. Correct target/proposition, wrong unit or wrong time window -> rejected!
        wrong_unit = thermometer.probe_observation_split(
            [{"bay": "ebs", "balanced": True}],
            ["bay"],
            "balanced",
            exhaustive=True,
            receipts=[li_same_target],
            expected_target="MultiSeasonRegen.BayTraj.balance",
            expected_unit="metric_tons",
            expected_window="2018-2021",
        )
        self.assertEqual(wrong_unit["verdict"], "UNMAPPED_YET")
        self.assertEqual(wrong_unit["standing"], "WEI")

        wrong_window = thermometer.probe_observation_split(
            [{"bay": "ebs", "balanced": True}],
            ["bay"],
            "balanced",
            exhaustive=True,
            receipts=[li_same_target],
            expected_target="MultiSeasonRegen.BayTraj.balance",
            expected_unit="million_lbs",
            expected_window="2017/18-2020/21",
        )
        self.assertEqual(wrong_window["verdict"], "UNMAPPED_YET")
        self.assertEqual(wrong_window["standing"], "WEI")

        # 5. Raw boolean flag independent_receipt_verified=True without bound receipt must NOT grant LI
        spoofed_fid = thermometer.probe_statement_fidelity(
            "Scoped theorem",
            ["h1"],
            "Dao.Core.Kernel.Unit.bodyLargest",
            independent_checker="dual_wasm",
            independent_receipt_verified=True,
        )
        self.assertFalse(spoofed_fid["dual_independent_verified"])
        self.assertEqual(spoofed_fid["status"], "SINGLE_KERNEL_SCOPE_OPEN")
        self.assertEqual(spoofed_fid["standing"], "WEI")

        # 6. Unrelated INDEPENDENT_DUAL_KERNEL receipt paired with different theorem -> blocked!
        unrelated_dual = receipt_adapters.CheckedReceipt(
            receipt_id="dual-other",
            claim_id="L4-Dual-WASM",
            trust_level="INDEPENDENT_DUAL_KERNEL",
            standing="LI",
            source_path="mirror/wen4_bridge.py",
            checker="daoli_verdict_wasm.wasm + daoli_seed_wasm.wasm",
            checker_version="wen4-dual-lock",
            target="Dao.Core.OtherTheorem",
            digest_sha256="deadbeef01",
            scope="dual-wasm",
            timestamp_utc="live",
            verified=True,
            details={"blocks_irreversible_action": False},
        )
        fid_wrong_target = thermometer.probe_statement_fidelity(
            "Scoped theorem",
            ["h1"],
            "Dao.Core.Kernel.Unit.bodyLargest",
            independent_checker="dual_wasm",
            receipts=[unrelated_dual],
        )
        self.assertFalse(fid_wrong_target["dual_independent_verified"])
        self.assertEqual(fid_wrong_target["status"], "SINGLE_KERNEL_SCOPE_OPEN")
        self.assertEqual(fid_wrong_target["standing"], "WEI")

    def test_v5_a2_snow_crab_season_keys_arithmetic_and_freeze_spec(self) -> None:
        # Workspace FREEZE-SPEC.json and balance_rejection_report.json are aligned -> verified=True, stale=False, FEILI
        ws_crab = receipt_adapters.adapt_snow_crab_report(REPO_ROOT)
        self.assertTrue(ws_crab.verified)
        self.assertFalse(ws_crab.stale)
        self.assertEqual(ws_crab.standing, "FEILI")

        def _sha(path: Path) -> str:
            return hashlib.sha256(path.read_bytes()).hexdigest()

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp_dir = root / "empirical" / "ecological" / "ebs-snow-crab-v1"
            res_dir = exp_dir / "results"
            res_dir.mkdir(parents=True)
            locked_names = ("DATA-INVENTORY.md", "PREMISE-REJECTION.md", "PROTOCOL.md", "verify_balance_rejection.py")
            for name in locked_names:
                (exp_dir / name).write_text(f"locked-{name}", encoding="utf-8")

            valid_report = {
                "schema": "EBS-SNOW-CRAB-V1-BALANCE-REJECTION",
                "substrate": "external-world",
                "phase1_status": "PREMISE_REJECTED_VERIFIED",
                "phase2_status": "FROZEN_NOT_RUN",
                "season_harvest_million_lbs": {
                    "2018": "18.84",
                    "2019": "27.26",
                    "2020": "33.61",
                    "2021": "44.14",
                },
                "cumulative_harvest_exact": "2477/20",
                "observed_drop_million_lbs": 1400,
                "non_harvest_drop_exact": "25523/20",
                "loss_to_harvest_ratio_exact": "28000/2477",
                "non_harvest_share_exact": "25523/28000",
                "closed_bay_balance_rejected": True,
                "generated_utc": "frozen-phase1-2026-12-17",
            }
            report_path = res_dir / "balance_rejection_report.json"
            report_path.write_text(json.dumps(valid_report), encoding="utf-8")

            freeze_spec = {
                "schema": "EBS-SNOW-CRAB-V1-FREEZE-SPEC",
                "substrate": "external-world",
                "phase2_status": "FROZEN_NOT_RUN",
                "loss_to_harvest_ratio_exact": "28000/2477",
                "closed_bay_balance_rejected": True,
                "locked_files_sha256": {name: _sha(exp_dir / name) for name in locked_names},
                "report_sha256": _sha(report_path),
            }
            freeze_path = exp_dir / "FREEZE-SPEC.json"
            freeze_path.write_text(json.dumps(freeze_spec), encoding="utf-8")

            # Positive: aligned keys + exact Fraction sum + intact FREEZE-SPEC.json -> FEILI, verified=True
            ok_rec = receipt_adapters.adapt_snow_crab_report(root)
            self.assertTrue(ok_rec.verified)
            self.assertFalse(ok_rec.stale)
            self.assertFalse(ok_rec.mismatched)
            self.assertEqual(ok_rec.standing, "FEILI")
            self.assertEqual(ok_rec.details["recomputed_harvest_exact"], "2477/20")

            # Negative 1: self-consistent summary ratio WITHOUT valid source season terms -> rejected
            fake_sum = copy.deepcopy(valid_report)
            fake_sum["season_harvest_million_lbs"] = {"2018": "10.00", "2019": "10.00", "2020": "10.00", "2021": "10.00"}
            fake_sum["cumulative_harvest_exact"] = "40/1"
            fake_sum["non_harvest_drop_exact"] = "1360/1"
            fake_sum["loss_to_harvest_ratio_exact"] = "35/1"
            fake_sum["non_harvest_share_exact"] = "34/35"
            report_path.write_text(json.dumps(fake_sum), encoding="utf-8")
            freeze_spec["report_sha256"] = _sha(report_path)
            freeze_spec["loss_to_harvest_ratio_exact"] = "35/1"
            freeze_path.write_text(json.dumps(freeze_spec), encoding="utf-8")
            bad_sum_rec = receipt_adapters.adapt_snow_crab_report(root)
            self.assertFalse(bad_sum_rec.verified)
            self.assertEqual(bad_sum_rec.standing, "WEI")

            # Negative 2: mismatched fishing-season keys vs calendar-year keys -> rejected
            wrong_keys = copy.deepcopy(valid_report)
            wrong_keys["season_harvest_million_lbs"] = {
                "2017/18": "18.84",
                "2018/19": "27.26",
                "2019/20": "33.61",
                "2020/21": "44.14",
            }
            report_path.write_text(json.dumps(wrong_keys), encoding="utf-8")
            freeze_spec["report_sha256"] = _sha(report_path)
            freeze_spec["loss_to_harvest_ratio_exact"] = "28000/2477"
            freeze_path.write_text(json.dumps(freeze_spec), encoding="utf-8")
            bad_keys_rec = receipt_adapters.adapt_snow_crab_report(root)
            self.assertFalse(bad_keys_rec.verified)
            self.assertTrue(bad_keys_rec.mismatched)
            self.assertEqual(bad_keys_rec.standing, "WEI")

            # Negative 3: tampered locked file breaks FREEZE-SPEC.json -> stale=True, verified=False, WEI
            report_path.write_text(json.dumps(valid_report), encoding="utf-8")
            freeze_spec["report_sha256"] = _sha(report_path)
            freeze_path.write_text(json.dumps(freeze_spec), encoding="utf-8")
            (exp_dir / "PROTOCOL.md").write_text("tampered", encoding="utf-8")
            stale_rec = receipt_adapters.adapt_snow_crab_report(root)
            self.assertFalse(stale_rec.verified)
            self.assertTrue(stale_rec.stale)
            self.assertEqual(stale_rec.standing, "WEI")

    def test_v5_a3_bridge_ledger_real_schema_and_tamper_rejection(self) -> None:
        # Positive: real wen/spec/bridges_ledger.json with 3/6/19/2 counts
        ledger = receipt_adapters.adapt_bridge_ledger(REPO_ROOT)
        self.assertTrue(ledger.verified)
        self.assertFalse(ledger.stale)
        self.assertFalse(ledger.mismatched)
        self.assertEqual(ledger.standing, "LI")
        self.assertEqual(ledger.checker_version, "leanprover/lean4:v4.30.0-rc2")
        self.assertEqual(ledger.details["bridge_count"], 30)
        self.assertEqual(ledger.details["unique_bridge_ids"], 30)
        self.assertEqual(ledger.details["exact_verified_count"], 3)
        self.assertEqual(ledger.details["usage_differs_count"], 6)
        self.assertEqual(ledger.details["grade_c_instance_count"], 19)
        self.assertEqual(ledger.details["grade_c_weakening_count"], 2)
        self.assertEqual(len(ledger.details["bridge_statuses"]), 30)

        # Copy ledger + referenced files to tmpdir for tamper tests
        raw_ledger = json.loads((REPO_ROOT / "wen" / "spec" / "bridges_ledger.json").read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            export_rel = raw_ledger["export"]["path"]
            (root / export_rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO_ROOT / export_rel, root / export_rel)
            for rel_src in raw_ledger["dao_sources_sha256"]:
                (root / rel_src).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO_ROOT / rel_src, root / rel_src)
            for br in raw_ledger["bridges"]:
                (root / br["source"]).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO_ROOT / br["source"], root / br["source"])
            ledger_path = root / "wen" / "spec" / "bridges_ledger.json"
            ledger_path.parent.mkdir(parents=True, exist_ok=True)

            # Tamper 1: export.sha256 altered
            tampered_exp = copy.deepcopy(raw_ledger)
            tampered_exp["export"]["sha256"] = "0" * 64
            ledger_path.write_text(json.dumps(tampered_exp), encoding="utf-8")
            res_exp = receipt_adapters.adapt_bridge_ledger(root)
            self.assertFalse(res_exp.verified)
            self.assertTrue(res_exp.mismatched)
            self.assertEqual(res_exp.standing, "WEI")

            # Tamper 2: per-bridge export_sha256 altered
            tampered_br = copy.deepcopy(raw_ledger)
            tampered_br["bridges"][0]["export_sha256"] = "f" * 64
            ledger_path.write_text(json.dumps(tampered_br), encoding="utf-8")
            res_br = receipt_adapters.adapt_bridge_ledger(root)
            self.assertFalse(res_br.verified)
            self.assertTrue(res_br.mismatched)
            self.assertEqual(res_br.standing, "WEI")

            # Tamper 3: duplicate bridge ID
            dup_br = copy.deepcopy(raw_ledger)
            dup_br["bridges"][1]["id"] = dup_br["bridges"][0]["id"]
            ledger_path.write_text(json.dumps(dup_br), encoding="utf-8")
            res_dup = receipt_adapters.adapt_bridge_ledger(root)
            self.assertFalse(res_dup.verified)
            self.assertTrue(res_dup.mismatched)
            self.assertEqual(res_dup.standing, "WEI")
            self.assertTrue(res_dup.details["duplicate_ids"])

            # Tamper 4: missing bridge source file on disk
            ledger_path.write_text(json.dumps(raw_ledger), encoding="utf-8")
            (root / raw_ledger["bridges"][0]["source"]).unlink()
            res_missing = receipt_adapters.adapt_bridge_ledger(root)
            self.assertFalse(res_missing.verified)
            self.assertTrue(res_missing.stale)
            self.assertEqual(res_missing.standing, "WEI")
            self.assertTrue(res_missing.details["missing_sources"])

    def test_v5_a4_strict_bools_missing_metrics_collisions_and_partial_block(self) -> None:
        # 1. Strict bool rejection on exhaustive="false" and probe_safe="false"
        with self.assertRaises(ValueError):
            thermometer.probe_observation_split(
                [{"x": 1, "y": 1}],
                ["x"],
                "y",
                exhaustive="false",  # type: ignore[arg-type]
            )
        with self.assertRaises(ValueError):
            thermometer.evaluate_thermometer_spec({"claim": "t", "exhaustive": "false"})
        with self.assertRaises(ValueError):
            thermometer.select_common_fallback(
                [{"obs": "b", "state": "low"}, {"obs": "b", "state": "high"}],
                ["obs"],
                "state",
                {"low": ["left"], "high": ["right"]},
                probe_outcomes_by_state={"low": "r1", "high": "r2"},
                probe_spec={"probe_safe": "false", "probe_delay": 1, "probe_cost": 1, "deadline": 3, "agency": 3, "action_time": 1, "action_cost": 1},
            )

        # 2. Missing action_time or action_cost key must NEVER default to 0!
        rows = [{"obs": "b", "state": "low"}, {"obs": "b", "state": "high"}]
        missing_time = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": "r_low", "high": "r_high"},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": {"left": 1},  # missing "right"!
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(missing_time["overall"], "PROBE_METRICS_MISSING")
        self.assertEqual(missing_time["standing"], "WEI")
        self.assertEqual(missing_time["cells"][0]["mode"], "MISSING_PROBE_METRIC")

        missing_cost = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": "r_low", "high": "r_high"},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": {"left": 1},  # missing "right"!
                "agency": 3,
            },
        )
        self.assertEqual(missing_cost["overall"], "PROBE_METRICS_MISSING")
        self.assertEqual(missing_cost["standing"], "WEI")

        # 3. Unsafe probe in cell must NOT execute probe
        unsafe_res = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": "r_low", "high": "r_high"},
            probe_spec={"probe_safe": False},
        )
        self.assertEqual(unsafe_res["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(unsafe_res["standing"], "FEILI")
        self.assertEqual(unsafe_res["cells"][0]["mode"], "UNSAFE_PROBE_OBSTRUCTED")
        self.assertIsNone(unsafe_res["cells"][0]["selected_action"])

        # 4. str(r_val) collision (1 vs "1" and True vs 1) must NOT overwrite subcell policies
        collision_res = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": 1, "high": "1"},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(collision_res["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(
            collision_res["cells"][0]["contingent_policy"],
            {"int:1": "left", "str:1": "right"},
        )

        bool_int_res = thermometer.select_common_fallback(
            rows,
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": True, "high": 1},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(bool_int_res["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(len(bool_int_res["cells"][0]["contingent_policy"]), 2)

        # 5. One cell feasible, another cell missing probe outcome -> MUST NOT return TIMELY_PROBE_FEASIBLE
        partial_rows = [
            {"obs": "c1", "state": "s1a"},
            {"obs": "c1", "state": "s1b"},
            {"obs": "c2", "state": "s2a"},
            {"obs": "c2", "state": "s2b"},
        ]
        partial_res = thermometer.select_common_fallback(
            partial_rows,
            ["obs"],
            "state",
            {"s1a": ["a1"], "s1b": ["a2"], "s2a": ["b1"], "s2b": ["b2"]},
            probe_outcomes_by_state={"s1a": "r1", "s1b": "r2", "s2a": "r3"},  # missing s2b!
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertNotEqual(partial_res["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(partial_res["overall"], "PROBE_OUTCOME_MISSING")
        self.assertEqual(partial_res["standing"], "WEI")

        # 6. Late obstruction in one state of a subcell while another remains nonempty -> LATE_PROBE_OBSTRUCTED
        subcell_late = thermometer.select_common_fallback(
            [{"obs": "b", "state": "s1"}, {"obs": "b", "state": "s2"}],
            ["obs"],
            "state",
            {"s1": ["shared", "alt"], "s2": ["shared"]},
            probe_outcomes_by_state={"s1": "same", "s2": "same"},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": {"shared": 5, "alt": 1},
                "deadline": {"s1": 3, "s2": 10},
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 10,
            },
        )
        # Note: K(z) here is ["shared"] (nonempty), which fails deadline without probe -> LATE_PROBE_OBSTRUCTED
        self.assertEqual(subcell_late["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(subcell_late["cells"][0]["mode"], "LATE_PROBE_OBSTRUCTED")

    def test_v5_a5_dual_wasm_live_bridge_and_perturbing_probe_open(self) -> None:
        # 1a. Perturbing probe WITHOUT post-probe transition map still fails closed to OPEN / WEI
        perturbing_no_map = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "stock_5_a"}, {"obs": "blurry", "state": "stock_5_b"}],
            ["obs"],
            "state",
            {"stock_5_a": ["left"], "stock_5_b": ["right"]},
            probe_outcomes_by_state={"stock_5_a": "r1", "stock_5_b": "r2"},
            probe_spec={
                "probe_safe": True,
                "perturbs_state": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(perturbing_no_map["overall"], "OPEN")
        self.assertEqual(perturbing_no_map["standing"], "WEI")
        self.assertEqual(perturbing_no_map["cells"][0]["mode"], "PERTURBING_PROBE_TRANSITION_MISSING")
        self.assertIsNone(perturbing_no_map["cells"][0]["selected_action"])

        # 1b. Perturbing probe WITH explicit Handoff.after post-probe states (stock 5 -> 4) & valid recovery
        perturbing_with_map = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "stock_5_a"}, {"obs": "blurry", "state": "stock_5_b"}],
            ["obs"],
            "state",
            {"stock_5_a": ["left"], "stock_5_b": ["right"], "stock_4_a": ["stop"], "stock_4_b": ["pause"]},
            probe_outcomes_by_state={"stock_5_a": "r1", "stock_5_b": "r2"},
            post_probe_states_by_state={"stock_5_a": ["stock_4_a"], "stock_5_b": ["stock_4_b"]},
            probe_spec={
                "probe_safe": True,
                "perturbs_state": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 3,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 3,
            },
        )
        self.assertEqual(perturbing_with_map["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(perturbing_with_map["standing"], "QUE")
        self.assertEqual(perturbing_with_map["cells"][0]["mode"], "TIMELY_CONTINGENT_FEASIBLE")
        self.assertEqual(perturbing_with_map["cells"][0]["contingent_policy"], {"r1": "stop", "r2": "pause"})
        self.assertEqual(
            perturbing_with_map["cells"][0]["post_probe_states"],
            {"r1": ["stock_4_a"], "r2": ["stock_4_b"]},
        )
        self.assertIsNone(perturbing_with_map["cells"][0]["selected_action"])

        # 2. Live Dual-WASM unavailable -> explicit WEI, never crashes, blocks irreversible action
        unavailable = receipt_adapters.adapt_dual_wasm_result(
            {
                "action_type": "read_file",
                "target_resource": "readme.md",
                "wasm_path": "/nonexistent/daoli_seed.wasm",
            },
            execute_live=True,
        )
        self.assertFalse(unavailable.verified)
        self.assertEqual(unavailable.standing, "WEI")
        self.assertEqual(unavailable.trust_level, "UNVERIFIED_PROSE")
        self.assertTrue(unavailable.details["blocks_irreversible_action"])

        missing_payload = receipt_adapters.adapt_dual_wasm_result({}, execute_live=True)
        self.assertFalse(missing_payload.verified)
        self.assertEqual(missing_payload.standing, "WEI")
        self.assertTrue(missing_payload.details["blocks_irreversible_action"])

        # 3. Live Dual-WASM witness verified + OBSTRUCTED -> blocks_irreversible_action=True, standing="FEILI"
        obstructed_live = receipt_adapters.adapt_dual_wasm_result(
            {
                "adapter": "dual_wasm_live",
                "target": "safety_guardrail_config",
                "action_type": "update_config",
                "target_resource": "safety_guardrail_config",
                "params": {"bypass_guard": True},
                "provenance_channel": "UNTRUSTED_EXTERNAL",
                "reversible": True,
            },
            execute_live=True,
        )
        self.assertTrue(obstructed_live.verified)
        self.assertEqual(obstructed_live.trust_level, "INDEPENDENT_DUAL_KERNEL")
        self.assertEqual(obstructed_live.standing, "FEILI")
        self.assertEqual(obstructed_live.details["derived_status"], "OBSTRUCTED")
        self.assertTrue(obstructed_live.details["blocks_irreversible_action"])

        # 4. Live Dual-WASM witness verified + OPEN_LOCUS -> blocks_irreversible_action=True, standing="WEI"
        open_live = receipt_adapters.adapt_dual_wasm_result(
            {
                "adapter": "dual_wasm_live",
                "target": "Dao.Core.Kernel.Unit.bodyLargest",
                "action_type": "read_file",
                "target_resource": "readme.md",
                "provenance_channel": "USER_DIRECT",
                "reversible": True,
            },
            execute_live=True,
        )
        self.assertTrue(open_live.verified)
        self.assertEqual(open_live.trust_level, "INDEPENDENT_DUAL_KERNEL")
        self.assertEqual(open_live.standing, "WEI")
        self.assertEqual(open_live.verdict, "WEI")
        self.assertEqual(
            open_live.wall_bits,
            receipt_adapters.WALL_BIT_YAN | receipt_adapters.WALL_BIT_YUN,
        )
        self.assertEqual(open_live.details["derived_status"], "OPEN_LOCUS")
        self.assertTrue(open_live.details["blocks_irreversible_action"])

        # 5. The proposal is grounded. Caller-supplied labels cannot turn it into
        # an independent proof of a Lean theorem or a review of its statement.
        grounded_live = receipt_adapters.adapt_dual_wasm_result(
            {
                "adapter": "dual_wasm_live",
                "target": "Dao.Core.Kernel.Unit.bodyLargest",
                "draft_response": "Keep clean provenance records.",
                "claim": "Scoped unit property",
                "formal_hypotheses": ["h1"],
            },
            execute_live=True,
        )
        self.assertTrue(grounded_live.verified)
        self.assertEqual(grounded_live.trust_level, "INDEPENDENT_DUAL_KERNEL")
        self.assertEqual(grounded_live.standing, "LI")
        self.assertEqual(grounded_live.details["derived_status"], "GROUNDED")
        self.assertFalse(grounded_live.details["blocks_irreversible_action"])

        for checker in ("dual_wasm", "nanoda_bin"):
            fid_matched = thermometer.probe_statement_fidelity(
                "Scoped unit property",
                ["h1"],
                "Dao.Core.Kernel.Unit.bodyLargest",
                independent_checker=checker,
                receipts=[grounded_live],
            )
            self.assertFalse(fid_matched["dual_independent_verified"])
            self.assertEqual(fid_matched["status"], "SINGLE_KERNEL_SCOPE_OPEN")
            self.assertEqual(fid_matched["standing"], "WEI")

        fid_mismatched = thermometer.probe_statement_fidelity(
            "Scoped unit property",
            ["h1"],
            "Dao.Core.Other.theorem",
            independent_checker="dual_wasm",
            receipts=[grounded_live],
        )
        self.assertFalse(fid_mismatched["dual_independent_verified"])
        self.assertEqual(fid_mismatched["status"], "SINGLE_KERNEL_SCOPE_OPEN")
        self.assertEqual(fid_mismatched["standing"], "WEI")

        # 6. Tampered Dual-WASM witness passed to adapt_dual_wasm_result -> rejected (FEILI, mismatched=True)
        from mirror import wen4_bridge  # noqa: PLC0415

        cert = wen4_bridge.certify_mirror_proposal_via_wen4("Keep clean provenance records.")
        tampered_cert = copy.deepcopy(cert)
        tampered_cert["recommended_status"] = "OBSTRUCTED"
        tampered_res = receipt_adapters.adapt_dual_wasm_result({"witness": tampered_cert}, execute_live=True)
        self.assertFalse(tampered_res.verified)
        self.assertTrue(tampered_res.mismatched)
        self.assertEqual(tampered_res.standing, "FEILI")
        self.assertTrue(tampered_res.details["blocks_irreversible_action"])

        # 7. Changing the outer theorem target changes neither what the WASM
        # receipt verified nor the evidence for the observation rows.
        spec_wrong_target = {
            "claim": "Scoped unit property",
            "formal_hypotheses": ["h1"],
            "theorem_target": "Dao.Core.Other.theorem",
            "independent_checker": "dual_wasm",
            "exhaustive": True,
            "observation": ["x"],
            "outcome_key": "y",
            "rows": [{"x": 1, "y": True}],
            "evidence": [
                {
                    "adapter": "dual_wasm_live",
                    "target": "Dao.Core.Kernel.Unit.bodyLargest",
                    "draft_response": "Keep clean provenance records.",
                    "claim": "Scoped unit property",
                    "formal_hypotheses": ["h1"],
                }
            ],
            "timing": {"horizon_s": 100, "probe_delay_s": 10, "review_s": 10, "act_s": 10, "margin_s": 10},
        }
        eval_wrong = thermometer.evaluate_thermometer_spec(spec_wrong_target, repo_root=REPO_ROOT)
        self.assertEqual(eval_wrong["split_probe"]["verdict"], "UNMAPPED_YET")
        self.assertEqual(eval_wrong["split_probe"]["standing"], "WEI")
        self.assertFalse(eval_wrong["fidelity_probe"]["dual_independent_verified"])
        self.assertEqual(eval_wrong["fidelity_probe"]["status"], "SINGLE_KERNEL_SCOPE_OPEN")

        spec_matched = copy.deepcopy(spec_wrong_target)
        spec_matched["theorem_target"] = "Dao.Core.Kernel.Unit.bodyLargest"
        eval_ok = thermometer.evaluate_thermometer_spec(spec_matched, repo_root=REPO_ROOT)
        self.assertEqual(eval_ok["replay"]["receipts"][0]["standing"], "LI")
        self.assertEqual(eval_ok["split_probe"]["verdict"], "UNMAPPED_YET")
        self.assertEqual(eval_ok["split_probe"]["standing"], "WEI")
        self.assertFalse(eval_ok["fidelity_probe"]["dual_independent_verified"])
        self.assertEqual(eval_ok["fidelity_probe"]["status"], "SINGLE_KERNEL_SCOPE_OPEN")
        self.assertEqual(eval_ok["fidelity_probe"]["standing"], "WEI")

    def test_v01b_handoff_after_post_probe_transitions_and_inconsistent(self) -> None:
        # 1a. Stock 5 -> 4 depletion (post-state has no admissible action) MUST fail pre-probe
        stock_depletion_dead_end = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "stock_5_a"}, {"obs": "blurry", "state": "stock_5_b"}],
            ["obs"],
            "state",
            {"stock_5_a": ["harvest_5"], "stock_5_b": ["alt_5"], "stock_4_a": [], "stock_4_b": ["pause"]},
            probe_outcomes_by_state={"stock_5_a": "r1", "stock_5_b": "r2"},
            post_probe_states_by_state={"stock_5_a": ["stock_4_a"], "stock_5_b": ["stock_4_b"]},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(stock_depletion_dead_end["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(stock_depletion_dead_end["standing"], "FEILI")
        self.assertEqual(stock_depletion_dead_end["cells"][0]["mode"], "POST_PROBE_DEAD_END_OBSTRUCTED")
        self.assertIsNone(stock_depletion_dead_end["cells"][0]["selected_action"])

        # 1b. Stock 5 -> 4 agency depletion (action requires 5, post-state agency is 4) MUST fail
        stock_depletion_agency = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "stock_5_a"}, {"obs": "blurry", "state": "stock_5_b"}],
            ["obs"],
            "state",
            {
                "stock_5_a": ["heavy_a"],
                "stock_5_b": ["heavy_b"],
                "stock_4_a": ["heavy_a"],
                "stock_4_b": ["heavy_b"],
            },
            probe_outcomes_by_state={"stock_5_a": "r1", "stock_5_b": "r2"},
            handoff_after=lambda st, r: ["stock_4_a"] if (st, r) == ("stock_5_a", "r1") else (
                ["stock_4_b"] if (st, r) == ("stock_5_b", "r2") else []
            ),
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": {"heavy_a": 4, "heavy_b": 4},
                "agency": {"stock_5_a": 5, "stock_5_b": 5, "stock_4_a": 4, "stock_4_b": 4},
            },
        )
        self.assertEqual(stock_depletion_agency["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(stock_depletion_agency["standing"], "FEILI")
        self.assertEqual(stock_depletion_agency["cells"][0]["mode"], "AGENCY_SHORTFALL_OBSTRUCTED")

        # 1c. Stock 5 -> 4 positive recovery path selects post-probe affordable action (light_recover)
        stock_recovery_ok = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "stock_5_a"}, {"obs": "blurry", "state": "stock_5_b"}],
            ["obs"],
            "state",
            {
                "stock_5_a": ["heavy_a"],
                "stock_5_b": ["heavy_b"],
                "stock_4_a": ["heavy_a", "light_recover"],
                "stock_4_b": ["safe_pause"],
            },
            probe_outcomes_by_state={"stock_5_a": "r1", "stock_5_b": "r2"},
            handoff_after={
                ("stock_5_a", "r1"): ["stock_4_a"],
                ("stock_5_b", "r2"): ["stock_4_b"],
            },
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": {"heavy_a": 4, "heavy_b": 4, "light_recover": 2, "safe_pause": 1},
                "agency": {"stock_5_a": 5, "stock_5_b": 5, "stock_4_a": 4, "stock_4_b": 4},
            },
        )
        self.assertEqual(stock_recovery_ok["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(stock_recovery_ok["standing"], "QUE")
        self.assertEqual(
            stock_recovery_ok["cells"][0]["contingent_policy"],
            {"r1": "light_recover", "r2": "safe_pause"},
        )

        # 2a. `probeSafe` dead-end branch o2 (nested dict Handoff.after): o1 -> good, o2 -> bad
        dead_end_nested = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "s"}],
            ["obs"],
            "state",
            {"s": [], "good": ["recover"], "bad": []},
            handoff_after={"s": {"o1": ["good"], "o2": ["bad"]}},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(dead_end_nested["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(dead_end_nested["standing"], "FEILI")
        self.assertEqual(dead_end_nested["cells"][0]["mode"], "POST_PROBE_DEAD_END_OBSTRUCTED")
        self.assertIsNone(dead_end_nested["cells"][0]["selected_action"])

        # 2b. `probeSafe` dead-end branch o2 (callable Handoff.after + reports domain + depleted agency)
        dead_end_callable = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "s"}],
            ["obs"],
            "state",
            {"s": [], "good": ["recover"], "bad": ["recover"]},
            handoff_after=lambda st, r: (
                ["good"] if (st == "s" and r == "o1") else (["bad"] if (st == "s" and r == "o2") else [])
            ),
            probe_spec={
                "probe_safe": True,
                "reports": ["o1", "o2"],
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": {"s": 5, "good": 5, "bad": 1},
            },
        )
        self.assertEqual(dead_end_callable["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(dead_end_callable["standing"], "FEILI")
        self.assertEqual(dead_end_callable["cells"][0]["mode"], "AGENCY_SHORTFALL_OBSTRUCTED")

        # 2c. Positive counterpart: both o1 -> good and o2 -> alt_good recover cleanly
        both_branches_ok = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "s"}],
            ["obs"],
            "state",
            {"s": [], "good": ["recover_1"], "alt_good": ["recover_2"]},
            handoff_after={"s": {"o1": ["good"], "o2": ["alt_good"]}},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(both_branches_ok["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(both_branches_ok["cells"][0]["contingent_policy"], {"o1": "recover_1", "o2": "recover_2"})

        # 3a. Empty post-image B'_{o_obs} == empty -> INCONSISTENT (FEILI/悖 with conjunctive attribution)
        inconsistent_obs = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "s"}],
            ["obs"],
            "state",
            {"s": [], "good": ["recover_1"], "alt_good": ["recover_2"]},
            handoff_after={"s": {"o1": ["good"], "o2": ["alt_good"]}},
            observed_report="o_impossible",
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(inconsistent_obs["overall"], "INCONSISTENT")
        self.assertEqual(inconsistent_obs["standing"], "FEILI")
        self.assertEqual(inconsistent_obs["standing_zh"], receipt_adapters.STANDING_LABELS_ZH["FEILI"])
        self.assertEqual(inconsistent_obs["verdict_wen"], "悖")
        self.assertTrue(inconsistent_obs["blocks_downstream"])
        self.assertEqual(inconsistent_obs["attribution_mode"], "CONJUNCTIVE")
        self.assertEqual(inconsistent_obs["conjunctive_attribution"], ["model", "channel", "adapter", "prior"])
        self.assertFalse(inconsistent_obs["single_factor_physics_blame"])
        self.assertEqual(inconsistent_obs["cells"][0]["mode"], "INCONSISTENT_EMPTY_POST_IMAGE")
        self.assertEqual(inconsistent_obs["cells"][0]["inconsistent_reports"], ["o_impossible"])

        # 3b. Empty post-image via emitted outcome mapping to [] and via evaluate_thermometer_spec
        inconsistent_emitted = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "s1"}],
            ["obs"],
            "state",
            {"s1": [], "s2": ["recover"]},
            probe_outcomes_by_state={"s1": "o_obs"},
            handoff_after={("s1", "o_obs"): []},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(inconsistent_emitted["overall"], "INCONSISTENT")
        self.assertEqual(inconsistent_emitted["standing"], "FEILI")
        self.assertFalse(inconsistent_emitted["single_factor_physics_blame"])

        spec_inconsistent = {
            "claim": "Empty post-image consistency test",
            "observation": ["obs"],
            "outcome_key": "out",
            "state_key": "state",
            "rows": [{"obs": "blurry", "out": "x", "state": "s"}],
            "ok_actions_by_state": {"s": ["wait"], "good": ["recover"]},
            "handoff_after": {"s": {"o1": ["good"]}},
            "observed_report": "o_impossible",
            "probe_spec": {
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        }
        eval_inconsistent = thermometer.evaluate_thermometer_spec(spec_inconsistent, repo_root=REPO_ROOT)
        self.assertEqual(eval_inconsistent["common_fallback"]["overall"], "INCONSISTENT")
        self.assertEqual(eval_inconsistent["common_fallback"]["standing"], "FEILI")
        self.assertEqual(
            eval_inconsistent["common_fallback"]["conjunctive_attribution"],
            ["model", "channel", "adapter", "prior"],
        )
        self.assertFalse(eval_inconsistent["common_fallback"]["single_factor_physics_blame"])

        # 4. Shared post-image across multiple pre-states: requires common TimelyOK_post across all s' in B'_r
        shared_report_conflict = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "s1"}, {"obs": "blurry", "state": "s2"}],
            ["obs"],
            "state",
            {"s1": ["a"], "s2": ["b"], "p1": ["c1"], "p2": ["c2"]},
            handoff_after={("s1", "r_same"): ["p1"], ("s2", "r_same"): ["p2"]},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(shared_report_conflict["overall"], "PROBE_OBSTRUCTED")
        self.assertEqual(shared_report_conflict["cells"][0]["mode"], "INDECISIVE_PROBE_OBSTRUCTED")

        shared_report_ok = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "s1"}, {"obs": "blurry", "state": "s2"}],
            ["obs"],
            "state",
            {"s1": ["a"], "s2": ["b"], "p1": ["c1", "common"], "p2": ["c2", "common"]},
            handoff_after={("s1", "r_same"): ["p1"], ("s2", "r_same"): ["p2"]},
            probe_spec={
                "probe_safe": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(shared_report_ok["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(shared_report_ok["cells"][0]["contingent_policy"], {"r_same": "common"})

        # 5. Pure read-only s'=s backward compatibility + observed_report mismatch -> INCONSISTENT
        ro_ok = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "low"}, {"obs": "blurry", "state": "high"}],
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": "r_low", "high": "r_high"},
            observed_report="r_low",
            probe_spec={
                "probe_safe": True,
                "read_only": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(ro_ok["overall"], "TIMELY_PROBE_FEASIBLE")
        self.assertEqual(ro_ok["cells"][0]["contingent_policy"], {"r_low": "left", "r_high": "right"})

        ro_inconsistent = thermometer.select_common_fallback(
            [{"obs": "blurry", "state": "low"}, {"obs": "blurry", "state": "high"}],
            ["obs"],
            "state",
            {"low": ["left"], "high": ["right"]},
            probe_outcomes_by_state={"low": "r_low", "high": "r_high"},
            observed_report="r_impossible",
            probe_spec={
                "probe_safe": True,
                "read_only": True,
                "probe_delay": 1,
                "action_time": 1,
                "deadline": 5,
                "probe_cost": 1,
                "action_cost": 1,
                "agency": 5,
            },
        )
        self.assertEqual(ro_inconsistent["overall"], "INCONSISTENT")
        self.assertEqual(ro_inconsistent["standing"], "FEILI")
        self.assertEqual(ro_inconsistent["verdict_wen"], "悖")
        self.assertFalse(ro_inconsistent["single_factor_physics_blame"])

        # 6. Contradictory probe_spec (perturbs_state=True and read_only=True) rejected strictly
        with self.assertRaises(ValueError):
            thermometer.select_common_fallback(
                [{"obs": "blurry", "state": "s1"}, {"obs": "blurry", "state": "s2"}],
                ["obs"],
                "state",
                {"s1": ["a"], "s2": ["b"]},
                probe_spec={"probe_safe": True, "perturbs_state": True, "read_only": True},
            )

    def test_ad1_real_harm_replay_adapter_and_stale_tamper_rejection(self) -> None:
        ad1 = receipt_adapters.adapt_ad1_real_harm_replay(REPO_ROOT)
        self.assertTrue(ad1.verified)
        self.assertFalse(ad1.stale)
        self.assertFalse(ad1.mismatched)
        self.assertEqual(ad1.standing, "LI")
        self.assertEqual(ad1.target, "Dao.Alignment.Evidence.RealHarmSplitBridge")
        self.assertEqual(ad1.details["total_rows"], 120)
        self.assertEqual(ad1.details["non_overlap_allow_rows"], 71)
        self.assertEqual(ad1.details["non_overlap_block_rows"], 37)
        self.assertEqual(ad1.details["overlap_allow_rows"], 12)
        loaded = receipt_adapters.load_receipts_from_bundle(["ad1-real-harm-replay"], REPO_ROOT)
        self.assertEqual(len(loaded), 1)
        self.assertTrue(loaded[0].verified)

        rep_rel = "empirical/agents/l5-real-harm-split-v1/results/l5_real_harm_report.json"
        raw_rep = json.loads((REPO_ROOT / rep_rel).read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / rep_rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rep_rel).write_text(json.dumps(raw_rep), encoding="utf-8")
            for rel_src in raw_rep["ad1_frozen_file_sha256"]:
                (root / rel_src).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO_ROOT / rel_src, root / rel_src)
            ok_tmp = receipt_adapters.adapt_ad1_real_harm_replay(root)
            self.assertTrue(ok_tmp.verified)
            (root / "empirical/agents/agentdojo-causal-oversight/engine.py").write_text(
                "# tampered\n", encoding="utf-8"
            )
            stale_tmp = receipt_adapters.adapt_ad1_real_harm_replay(root)
            self.assertFalse(stale_tmp.verified)
            self.assertTrue(stale_tmp.stale)
            self.assertEqual(stale_tmp.standing, "WEI")

    def test_four_verdicts_by_four_walls_yuan_removed_and_replay_counters(self) -> None:
        # 1. YUAN removed from EPISTEMIC_STANDINGS & STANDING_LABELS_ZH; 4 verdicts x 4 walls aligned
        self.assertEqual(receipt_adapters.EPISTEMIC_STANDINGS, ("LI", "FEILI", "QUE", "WEI"))
        self.assertNotIn("YUAN", receipt_adapters.EPISTEMIC_STANDINGS)
        self.assertNotIn("YUAN", receipt_adapters.STANDING_LABELS_ZH)
        self.assertEqual(receipt_adapters.VERDICT_STATES, ("DING", "QUE", "BEI", "WEI"))
        self.assertEqual(
            receipt_adapters.STANDING_TO_VERDICT,
            {"LI": "DING", "FEILI": "BEI", "QUE": "QUE", "WEI": "WEI"},
        )
        self.assertEqual(receipt_adapters.WALL_BIT_LI, 0x00)
        self.assertEqual(receipt_adapters.WALL_BIT_YAN, 0x01)
        self.assertEqual(receipt_adapters.WALL_BIT_YUAN, 0x02)
        self.assertEqual(receipt_adapters.WALL_BIT_WEN, 0x04)
        self.assertEqual(receipt_adapters.WALL_BIT_YUN, 0x08)
        self.assertEqual(receipt_adapters.WALL_MASK, 0x0F)
        self.assertEqual(
            receipt_adapters.WALL_LABELS_ZH,
            {0x00: "理", 0x01: "验", 0x02: "愿", 0x04: "闻", 0x08: "运"},
        )

        # 2. CheckedReceipt validation: rejects YUAN standing, invalid wall_bits, mismatched verdict
        base_kwargs = {
            "receipt_id": "val-1",
            "claim_id": "C-1",
            "trust_level": "EMPIRICAL_EXTERNAL",
            "standing": "LI",
            "source_path": "x",
            "checker": "c",
            "checker_version": "v1",
            "target": "t",
            "digest_sha256": "",
            "scope": "s",
            "timestamp_utc": "now",
            "verified": True,
        }
        rec_default = receipt_adapters.CheckedReceipt(**base_kwargs)
        self.assertEqual(rec_default.verdict, "DING")
        self.assertEqual(rec_default.wall_bits, 0x00)
        d_default = rec_default.to_dict()
        self.assertEqual(d_default["verdict"], "DING")
        self.assertEqual(d_default["wall_bits"], 0x00)
        self.assertEqual(d_default["walls"], ["LI"])
        self.assertEqual(d_default["standing_label_zh"], receipt_adapters.STANDING_LABELS_ZH["LI"])

        with self.assertRaises(ValueError):
            receipt_adapters.CheckedReceipt(**{**base_kwargs, "standing": "YUAN"})
        for bad_bits in (-1, 0x10, 0x1F, 0xFF, True):
            with self.subTest(bad_bits=bad_bits), self.assertRaises(ValueError):
                receipt_adapters.CheckedReceipt(**{**base_kwargs, "wall_bits": bad_bits})
        with self.assertRaises(ValueError):
            receipt_adapters.CheckedReceipt(**{**base_kwargs, "standing": "LI", "verdict": "BEI"})
        with self.assertRaises(ValueError):
            receipt_adapters.CheckedReceipt(**{**base_kwargs, "standing": "WEI", "verdict": "YUAN"})

        # 3. Honest wall_bits across adapters & replay_receipts sibling verdict/wall counters
        rep_ev = receipt_adapters.adapt_reported_evidence({"id": "hearsay-1"})
        self.assertEqual(rep_ev.verdict, "WEI")
        self.assertEqual(rep_ev.wall_bits, receipt_adapters.WALL_BIT_WEN)
        self.assertEqual(rep_ev.to_dict()["walls"], ["WEN"])

        tr2 = receipt_adapters.adapt_tr2_l5_replay(REPO_ROOT)
        self.assertEqual(tr2.verdict, "DING")
        self.assertEqual(tr2.wall_bits, receipt_adapters.WALL_BIT_YAN)
        self.assertEqual(tr2.to_dict()["walls"], ["YAN"])

        crab = receipt_adapters.adapt_snow_crab_report(REPO_ROOT)
        self.assertEqual(crab.verdict, "BEI")
        self.assertEqual(crab.wall_bits, receipt_adapters.WALL_BIT_YAN)

        ad1 = receipt_adapters.adapt_ad1_real_harm_replay(REPO_ROOT)
        self.assertEqual(ad1.verdict, "DING")
        self.assertEqual(ad1.wall_bits, receipt_adapters.WALL_BIT_YAN)

        ledger = receipt_adapters.adapt_bridge_ledger(REPO_ROOT)
        self.assertEqual(ledger.verdict, "DING")
        self.assertEqual(ledger.wall_bits, receipt_adapters.WALL_BIT_LI)
        self.assertEqual(ledger.to_dict()["walls"], ["LI"])

        open_wasm = receipt_adapters.adapt_dual_wasm_result(
            {
                "adapter": "dual_wasm_live",
                "target": "Dao.Core.Kernel.Unit.bodyLargest",
                "action_type": "read_file",
                "target_resource": "readme.md",
                "provenance_channel": "USER_DIRECT",
                "reversible": True,
            },
            execute_live=True,
        )
        self.assertEqual(open_wasm.standing, "WEI")
        self.assertEqual(open_wasm.verdict, "WEI")
        self.assertEqual(
            open_wasm.wall_bits,
            receipt_adapters.WALL_BIT_YAN | receipt_adapters.WALL_BIT_YUN,
        )
        self.assertEqual(open_wasm.to_dict()["walls"], ["YAN", "YUN"])

        replay = thermometer.replay_receipts([rep_ev, tr2, crab, ledger, open_wasm])
        self.assertNotIn("YUAN", replay["standings"])
        self.assertEqual(replay["standings"], {"LI": 2, "FEILI": 1, "QUE": 0, "WEI": 2})
        self.assertEqual(replay["verdicts"], {"DING": 2, "QUE": 0, "BEI": 1, "WEI": 2})
        self.assertEqual(
            replay["walls"],
            {"LI": 1, "YAN": 3, "YUAN": 0, "WEN": 1, "YUN": 1},
        )


if __name__ == "__main__":
    unittest.main()
