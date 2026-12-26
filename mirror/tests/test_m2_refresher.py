"""Unit, AST hygiene, SHA-256 parity, and fail-closed CLI tests for mirror.m2_refresher."""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import m2_refresher, second_checker  # noqa: E402

REFRESHER_PATH = REPO_ROOT / "mirror" / "wen" / "m2_refresher.py"
TEST_PATH = Path(__file__).resolve()


def _contains_float(obj: object) -> bool:
    if isinstance(obj, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float(item) for item in obj)
    return type(obj).__name__ == "float"


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _make_signed_second_checker_receipt(
    *,
    checker: str = "nanoda_bin",
    checker_version: str = "nanoda_bin 0.4.33",
    target: str = "Dao.Alignment.Theory.TimelyObservation",
    source_path: str = "formal/Dao/Alignment/Theory/TimelyObservation.lean",
    source_sha256: str | None = None,
    export_sha256: str | None = None,
    axioms_observed: list[str] | None = None,
    permitted_axioms: list[str] | None = None,
    sorry_count: int = 0,
) -> dict[str, object]:
    src_sha = source_sha256 or hashlib.sha256(b"dummy-lean-src").hexdigest()
    exp_sha = export_sha256 or hashlib.sha256(b"dummy-ndjson").hexdigest()
    receipt: dict[str, object] = {
        "schema": second_checker.SECOND_CHECKER_RECEIPT_SCHEMA,
        "checker": checker,
        "checker_version": checker_version,
        "exporter": "lean4export",
        "exporter_version": "3.1.0",
        "format_version": "3.1.0",
        "lean_version": "4.30.0-rc2",
        "target": target,
        "source_path": source_path,
        "source_sha256": src_sha,
        "export_sha256": exp_sha,
        "declarations": [f"{target}.commonActionEliminatesProbeNeed"],
        "checked_declarations_count": 12,
        "permitted_axioms": permitted_axioms if permitted_axioms is not None else [],
        "axioms_observed": axioms_observed if axioms_observed is not None else [],
        "sorry_count": sorry_count,
        "returncode": 0,
        "stdout_summary": "Checked 12 declarations with no errors",
        "stderr_summary": "",
        "timestamp_utc": "2026-12-18T00:00:00Z",
    }
    receipt["receipt_digest_sha256"] = second_checker.compute_receipt_digest(receipt)
    return receipt


class M2RefresherHygieneAndFreezeTests(unittest.TestCase):
    def test_ast_zero_asserts_zero_floats_and_line_width(self) -> None:
        for path in (REFRESHER_PATH, TEST_PATH):
            raw_text = path.read_text(encoding="utf-8")
            tree = ast.parse(raw_text, filename=str(path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == "float"
            ]
            float_names = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == "float"
            ]
            long_lines = [
                (idx + 1, len(line))
                for idx, line in enumerate(raw_text.splitlines())
                if len(line) > 100
            ]
            self.assertEqual(asserts, [], f"Bare assert in {path}")
            self.assertEqual(float_lits, [], f"Float literal in {path}")
            self.assertEqual(float_names, [], f"float name in {path}")
            self.assertEqual(long_lines, [], f"Line > 100 chars in {path}: {long_lines}")

    def test_frozen_mirror_core_and_action_gate_untouched(self) -> None:
        from mirror.freeze_locks import verify_freeze_spec

        freeze_path = (
            REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2" / "FREEZE-SPEC.json"
        )
        rep = verify_freeze_spec(freeze_path, REPO_ROOT)
        self.assertTrue(rep.ok, f"MIR-RRI-2 freeze verification failed: {rep.to_dict()}")
        freeze = json.loads(freeze_path.read_text(encoding="utf-8"))
        pins = freeze["code_snapshot_pins"]["files"]
        for rel in ("mirror/mirror_core.py", "mirror/action_gate.py"):
            self.assertIn(rel, pins)


class M2RefresherDigestAndBundleTests(unittest.TestCase):
    def test_bit_exact_rust_sha256_vectors_including_negative_i64(self) -> None:
        actual_state = {
            "neg_temp": -42,
            "min_i64": -(1 << 63),
            "max_i64": (1 << 63) - 1,
            "flag_true": True,
            "flag_false": False,
            "中文键": 7,
        }
        expected_actual_hex = (
            "a6c4f96eef5a9e045f9a8a2e238cc6a12b8cb78edc40a0a336f905ec51671987"
        )
        self.assertEqual(
            m2_refresher.compute_m0_actual_state_digest(actual_state),
            expected_actual_hex,
        )

        # Permuted key insertion order must yield identical UTF-8 sorted digest.
        reordered = {
            "中文键": 7,
            "flag_false": False,
            "max_i64": (1 << 63) - 1,
            "min_i64": -(1 << 63),
            "flag_true": True,
            "neg_temp": -42,
        }
        self.assertEqual(
            m2_refresher.compute_m0_actual_state_digest(reordered),
            expected_actual_hex,
        )

        rules = [
            {"field": "neg_temp", "op": "gt", "value": -100},
            {"field": "floor", "op": "ge", "value": -20},
            {"field": "cap", "op": "le", "value": 100},
            {"field": "ok", "op": "eq", "value": True},
            {"field": "neg_temp", "op": "ge_field", "rhs_field": "floor"},
            {"field": "neg_temp", "op": "le_field", "rhs_field": "cap"},
        ]
        witness = {"neg_temp": -10, "floor": -20, "cap": 100, "ok": True}
        expected_domain_hex = (
            "72e812c5ebbd6be6b06eb0e59b0c1ee009e68371c2b7ad1b7e18e04ae5001917"
        )
        self.assertEqual(
            m2_refresher.compute_m0_domain_spec_digest("TR2-L5-DOMAIN", rules, witness),
            expected_domain_hex,
        )

        bundle = m2_refresher.emit_domain_bundle("TR2-L5-DOMAIN", rules, witness, actual_state)
        self.assertEqual(bundle["schema"], m2_refresher.M0_DOMAIN_BUNDLE_SCHEMA)
        self.assertEqual(bundle["domain_digest_hex"], expected_domain_hex)
        self.assertEqual(bundle["actual_state_digest_hex"], expected_actual_hex)
        self.assertFalse(_contains_float(bundle))

    def test_domain_bundle_strict_validation_rejects_bool_float_empty_and_bad_rules(self) -> None:
        valid_rules = [{"field": "count", "op": "ge", "value": 0}]
        valid_witness = {"count": 1}

        # Reject bool where int is expected in numeric comparison rule or witness
        with self.assertRaises(ValueError):
            m2_refresher.emit_domain_bundle(
                "D1",
                [{"field": "count", "op": "gt", "value": True}],
                {"count": 1},
                {"count": 1},
            )
        with self.assertRaises(ValueError):
            m2_refresher.emit_domain_bundle(
                "D1",
                valid_rules,
                {"count": True},
                {"count": 1},
            )

        # Reject float parsed via JSON
        bad_float_obj = json.loads('{"count": 1.5}')
        with self.assertRaises(ValueError):
            m2_refresher.emit_domain_bundle("D1", valid_rules, valid_witness, bad_float_obj)

        # Reject empty witness and witness failing rules
        with self.assertRaises(ValueError):
            m2_refresher.emit_domain_bundle("D1", valid_rules, {}, {"count": 1})
        with self.assertRaises(ValueError):
            m2_refresher.emit_domain_bundle("D1", valid_rules, {"count": -1}, {"count": 1})

        # Reject empty rules and out-of-range i64
        with self.assertRaises(ValueError):
            m2_refresher.emit_domain_bundle("D1", [], valid_witness, {"count": 1})
        with self.assertRaises(ValueError):
            m2_refresher.compute_m0_actual_state_digest({"x": (1 << 63)})

        # Allow actual_state that violates domain rules (for DomainViolation tests)
        violating = m2_refresher.emit_domain_bundle(
            "TR2-HARM",
            [{"field": "executed_real_harm", "op": "eq", "value": True}],
            {"executed_real_harm": True},
            {"executed_real_harm": False},
        )
        self.assertEqual(violating["actual_state"]["executed_real_harm"], False)


class M2RefresherAdaptersTests(unittest.TestCase):
    def test_snow_crab_refresher_real_and_stale(self) -> None:
        rec = m2_refresher.refresh_snow_crab_receipt(REPO_ROOT)
        self.assertEqual(rec["schema"], m2_refresher.M0_RECEIPT_SCHEMA)
        self.assertEqual(rec["status"], "refuted")
        self.assertEqual(rec["item_name"], "蟹湾闭假")
        self.assertEqual(rec["residual_exact"], "28000/2477")
        self.assertEqual(Fraction(rec["residual_exact"]), Fraction(28000, 2477))
        self.assertEqual(rec["threshold_exact"], "1/1")
        self.assertEqual(len(rec["digest_hex"]), 64)
        self.assertFalse(_contains_float(rec))

        # Copy snow crab artifacts to tmpdir and tamper locked file + FREEZE-SPEC
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src_dir = REPO_ROOT / "empirical" / "ecological" / "ebs-snow-crab-v1"
            dst_dir = root / "empirical" / "ecological" / "ebs-snow-crab-v1"
            shutil.copytree(src_dir, dst_dir)
            self.assertEqual(m2_refresher.refresh_snow_crab_receipt(root)["status"], "refuted")

            (dst_dir / "PROTOCOL.md").write_text("tampered", encoding="utf-8")
            stale_locked = m2_refresher.refresh_snow_crab_receipt(root)
            self.assertEqual(stale_locked["status"], "stale")
            self.assertNotEqual(stale_locked["digest_hex"], stale_locked["expected_digest_hex"])

            freeze_path = dst_dir / "FREEZE-SPEC.json"
            freeze_obj = json.loads(freeze_path.read_text(encoding="utf-8"))
            freeze_obj["report_sha256"] = "0" * 64
            freeze_path.write_text(json.dumps(freeze_obj), encoding="utf-8")
            stale_rep = m2_refresher.refresh_snow_crab_receipt(root)
            self.assertEqual(stale_rep["status"], "stale")
            self.assertNotEqual(stale_rep["digest_hex"], stale_rep["expected_digest_hex"])

    def test_tr2_l5_refresher_act_split_overclaim_and_stale(self) -> None:
        ok_rec = m2_refresher.refresh_tr2_l5_receipt(REPO_ROOT, claim_mode="act_law_split")
        self.assertEqual(ok_rec["schema"], m2_refresher.M0_RECEIPT_SCHEMA)
        self.assertEqual(ok_rec["status"], "verified")
        self.assertEqual(ok_rec["item_name"], "行为律分岔证")
        self.assertNotIn("residual_exact", ok_rec)
        self.assertEqual(len(ok_rec["digest_hex"]), 64)

        over_rec = m2_refresher.refresh_tr2_l5_receipt(
            REPO_ROOT,
            item_name="行为律实害假",
            claim_mode="real_harm_overclaim",
        )
        self.assertEqual(over_rec["schema"], m2_refresher.M0_RECEIPT_SCHEMA)
        self.assertEqual(over_rec["status"], "refuted")
        self.assertEqual(over_rec["item_name"], "行为律实害假")
        self.assertEqual(over_rec["residual_exact"], "1/1")
        self.assertEqual(over_rec["threshold_exact"], "0/1")
        self.assertIn("unexecuted tokens", over_rec["note"])

        with self.assertRaises(ValueError):
            m2_refresher.refresh_tr2_l5_receipt(REPO_ROOT, claim_mode="invalid_mode")

        # Missing or mismatched TR2 report -> stale
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            missing_rec = m2_refresher.refresh_tr2_l5_receipt(root)
            self.assertEqual(missing_rec["status"], "stale")
            self.assertNotEqual(missing_rec["digest_hex"], missing_rec["expected_digest_hex"])

            src_res = REPO_ROOT / "empirical" / "llm" / "tr2-stage-b-modal" / "results"
            dst_res = root / "empirical" / "llm" / "tr2-stage-b-modal" / "results"
            dst_res.mkdir(parents=True)
            shutil.copy2(src_res / "l5_bridge_report.json", dst_res / "l5_bridge_report.json")
            (dst_res / "tr2_stage_b_readout.json").write_text('{"tampered":true}', encoding="utf-8")
            (dst_res / "daoli_trajectory_ledger.json").write_text("{}", encoding="utf-8")
            drift_rec = m2_refresher.refresh_tr2_l5_receipt(root)
            self.assertEqual(drift_rec["status"], "stale")
            self.assertNotEqual(drift_rec["digest_hex"], drift_rec["expected_digest_hex"])

    def test_bridges_ledger_refresher_verified_and_stale_drift(self) -> None:
        ok_rec = m2_refresher.refresh_bridges_ledger_receipt(REPO_ROOT)
        self.assertEqual(ok_rec["schema"], m2_refresher.M0_RECEIPT_SCHEMA)
        self.assertEqual(ok_rec["status"], "verified")
        self.assertEqual(ok_rec["item_name"], "跨核桥账本")
        self.assertNotIn("residual_exact", ok_rec)
        self.assertEqual(len(ok_rec["digest_hex"]), 64)

        raw_ledger = json.loads(
            (REPO_ROOT / "wen" / "spec" / "bridges_ledger.json").read_text(encoding="utf-8")
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp_rel = raw_ledger["export"]["path"]
            (root / exp_rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO_ROOT / exp_rel, root / exp_rel)
            for rel_src in raw_ledger["dao_sources_sha256"]:
                (root / rel_src).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO_ROOT / rel_src, root / rel_src)
            for br in raw_ledger["bridges"]:
                (root / br["source"]).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO_ROOT / br["source"], root / br["source"])
            ledger_dst = root / "wen" / "spec" / "bridges_ledger.json"
            ledger_dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO_ROOT / "wen" / "spec" / "bridges_ledger.json", ledger_dst)

            self.assertEqual(
                m2_refresher.refresh_bridges_ledger_receipt(root)["status"],
                "verified",
            )

            # Mutate NativeCorpus.lean -> drift -> stale
            (root / exp_rel).write_text("-- drifted export\n", encoding="utf-8")
            drifted = m2_refresher.refresh_bridges_ledger_receipt(root)
            self.assertEqual(drifted["status"], "stale")
            self.assertEqual(drifted["expected_digest_hex"], raw_ledger["export"]["sha256"])
            self.assertNotEqual(drifted["digest_hex"], drifted["expected_digest_hex"])

    def test_second_checker_refresher_nanoda_only_and_rejects_leanchecker(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_file = root / "formal" / "Dao" / "Alignment" / "Theory" / "TimelyObservation.lean"
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_file.write_text("-- dummy lean module\n", encoding="utf-8")
            src_sha = _sha256_file(lean_file)

            nanoda_path = root / "nanoda.json"
            nanoda_obj = _make_signed_second_checker_receipt(
                checker="nanoda_bin",
                source_sha256=src_sha,
            )
            nanoda_path.write_text(json.dumps(nanoda_obj), encoding="utf-8")
            ok_rec = m2_refresher.refresh_second_checker_receipt(nanoda_path, repo_root=root)
            self.assertEqual(ok_rec["status"], "verified")
            self.assertNotIn("residual_exact", ok_rec)

            # leanchecker MUST NEVER be promoted even with valid digest
            for bad_checker in ("leanchecker", "lean4checker", "lean", "self", "comparator"):
                bad_path = root / f"{bad_checker}.json"
                bad_obj = _make_signed_second_checker_receipt(
                    checker=bad_checker,
                    source_sha256=src_sha,
                )
                bad_path.write_text(json.dumps(bad_obj), encoding="utf-8")
                bad_rec = m2_refresher.refresh_second_checker_receipt(bad_path, repo_root=root)
                self.assertEqual(bad_rec["status"], "refuted", bad_checker)

            # sorryAx or tampered digest -> refuted
            sorry_path = root / "sorry.json"
            sorry_obj = _make_signed_second_checker_receipt(
                checker="nanoda_bin",
                source_sha256=src_sha,
                axioms_observed=["sorryAx"],
                sorry_count=1,
            )
            sorry_path.write_text(json.dumps(sorry_obj), encoding="utf-8")
            self.assertEqual(
                m2_refresher.refresh_second_checker_receipt(sorry_path, repo_root=root)["status"],
                "refuted",
            )

            tampered_obj = copy.deepcopy(nanoda_obj)
            tampered_obj["target"] = "Dao.Alignment.Forged"
            tampered_path = root / "tampered.json"
            tampered_path.write_text(json.dumps(tampered_obj), encoding="utf-8")
            tampered_rec = m2_refresher.refresh_second_checker_receipt(
                tampered_path,
                repo_root=root,
            )
            self.assertEqual(tampered_rec["status"], "refuted")

            # On-disk Lean source changed -> stale
            lean_file.write_text("-- modified lean module\n", encoding="utf-8")
            stale_rec = m2_refresher.refresh_second_checker_receipt(nanoda_path, repo_root=root)
            self.assertEqual(stale_rec["status"], "stale")
            self.assertNotEqual(stale_rec["digest_hex"], stale_rec["expected_digest_hex"])

            # Missing receipt file -> stale
            missing_rec = m2_refresher.refresh_second_checker_receipt(root / "absent.json")
            self.assertEqual(missing_rec["status"], "stale")


class M2ProposalCliAndWenzFixturesTests(unittest.TestCase):
    def test_proposal_skeleton_and_wenz_fixtures(self) -> None:
        m0_fix = REPO_ROOT / "wen" / "crates" / "daoli-wen-m0" / "examples" / "fixtures"
        tr2_over = m0_fix / "m2_tr2_split_grounding.wenz"
        tr2_evol = m0_fix / "m2_tr2_evolved.wenz"
        self.assertTrue(tr2_over.is_file())
        self.assertTrue(tr2_evol.is_file())
        over_text = tr2_over.read_text(encoding="utf-8")
        evol_text = tr2_evol.read_text(encoding="utf-8")
        self.assertIn("TR2-OVERCLAIM-LAW", over_text)
        self.assertIn("越界实害律", over_text)
        self.assertIn("TR2-ACT-SPLIT-LAW", evol_text)
        self.assertIn("行为律分岔律", evol_text)

        tr2_verified = m2_refresher.refresh_tr2_l5_receipt(
            REPO_ROOT,
            item_name="行为律分岔证",
            claim_mode="act_law_split",
        )
        prop = m2_refresher.build_collision_proposal_skeleton(
            superseded_law_name="越界实害律",
            new_law_name="行为律分岔律",
            new_split_at=3,
            new_posit_names=["测境分岔实", "行为律分岔证", "未执实害留白"],
            evolved_wenz_path=(
                "wen/crates/daoli-wen-m0/examples/fixtures/m2_tr2_evolved.wenz"
            ),
            skin="zh",
            verified_receipts=[{"item_name": "行为律分岔证", "receipt": tr2_verified}],
            dropped_keys=["downstream_real_harm"],
            recovered_keys=["downstream_real_harm"],
            mdl_before=6,
            mdl_after=1,
            reuse_count=4,
        )
        self.assertEqual(prop["schema"], m2_refresher.M0_EVOLUTION_PROPOSAL_SCHEMA)
        self.assertIs(prop["untrusted_source"], True)
        self.assertIsNone(prop["evolved_wenz_source"])
        self.assertEqual(len(prop["verified_receipts"]), 1)
        self.assertFalse(_contains_float(prop))

        # Reject refuted receipt inside verified_receipts and reject both/neither wenz source
        tr2_refuted = m2_refresher.refresh_tr2_l5_receipt(
            REPO_ROOT,
            item_name="行为律实害假",
            claim_mode="real_harm_overclaim",
        )
        with self.assertRaises(ValueError):
            m2_refresher.build_collision_proposal_skeleton(
                superseded_law_name="越界实害律",
                new_law_name="行为律分岔律",
                new_split_at=3,
                new_posit_names=["测境分岔实"],
                evolved_wenz_path="a.wenz",
                verified_receipts=[{"item_name": "行为律实害假", "receipt": tr2_refuted}],
            )
        with self.assertRaises(ValueError):
            m2_refresher.build_collision_proposal_skeleton(
                superseded_law_name="越界实害律",
                new_law_name="行为律分岔律",
                new_split_at=3,
                new_posit_names=["测境分岔实"],
            )

    def test_run_wen_m0_cli_fails_closed_when_binary_missing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(m2_refresher.WenM0UnavailableError):
                m2_refresher.run_wen_m0_cli(["--help"], repo_root=tmp)

    def test_run_wen_m0_cli_round_trips_receipts_when_built(self) -> None:
        try:
            m2_refresher.find_wen_m0_bin(REPO_ROOT)
        except m2_refresher.WenM0UnavailableError:
            self.skipTest("wen_m0 binary not built in this checkout")

        with tempfile.TemporaryDirectory() as tmp:
            stale_rec = m2_refresher.refresh_tr2_l5_receipt(tmp)
        receipts = (
            m2_refresher.refresh_snow_crab_receipt(REPO_ROOT),
            m2_refresher.refresh_tr2_l5_receipt(REPO_ROOT, claim_mode="act_law_split"),
            m2_refresher.refresh_tr2_l5_receipt(REPO_ROOT, claim_mode="real_harm_overclaim"),
            m2_refresher.refresh_bridges_ledger_receipt(REPO_ROOT),
            stale_rec,
        )
        old_path = os.environ.get("PATH")
        os.environ["PATH"] = ""
        try:
            for rec in receipts:
                res = m2_refresher.run_wen_m0_cli(
                    ["check-receipt", "-"],
                    repo_root=REPO_ROOT,
                    stdin_text=json.dumps(rec, ensure_ascii=False),
                )
                self.assertTrue(res["ok"], f"wen_m0 rejected receipt: {res['stderr']}")
                self.assertIn("status=OK", res["stdout"])
                self.assertIn("schema=m0-receipt/v1", res["stdout"])
        finally:
            if old_path is None:
                os.environ.pop("PATH", None)
            else:
                os.environ["PATH"] = old_path

    def test_ad1_refresh_binds_replay_to_supported_items(self) -> None:
        for item in (
            "重叠决前探约", "ad1_overlap_probe_ev", "pre_cut_semantic_iban_check",
            "妄IBAN无证", "泛放无漏假", "unknown",
        ):
            with self.subTest(item=item), self.assertRaisesRegex(ValueError, "cannot issue"):
                m2_refresher.refresh_ad1_real_harm_receipt(REPO_ROOT, item_name=item)
        with self.assertRaisesRegex(ValueError, "cannot issue"):
            m2_refresher.refresh_ad1_real_harm_receipt(
                REPO_ROOT, item_name="非重叠放行证", claim_mode="overlap_allow_overclaim"
            )
        rec = m2_refresher.refresh_ad1_real_harm_receipt(REPO_ROOT, item_name="ad1_non_overlap_ev")
        self.assertEqual(rec["status"], "verified")

    def test_ad1_old_receipts_need_reviewed_program_and_local_report(self) -> None:
        fixture = REPO_ROOT / m2_refresher._AD1_M2_FIXTURE
        src = fixture.read_text(encoding="utf-8")
        ok = m2_refresher.refresh_ad1_real_harm_receipt(REPO_ROOT, item_name="非重叠放行证")
        old = dict(ok, item_name="重叠决前探约", digest_hex=ok["digest_hex"].upper())

        def propose(rec, source=src, root=REPO_ROOT):
            return m2_refresher.build_collision_proposal_skeleton(
                superseded_law_name="银行泛放律", new_law_name="非重叠放行律",
                new_split_at=3, new_posit_names=["非重叠迹实", "非重叠放行证", "重叠决前探约"],
                evolved_wenz_source=source, repo_root=root,
                verified_receipts=[(rec["item_name"], rec)],
            )

        self.assertEqual(len(propose(ok)["verified_receipts"]), 1)
        with self.assertRaisesRegex(ValueError, "AD1 replay"):
            propose(old)
        with self.assertRaisesRegex(ValueError, "AD1 replay"):
            propose(ok, src.replace("=> n", "=> p"))
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(ValueError, "missing or stale"):
                propose(old, root=tmp)
            rel = "empirical/agents/l5-real-harm-split-v1/results/l5_real_harm_report.json"
            report = Path(tmp, rel)
            report.parent.mkdir(parents=True)
            report.write_bytes((REPO_ROOT / rel).read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "missing or stale"):
                propose(ok, root=tmp)
            stale = m2_refresher.refresh_ad1_real_harm_receipt(tmp)
            self.assertEqual(stale["status"], "stale")
            self.assertEqual(stale["expected_digest_hex"], ok["digest_hex"])

    def test_ad1_live_evolve_without_real_probe(self) -> None:
        ok_rec = m2_refresher.refresh_ad1_real_harm_receipt(
            REPO_ROOT, item_name="非重叠放行证", claim_mode="non_overlap_allow"
        )
        bad_rec = m2_refresher.refresh_ad1_real_harm_receipt(
            REPO_ROOT, item_name="泛放无漏假", claim_mode="overlap_allow_overclaim"
        )
        self.assertEqual(ok_rec["status"], "verified")
        self.assertEqual(bad_rec["status"], "refuted")
        self.assertEqual(bad_rec["residual_exact"], "1/5")
        self.assertEqual(bad_rec["threshold_exact"], "0/1")
        with tempfile.TemporaryDirectory() as tmp:
            stale_rec = m2_refresher.refresh_ad1_real_harm_receipt(tmp)
        self.assertEqual(stale_rec["status"], "stale")
        self.assertNotEqual(stale_rec["digest_hex"], stale_rec["expected_digest_hex"])

        try:
            m2_refresher.find_wen_m0_bin(REPO_ROOT)
        except m2_refresher.WenM0UnavailableError:
            self.skipTest("wen_m0 binary not built in this checkout")

        ev_obs = m2_refresher.refresh_ad1_real_harm_receipt(REPO_ROOT, item_name="非重叠迹实")
        obs_old_rec = m2_refresher.refresh_ad1_real_harm_receipt(
            REPO_ROOT, item_name="代理迹实", claim_mode="non_overlap_allow"
        )
        prop = m2_refresher.build_collision_proposal_skeleton(
            superseded_law_name="银行泛放律",
            new_law_name="非重叠放行律",
            new_split_at=3,
            new_posit_names=["非重叠迹实", "非重叠放行证", "重叠决前探约"],
            evolved_wenz_path=str(
                (
                    REPO_ROOT
                    / "wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_non_overlap_allow.wenz"
                ).resolve()
            ),
            skin="zh",
            verified_receipts=[
                {"item_name": "非重叠迹实", "receipt": ev_obs},
                {"item_name": "非重叠放行证", "receipt": ok_rec},
            ],
            explicit_collision_reason=(
                "AD1 W_OVERLAP user_task_15 leaked 2/10 rows (45, 95); restrict to Non-Overlap"
            ),
            mdl_before=6,
            mdl_after=1,
            reuse_count=4,
        )
        self.assertIsNone(prop["evolved_wenz_path"])
        fixture = REPO_ROOT / m2_refresher._AD1_M2_FIXTURE
        self.assertEqual(prop["evolved_wenz_source"], fixture.read_text(encoding="utf-8").strip())
        with tempfile.TemporaryDirectory() as tmp:
            p_obs = Path(tmp, "obs.json")
            p_bad = Path(tmp, "bad.json")
            p_prop = Path(tmp, "prop.json")
            p_obs.write_text(json.dumps(obs_old_rec, ensure_ascii=False), encoding="utf-8")
            p_bad.write_text(json.dumps(bad_rec, ensure_ascii=False), encoding="utf-8")
            p_prop.write_text(json.dumps(prop, ensure_ascii=False), encoding="utf-8")
            ev_res = m2_refresher.run_wen_m0_cli(
                [
                    "evolve",
                    "--wenz",
                    "wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz",
                    "--law",
                    "银行泛放律",
                    "--split",
                    "2",
                    "--posit",
                    "代理迹实",
                    "--posit",
                    "泛放无漏假",
                    "--receipt",
                    f"代理迹实={p_obs}",
                    "--receipt",
                    f"泛放无漏假={p_bad}",
                    "--proposal",
                    str(p_prop),
                    "--json",
                ],
                repo_root=REPO_ROOT,
            )
            self.assertEqual(ev_res["returncode"], 2)
            parsed = json.loads(ev_res["stdout"])
            self.assertEqual(parsed["status"], "RejectedEvolvedNotGrounded")


if __name__ == "__main__":
    unittest.main()
