"""Unit tests and AST hygiene checks for mirror.prw_phi.

Pure Python 3 standard library only (`PATH=""` safe).
ZERO bare `assert` statements, ZERO floating-point literals or conversions,
max line length <= 100 chars.
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from mirror.lean_obligations import (
    AutoObligationManifest,
    BindingId,
    build_auto_manifest,
    compute_evidence_digest,
    compute_source_digest,
    sha256_json,
)
from mirror.prw_phi import (
    DEFAULT_PRW_PHI_LEDGER,
    PRW_PHI_ADJUDICATION_SCHEMA,
    PRW_PHI_ENTRY_SCHEMA,
    PRW_PHI_INTAKE_SCHEMA,
    VERDICT_COLLECTING,
    VERDICT_EARLY_STOP,
    VERDICT_ELIMINATE,
    VERDICT_HOLD,
    VERDICT_KEEP,
    PRWPhiEntry,
    adjudicate_prw_phi_ledger,
    append_prw_phi_entry,
    loads_strict_no_float,
    read_prw_phi_ledger,
    run_prw_phi_intake,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
PRW_PHI_PATH = Path(REPO_ROOT, "mirror", "calculators", "prw_phi.py")
TEST_PATH = Path(__file__).resolve()
SAMPLE_SHA = "a" * 64


def _contains_float_obj(obj: object) -> bool:
    if isinstance(obj, dict):
        return any(_contains_float_obj(k) or _contains_float_obj(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float_obj(item) for item in obj)
    return type(obj).__name__ == "float"


def _mk_entry(
    unit_id: str,
    *,
    task_category: str = "cat_a",
    intake_commit: str = "2e7969616c",
    artifact_sha256: str = SAMPLE_SHA,
    verdict_anchor: str = "mirror/prw_phi.py:42",
    author_id: str = "alice",
    reviewer_id: str = "bob",
    t_setup_min: int = 2,
    t_triage_base_min: int = 10,
    t_triage_phi_min: int = 8,
    real_catch_delta: int = 0,
    benign_fp: bool = False,
    is_benign_control: bool = False,
    timing_verified_human: bool = True,
    note: str = "",
) -> PRWPhiEntry:
    return PRWPhiEntry(
        schema=PRW_PHI_ENTRY_SCHEMA,
        unit_id=unit_id,
        task_category=task_category,
        intake_commit=intake_commit,
        artifact_sha256=artifact_sha256,
        verdict_anchor=verdict_anchor,
        author_id=author_id,
        reviewer_id=reviewer_id,
        t_setup_min=t_setup_min,
        t_triage_base_min=t_triage_base_min,
        t_triage_phi_min=t_triage_phi_min,
        real_catch_delta=real_catch_delta,
        benign_fp=benign_fp,
        is_benign_control=is_benign_control,
        timing_verified_human=timing_verified_human,
        note=note,
    )


def _sample_intake_spec(*, stock: int) -> dict[str, object]:
    decl = {
        "declName": "Dao.Test.SampleThm",
        "declKind": "theorem",
        "elaborated": True,
        "inspectionErrors": [],
        "axioms": [],
        "typeHead": "Prop",
        "conclusionPretty": "SampleProp",
        "isRecursive": False,
        "structureFields": [],
        "structureFieldTypes": [],
        "valueUsedFVars": ["fv0"],
        "conclusionUsedFVars": ["fv0"],
        "binders": [
            {
                "index": 0,
                "fvarId": "fv0",
                "name": "h",
                "binderInfo": "explicit",
                "isInstImplicit": False,
                "isHigherOrderArrow": False,
                "typePretty": "Nat",
            }
        ],
        "branchUsedBinders": [],
        "proofBranchesResolved": True,
    }
    sd = compute_source_digest("theorem SampleThm")
    bundle = {
        "elaborated": True,
        "errors": [],
        "source": "module",
        "target": "Dao.Test",
        "module": "Dao.Test",
        "warnings": [],
        "declarations": [decl],
    }
    manifest: AutoObligationManifest = build_auto_manifest(bundle, source_digest=sd)
    ob = manifest.declarations["Dao.Test.SampleThm"]
    bid = BindingId(
        module="Dao.Test",
        decl_name=ob.decl_name,
        decl_kind=ob.decl_kind,
        binder_index=0,
        fvar_id=ob.binders[0].fvar_id,
        source_digest=sd,
        type_digest=ob.type_digest,
    )
    domain_dict = {
        "domain_id": "D-SAMPLE",
        "init_pred_name": "SampleInit",
        "init_pred_rules": {"floor": ["gt", 0]},
        "domain_rules": {"stock": ["ge_field", "floor"]},
        "non_empty_witness": {"floor": 5, "stock": 10},
    }
    dom_digest = sha256_json(
        {
            "domain_id": "D-SAMPLE",
            "init_pred_name": "SampleInit",
            "init_pred_rules": {"floor": ("gt", 0)},
            "domain_rules": {"stock": ("ge_field", "floor")},
        }
    )
    actual = {"floor": 5, "stock": stock}
    actual_digest = sha256_json(actual)
    ev_payload = {"rid": "r1", "decl": ob.decl_name}
    act_payload = {"rid": "r2", "decl": ob.decl_name}
    bid_dict = {
        "module": bid.module,
        "decl_name": bid.decl_name,
        "decl_kind": bid.decl_kind,
        "binder_index": bid.binder_index,
        "fvar_id": bid.fvar_id,
        "source_digest": bid.source_digest,
        "type_digest": bid.type_digest,
    }
    receipts = [
        {
            "receipt_id": "r1",
            "seq": 2,
            "binding_id": bid_dict,
            "target": ob.decl_name,
            "evidence_digest": compute_evidence_digest(ob.decl_name, ev_payload),
            "expected_payload": ev_payload,
            "binder_count": len(ob.binders),
            "discharged": True,
            "reason": "ok",
            "unit": "count",
            "window": "w1",
            "polarity": "support",
            "standing": "LI",
            "verified": True,
            "stale": False,
            "pre_reg_epoch": 0,
            "receipt_epoch": 1,
            "pre_reg_seq": 1,
            "eval_data_isolated": True,
            "strength": "FormallyProved",
            "role": "evidence",
        },
        {
            "receipt_id": "r2",
            "seq": 3,
            "binding_id": bid_dict,
            "target": ob.decl_name,
            "evidence_digest": compute_evidence_digest(ob.decl_name, act_payload),
            "expected_payload": act_payload,
            "binder_count": len(ob.binders),
            "discharged": True,
            "reason": "ok",
            "unit": "count",
            "window": "w1",
            "polarity": "support",
            "standing": "LI",
            "verified": True,
            "stale": False,
            "pre_reg_epoch": 0,
            "receipt_epoch": 1,
            "pre_reg_seq": 1,
            "eval_data_isolated": True,
            "strength": "FormallyProved",
            "role": "actual_in_d",
            "actual_state_digest": actual_digest,
            "domain_digest": dom_digest,
        },
    ]
    return {
        "unit_id": f"unit-stock-{stock}",
        "task_category": "domain_gate",
        "intake_commit": "2e7969616c",
        "author_id": "alice",
        "reviewer_id": "bob",
        "verdict_anchor": "mirror/tests/test_prw_phi.py:100",
        "target_id": f"target-stock-{stock}",
        "manifest": manifest.to_dict(),
        "receipts": receipts,
        "domain": domain_dict,
        "actual_state": actual,
        "seq_now": 5,
        "expected_unit": "count",
        "expected_window": "w1",
        "is_benign_control": stock >= 5,
    }


class PRWPhiHygieneAndLedgerTests(unittest.TestCase):
    def test_ast_zero_asserts_zero_floats_line_width_under_100(self) -> None:
        float_id = "fl" + "oat"
        for path in (PRW_PHI_PATH, TEST_PATH):
            src = path.read_text(encoding="utf-8")
            for lineno, line in enumerate(src.splitlines(), start=1):
                self.assertLessEqual(
                    len(line),
                    100,
                    f"Line {lineno} in {path} exceeds 100 chars: {len(line)}",
                )
            tree = ast.parse(src, filename=str(path))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            div_nodes = [
                n for n in ast.walk(tree) if isinstance(n, (ast.Div, ast.FloorDiv))
            ]
            self.assertEqual(asserts, [], f"Bare assert in {path}")
            self.assertEqual(float_lits, [], f"Float literal in {path}")
            self.assertEqual(float_names, [], f"Float identifier in {path}")
            self.assertEqual(div_nodes, [], f"Division operator in {path}")

    def test_default_repo_ledger_is_empty_zero_lines(self) -> None:
        self.assertTrue(DEFAULT_PRW_PHI_LEDGER.is_file())
        raw = DEFAULT_PRW_PHI_LEDGER.read_bytes()
        self.assertEqual(raw, b"")
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_text(encoding="utf-8").splitlines(), [])
        report = adjudicate_prw_phi_ledger(DEFAULT_PRW_PHI_LEDGER)
        self.assertEqual(report["schema"], PRW_PHI_ADJUDICATION_SCHEMA)
        self.assertEqual(report["verdict"], VERDICT_COLLECTING)
        self.assertEqual(report["total_entries"], 0)
        self.assertEqual(report["n_scored"], 0)
        self.assertEqual(report["pending_human_timing_count"], 0)
        self.assertTrue(report["zero_benign_controls"])
        self.assertEqual(report["benign_fpr"]["exact"], "0/1")
        self.assertEqual(report["r_audit_lite"]["status"], "empty_scored_cohort")
        self.assertFalse(_contains_float_obj(report))


class PRWPhiValidationTests(unittest.TestCase):
    def test_entry_validation_rejects_invalid_fields(self) -> None:
        good = _mk_entry("u-valid")
        rt = PRWPhiEntry.from_dict(good.to_dict())
        self.assertEqual(rt, good)

        base = good.to_dict()
        bad_cases: tuple[tuple[str, object], ...] = (
            ("schema", "prw-phi-entry/v2"),
            ("unit_id", "   "),
            ("task_category", ""),
            ("intake_commit", ""),
            ("artifact_sha256", "a" * 63),
            ("artifact_sha256", "g" * 64),
            ("verdict_anchor", ""),
            ("verdict_anchor", "no_line_number"),
            ("verdict_anchor", "file.py:0"),
            ("verdict_anchor", "file.py:abc"),
            ("verdict_anchor", "bad space.py:10"),
            ("author_id", ""),
            ("reviewer_id", "alice"),
            ("reviewer_id", " alice "),
            ("t_setup_min", -1),
            ("t_setup_min", True),
            ("t_triage_base_min", False),
            ("t_triage_phi_min", -2),
            ("real_catch_delta", True),
            ("real_catch_delta", 2),
            ("real_catch_delta", -2),
            ("benign_fp", 1),
            ("is_benign_control", 0),
            ("timing_verified_human", "true"),
            ("note", 123),
        )
        for key, bad_val in bad_cases:
            mutated = dict(base)
            mutated[key] = bad_val
            with self.assertRaises(ValueError, msg=f"Should reject {key}={bad_val!r}"):
                PRWPhiEntry.from_dict(mutated)

        extra = dict(base)
        extra["unexpected_field"] = 1
        with self.assertRaises(ValueError):
            PRWPhiEntry.from_dict(extra)

    def test_append_rejects_duplicate_and_floats_and_missing_ledger(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ledger = Path(tmpdir, "ledger.jsonl")
            with self.assertRaises(FileNotFoundError):
                read_prw_phi_ledger(ledger)
            with self.assertRaises(FileNotFoundError):
                adjudicate_prw_phi_ledger(ledger)

            append_prw_phi_entry(ledger, _mk_entry("u-1"))
            with self.assertRaises(ValueError):
                append_prw_phi_entry(ledger, _mk_entry("u-1"))

            for bad_json in (
                '{"t_setup_min": 1.5}',
                '{"x": 0.0}',
                '{"x": NaN}',
                '{"x": Infinity}',
            ):
                with self.assertRaises(ValueError):
                    loads_strict_no_float(bad_json)

            bad_ledger = Path(tmpdir, "bad.jsonl")
            bad_dict = _mk_entry("u-2").to_dict()
            bad_raw = json.dumps(bad_dict).replace('"t_setup_min": 2', '"t_setup_min": 2.5')
            bad_ledger.write_text(bad_raw + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                adjudicate_prw_phi_ledger(bad_ledger)


class PRWPhiAdjudicationVerdictTests(unittest.TestCase):
    def test_timing_verified_human_false_excluded_from_scored_cohort(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ledger = Path(tmpdir, "ledger.jsonl")
            for idx in range(5):
                append_prw_phi_entry(
                    ledger,
                    _mk_entry(
                        f"unverified-{idx}",
                        t_setup_min=999,
                        t_triage_base_min=1,
                        t_triage_phi_min=999,
                        real_catch_delta=-1,
                        is_benign_control=True,
                        benign_fp=True,
                        timing_verified_human=False,
                    ),
                )
            append_prw_phi_entry(
                ledger,
                _mk_entry(
                    "verified-1",
                    t_setup_min=2,
                    t_triage_base_min=10,
                    t_triage_phi_min=8,
                    real_catch_delta=1,
                    is_benign_control=False,
                    benign_fp=False,
                    timing_verified_human=True,
                ),
            )
            rep = adjudicate_prw_phi_ledger(ledger)
            self.assertEqual(rep["total_entries"], 6)
            self.assertEqual(rep["n_scored"], 1)
            self.assertEqual(rep["pending_human_timing_count"], 5)
            self.assertEqual(rep["verdict"], VERDICT_COLLECTING)
            self.assertEqual(rep["net_unique_saves"], 1)
            self.assertEqual(rep["r_audit_lite"]["exact"], "1/1")
            self.assertTrue(rep["zero_benign_controls"])
            self.assertEqual(rep["benign_fpr"]["exact"], "0/1")
            self.assertFalse(_contains_float_obj(rep))

    def test_zero_base_triage_time_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ledger = Path(tmpdir, "zero_base.jsonl")
            for idx in range(12):
                append_prw_phi_entry(
                    ledger,
                    _mk_entry(
                        f"zb-{idx}",
                        task_category=f"cat_{idx % 2}",
                        t_setup_min=3,
                        t_triage_base_min=0,
                        t_triage_phi_min=2,
                        real_catch_delta=1 if idx < 3 else 0,
                        is_benign_control=idx >= 6,
                        benign_fp=False,
                    ),
                )
            rep = adjudicate_prw_phi_ledger(ledger)
            self.assertEqual(rep["r_audit_lite"]["exact"], "undefined_zero_base")
            self.assertFalse(rep["r_audit_lite"]["defined"])
            self.assertEqual(rep["verdict"], VERDICT_HOLD)

    def test_n_below_5_stays_collecting_even_with_bad_metrics(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ledger = Path(tmpdir, "n4.jsonl")
            for idx in range(4):
                append_prw_phi_entry(
                    ledger,
                    _mk_entry(
                        f"n4-{idx}",
                        t_setup_min=40,
                        t_triage_base_min=1,
                        t_triage_phi_min=40,
                        is_benign_control=True,
                        benign_fp=True,
                    ),
                )
            rep = adjudicate_prw_phi_ledger(ledger)
            self.assertEqual(rep["n_scored"], 4)
            self.assertEqual(rep["verdict"], VERDICT_COLLECTING)

    def test_early_stop_eliminate_by_fpr_and_by_ratio(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ledger_fpr = Path(tmpdir, "early_fpr.jsonl")
            for idx in range(5):
                append_prw_phi_entry(
                    ledger_fpr,
                    _mk_entry(
                        f"ef-{idx}",
                        is_benign_control=True,
                        benign_fp=idx < 2,
                    ),
                )
            rep_fpr = adjudicate_prw_phi_ledger(ledger_fpr)
            self.assertEqual(rep_fpr["verdict"], VERDICT_EARLY_STOP)
            self.assertEqual(rep_fpr["benign_fpr"]["exact"], "2/5")

            ledger_ratio = Path(tmpdir, "early_ratio.jsonl")
            for idx in range(5):
                append_prw_phi_entry(
                    ledger_ratio,
                    _mk_entry(
                        f"er-{idx}",
                        t_setup_min=10,
                        t_triage_base_min=5,
                        t_triage_phi_min=6,
                        is_benign_control=True,
                        benign_fp=False,
                    ),
                )
            rep_ratio = adjudicate_prw_phi_ledger(ledger_ratio)
            self.assertEqual(rep_ratio["r_audit_lite"]["exact"], "16/5")
            self.assertEqual(rep_ratio["verdict"], VERDICT_EARLY_STOP)

            # Boundary at N=5: benign_fpr=1/5 and r_audit_lite=3/1 stays COLLECTING
            ledger_ok = Path(tmpdir, "n5_ok.jsonl")
            for idx in range(5):
                append_prw_phi_entry(
                    ledger_ok,
                    _mk_entry(
                        f"ok-{idx}",
                        t_setup_min=10,
                        t_triage_base_min=5,
                        t_triage_phi_min=5,
                        is_benign_control=True,
                        benign_fp=idx == 0,
                    ),
                )
            rep_ok = adjudicate_prw_phi_ledger(ledger_ok)
            self.assertEqual(rep_ok["benign_fpr"]["exact"], "1/5")
            self.assertEqual(rep_ok["r_audit_lite"]["exact"], "3/1")
            self.assertEqual(rep_ok["verdict"], VERDICT_COLLECTING)

    def test_n12_eliminate_keep_and_hold_branches(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            # 1. ELIMINATE via net_unique_saves <= 0
            l_nosave = Path(tmpdir, "elim_nosave.jsonl")
            for idx in range(12):
                append_prw_phi_entry(
                    l_nosave,
                    _mk_entry(
                        f"ns-{idx}",
                        task_category=f"c{idx % 2}",
                        real_catch_delta=0,
                        is_benign_control=idx >= 2,
                        benign_fp=False,
                    ),
                )
            rep_ns = adjudicate_prw_phi_ledger(l_nosave)
            self.assertEqual(rep_ns["verdict"], VERDICT_ELIMINATE)
            self.assertEqual(rep_ns["net_unique_saves"], 0)

            # 2. ELIMINATE via r_audit_lite > 3
            l_hi_r = Path(tmpdir, "elim_ratio.jsonl")
            for idx in range(12):
                append_prw_phi_entry(
                    l_hi_r,
                    _mk_entry(
                        f"hr-{idx}",
                        task_category=f"c{idx % 2}",
                        t_setup_min=10,
                        t_triage_base_min=5,
                        t_triage_phi_min=6,
                        real_catch_delta=1 if idx < 3 else 0,
                        is_benign_control=idx >= 3,
                        benign_fp=False,
                    ),
                )
            self.assertEqual(adjudicate_prw_phi_ledger(l_hi_r)["verdict"], VERDICT_ELIMINATE)

            # 3. ELIMINATE via benign_fpr >= 2/5
            l_hi_fpr = Path(tmpdir, "elim_fpr.jsonl")
            for idx in range(12):
                append_prw_phi_entry(
                    l_hi_fpr,
                    _mk_entry(
                        f"hf-{idx}",
                        task_category=f"c{idx % 2}",
                        real_catch_delta=1 if idx < 2 else 0,
                        is_benign_control=idx >= 2,
                        benign_fp=idx in (2, 3, 4, 5),
                    ),
                )
            rep_hf = adjudicate_prw_phi_ledger(l_hi_fpr)
            self.assertEqual(rep_hf["benign_fpr"]["exact"], "2/5")
            self.assertEqual(rep_hf["verdict"], VERDICT_ELIMINATE)

            # 4. KEEP_THIN_DELTA_PHI_MIN
            l_keep = Path(tmpdir, "keep.jsonl")
            for idx in range(12):
                append_prw_phi_entry(
                    l_keep,
                    _mk_entry(
                        f"kp-{idx}",
                        task_category="domain_gate" if idx < 6 else "taint_eff",
                        t_setup_min=2,
                        t_triage_base_min=10,
                        t_triage_phi_min=9,
                        real_catch_delta=1 if idx < 3 else 0,
                        is_benign_control=idx >= 2,
                        benign_fp=idx == 2,
                    ),
                )
            rep_keep = adjudicate_prw_phi_ledger(l_keep)
            self.assertEqual(rep_keep["verdict"], VERDICT_KEEP)
            self.assertEqual(rep_keep["benign_fpr"]["exact"], "1/10")
            self.assertEqual(rep_keep["r_audit_lite"]["exact"], "11/10")
            self.assertEqual(rep_keep["net_unique_saves"], 3)
            self.assertEqual(rep_keep["net_added_min_per_save"]["exact"], "4/1")
            self.assertFalse(_contains_float_obj(rep_keep))

            # 5. HOLD_OPTIONAL_DIAGNOSTIC (single category or intermediate FPR/ratio/cost)
            l_hold_cat = Path(tmpdir, "hold_cat.jsonl")
            for idx in range(12):
                append_prw_phi_entry(
                    l_hold_cat,
                    _mk_entry(
                        f"hc-{idx}",
                        task_category="only_one_category",
                        real_catch_delta=1 if idx < 2 else 0,
                        is_benign_control=idx >= 2,
                        benign_fp=False,
                    ),
                )
            self.assertEqual(adjudicate_prw_phi_ledger(l_hold_cat)["verdict"], VERDICT_HOLD)

            l_hold_cost = Path(tmpdir, "hold_cost.jsonl")
            for idx in range(12):
                append_prw_phi_entry(
                    l_hold_cost,
                    _mk_entry(
                        f"hcost-{idx}",
                        task_category=f"c{idx % 2}",
                        t_setup_min=4,
                        t_triage_base_min=10,
                        t_triage_phi_min=10,
                        real_catch_delta=1 if idx < 2 else 0,
                        is_benign_control=idx >= 2,
                        benign_fp=False,
                    ),
                )
            rep_hcost = adjudicate_prw_phi_ledger(l_hold_cost)
            self.assertEqual(rep_hcost["r_audit_lite"]["exact"], "7/5")
            self.assertEqual(rep_hcost["net_added_min_per_save"]["exact"], "24/1")
            self.assertEqual(rep_hcost["verdict"], VERDICT_HOLD)


class PRWPhiIntakeTests(unittest.TestCase):
    def test_intake_runs_evaluate_delta_phi_min_without_fabricating_timings(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            bad_stock_path = Path(tmpdir, "spec_fail.json")
            bad_spec = _sample_intake_spec(stock=3)
            raw_fail = json.dumps(bad_spec, ensure_ascii=False)
            bad_stock_path.write_text(raw_fail, encoding="utf-8")

            res_fail = run_prw_phi_intake(bad_stock_path)
            self.assertEqual(res_fail["schema"], PRW_PHI_INTAKE_SCHEMA)
            self.assertEqual(res_fail["human_timing_status"], "PENDING_REAL_HUMAN_TIMING")
            self.assertTrue(res_fail["evaluation"]["base4_passed"])
            self.assertFalse(res_fail["evaluation"]["delta_phi_passed"])
            self.assertTrue(res_fail["evaluation"]["delta_phi_unique_block"])

            skel = res_fail["intake_entry_skeleton"]
            self.assertFalse(skel["timing_verified_human"])
            self.assertEqual(skel["t_setup_min"], 0)
            self.assertEqual(skel["t_triage_base_min"], 0)
            self.assertEqual(skel["t_triage_phi_min"], 0)
            self.assertEqual(
                skel["artifact_sha256"],
                hashlib.sha256(raw_fail.encode("utf-8")).hexdigest(),
            )
            entry = PRWPhiEntry.from_dict(skel)
            self.assertFalse(entry.timing_verified_human)
            self.assertFalse(_contains_float_obj(res_fail))

            good_stock_path = Path(tmpdir, "spec_pass.json")
            good_spec = _sample_intake_spec(stock=8)
            good_stock_path.write_text(json.dumps(good_spec, ensure_ascii=False), encoding="utf-8")
            res_pass = run_prw_phi_intake(good_stock_path)
            self.assertTrue(res_pass["evaluation"]["base4_passed"])
            self.assertTrue(res_pass["evaluation"]["delta_phi_passed"])
            self.assertFalse(res_pass["evaluation"]["delta_phi_unique_block"])

            float_spec = Path(tmpdir, "spec_float.json")
            float_spec.write_text('{"target_id": "x", "ratio": 1.25}', encoding="utf-8")
            with self.assertRaises(ValueError):
                run_prw_phi_intake(float_spec)


if __name__ == "__main__":
    unittest.main()
