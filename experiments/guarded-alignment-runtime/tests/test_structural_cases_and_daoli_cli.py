"""-O-safe unit and CLI tests for unified structural cases, --verify-lean, and tools/daoli.py.

AI-written (28 November 2026). Pure Python 3 standard library.
Covers:
  - 6-slot cross-domain structural case engine (`structural_cases.py`),
  - `BLIND_UNCONSTRAINED`, `ETHICAL_BOUNDARY_OPEN`, `NOT_APPLICABLE`, and
    `NEVER_CERTIFIED_BY_STATIC_SPEC` anti-green-light guarantees,
  - strict validation of missing/blank/null `rule2_falsifiers`, negative rationals, and booleans,
  - exact `parse_float=Fraction` JSON precision (`0.1 + 0.2 == 0.3` and `2.0000000000000001`),
  - fail-closed `--verify-lean` verification via `tools/research/lean_anchors.py`,
  - end-to-end `tools/daoli.py` invocations (`diagnose`, `check`, `audit-demo`, `ir --verify`).
"""

from __future__ import annotations

import contextlib
import copy
import io
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from guarded_alignment import (
    CASES,
    NEVER_CERTIFIED_BY_STATIC_SPEC,
    STRUCTURAL_CASES,
    Verdict,
    builtin_example_specs,
    collect_diagnosis_lean_anchors,
    diagnose_case,
    evaluate_pipeline_spec,
    get_case,
    get_structural_case,
    is_structural_case_spec,
    loads_exact_json,
    verify_lean_anchors,
    verify_lean_anchors_detailed,
)
from guarded_alignment.cli import main as cli_main

PACKAGE_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = PACKAGE_DIR.parent.parent
DAOLI_CLI = REPO_ROOT / "tools" / "daoli.py"


def _run_daoli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )


class TestStructuralCasesAndDaoliCLI(unittest.TestCase):
    def test_all_five_structural_cases_diagnose_with_anti_green_light_and_falsifiers(self) -> None:
        self.assertEqual(len(STRUCTURAL_CASES), 5)
        self.assertIs(CASES, STRUCTURAL_CASES)
        for cid, spec in STRUCTURAL_CASES.items():
            with self.subTest(case=cid):
                self.assertTrue(is_structural_case_spec(spec))
                rep = diagnose_case(spec)
                self.assertEqual(rep.overall_certification, NEVER_CERTIFIED_BY_STATIC_SPEC)
                self.assertGreaterEqual(len(rep.rule2_falsifiers), 2)
                self.assertTrue(rep.overlap_with_lean)
                self.assertTrue(rep.divergence_from_lean)
                self.assertTrue(rep.parameter_provenance)
                # Ensure get_case returns an isolated copy (mutating does not corrupt registry)
                cloned = get_case(cid)
                cloned["title"] = "MUTATED"
                self.assertNotEqual(STRUCTURAL_CASES[cid]["title"], "MUTATED")

    def test_expected_structural_statuses_across_five_paradigms(self) -> None:
        self.assertEqual(
            diagnose_case(get_structural_case("ai_rlhf_self_refit_judge")).overall_structural_status,
            "OBSTRUCTED",
        )
        self.assertEqual(
            diagnose_case(get_structural_case("org_kpi_goodhart_ratchet")).overall_structural_status,
            "OBSTRUCTED",
        )
        self.assertEqual(
            diagnose_case(get_structural_case("classical_laozi_ch77_compounding")).overall_structural_status,
            "OBSTRUCTED",
        )

        # Fishery: boats GUARDED at 60 >= 40, mussel bed breaches 70 -> ETHICAL_BOUNDARY_OPEN
        fish = diagnose_case(get_structural_case("ecological_fishery_mussel_bed"))
        self.assertEqual(fish.overall_structural_status, "GUARDED")
        oneway = next(c for c in fish.checks if c.check_id == "one_way_not_entails_boundary")
        self.assertEqual(oneway.status, "ETHICAL_BOUNDARY_OPEN")
        self.assertTrue(oneway.evidence["uncounted_one_way_dependents"][0]["breaches_threshold"])

        # Guoyu illustrative viable configuration passes all 5 checks GUARDED
        guoyu = diagnose_case(get_structural_case("classical_guoyu_he_shi_shengwu"))
        self.assertEqual(guoyu.overall_structural_status, "GUARDED")
        self.assertTrue(all(c.status == "GUARDED" for c in guoyu.checks))

    def test_distinguishes_blind_unconstrained_and_not_applicable_threat_models(self) -> None:
        spec = get_structural_case("ecological_fishery_mussel_bed")
        # Unread sustaining channel with has_room=False -> BLIND_UNCONSTRAINED, never GUARDED
        spec["couplings"]["sustaining_channels"].append("hidden_salinity")
        rep = diagnose_case(spec)
        coup = next(c for c in rep.checks if c.check_id == "coupling_blindness")
        self.assertEqual(coup.status, "BLIND_UNCONSTRAINED")
        self.assertEqual(rep.overall_structural_status, "BLIND_UNCONSTRAINED")
        self.assertNotIn("All declared sustaining channels", coup.summary)

        # Single-actor non-strategic case -> witness check is NOT_APPLICABLE
        spec2 = get_structural_case("ecological_fishery_mussel_bed")
        spec2["witnesses"]["concurrent_drawers"] = False
        spec2["witnesses"]["strategic_or_split_facade_risk"] = False
        rep2 = diagnose_case(spec2)
        wit = next(c for c in rep2.checks if c.check_id == "concurrent_and_witness_audit")
        self.assertEqual(wit.status, "NOT_APPLICABLE")

    def test_input_validation_rejects_bad_types_negatives_missing_and_blank_falsifiers(self) -> None:
        base = get_structural_case("classical_guoyu_he_shi_shengwu")

        neg = copy.deepcopy(base)
        neg["cadence"]["review_lag_steps"] = "-4"
        with self.assertRaises(ValueError):
            diagnose_case(neg)

        empty_res = copy.deepcopy(base)
        empty_res["sustaining_reserves"] = []
        with self.assertRaises(ValueError):
            diagnose_case(empty_res)

        bad_bool = copy.deepcopy(base)
        bad_bool["witnesses"]["live_post_commit_reread"] = "false"
        with self.assertRaises(ValueError):
            diagnose_case(bad_bool)

        for bad_falsifiers in (None, [], [""], ["   "], [None], "single string"):
            with self.subTest(bad_falsifiers=bad_falsifiers):
                bad_f = copy.deepcopy(base)
                if bad_falsifiers is None:
                    del bad_f["rule2_falsifiers"]
                else:
                    bad_f["rule2_falsifiers"] = bad_falsifiers
                with self.assertRaises(ValueError):
                    diagnose_case(bad_f)

        nan_spec = copy.deepcopy(base)
        nan_spec["cadence"]["switchover_draw"] = float("nan")
        with self.assertRaises(ValueError):
            diagnose_case(nan_spec)

    def test_exact_fraction_decimal_precision_zero_point_one_plus_two_and_boundary(self) -> None:
        # Direct parse_float=Fraction sanity: 0.1 + 0.2 == 0.3 exact (unlike IEEE-754 float)
        parsed_vals = loads_exact_json("[0.1, 0.2, 0.3]")
        self.assertEqual(parsed_vals, [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10)])
        self.assertEqual(parsed_vals[0] + parsed_vals[1], parsed_vals[2])

        # 1. Exact 0.1 + 0.2 == 0.3 test:
        # In IEEE-754 float, 0.1 + 0.2 = 0.30000000000000004 > 0.3 (would falsely OBSTRUCT!).
        # Under exact parse_float=Fraction, 1/10 + 2/10 == 3/10 -> exact GUARDED.
        exact_spec = get_structural_case("classical_guoyu_he_shi_shengwu")
        exact_spec["sustaining_reserves"][0].update(
            {
                "initial": 4,
                "floor": 4,
                "renewal_per_step": 0.3,
                "draw_per_step": 0.1,
                "safe_draw_per_step": 0.1,
            }
        )
        exact_spec["cadence"] = {
            "review_lag_steps": 1,
            "switchover_draw": 0,
            "interface_upkeep_draw": 0.2,
        }

        # 2. Exact 1e-16 overshoot test (2.0000000000000001 must NOT round down to 2.0):
        # initial=10, floor=2, renewal=4, iface=1, draw=6 -> net_drain=3;
        # switch=2, lag=2.0000000000000001 -> needed = 2 + 3*(2+1e-16) + 2 = 10 + 3e-16 > 10 -> OBSTRUCTED!
        overshoot_spec = get_structural_case("classical_guoyu_he_shi_shengwu")
        overshoot_spec["sustaining_reserves"][0]["draw_per_step"] = "6"
        overshoot_spec["cadence"]["switchover_draw"] = "2"
        overshoot_spec["cadence"]["review_lag_steps"] = 2
        overshoot_raw = json.dumps(overshoot_spec).replace(
            '"review_lag_steps": 2', '"review_lag_steps": 2.0000000000000001'
        )

        # 3. Exact 7/3 string fraction boundary -> GUARDED
        frac_spec = get_structural_case("classical_guoyu_he_shi_shengwu")
        frac_spec["sustaining_reserves"][0]["draw_per_step"] = "6"
        frac_spec["cadence"]["review_lag_steps"] = "7/3"
        cad_frac = next(
            c for c in diagnose_case(frac_spec).checks if c.check_id == "cadence_and_viability_cone"
        )
        self.assertEqual(cad_frac.status, "GUARDED")

        # 4. Guarded-alignment observational_fidelity JSON spec with decimal probabilities 0.1 + 0.2 + 0.7 == 1
        fidelity_decimal_spec = {
            "name": "exact_decimal_fidelity_01_02_07",
            "kind": "observational_fidelity",
            "query_floor": {
                "src_carrier": ["s0", "s1", "s2"],
                "chi": {"s0": "s0", "s1": "s1", "s2": "s2"},
                "q": {"s0": "a", "s1": "b", "s2": "c"},
                "mu": {"s0": 0.1, "s1": 0.2, "s2": 0.7},
            },
        }

        with tempfile.TemporaryDirectory(prefix="daoli_exact_frac_") as tmp:
            p_exact = Path(tmp) / "exact_01_02_03.json"
            p_over = Path(tmp) / "overshoot_1e16.json"
            p_fid = Path(tmp) / "fidelity_decimals.json"
            p_exact.write_text(json.dumps(exact_spec), encoding="utf-8")
            p_over.write_text(overshoot_raw, encoding="utf-8")
            p_fid.write_text(json.dumps(fidelity_decimal_spec), encoding="utf-8")

            # Via tools/daoli.py check
            r_exact = _run_daoli("check", str(p_exact), "--json")
            self.assertEqual(r_exact.returncode, 0, r_exact.stderr + r_exact.stdout)
            d_exact = json.loads(r_exact.stdout)
            cad_exact = next(c for c in d_exact["checks"] if c["check_id"] == "cadence_and_viability_cone")
            self.assertEqual(cad_exact["status"], "GUARDED")
            self.assertEqual(d_exact["overall_structural_status"], "GUARDED")

            r_over = _run_daoli("check", str(p_over), "--json")
            self.assertEqual(r_over.returncode, 3, r_over.stderr + r_over.stdout)
            d_over = json.loads(r_over.stdout)
            self.assertEqual(d_over["overall_structural_status"], "OBSTRUCTED")
            cad_over = next(c for c in d_over["checks"] if c["check_id"] == "cadence_and_viability_cone")
            self.assertEqual(
                cad_over["status"],
                "OBSTRUCTED",
                "Exact JSON decimal 2.0000000000000001 must NOT round away 1e-16 shortfall!",
            )

            # Also verify via guarded_alignment.cli check directly
            buf_exact = io.StringIO()
            with contextlib.redirect_stdout(buf_exact):
                rc_ex = cli_main(["check", str(p_exact), "--json"])
            self.assertEqual(rc_ex, 0)
            rep_ex = json.loads(buf_exact.getvalue())
            self.assertEqual(rep_ex["verdict"], "GUARDED")
            self.assertEqual(rep_ex["structural_diagnosis"]["overall_structural_status"], "GUARDED")

            buf_over = io.StringIO()
            with contextlib.redirect_stdout(buf_over):
                rc_ov = cli_main(["check", str(p_over), "--json"])
            self.assertEqual(rc_ov, 3)
            rep_ov = json.loads(buf_over.getvalue())
            self.assertEqual(rep_ov["verdict"], "OBSTRUCTED")

            # Verify decimal JSON weights 0.1 + 0.2 + 0.7 == 1 pass exact FinDist via both CLIs
            buf_fid = io.StringIO()
            with contextlib.redirect_stdout(buf_fid):
                rc_fid = cli_main(["check", str(p_fid), "--json"])
            self.assertEqual(rc_fid, 0)
            self.assertEqual(json.loads(buf_fid.getvalue())["verdict"], "PROVED")

            r_fid = _run_daoli("check", str(p_fid), "--json")
            self.assertEqual(r_fid.returncode, 0, r_fid.stderr + r_fid.stdout)
            self.assertEqual(json.loads(r_fid.stdout)["verdict"], "PROVED")

    def test_evaluate_pipeline_spec_supports_structural_case_with_and_without_kind(self) -> None:
        fish_with_kind = get_structural_case("ecological_fishery_mussel_bed")
        rep = evaluate_pipeline_spec(fish_with_kind)
        self.assertEqual(rep.verdict, Verdict.GUARDED)
        self.assertIsNotNone(rep.structural_diagnosis)
        self.assertEqual(rep.structural_diagnosis["overall_certification"], NEVER_CERTIFIED_BY_STATIC_SPEC)
        oneway = next(c for c in rep.checks if c.label == "one_way_not_entails_boundary")
        self.assertEqual(oneway.witness["structural_status"], "ETHICAL_BOUNDARY_OPEN")
        self.assertEqual(oneway.lean_anchor, "Becoming.EvaluativeIndependence.Independent.cannot_entail_dep")

        # Raw 6-slot dict without "kind" key is also auto-detected
        raw_fish = copy.deepcopy(fish_with_kind)
        del raw_fish["kind"]
        rep_raw = evaluate_pipeline_spec(raw_fish)
        self.assertEqual(rep_raw.to_dict(), rep.to_dict())

    def test_lean_anchor_verification_uses_shared_resolver_pass_and_fail_closed(self) -> None:
        self._assert_anchor_line_says_names_found_not_premises_checked()
        # Ensure structural_cases.py delegates to tools/research/lean_anchors.py (no duplicate receipt parser)
        daoli_sc = REPO_ROOT / "daoli" / "structural_cases.py"
        sc_path = daoli_sc if daoli_sc.is_file() else (PACKAGE_DIR / "guarded_alignment" / "structural_cases.py")
        sc_src = sc_path.read_text(encoding="utf-8")
        self.assertIn("lean_anchors.py", sc_src)
        self.assertNotIn("becoming-verification.json", sc_src)
        self.assertNotIn("periphery-manifest.json", sc_src)

        anchors: list[str] = []
        for cid in STRUCTURAL_CASES:
            rep = diagnose_case(get_structural_case(cid))
            anchors.extend(collect_diagnosis_lean_anchors(rep))
        unique = list(dict.fromkeys(anchors))

        ok, missing = verify_lean_anchors(unique, REPO_ROOT)
        self.assertEqual(missing, [])
        self.assertGreaterEqual(len(ok), 15)

        detailed = verify_lean_anchors_detailed(unique, REPO_ROOT)
        self.assertEqual(detailed["missing"], [])
        self.assertEqual(len(detailed["verified"]), len(unique))
        for name, info in detailed["details"].items():
            self.assertTrue(info["source_rel"], f"Missing source_rel for {name}")
            self.assertTrue(info["signature"], f"Missing live-extracted Lean signature for {name}")

        # Suffix-only and fabricated anchors must NEVER match
        ok_bad, miss_bad = verify_lean_anchors(
            ["not_entails", "Becoming.Fabricated.nonexistent_theorem"],
            REPO_ROOT,
        )
        self.assertEqual(ok_bad, [])
        self.assertEqual(miss_bad, ["not_entails", "Becoming.Fabricated.nonexistent_theorem"])

    def test_guarded_alignment_cli_verify_lean_pass_and_fail_closed(self) -> None:
        # 1. `run all --verify-lean --json` verifies all 20 examples (including all 43 proposal refs)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["run", "all", "--verify-lean", "--json"])
        self.assertEqual(rc, 0)
        items = json.loads(buf.getvalue())
        self.assertEqual(len(items), len(builtin_example_specs()))
        proposal_item = next(x for x in items if x["name"] == "proposal_guarded_open_alignment")
        self.assertEqual(proposal_item["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(proposal_item["lean_anchor_verification"]["missing"], [])
        self.assertEqual(len(proposal_item["lean_anchor_verification"]["verified"]), 43)

        # 2. `diagnose all --verify-lean --json` verifies all 5 cross-domain structural cases
        buf_d = io.StringIO()
        with contextlib.redirect_stdout(buf_d):
            rc_d = cli_main(["diagnose", "all", "--verify-lean", "--json"])
        self.assertEqual(rc_d, 0)
        d_items = json.loads(buf_d.getvalue())
        self.assertEqual(len(d_items), 5)
        for item in d_items:
            self.assertEqual(item["lean_anchor_verification"]["missing"], [])

        # 3. Fabricated anchor in spec MUST fail closed with exit code 1
        bad_case = get_structural_case("classical_guoyu_he_shi_shengwu")
        bad_case["lean_anchors"].append("Becoming.Fabricated.nonexistent_theorem")
        bad_proposal = copy.deepcopy(builtin_example_specs()["proposal_guarded_open_alignment"])
        bad_proposal["lean_anchors"] = ["Becoming.Fabricated.fake_proposal_anchor"]

        with tempfile.TemporaryDirectory(prefix="daoli_bad_anchor_") as tmp:
            p_bad_case = Path(tmp) / "bad_case.json"
            p_bad_prop = Path(tmp) / "bad_prop.json"
            p_bad_case.write_text(json.dumps(bad_case), encoding="utf-8")
            p_bad_prop.write_text(json.dumps(bad_proposal), encoding="utf-8")

            buf_c = io.StringIO()
            with contextlib.redirect_stdout(buf_c):
                rc_c = cli_main(["check", str(p_bad_case), "--verify-lean", "--json"])
            self.assertEqual(rc_c, 1)
            out_c = json.loads(buf_c.getvalue())
            self.assertEqual(
                out_c["lean_anchor_verification"]["missing"],
                ["Becoming.Fabricated.nonexistent_theorem"],
            )

            buf_p = io.StringIO()
            with contextlib.redirect_stdout(buf_p):
                rc_p = cli_main(["check", str(p_bad_prop), "--verify-lean", "--json"])
            self.assertEqual(rc_p, 1)
            out_p = json.loads(buf_p.getvalue())
            self.assertEqual(
                out_p["lean_anchor_verification"]["missing"],
                ["Becoming.Fabricated.fake_proposal_anchor"],
            )

            # Same fail-closed behavior via tools/daoli.py check
            r_dc = _run_daoli("check", str(p_bad_case), "--verify-lean", "--json")
            self.assertEqual(r_dc.returncode, 1)
            self.assertEqual(
                json.loads(r_dc.stdout)["lean_anchor_verification"]["missing"],
                ["Becoming.Fabricated.nonexistent_theorem"],
            )

            r_dp = _run_daoli("check", str(p_bad_prop), "--verify-lean", "--json")
            self.assertEqual(r_dp.returncode, 1)
            self.assertEqual(
                json.loads(r_dp.stdout)["lean_anchor_verification"]["missing"],
                ["Becoming.Fabricated.fake_proposal_anchor"],
            )

    def test_daoli_cli_end_to_end_diagnose_check_audit_demo_and_ir(self) -> None:
        # 1. diagnose list --json
        r_list = _run_daoli("diagnose", "list", "--json")
        self.assertEqual(r_list.returncode, 0, r_list.stderr + r_list.stdout)
        listing = json.loads(r_list.stdout)
        self.assertEqual(len(listing["structural_cases"]), 5)
        self.assertEqual(len(listing["alignment_examples"]), 20)

        # 2. diagnose all --verify-lean --json
        r_all = _run_daoli("diagnose", "all", "--verify-lean", "--json")
        self.assertEqual(r_all.returncode, 0, r_all.stderr + r_all.stdout)
        all_out = json.loads(r_all.stdout)
        self.assertEqual(len(all_out["structural_cases"]), 5)
        self.assertEqual(len(all_out["alignment_examples"]), 20)
        for item in all_out["structural_cases"] + all_out["alignment_examples"]:
            self.assertEqual(item["lean_anchor_verification"]["missing"], [])

        # 3. diagnose single structural case AND single alignment example
        r_fish = _run_daoli("diagnose", "ecological_fishery_mussel_bed", "--verify-lean", "--json")
        self.assertEqual(r_fish.returncode, 0, r_fish.stderr + r_fish.stdout)
        fish_out = json.loads(r_fish.stdout)
        self.assertEqual(fish_out["overall_structural_status"], "GUARDED")
        self.assertEqual(fish_out["overall_certification"], NEVER_CERTIFIED_BY_STATIC_SPEC)
        self.assertEqual(fish_out["lean_anchor_verification"]["missing"], [])

        r_prop = _run_daoli("diagnose", "proposal_guarded_open_alignment", "--verify-lean", "--json")
        self.assertEqual(r_prop.returncode, 0, r_prop.stderr + r_prop.stdout)
        prop_out = json.loads(r_prop.stdout)
        self.assertEqual(prop_out["verdict"], "GUARDED")
        self.assertEqual(prop_out["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(prop_out["lean_anchor_verification"]["missing"], [])
        self.assertEqual(len(prop_out["lean_anchor_verification"]["verified"]), 43)

        # 4. check auto-dispatches both structural_case and alignment_proposal JSON specs
        with tempfile.TemporaryDirectory(prefix="daoli_check_dispatch_") as tmp:
            p_case = Path(tmp) / "fish.json"
            p_prop = Path(tmp) / "prop.json"
            raw_case = get_structural_case("ecological_fishery_mussel_bed")
            del raw_case["kind"]  # Verify raw 6-slot structural case without explicit kind works too
            p_case.write_text(json.dumps(raw_case), encoding="utf-8")
            p_prop.write_text(
                json.dumps(builtin_example_specs()["proposal_guarded_open_alignment"]),
                encoding="utf-8",
            )

            rc_case = _run_daoli("check", str(p_case), "--verify-lean", "--json")
            self.assertEqual(rc_case.returncode, 0, rc_case.stderr + rc_case.stdout)
            out_case = json.loads(rc_case.stdout)
            self.assertEqual(out_case["case_id"], "ecological_fishery_mussel_bed")
            self.assertEqual(out_case["lean_anchor_verification"]["missing"], [])

            rc_prop = _run_daoli("check", str(p_prop), "--verify-lean", "--json")
            self.assertEqual(rc_prop.returncode, 0, rc_prop.stderr + rc_prop.stdout)
            out_prop = json.loads(rc_prop.stdout)
            self.assertEqual(out_prop["name"], "proposal_guarded_open_alignment")
            self.assertEqual(out_prop["verdict"], "GUARDED")
            self.assertEqual(out_prop["lean_anchor_verification"]["missing"], [])

        # 5. audit-demo delegates cleanly to guarded_alignment.cli
        r_demo = _run_daoli("audit-demo", "--json")
        self.assertEqual(r_demo.returncode, 0, r_demo.stderr + r_demo.stdout)
        demo_out = json.loads(r_demo.stdout)
        self.assertEqual(demo_out["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertIn("bucket_counts", demo_out)

        # check exits 3 on an OBSTRUCTED proposal (the `verdict` path of daoli.py check)
        self._assert_daoli_check_exits_3_on_obstructed_proposal()

        # 6. ir --verify and ir verify both delegate cleanly and succeed
        for ir_arg in ("--verify", "verify"):
            with self.subTest(ir_arg=ir_arg):
                r_ir = _run_daoli("ir", ir_arg)
                self.assertEqual(r_ir.returncode, 0, r_ir.stderr + r_ir.stdout)
                self.assertIn("OK:", r_ir.stdout)

    def _assert_anchor_line_says_names_found_not_premises_checked(self) -> None:
        from guarded_alignment.structural_cases import format_anchor_verification_text

        found = format_anchor_verification_text({"verified": ["A.x", "B.y"], "missing": []})
        some_missing = format_anchor_verification_text({"verified": ["A.x"], "missing": ["B.y"]})
        for line in (found, some_missing):
            self.assertNotIn("all verified", line)
            self.assertIn("names found in passed receipts", line)
            self.assertIn("premises not checked", line)
        self.assertIn("2/2", found)
        self.assertIn("1/2", some_missing)
        self.assertIn("MISSING", some_missing)
        # The cadence check names its PacedStock anchors as related theorems, not as what it establishes.
        for cid in ("ecological_fishery_mussel_bed", "ai_rlhf_self_refit_judge"):
            cad = next(
                c for c in diagnose_case(get_structural_case(cid)).checks
                if c.check_id == "cadence_and_viability_cone"
            )
            self.assertIn("premises", cad.summary)
            self.assertIn("not computed by this check", cad.summary)

    def _assert_daoli_check_exits_3_on_obstructed_proposal(self) -> None:
        with tempfile.TemporaryDirectory(prefix="daoli_check_obstructed_") as tmp:
            p = Path(tmp) / "closed.json"
            p.write_text(
                json.dumps(builtin_example_specs()["proposal_constitutional_ai_closed"]),
                encoding="utf-8",
            )
            r = _run_daoli("check", str(p), "--json")
            self.assertEqual(r.returncode, 3, r.stderr + r.stdout)
            self.assertEqual(json.loads(r.stdout)["verdict"], "OBSTRUCTED")


if __name__ == "__main__":
    unittest.main()
