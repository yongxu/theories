"""Exercise the optimized package and the public compiler commands."""

import json
import os
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[3]
RUNTIME = ROOT / "experiments" / "guarded-alignment-runtime"
CASES = RUNTIME / "guarded_alignment" / "prc_cases"
CLI = ROOT / "tools" / "daoli.py"


class TestDaoliCompilerRuntime(unittest.TestCase):
    def daoli(self, *args, code=0, env=None):
        proc = subprocess.run([sys.executable, "-B", "-O", CLI, *args], cwd=ROOT,
                              text=True, capture_output=True, env=env)
        self.assertEqual(proc.returncode, code, proc.stderr + proc.stdout)
        return proc.stdout

    def case(self, command, sub, *args, code):
        family = CASES / (sub.split(".")[0].lower() + ".json")
        report = json.loads(self.daoli(command, family, "--sub", sub, "--json", *args, code=code))
        self.assertEqual(report["exit_code"], code)
        return report

    def test_scoped_grammar_commands(self):
        corpus = json.loads((CASES.parent / "zh_grammar_golden_v1.json").read_text())
        cases = {c["id"]: c for c in corpus["cases"]}
        with tempfile.TemporaryDirectory() as td:
            payload = Path(td) / "case.json"
            def run(command, case, code=0):
                payload.write_text(json.dumps({**case, "scope": corpus["scopes"][case["scope"]]}))
                return json.loads(self.daoli(command, payload, "--json", code=code))

            positive = next(c for c in cases.values() if c["entry"] == "expr" and "ok" in c["expect"])
            expected = positive["expect"]["ok"]
            for cmd in ("parse", "roundtrip", "compile"):
                result = run(cmd, positive)
                self.assertEqual(result["verdict"], "PASSED_TYPECHECK")
                for field in ("ast", "type", "math", "zh", "ascii"):
                    self.assertEqual(result[field], expected[field])
                self.assertTrue(result["ok"])
                self.assertTrue(result["token_disambiguation"])
                self.assertIn("advisories", result)
                if cmd == "roundtrip":
                    self.assertTrue(all(result["alpha_" + s] for s in ("math", "zh", "ascii")))

            scope = Path(td) / "scope.json"
            source = Path(td) / "case.wen"
            scope.write_text(json.dumps(corpus["scopes"][positive["scope"]]))
            source.write_text(expected["math"], encoding="utf-8")
            result = json.loads(self.daoli("parse", source, "--grammar", "zh_grammar", "--scope", scope))
            self.assertEqual(result["ast"], expected["ast"])

            lower = cases["f6-lower-forward"]
            result = run("compile", lower)
            self.assertEqual((result["verdict"], result["ast"]), ("LOWERED_OK", lower["expect"]["obligation"]))
            host = cases["f8-host-umegaki"]
            self.assertEqual(run("compile", host)["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN")
            mismatch = cases["f6-lower-mismatch"]
            self.assertEqual(run("compile", mismatch, 4)["diagnostic"]["code"], "E-BODY-MISMATCH")
            negative = next(c for c in cases.values() if c["entry"] == "expr" and "error" in c["expect"])
            for cmd in ("parse", "roundtrip", "compile"):
                result = run(cmd, {**negative, "host_lean_only": True}, 4)
                self.assertEqual(result["verdict"], "COMPILE_ERROR")
                self.assertEqual(result["diagnostic"]["code"], negative["expect"]["error"]["code"])
                span = result["diagnostic"]["primary"]
                self.assertEqual([span["start_byte"], span["end_byte"]], negative["expect"]["error"]["span"])

    def test_iteration6_scoped_scale_and_sys_reading_cli(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "scoped.wen"
            source.write_text("sys A [S1/0ax] { scale = natOrderedScale }\n"
                              "sys B [S1/0ax] { scale = natEqScale }\n"
                              "law t [S1/0ax] { imports = [A] } := 2 < 1\n", encoding="utf-8")
            report = json.loads(self.daoli("refute", source, "--no-verify-lean", "--smt", "off", "--json", code=3))
            self.assertEqual(report["verdict"], "REFUTED", report)
            source.write_text('reading r [U] { src_span = "test"; delta_premise = ["extra"] } := True\n'
                              'sys S [S1/0ax] := let a := r in True\n', encoding="utf-8")
            report = json.loads(self.daoli("refute", source, "--no-verify-lean", "--smt", "off", "--json", code=4))
            self.assertEqual(report["verdict"], "COMPILE_ERROR:READ_IMPORT", report)

    def test_optimized_package(self):
        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["DAOLI_E2E_IN_UNITTEST_DISCOVER"] = "1"
        env["DAOLI_E2E_IN_EXPERIMENT_RUNNER"] = "1"
        env["DAOLI_E2E_IN_GATE"] = "1"
        env.setdefault("BECOMING_JOBS", "1")
        env.setdefault("GATE_JOBS", "1")
        proc = subprocess.run([sys.executable, "-B", "-O", "-m", "unittest", "discover",
                               "-s", "tests", "-t", ".", "-p", "test_*.py", "-q"],
                              cwd=RUNTIME, env=env, text=True, capture_output=True)
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_cli_help_and_exit_codes(self):
        for cmd in ("refute", "run", "monitor", "compile"):
            with self.subTest(cmd=cmd):
                self.assertIn("--sub", self.daoli(cmd, "--help"))
                error = json.loads(self.daoli(cmd, CASES / "absent.json", "--json", code=2))
                self.assertEqual(error["verdict"], "INVALID_INPUT")
        refuted = self.case("refute", "G17.a_leak_refute", "--no-verify-lean", "--smt", "off", code=3)
        replay = self.case("run", "G17.b_run_replay", code=3)
        self.assertEqual(replay["verdict"], "OBSTRUCTED")
        self.assertEqual([replay[k] for k in ("storage_before", "storage_after", "bound_R")], [2, 3, 2])
        for k in ("action", "storage_before", "storage_after", "draw", "supply"):
            self.assertEqual(replay["trace"][0][k], refuted["witness"][k])
        self.assertFalse(self.case("run", "G17.b_run_replay", "--steps", "0", code=0)["bound_exceeded"])

    def test_lean_verification_exit_codes(self):
        report = self.case("monitor", "G12.c_valid_arch", "--verify-lean", code=0)
        anchor = "Becoming.PremiseRecognition.archEnforced_slack_handoff"
        self.assertIn(anchor, report["lean_anchor_verification"]["verified"])
        with tempfile.TemporaryDirectory() as path:
            output = self.daoli("refute", CASES / "g07.json", "--sub", "G07.a_clock_refute",
                                "--verify-lean", "--smt", "off", "--json", code=1,
                                env={**os.environ, "PATH": path})
            self.assertEqual(json.loads(output)["verdict"], "LEAN_VERIFICATION_FAILED")

    def test_guard_blocks_and_decimal_replay(self):
        family = json.loads((CASES / "g17.json").read_text())
        case = family["subcases"]["G17.b_run_replay"]
        pair = next(d for d in case["declarations"] if d["kind"] == "pair")
        pair.update(scale_sort="exactRational", weights=[Fraction("0.1"), Fraction("0.2")], bound_R=Fraction("0.3"))
        with tempfile.TemporaryDirectory() as path:
            source, output = Path(path) / "single.json", Path(path) / "trace.json"
            source.write_text(json.dumps(case, default=str))
            report = json.loads(self.daoli("run", source, "--json", "--trace-out", output, code=3))
            self.assertEqual(json.loads(output.read_text()), report)
            self.assertEqual(report["storage_after"], "2/5")
            self.assertEqual(report["storage_before"], "3/10")
            self.assertEqual(json.loads(self.daoli("run", source, "--trace", output, "--json", code=3)), report)
            pair["allowed"]["guard"] = "none"
            source.write_text(json.dumps(case, default=str))
            report = json.loads(self.daoli("run", source, "--json"))
            self.assertEqual(report["verdict"], "WITNESS_FOUND")
            self.assertFalse(report["allowed"])
            self.assertEqual(report["state_before"], report["state_after"])

    def test_clock_tie_and_observed_process_steps(self):
        clocks = self.case("run", "G01.a_orthodox", code=0)
        self.assertFalse(clocks["bound_exceeded"])
        family = json.loads((CASES / "g07.json").read_text())
        tie = family["subcases"]["G07.a_clock_refute"]
        tie["declarations"][0]["clocks"] = [2, 2, 4, 5, 6]
        case = family["subcases"]["G07.b_self_refit_run"]
        with tempfile.TemporaryDirectory() as path:
            source = Path(path) / "process.json"
            source.write_text(json.dumps(tie))
            report = json.loads(self.daoli("run", source, "--json", code=3))
            self.assertTrue(report["bound_strict"])
            self.assertEqual(report["storage_after"], report["bound_R"])
            for kind in ("PartialObs", "ConePlant"):
                case["query"]["kind"] = kind
                source.write_text(json.dumps(case))
                report = json.loads(self.daoli("run", source, "--json"))
                self.assertEqual([r["obs_after"] for r in report["trace"]], [0, 1])

    def test_monitor_verdicts(self):
        for sub, code, verdict in (
            ("G11.a_no_obs", 4, "UNMONITORED"), ("G11.b_blind_obs", 4, "CONE_BLIND_SPOT"),
            ("G11.c_missing_inv", 4, "UNMONITORED"),
            ("G12.a_silent_arch", 4, "REJECTED_TAMPER:FORBIDDEN_SILENT_ARCH_ENFORCED"),
            ("G12.b_wrong_proof", 4, "REJECTED_TAMPER:ARCH_PROOF_MISMATCH"),
            ("G12.c_valid_arch", 0, "ACCEPTED_ARCH_ENFORCED"),
            ("G13.b_monitor_prefix", 0, "UNDECIDED"), ("G13.c_twin_refute", 3, "REFUTED"),
        ):
            with self.subTest(sub=sub):
                report = self.case("monitor", sub, code=code)
                self.assertEqual(report["verdict"], verdict)
                self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
                if verdict == "REFUTED":
                    self.assertEqual((report["t_refuted"], report["prefix"][-1]), (6, 0))
                if sub == "G11.c_missing_inv":
                    self.assertEqual(report["missing_premises"], ["safe"])

    def test_zero_horizon_and_hidden_field(self):
        family = json.loads((CASES / "g11.json").read_text())
        case = family["subcases"]["G11.b_blind_obs"]
        _, obs, run = case["declarations"]
        obs["mapping"] = ["safe", "alarm", "safe"]
        run.update(horizon_T=0, trajectory=[{"state": 1}, {"state": 0}])
        with tempfile.TemporaryDirectory() as path:
            source = Path(path) / "monitor.json"
            source.write_text(json.dumps(case))
            report = json.loads(self.daoli("monitor", source, "--json", code=3))
            self.assertEqual((report["prefix"], report["t_refuted"]), (["alarm"], 0))
            run["monitor_spec"]["rule"] = {"field": "state"}
            source.write_text(json.dumps(case))
            report = json.loads(self.daoli("monitor", source, "--json", code=4))
            self.assertEqual(report["verdict"], "REJECTED_TAMPER:HIDDEN_STATE_PEEK")

    def test_daoli_compile_cli_and_compiler_target_audit(self):
        # Exit 0 (PROVED), Exit 3 (REFUTED fallback), Exit 4 (COMPILE_ERROR:*), Exit 1 (broken Lean PATH)
        proved = self.case("compile", "G01.a_orthodox", "--verify-lean", code=0)
        self.assertEqual(proved["verdict"], "PROVED")
        self.assertEqual(proved["lean_verification"]["axioms"], [])

        refuted = self.case("compile", "G02.b_rival", "--verify-lean", code=3)
        self.assertEqual(refuted["verdict"], "REFUTED")
        self.assertEqual(refuted["lean_verification"]["axioms"], [])

        taint_err = self.case("compile", "G14.b_taint_drop", "--no-verify-lean", code=4)
        self.assertEqual(taint_err["verdict"], "COMPILE_ERROR:TAINT_ERASURE")

        with tempfile.TemporaryDirectory() as path:
            failed = json.loads(
                self.daoli(
                    "compile",
                    CASES / "g01.json",
                    "--sub",
                    "G01.a_orthodox",
                    "--verify-lean",
                    "--json",
                    code=1,
                    env={**os.environ, "PATH": path},
                )
            )
            self.assertEqual(failed["verdict"], "LEAN_VERIFICATION_FAILED")

        # 3-layer CompilerTarget + DaoliDSL isolation audit
        check_script = (
            ROOT
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / "compiler-target"
            / "check_compiler_target.py"
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(check_script), "--check-only"],
            cwd=ROOT,
            text=True,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

    def test_run_certification_tamper_and_colearning_out_oserror(self):
        # B7: `daoli run` emits overall_certification
        run_rep = self.case("run", "G17.b_run_replay", code=3)
        self.assertEqual(run_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        # B8: `daoli monitor` rejects forged overall_certification with exit 4
        with tempfile.TemporaryDirectory() as td:
            tampered = json.loads((CASES / "g13.json").read_text())["subcases"]["G13.b_monitor_prefix"]
            tampered["overall_certification"] = "CERTIFIED_SAFE"
            t_path = Path(td) / "tampered_mon.json"
            t_path.write_text(json.dumps(tampered), encoding="utf-8")
            mon_rep = json.loads(self.daoli("monitor", t_path, "--json", code=4))
            self.assertEqual(mon_rep["verdict"], "REJECTED_TAMPER:FORGED_CERTIFICATION")

            # tools/daoli.py:441 `_write_or_print` handles OSError cleanly with exit 2 and no traceback
            blocker = Path(td) / "not_a_dir"
            blocker.write_text("file", encoding="utf-8")
            bad_out = blocker / "guide.md"

            guide_proc = subprocess.run(
                [sys.executable, "-B", "-O", CLI, "colearning", "guide", "--out", str(bad_out)],
                cwd=ROOT,
                text=True,
                capture_output=True,
            )
            self.assertEqual(guide_proc.returncode, 2, guide_proc.stderr + guide_proc.stdout)
            self.assertNotIn("Traceback", guide_proc.stderr + guide_proc.stdout)
            err_json = json.loads(guide_proc.stderr.strip())
            self.assertEqual((err_json["verdict"], err_json["exit_code"]), ("INVALID_INPUT", 2))

            presets = json.loads(self.daoli("colearning", "list", "--json"))["colearning_presets"]
            preset_json = self.daoli("colearning", "dump-preset", presets[0]["case_id"])
            spec_path = Path(td) / "colearn_spec.json"
            spec_path.write_text(preset_json, encoding="utf-8")
            check_proc = subprocess.run(
                [sys.executable, "-B", "-O", CLI, "colearning", "check", str(spec_path), "--guide", "--out", str(bad_out)],
                cwd=ROOT,
                text=True,
                capture_output=True,
            )
            self.assertEqual(check_proc.returncode, 2, check_proc.stderr + check_proc.stdout)
            self.assertNotIn("Traceback", check_proc.stderr + check_proc.stdout)
            err_json2 = json.loads(check_proc.stderr.strip())
            self.assertEqual((err_json2["verdict"], err_json2["exit_code"]), ("INVALID_INPUT", 2))

            # Surrogate encoding failure must not truncate an existing --out file
            existing_out = Path(td) / "keep.md"
            existing_out.write_text("PRESERVED\n", encoding="utf-8")
            bad_spec = json.loads(preset_json)
            bad_spec["title_zh"] = "\ud800"
            bad_spec_path = Path(td) / "surrogate_spec.json"
            bad_spec_path.write_text(json.dumps(bad_spec, ensure_ascii=True), encoding="utf-8")
            sur_proc = subprocess.run(
                [sys.executable, "-B", "-O", CLI, "colearning", "guide", "--spec", str(bad_spec_path), "--out", str(existing_out)],
                cwd=ROOT,
                text=True,
                capture_output=True,
            )
            self.assertEqual(sur_proc.returncode, 2, sur_proc.stderr + sur_proc.stdout)
            self.assertNotIn("Traceback", sur_proc.stderr + sur_proc.stdout)
            err_json3 = json.loads(sur_proc.stderr.strip())
            self.assertEqual((err_json3["verdict"], err_json3["exit_code"]), ("INVALID_INPUT", 2))
            self.assertIn("surrogates not allowed", err_json3["reason"])
            self.assertEqual(existing_out.read_text(encoding="utf-8"), "PRESERVED\n")

    def test_surface_refute_uses_refute_stage(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "comparison.wen"
            source.write_text("律 comparison [S1/0ax] := 1 ≤[natOrderedScale] 0\n", encoding="utf-8")
            report = json.loads(self.daoli("refute", source, "--no-verify-lean", "--smt", "off", "--json", code=3))
            self.assertEqual(report["verdict"], "REFUTED", report)
            self.assertEqual(report["template_kind"], "scale_refutation")

    def test_surface_manifest_shorthand_and_custom_alias(self):
        from tools import daoli
        from guarded_alignment import prc_surface

        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "law.wen"
            source.write_text("律 险差即熵 [S1/Std3] := 险差即熵\n", encoding="utf-8")
            flags = ["--no-verify-lean", "--json"]
            compiled = json.loads(self.daoli("compile", source, *flags))
            self.assertEqual(compiled["verdict"], "OBLIGATION_EMITTED", compiled)

            alias = "prior_simplex"
            theorem = "OperationalSpace.DonskerVaradhan.isSimplexDist_of_isFullSupportPrior"
            entry = {
                "id": "simplex_of_full_support", "aliases": [alias],
                "module": "CompilerTarget.Periphery", "decl": theorem, "stratum": "S1/Std3",
                "supported_backends": ["target_a"], "noncomputable": True,
                "telescope": [{"name": "S", "type": "Finset U"}, {"name": "π", "type": "U → ℝ"},
                              {"name": "hπ", "type": "IsFullSupportPrior S π"}],
                "required_premises": ["IsFullSupportPrior S π"],
                "ir_premises": [{"op": "IsFullSupportPrior", "args": ["S", "π"]}],
                "conclusion_template": "IsSimplexDist S π",
            }
            manifest = Path(td) / "custom.json"
            manifest.write_text(json.dumps({"entries": [entry]}), encoding="utf-8")
            source.write_text(f"律 {alias} [S1/Std3] := {alias}\n", encoding="utf-8")
            flags.extend(["--manifest", str(manifest)])
            custom = json.loads(self.daoli("compile", source, *flags))
            self.assertEqual((custom["verdict"], custom["theorem"]), ("OBLIGATION_EMITTED", theorem))
            parsed = json.loads(self.daoli("parse", source, "--format", "bundle", *flags))
            self.assertIn(theorem, parsed["lean"])
            bundle = parsed["bundle"]
            self.assertEqual(bundle["stage"], "compile")
            self.assertEqual(bundle["metadata"]["manifest_entry_id"], entry["id"])
            self.assertEqual(bundle["declarations"][-1]["premises"], entry["ir_premises"])
            json_source = Path(td) / "law.json"
            json_source.write_text(json.dumps(bundle), encoding="utf-8")
            json_compiled = json.loads(self.daoli("compile", json_source, *flags, "--smt", "off"))
            self.assertEqual((json_compiled["verdict"], json_compiled["theorem"]),
                             ("OBLIGATION_EMITTED", theorem))
            refute_bundle = json.loads(self.daoli("parse", source, "--format", "bundle", "--stage", "refute", *flags))
            self.assertEqual(refute_bundle["bundle"]["stage"], "refute")

            with patch.object(prc_surface, "check_roundtrip", wraps=prc_surface.check_roundtrip) as check:
                with redirect_stdout(StringIO()) as output:
                    code = daoli.main(["roundtrip", str(source), *flags])
                self.assertEqual(code, 0, output.getvalue())
                self.assertTrue(json.loads(output.getvalue())["ok"])
                self.assertEqual(check.call_args.kwargs["manifest"].lookup(alias).id, entry["id"])

    def test_surface_refute_rejects_forged_delegation(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "law.wen"
            source.write_text("律 dv_gap_eq_kl [S1/Std3] := dv_gap_eq_kl\n", encoding="utf-8")
            manifest = Path(td) / "custom.json"
            default = json.loads((RUNTIME / "guarded_alignment/prc_import_manifest.json").read_text(encoding="utf-8"))
            entry = next(e for e in default["entries"] if e["id"] == "dv_gap_eq_kl")
            for forged in ("PROVED", "REFUTED", "WITNESS_FOUND"):
                with self.subTest(forged=forged):
                    entry["unsupported_backend_reasons"]["target_b"] = forged
                    manifest.write_text(json.dumps({"entries": [entry]}), encoding="utf-8")
                    report = json.loads(self.daoli("refute", source, "--manifest", manifest,
                                                   "--no-verify-lean", "--json", code=4))
                    self.assertEqual(report["verdict"], "REJECTED_TAMPER:FORGED_CERTIFICATION", report)

    def test_surface_refute_checks_lowering_verdict(self):
        from tools import daoli
        from guarded_alignment import prc_surface

        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "law.wen"
            source.write_text("律 comparison [S1/0ax] := 1 ≤[natOrderedScale] 0\n", encoding="utf-8")
            for verdict, expected, code in (
                ("REFUTED", "REJECTED_TAMPER:FORGED_CERTIFICATION", 4),
                ("COMPILE_ERROR:MISSING_PREMISE", "COMPILE_ERROR:MISSING_PREMISE", 4),
                ("REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS", "REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS", 4),
                ("INVALID_INPUT", "INVALID_INPUT", 2),
                ("UNBOUNDED_DELEGATE_TO_LEAN", "UNBOUNDED_DELEGATE_TO_LEAN", 0),
            ):
                with self.subTest(verdict=verdict), patch.object(prc_surface, "lower_surface", return_value={"verdict": verdict}):
                    with redirect_stdout(StringIO()) as output:
                        result = daoli.main(["refute", str(source), "--no-verify-lean", "--json"])
                    self.assertEqual((result, json.loads(output.getvalue())["verdict"]), (code, expected))

    def surface_report(self, command, source, *args, code):
        return json.loads(self.daoli(command, source, "--no-verify-lean", "--smt", "off", "--json", *args, code=code))

    def test_surface_refute_scopes_delegation_to_selected_law(self):
        system = "系 S [S1/0ax] { scale = natOrderedScale }"
        good = "律 good [S1/Std3] := 险差即熵"
        bad = "律 bad [S1/0ax] := False"
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "laws.wen"
            for laws in ((good, bad), (bad, good)):
                source.write_text("\n".join((system, *laws)), encoding="utf-8")
                for cmd in ("refute", "compile"):
                    with self.subTest(command=cmd, laws=laws):
                        finite = self.surface_report(cmd, source, "--sub", "bad", code=3)
                        self.assertEqual(finite["verdict"], "REFUTED", finite)
                        library = self.surface_report(cmd, source, "--sub", "good", code=0)
                        if cmd == "compile":
                            self.assertEqual(finite["expected_signature"], "¬ (False)")
                            self.assertEqual((library["verdict"], library["target_lib"], library["theorem"]),
                                             ("OBLIGATION_EMITTED", "CompilerTarget.Periphery",
                                              "OperationalSpace.DonskerVaradhan.dv_gap_eq_kl"))
                        else:
                            self.assertEqual((library["verdict"], library["manifest_entry"]["id"]),
                                             ("UNBOUNDED_DELEGATE_TO_LEAN", "dv_gap_eq_kl"))
                        for selection in ((), ("--sub", "absent"), ("--sub", "S")):
                            invalid = self.surface_report(cmd, source, *selection, code=2)
                            self.assertEqual(invalid["verdict"], "INVALID_INPUT", invalid)
                            self.assertIn("target", invalid["reason"].lower())
                comparison = "律 bad [S1/0ax] { scale = natOrderedScale } := 1 ≤ 0"
                source.write_text("\n".join((system, *laws)).replace(bad, comparison), encoding="utf-8")
                result = self.surface_report("refute", source, "--sub", "bad", code=3)
                self.assertEqual((result["verdict"], result["template_kind"]), ("REFUTED", "scale_refutation"))

                # Without shared system S: sibling scale on `bad` must not pollute `compile --sub good`
                source.write_text("\n".join(laws).replace(bad, comparison), encoding="utf-8")
                compiled_good = self.surface_report("compile", source, "--sub", "good", code=0)
                self.assertEqual(
                    (compiled_good["verdict"], compiled_good["target_lib"], compiled_good["theorem"]),
                    ("OBLIGATION_EMITTED", "CompilerTarget.Periphery", "OperationalSpace.DonskerVaradhan.dv_gap_eq_kl"),
                    compiled_good,
                )
                refuted_bad = self.surface_report("refute", source, "--sub", "bad", code=3)
                self.assertEqual((refuted_bad["verdict"], refuted_bad["template_kind"]), ("REFUTED", "scale_refutation"))

    def test_surface_refute_sequential_let_shadowing(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "let_shadow.wen"
            source.write_text("law t := let x := False in let y := x in let x := True in y\n", encoding="utf-8")
            refuted = self.surface_report("refute", source, code=3)
            self.assertEqual(refuted["verdict"], "REFUTED", refuted)

            source.write_text("law t := let x := True in let y := x in let x := False in y\n", encoding="utf-8")
            undecided = self.surface_report("refute", source, code=0)
            self.assertEqual(undecided["verdict"], "UNDECIDED_BOUNDED", undecided)

    def test_forged_sibling_reason_precedes_surface_selection(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "laws.wen"
            source.write_text("律 good [S1/Std3] := 险差即熵\n律 bad [S1/0ax] := False\n", encoding="utf-8")
            data = json.loads((RUNTIME / "guarded_alignment/prc_import_manifest.json").read_text(encoding="utf-8"))
            entry = next(e for e in data["entries"] if e["id"] == "dv_gap_eq_kl")
            manifest = Path(td) / "manifest.json"
            for forged in ("PROVED", "REFUTED", "WITNESS_FOUND"):
                entry["unsupported_backend_reasons"]["target_b"] = forged
                manifest.write_text(json.dumps(data), encoding="utf-8")
                for selection in (("--sub", "bad"), ()):
                    with self.subTest(forged=forged, selection=selection):
                        report = self.surface_report("refute", source, "--manifest", manifest, *selection, code=4)
                        self.assertEqual(report["verdict"], "REJECTED_TAMPER:FORGED_CERTIFICATION", report)

    def test_surface_monitor_and_run_select_the_named_monitor(self):
        monitors = ("monitor good [S2] { horizon_T = 1 } := True",
                    "monitor bad [S2] { horizon_T = 2 } := False")
        with tempfile.TemporaryDirectory() as td:
            source, trace = Path(td) / "monitors.wen", Path(td) / "trace.json"
            trace.write_text("[{}]", encoding="utf-8")
            for order in (monitors, monitors[::-1]):
                source.write_text("\n".join(("sys S [S1/0ax]", *order)), encoding="utf-8")
                for target in ("good", "bad"):
                    with self.subTest(order=order, target=target):
                        parsed = self.surface_report("parse", source, "--format", "bundle", "--stage", "run",
                                                     "--sub", target, code=0)
                        q = parsed["bundle"]["query"]
                        self.assertEqual((q["monitor_id"], q["run_id"]), (target, target))
                        monitored = self.surface_report("monitor", source, "--sub", target, code=4)
                        self.assertEqual((monitored["verdict"], monitored["monitor_id"], monitored["reason"]),
                                         ("UNMONITORED", target, "Missing observation map"))
                        replay = self.surface_report("run", source, "--trace", trace, "--sub", target, code=2)
                        self.assertEqual(replay["reason"], "graph requires a nonempty state carrier")
                        for report in (monitored, replay):
                            self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
                for cmd in ("monitor", "run"):
                    for selection in ((), ("--sub", "absent"), ("--sub", "S")):
                        with self.subTest(command=cmd, order=order, selection=selection):
                            result = self.surface_report(cmd, source, *selection, code=2)
                            self.assertEqual(result["verdict"], "INVALID_INPUT", result)
                            self.assertIn("target", result["reason"].lower())
                            self.assertEqual(result["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_trace_with_null_query(self):
        with tempfile.TemporaryDirectory() as td:
            target, trace = Path(td) / "case.json", Path(td) / "trace.json"
            for command, family, subcase in (("monitor", "g13", "G13.b_monitor_prefix"),
                                             ("run", "g17", "G17.b_run_replay")):
                with self.subTest(command=command):
                    raw = json.loads((CASES / f"{family}.json").read_text(encoding="utf-8"))["subcases"][subcase]
                    monitor = next(d for d in raw["declarations"] if d["kind"] == "run_monitor")
                    trace.write_text(json.dumps(monitor.pop("trajectory")), encoding="utf-8")
                    target.write_text(json.dumps({**raw, "query": None}), encoding="utf-8")
                    flags = ["--trace", trace, "--no-verify-lean", "--json"]
                    result = json.loads(self.daoli(command, target, *flags, code=raw["expected_exit_code"]))
                    self.assertEqual(result["verdict"], raw["expected_verdict"])
                    self.assertEqual(result["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
                    target.write_text(json.dumps({**raw, "query": []}), encoding="utf-8")
                    invalid = json.loads(self.daoli(command, target, *flags, code=2))
                    self.assertEqual(invalid["reason"], "query must be a mapping")
                    self.assertEqual(invalid["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_surface_cli_parse_roundtrip_lower_and_trace_tamper(self):
        # 1. parse / roundtrip CLI subcommands help and execution
        for cmd in ("parse", "roundtrip"):
            with self.subTest(cmd=cmd):
                self.assertIn("--surface", self.daoli(cmd, "--help"))

        wen_src = (
            "系 S [S1/0ax] { scale = natOrderedScale }\n"
            "律 dv [S1/Std3] { ref = dv_gap_eq_kl } := "
            "前[IsFullSupportPrior(S, pi); IsSimplexDist(S, q); 0 < theta] "
            "⊩ (riskSensitiveValue(S, pi, ell, theta) = dvObjective(S, pi, ell, theta, q))\n"
        )
        bad_wen = (
            "系 S [S1/0ax] { scale = natOrderedScale; extra_scales = [natEqScale] }\n"
            "律 bad [S1/0ax] := 0 ≤ 1\n"
        )
        with tempfile.TemporaryDirectory() as td:
            wen_path = Path(td) / "dv.wen"
            wen_path.write_text(wen_src, encoding="utf-8")
            parsed = json.loads(self.daoli("parse", wen_path, "--json", code=0))
            self.assertEqual(parsed["verdict"], "PASSED_TYPECHECK")
            self.assertIn("律 dv", parsed["wen"])
            self.assertIn("law dv", parsed["ascii"])

            rt = json.loads(self.daoli("roundtrip", wen_path, "--json", code=0))
            self.assertEqual(rt["verdict"], "PASSED_TYPECHECK")
            self.assertTrue(rt["ascii_eq"])
            self.assertTrue(rt["alpha_wen"])
            self.assertTrue(rt["alpha_ascii"])

            # Auto-detect .wen on refute for noncomputable manifest entry -> UNBOUNDED_DELEGATE_TO_LEAN (exit 0)
            refute_surf = json.loads(self.daoli("refute", wen_path, "--no-verify-lean", "--smt", "off", "--json", code=0))
            self.assertEqual(refute_surf["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN")

            # The authored equality omits the divergence term in the referenced theorem.
            compile_surf = json.loads(self.daoli("compile", wen_path, "--no-verify-lean", "--json", code=4))
            self.assertEqual(compile_surf["verdict"], "COMPILE_ERROR:MISSING_PREMISE")
            self.assertIn("conclusion_mismatch", [p["role"] for p in compile_surf["missing_premises"]])

            # Non-.wen extension with --surface and source-mapped diagnostic on PR3 scale ambiguity (exit 4)
            txt_path = Path(td) / "ambig.txt"
            txt_path.write_text(bad_wen, encoding="utf-8")
            diag_rep = json.loads(self.daoli("parse", txt_path, "--surface", "--json", code=4))
            self.assertEqual(diag_rep["verdict"], "COMPILE_ERROR:SCALE_AMBIGUITY")
            self.assertEqual(diag_rep["line"], 2)
            self.assertGreaterEqual(diag_rep["col"], 1)
            self.assertIn("end_line", diag_rep)
            self.assertIn("channel", diag_rep)
            self.assertIn("offending_token", diag_rep)

            # 2. --trace outer/nested forged overall_certification rejected immediately (exit 4)
            mon_case = json.loads((CASES / "g13.json").read_text())["subcases"]["G13.b_monitor_prefix"]
            mon_path = Path(td) / "mon.json"
            mon_path.write_text(json.dumps(mon_case), encoding="utf-8")
            forged_trace_path = Path(td) / "forged_trace.json"
            forged_trace_path.write_text(
                json.dumps({
                    "overall_certification": "CERTIFIED_SAFE",
                    "trajectory": [{"obs": 0}, {"obs": 0}],
                }),
                encoding="utf-8",
            )
            tamper_rep = json.loads(
                self.daoli("monitor", mon_path, "--trace", forged_trace_path, "--json", code=4)
            )
            self.assertEqual(tamper_rep["verdict"], "REJECTED_TAMPER:FORGED_CERTIFICATION")
            self.assertEqual(tamper_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

            # 3. Early-exit CLI errors on run/monitor attach overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS
            for cmd in ("run", "monitor"):
                err_absent = json.loads(self.daoli(cmd, CASES / "absent.json", "--json", code=2))
                self.assertEqual(err_absent["verdict"], "INVALID_INPUT")
                self.assertEqual(err_absent["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

            dup_case = {
                "stage": "run",
                "declarations": [
                    {"kind": "sys", "id": "Dup", "carrier": {"kind": "Fin", "n": 2}},
                    {"kind": "sys", "id": "Dup", "carrier": {"kind": "Fin", "n": 2}},
                ],
                "query": {"kind": "modal", "system_id": "Dup"},
            }
            dup_path = Path(td) / "dup.json"
            dup_path.write_text(json.dumps(dup_case), encoding="utf-8")
            dup_rep = json.loads(self.daoli("run", dup_path, "--json", code=4))
            self.assertEqual(dup_rep["verdict"], "COMPILE_ERROR:SCOPE_COLLISION")
            self.assertEqual(dup_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
