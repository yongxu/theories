"""Exercise the optimized package and the public compiler commands."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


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

    def test_optimized_package(self):
        proc = subprocess.run([sys.executable, "-B", "-O", "-m", "unittest", "discover",
                               "-s", "tests", "-t", ".", "-p", "test_*.py", "-q"],
                              cwd=RUNTIME, text=True, capture_output=True)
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
        pair.update(scale_sort="exactRational", weights=[0.1, 0.2], bound_R=0.3)
        with tempfile.TemporaryDirectory() as path:
            source, output = Path(path) / "single.json", Path(path) / "trace.json"
            source.write_text(json.dumps(case))
            report = json.loads(self.daoli("run", source, "--json", "--trace-out", output, code=3))
            self.assertEqual(json.loads(output.read_text()), report)
            self.assertEqual(report["storage_after"], "2/5")
            self.assertEqual(report["storage_before"], "3/10")
            self.assertEqual(json.loads(self.daoli("run", source, "--trace", output, "--json", code=3)), report)
            pair["allowed"]["guard"] = "none"
            source.write_text(json.dumps(case))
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
            / "daoli-l2"
            / "check_daoli_native.py"
        )
        proc = subprocess.run(
            [sys.executable, "-B", str(check_script), "--check-compiler-target"],
            cwd=ROOT,
            text=True,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
