"""Public CLI routing, process status, and source tree invariants."""

import ast
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

try:
    from . import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean


RUNTIME = Path(__file__).resolve().parents[1]
ROOT = RUNTIME.parents[1]
PACKAGE = RUNTIME / "guarded_alignment"
DAOLI = [ROOT / "tools" / "daoli.py"]
MODULE = ["-m", "guarded_alignment"]
GLYPHS = ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"


def family(key):
    return ROOT / "daoli" / "prc_cases" / (key.partition(".")[0].lower() + ".json")


class TestPrcCLI(unittest.TestCase):
    def command(self, entry, args, code, env=None):
        proc = subprocess.run([sys.executable, "-B", "-O", *entry, *args, "--json"], cwd=RUNTIME,
                              text=True, capture_output=True, timeout=180, env=env)
        self.assertEqual(proc.returncode, code, proc.stderr + proc.stdout)
        return json.loads(proc.stdout)

    def test_daoli_commands_and_status(self):
        skip_lean = should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=ROOT)
        for cmd, key, flags, code, verdict in (
            ("refute", "G07.a_clock_refute", ["--verify-lean", "--smt", "off"], 3, "REFUTED"),
            ("refute", "G01.a_orthodox", ["--no-verify-lean", "--smt", "off"], 0, "WITNESS_FOUND"),
            ("run", "G17.b_run_replay", [], 3, "OBSTRUCTED"),
            ("monitor", "G13.b_monitor_prefix", [], 0, "UNDECIDED"),
            ("monitor", "G11.a_no_obs", [], 4, "UNMONITORED"),
            ("refute", "G01.unknown", [], 2, "INVALID_INPUT"),
        ):
            with self.subTest(cmd=cmd, key=key):
                eff_flags = (
                    ["--no-verify-lean" if f == "--verify-lean" else f for f in flags]
                    if skip_lean and "--verify-lean" in flags
                    else flags
                )
                report = self.command(DAOLI, [cmd, family(key), "--sub", key, *eff_flags], code)
                self.assertEqual((report["exit_code"], report["verdict"]), (code, verdict))
                if not skip_lean and "--verify-lean" in flags:
                    self.assertTrue(report["lean_verification"]["verified"])
                if cmd == "run":
                    self.assertEqual((report["storage_after"], report["bound_R"]), (3, 2))

    def test_package_parse_bundle_selects_surface_declaration(self):
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "choices.wen"
            source.write_text("law first := False\nlaw second := True\n", encoding="utf-8")
            args = ["parse", source, "--format", "bundle", "--stage", "refute", "--no-verify-lean", "--sub"]
            for target in ("first", "second"):
                parsed = self.command(MODULE, [*args, target], 0)
                self.assertEqual(parsed["bundle"]["query"]["law_id"], target)
            unknown = self.command(MODULE, [*args, "absent"], 2)
            self.assertEqual(unknown["verdict"], "INVALID_INPUT")

    def test_verifier_failure_and_explicit_opt_out(self):
        key = "G07.a_clock_refute"
        args = ["refute", family(key), "--sub", key, "--smt", "off"]
        with tempfile.TemporaryDirectory() as empty:
            env = {**os.environ, "PATH": empty}
            failed = self.command(DAOLI, [*args, "--verify-lean"], 1, env)
            self.assertEqual((failed["exit_code"], failed["verdict"]), (1, "LEAN_VERIFICATION_FAILED"))
            plain = self.command(DAOLI, [*args, "--no-verify-lean"], 3, env)
            self.assertEqual(plain["verdict"], "REFUTED")
            self.assertNotIn("lean_verification", plain)

    def test_daoli_cli_exit_code_1_on_missing_lean_anchor(self):
        from guarded_alignment.structural_cases import get_structural_case

        spec = json.loads(json.dumps(get_structural_case("ai_rlhf_self_refit_judge")))
        spec["lean_anchors"] = ["Becoming.Kernel.Modal.nonexistent_anchor_for_cli_exit1"]
        with tempfile.TemporaryDirectory() as td:
            spec_path = Path(td) / "tampered_anchor.json"
            spec_path.write_text(json.dumps(spec), encoding="utf-8")
            report = self.command(DAOLI, ["check", str(spec_path), "--verify-lean"], 1)
            self.assertEqual(
                report["lean_anchor_verification"]["missing"],
                ["Becoming.Kernel.Modal.nonexistent_anchor_for_cli_exit1"],
            )

    def test_package_cli_builtin_and_prc_routes(self):
        self.assertEqual(self.command(MODULE, ["run", "guarded_bc_upgrade"], 0)["verdict"], "GUARDED")
        for cmd, key, code, verdict in (
            ("refute", "G07.a_clock_refute", 3, "REFUTED"),
            ("monitor", "G13.b_monitor_prefix", 0, "UNDECIDED"),
            ("run", "G17.b_run_replay", 3, "OBSTRUCTED"),
        ):
            with self.subTest(cmd=cmd):
                args = [cmd, family(key), "--sub", key, "--no-verify-lean", "--smt", "off"]
                report = self.command(MODULE, args, code)
                self.assertEqual((report["exit_code"], report["verdict"]), (code, verdict))


class TestPrcHygiene(unittest.TestCase):
    def test_production_checks_survive_optimization(self):
        files = sorted(PACKAGE.glob("*.py"))
        self.assertIn(PACKAGE / "prc_ir.py", files)
        for path in files:
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

    def test_glyph_vocabulary_intact(self):
        data = json.loads(GLYPHS.read_text(encoding="utf-8"))
        formal = {row["char"] for row in data["roots"] + data["derived"]}
        substrate = {ch for text in data["lexical_substrate"].values() for ch in text}
        self.assertEqual(formal & substrate, set())
        self.assertIn("如", data["lexical_substrate"].get("unmapped_yet", ""))
        self.assertGreaterEqual(len(formal | substrate), 400)
        for name in ("zh_grammar_golden_v1.json", "prc_v3_adt_schema.json", "cgg_golden_v1.json"):
            self.assertTrue((ROOT / "daoli" / name).is_file(), f"Missing canonical {name}")

    def test_unified_wen_fiber_disjoint_18_heads(self):
        if str(ROOT) not in sys.path:
            sys.path.insert(0, str(ROOT))
        from daoli import unified_wen
        res = unified_wen.verify_fiber_context_disjoint()
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["collisions"], [])
        wen_tokens = {e.wen for e in unified_wen.UNIFIED_WEN_1_0_KEYWORDS}
        self.assertTrue(set(unified_wen.UNIFIED_WEN_18_HEADS).issubset(wen_tokens))
        self.assertEqual(unified_wen.decode_symbol_in_fiber("如", "DeclHead")["status"], "unmapped_yet")
        self.assertEqual(unified_wen.decode_symbol_in_fiber("东西", "ExprHead")["status"], "idiom_drift")
        self.assertIsNone(unified_wen.wall3_stratum_join_isolated("U", "S1"))

        for rel in (
            "zh_grammar.py",
            "unified_wen.py",
            "unified_compiler.py",
            "prc_ir.py",
            "prc_surface.py",
        ):
            p = ROOT / "daoli" / rel
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
            self.assertEqual([n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], rel)
