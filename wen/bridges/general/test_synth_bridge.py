#!/usr/bin/env python3
"""Tests for the Declarative General Bridge Synthesizer (`synth_bridge.py`).

Stdlib-only and safe under `python3 -B -O` (no `assert` statements for checks).

Covers:
  1. `synth_bridge.py --all --check` byte-for-byte reproducibility against committed `.lean` files.
  2. Schema & hygiene checks on all committed specs (no override fields, compact line counts).
  3. Clean Lean compilation (`-DwarningAsError=true`), `Guard.run` pass, bidirectional check,
     and strictly `#[]` axioms on every synthesized bridge (reusing compiled `GeneralCorpus.olean`
     and `Common.olean` inside a single temp directory).
  4. Adversarial anti-cheating tests: temporary specs whose `Iff` / `conclusionGlue` tries to
     invoke either the target Dao theorem or the target Wen theorem MUST fail Lean compilation
     because `WenBridges.General.Guard.run` rejects the forbidden theorem reachability.
  5. Clean failure (non-zero exit) on malformed specs (missing required field, unknown pattern,
     non-existent cone/law).
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import synth_bridge  # noqa: E402
import verify_general_bridges as vgb  # noqa: E402


SYNTH_SCRIPT = HERE / "synth_bridge.py"
SPECS_DIR = HERE / "specs"
FORBIDDEN_OVERRIDE_KEYS = ("conclusion_iff_proof_override", "conclusion_glue_override")


def _run_lean_module(
    formal: Path,
    lean_bin: str,
    base_lean_path: str,
    root: Path,
    module: str,
    report_dir: Path,
) -> subprocess.CompletedProcess[str]:
    src = root / Path(*module.split(".")).with_suffix(".lean")
    olean = src.with_suffix(".olean")
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS", "1")
    parts = [str(root)]
    if base_lean_path:
        parts.append(base_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(parts)
    env["WEN_GENERAL_BRIDGES_REPORT_DIR"] = str(report_dir)
    cmd = [lean_bin, "-DwarningAsError=true", "-R", str(root), "-o", str(olean), str(src)]
    return subprocess.run(cmd, cwd=formal, env=env, capture_output=True, text=True)


class SynthBridgeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.formal = vgb.find_formal(None)
        if not vgb.built(cls.formal):
            raise RuntimeError(f"no compiled Dao library under {cls.formal}")
        cls.toolchain = (cls.formal / "lean-toolchain").read_text(encoding="utf-8").strip()
        cls.lean_bin, cls.base_lean_path = vgb.lean_env(cls.formal, cls.toolchain)
        cls.tmp = Path(tempfile.mkdtemp(prefix="test-synth-bridge-"))
        cls.root = cls.tmp / "root"
        cls.pkg = cls.root / "WenBridges" / "General"
        (cls.pkg / "Export").mkdir(parents=True)
        cls.reports = cls.tmp / "reports"
        cls.reports.mkdir()
        shutil.copyfile(vgb.EXPORT, cls.pkg / "Export" / "GeneralCorpus.lean")
        shutil.copyfile(HERE / "Common.lean", cls.pkg / "Common.lean")

        r1 = _run_lean_module(
            cls.formal, cls.lean_bin, cls.base_lean_path, cls.root,
            "WenBridges.General.Export.GeneralCorpus", cls.reports,
        )
        if r1.returncode != 0:
            raise RuntimeError("failed to compile GeneralCorpus:\n" + r1.stdout + r1.stderr)
        r2 = _run_lean_module(
            cls.formal, cls.lean_bin, cls.base_lean_path, cls.root,
            "WenBridges.General.Common", cls.reports,
        )
        if r2.returncode != 0:
            raise RuntimeError("failed to compile Common:\n" + r2.stdout + r2.stderr)

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_01_all_check_byte_identical(self) -> None:
        r = subprocess.run(
            [sys.executable, "-B", "-O", str(SYNTH_SCRIPT), "--all", "--check"],
            cwd=REPO, capture_output=True, text=True,
        )
        self.assertEqual(r.returncode, 0, msg=r.stdout + r.stderr)
        self.assertIn("OK:", r.stdout)

    def test_02_committed_specs_hygiene(self) -> None:
        specs = sorted(SPECS_DIR.glob("*.json"))
        self.assertGreaterEqual(len(specs), 3)
        seen_ids: set[str] = set()
        seen_modules: set[str] = set()
        for sp in specs:
            lines = sp.read_text(encoding="utf-8").splitlines()
            self.assertLessEqual(len(lines), 40, msg=f"{sp.name} exceeds 40 lines ({len(lines)})")
            data = json.loads(sp.read_text(encoding="utf-8"))
            self.assertEqual(data.get("schema"), "wen-bridge-spec/v1")
            for key in FORBIDDEN_OVERRIDE_KEYS:
                self.assertNotIn(key, data, msg=f"committed spec {sp.name} must not set {key}")
            self.assertNotIn(data["id"], seen_ids)
            self.assertNotIn(data["module"], seen_modules)
            seen_ids.add(data["id"])
            seen_modules.add(data["module"])

    def test_03_synthesized_bridges_compile_guard_and_zero_axioms(self) -> None:
        specs = sorted(SPECS_DIR.glob("*.json"))
        for sp in specs:
            data = synth_bridge.load_spec(sp)
            mod = data["module"]
            src = HERE / f"{mod}.lean"
            self.assertTrue(src.exists(), msg=f"missing generated file {src}")
            shutil.copyfile(src, self.pkg / f"{mod}.lean")
            r = _run_lean_module(
                self.formal, self.lean_bin, self.base_lean_path, self.root,
                f"WenBridges.General.{mod}", self.reports,
            )
            out = r.stdout + r.stderr
            self.assertEqual(r.returncode, 0, msg=f"Lean rejected {mod}:\n{out[-4000:]}")
            self.assertIsNone(
                re.search(r"(^|:\d+:\d+: )(error|warning)", out, re.M),
                msg=f"unexpected warning/error in {mod}:\n{out[-4000:]}",
            )
            self.assertIn(f"general bridge {data['id']}: guard passed", out)
            self.assertIn("direction both", out)
            dirty = re.findall(r"^'([^']+)' depends on axioms: (.*)$", out, re.M)
            self.assertEqual(dirty, [], msg=f"{mod} has dirty axioms: {dirty}")
            clean = re.findall(r"^'([^']+)' does not depend on any axioms$", out, re.M)
            self.assertGreaterEqual(len(clean), 4, msg=f"{mod} missing #print axioms output")
            rp = self.reports / f"{data['id']}.json"
            self.assertTrue(rp.exists(), msg=f"missing guard JSON report for {data['id']}")
            rec = json.loads(rp.read_text(encoding="utf-8"))
            self.assertTrue(rec["guard"]["statements_match_theorem_types"])
            self.assertTrue(rec["guard"]["entries_match_both_telescopes"])
            self.assertTrue(rec["guard"]["glue_types_match_substitution_and_entries"])
            self.assertTrue(rec["guard"]["conclusion_glue_uses_dao_conclusion"])
            self.assertTrue(rec["guard"]["glue_reaches_no_outside_theorem"])
            self.assertTrue(rec["guard"]["bidirectional_dao_from_wen_checked"])
            for ax_rec in rec["axioms"]:
                self.assertEqual(ax_rec["axioms"], [], msg=f"dirty axiom in report: {ax_rec}")
            rp.unlink()

    def _run_cheating_spec(
        self,
        base_spec_name: str,
        cheat_module: str,
        override_key: str,
        override_expr: str,
        expected_substring: str,
    ) -> None:
        base = json.loads((SPECS_DIR / base_spec_name).read_text(encoding="utf-8"))
        base["id"] = base["id"] + "_cheat_test"
        base["module"] = cheat_module
        base[override_key] = override_expr
        cheat_spec = self.tmp / f"{cheat_module}.json"
        cheat_spec.write_text(json.dumps(base, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        cheat_lean = self.pkg / f"{cheat_module}.lean"

        rs = subprocess.run(
            [sys.executable, "-B", "-O", str(SYNTH_SCRIPT), "--spec", str(cheat_spec), "--out", str(cheat_lean)],
            cwd=REPO, capture_output=True, text=True,
        )
        self.assertEqual(rs.returncode, 0, msg=f"synth_bridge failed to emit cheating test file:\n{rs.stderr}")

        rl = _run_lean_module(
            self.formal, self.lean_bin, self.base_lean_path, self.root,
            f"WenBridges.General.{cheat_module}", self.reports,
        )
        out = rl.stdout + rl.stderr
        self.assertNotEqual(rl.returncode, 0, msg=f"Guard FAILED to reject cheating spec {cheat_module}!\n{out}")
        self.assertIn("general bridge guard:", out, msg=f"Expected Guard.run rejection, got:\n{out[-3000:]}")
        self.assertIn(expected_substring, out, msg=f"Unexpected guard message:\n{out[-3000:]}")

    def test_04_adversarial_cheat_iff_citing_dao_theorem_rejected(self) -> None:
        self._run_cheating_spec(
            "cd_nat_right_cancellative.json",
            "CheatDaoThmBridge",
            "conclusion_iff_proof_override",
            "⟨fun _ => Dao.Core.Dissipation.OrderedScale.natOrderedScaleRightCancellative, "
            "fun _ a b c hLe => DaoliKernelV2Export.le_of_add_le_add_right a b c hLe⟩",
            "Dao.Core.Dissipation.OrderedScale.natOrderedScaleRightCancellative",
        )

    def test_05_adversarial_cheat_iff_citing_wen_theorem_rejected(self) -> None:
        self._run_cheating_spec(
            "cd_nat_right_cancellative.json",
            "CheatWenThmBridge",
            "conclusion_iff_proof_override",
            "⟨fun _ {_ _ c} h => Dao.Core.Kernel.Arithmetic.leOfAddLeAddRight c h, "
            "fun _ => DaoliKernelV2Export.cd_nat_right_cancellative⟩",
            "DaoliKernelV2Export.cd_nat_right_cancellative",
        )

    def test_06_adversarial_cheat_glue_citing_dao_theorem_rejected(self) -> None:
        self._run_cheating_spec(
            "cs_total_refutes_crossed.json",
            "CheatRelGlueBridge",
            "conclusion_glue_override",
            "fun hSafe => let _ := hDao; "
            "falseFromDao ((Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations "
            "live le ((hTotalIff S le).mp hTotal) hCA (notToDao hCnB) hDB (notToDao hDnA)) "
            "(fun x y hxy ctx hx => hSafe x y hxy ctx hx))",
            "Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations",
        )

    def test_07_invalid_specs_fail_cleanly(self) -> None:
        # Missing required field
        bad1 = self.tmp / "bad_missing.json"
        bad1.write_text(json.dumps({"schema": "wen-bridge-spec/v1", "id": "x"}), encoding="utf-8")
        r1 = subprocess.run(
            [sys.executable, "-B", "-O", str(SYNTH_SCRIPT), "--spec", str(bad1)],
            cwd=REPO, capture_output=True, text=True,
        )
        self.assertNotEqual(r1.returncode, 0)
        self.assertIn("missing required field", r1.stderr)

        # Non-existent cone/law (both via CLI validation and directly via parse_cone)
        base = json.loads((SPECS_DIR / "cd_nat_right_cancellative.json").read_text(encoding="utf-8"))
        base["wen"]["name_en"] = "nonexistent_wave5_cone_xyz"
        bad2 = self.tmp / "bad_cone.json"
        bad2.write_text(json.dumps(base), encoding="utf-8")
        r2 = subprocess.run(
            [sys.executable, "-B", "-O", str(SYNTH_SCRIPT), "--spec", str(bad2)],
            cwd=REPO, capture_output=True, text=True,
        )
        self.assertNotEqual(r2.returncode, 0)
        self.assertIn("FAIL:", r2.stderr)
        corpus_text = vgb.EXPORT.read_text(encoding="utf-8")
        with self.assertRaises(synth_bridge.SpecError) as ctx:
            synth_bridge.parse_cone(corpus_text, "nonexistent_wave5_cone_xyz")
        self.assertIn("not found in GeneralCorpus.lean", str(ctx.exception))

        # Unsupported pattern
        base2 = json.loads((SPECS_DIR / "cd_nat_right_cancellative.json").read_text(encoding="utf-8"))
        base2["pattern"] = "magic_auto_cheat"
        bad3 = self.tmp / "bad_pattern.json"
        bad3.write_text(json.dumps(base2), encoding="utf-8")
        r3 = subprocess.run(
            [sys.executable, "-B", "-O", str(SYNTH_SCRIPT), "--spec", str(bad3)],
            cwd=REPO, capture_output=True, text=True,
        )
        self.assertNotEqual(r3.returncode, 0)
        self.assertIn("unsupported pattern", r3.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
