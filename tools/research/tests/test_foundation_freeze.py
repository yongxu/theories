"""Unit tests for the Lean Foundation v1 Freeze verifier (`check_foundation_freeze.py`).

Runs cleanly under `python3 -B -O -m unittest tools/research/tests/test_foundation_freeze.py -v`
and verifies `-O` safety, live baseline invariants, strict post-surgery gating, and tamper detection.
"""
from __future__ import annotations

import ast
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO = Path(__file__).resolve().parents[3]
CHECKER_PATH = REPO / "tools/research/check_foundation_freeze.py"
SPEC_PATH = REPO / "_process/FOUNDATION-FREEZE-v1.json"

from tools.research import check_foundation_freeze as cff  # noqa: E402


def _write_json(path: Path, payload: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def _write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _build_synthetic_repo(root: Path, *, post_surgery_clean: bool = True) -> dict:
    """Build a minimal self-contained repo mirroring the Foundation v1 Freeze contract."""
    spec = copy.deepcopy(json.loads(SPEC_PATH.read_text(encoding="utf-8")))
    _write_json(root / "_process/FOUNDATION-FREEZE-v1.json", spec)
    _write_text(
        root / "_process/FOUNDATION-FREEZE-v1.md",
        "# Lean Foundation v1 Freeze Charter\n\n*AI-written synthetic test charter.*\n",
    )

    # Tier A: core becoming-verification.json
    bar1 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_1_six_seam_loop")
    req_core = list(bar1["required_core_modules"])
    market_names = {} if post_surgery_clean else {"Becoming.Coverage.charge": ["charge"]}
    verif = {
        "status": "passed",
        "utc": "20261125T073030.514409Z",
        "toolchain": "leanprover/lean4:v4.29.1",
        "retained_run": "becoming-checks/20261125T073030.514409Z",
        "core_compiles_from_prelude": True,
        "core_modules": req_core,
        "core_closure": req_core,
        "market_names": market_names,
        "modules": [
            {
                "module": mod,
                "spine": True,
                "layer": "core",
                "theorems": 10,
                "declarations": [{"kind": "theorem", "name": f"{mod}.ok"}],
                "axiom_dependencies": {f"{mod}.ok": []},
            }
            for mod in req_core
        ],
    }
    _write_json(root / spec["paths"]["core_verification"], verif)

    # Tier B: 18 fresh periphery modules
    lean_root = (root / spec["paths"]["periphery_manifest"]).parent
    periph_entries = []
    for i in range(18):
        mod = f"PeriphMod{i:02d}"
        src_rel = f"periph_{i:02d}/{mod}.lean"
        rec_rel = f"periph_{i:02d}/{mod.lower()}-verification.json"
        src_body = f"-- {mod}\ntheorem ok_{i} : True := trivial\n"
        _write_text(lean_root / src_rel, src_body)
        _write_json(
            lean_root / rec_rel,
            {
                "status": "passed",
                "utc": "20261125T073623.607880Z",
                "source_paths": {mod: src_rel},
                "source_sha256": {mod: _sha256(src_body)},
            },
        )
        periph_entries.append(
            {
                "module": mod,
                "region": "knowing",
                "toolchain": "leanprover/lean4:v4.30.0-rc2" if i < 16 else "leanprover/lean4:v4.29.1",
                "mathlib": i < 16,
                "source": src_rel,
                "receipt": rec_rel,
                "checker": f"periph_{i:02d}/check.py",
                "record": f"rec-{i:02d}",
            }
        )
    _write_json(root / spec["paths"]["periphery_manifest"], {"version": 1, "modules": periph_entries})

    # Completion COVERAGE.json & COMPLETION.md
    _write_json(
        root / spec["paths"]["coverage_json"],
        {
            "rows": [
                {
                    "id": "alignment",
                    "axis": "domain",
                    "name": "Alignment",
                    "records": ["six-seam-alignment-loop"],
                    "declarations": ["Becoming.SeamLoop.seamLoop_metaethical_firewall"],
                    "status": "proved",
                    "open_items": [4],
                }
            ]
        },
    )
    comp_lines = [
        "# The completion criterion, run",
        "",
        "| | Criterion | Met | Findings |",
        "|---|---|---|---:|",
        "| K1 | Coverage | yes | 0 |",
        "| K2 | Unity | yes | 0 |",
        "| K3 | Premises | yes | 0 |",
        "| K4 | Representation | yes | 0 |",
        "| K5 | Enclosure | yes | 0 |",
        "| K6 | The ethics chain | yes | 0 |",
        "| K7 | Open register | yes | 0 |",
    ]
    _write_text(root / spec["paths"]["completion_md"], "\n".join(comp_lines) + "\n")

    # Flagship & surgery-tracked Lean files (with doc comments mentioning `0` `sorry` to test comment stripping)
    bar2 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_2_subtraction_honesty_surgery")
    for rel in set(spec["flagship_lean_files"]) | set(bar2["surgery_tracked_lean_files"]):
        extra = ""
        if rel.endswith("EndogenousDetectionRace.lean") and post_surgery_clean:
            extra = "\n-- Part C: endogenous discovery\ntheorem partC_endogenousDiscovery : True := trivial\n"
        if rel.endswith("MasterSpine.lean") and not post_surgery_clean:
            extra = "\ndef hollowCheck : Prop := (fun _ : Unit => True) ()\n"
        body = (
            "/-! Module note: `0` `sorry`, `0` `admit`, `0` `native_decide`. -/\n"
            "-- inline comment: sorry admit native_decide\n"
            "theorem clean_witness : True := trivial\n"
            + extra
        )
        _write_text(root / rel, body)

    return spec


class FoundationFreezeVerifierTest(unittest.TestCase):
    def test_no_assert_statements_in_checker_for_dash_O_safety(self) -> None:
        tree = ast.parse(CHECKER_PATH.read_text(encoding="utf-8"), filename=str(CHECKER_PATH))
        assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(assert_lines, [], f"assert statements found in checker: {assert_lines}")

    def test_live_repo_default_mode_passes_and_reports_pre_surgery_gaps(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(CHECKER_PATH)],
            cwd=REPO,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.assertEqual(proc.returncode, 0, f"stderr={proc.stderr}\nstdout={proc.stdout}")
        report = json.loads(proc.stdout)
        self.assertTrue(report["ok"])
        self.assertTrue(report["base_invariants_ok"])
        self.assertFalse(report["post_surgery_ready"])
        self.assertEqual(report["base_errors"], [])
        self.assertEqual(report["tier_a_core"]["nonempty_authored_axioms_count"], 0)
        self.assertTrue(report["tier_a_core"]["core_compiles_from_prelude"])
        self.assertEqual(report["tier_b_periphery"]["total"], 18)
        self.assertEqual(report["tier_b_periphery"]["stale_count"], 0)
        self.assertEqual(report["open_frontier"]["ranked_open_items_missing"], [])
        self.assertEqual(report["open_frontier"]["missing_buckets"], [])
        self.assertEqual(report["flagship_scan"]["forbidden_hits_total"], 0)
        self.assertGreater(report["flagship_scan"]["hollow_firewall_hits_total"], 0)
        self.assertFalse(report["flagship_scan"]["part_c_promoted"])

    def test_live_repo_strict_post_surgery_exits_one_on_current_debt(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(CHECKER_PATH), "--strict-post-surgery"],
            cwd=REPO,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.assertEqual(proc.returncode, 1, proc.stdout)
        report = json.loads(proc.stdout)
        self.assertFalse(report["ok"])
        self.assertTrue(report["base_invariants_ok"])
        self.assertFalse(report["post_surgery_ready"])
        self.assertTrue(any("hollow firewall" in gap for gap in report["post_surgery_gaps"]))
        self.assertTrue(any("Part C" in gap for gap in report["post_surgery_gaps"]))

    def test_tamper_nonempty_core_axiom_and_prelude_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-core-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["modules"][0]["axiom_dependencies"]["Becoming.SeamLoop.ok"] = ["Classical.choice"]
            _write_json(verif_path, verif)

            report = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(report["ok"])
            self.assertFalse(report["base_invariants_ok"])
            self.assertEqual(report["tier_a_core"]["nonempty_authored_axioms_count"], 1)
            self.assertTrue(any("nonempty authored axiom" in e for e in report["base_errors"]))

            # Restore axioms, tamper core_compiles_from_prelude -> False
            verif["modules"][0]["axiom_dependencies"]["Becoming.SeamLoop.ok"] = []
            verif["core_compiles_from_prelude"] = False
            _write_json(verif_path, verif)
            report2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(report2["ok"])
            self.assertTrue(any("core_compiles_from_prelude" in e for e in report2["base_errors"]))

    def test_tamper_stale_periphery_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-periph-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            lean_root = (root / spec["paths"]["periphery_manifest"]).parent
            target_lean = lean_root / "periph_03/PeriphMod03.lean"
            target_lean.write_text(target_lean.read_text(encoding="utf-8") + "\n-- tampered\n", encoding="utf-8")

            report = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(report["ok"])
            self.assertFalse(report["base_invariants_ok"])
            self.assertEqual(report["tier_b_periphery"]["stale_count"], 1)
            self.assertIn("PeriphMod03", report["tier_b_periphery"]["stale"])

    def test_tamper_missing_open_item_or_bucket_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-bucket-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            spec_path = root / "_process/FOUNDATION-FREEZE-v1.json"

            # Remove ranked item 12
            bad1 = copy.deepcopy(spec)
            del bad1["open_frontier"]["ranked_open_items_mapping"]["12"]
            _write_json(spec_path, bad1)
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["ok"])
            self.assertIn(12, rep1["open_frontier"]["ranked_open_items_missing"])

            # Remove required bucket empirical_crack_maintenance_channel
            bad2 = copy.deepcopy(spec)
            del bad2["open_frontier"]["buckets"]["empirical_crack_maintenance_channel"]
            _write_json(spec_path, bad2)
            rep2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep2["ok"])
            self.assertIn("empirical_crack_maintenance_channel", rep2["open_frontier"]["missing_buckets"])

    def test_tamper_sorry_admit_native_decide_injection_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-sorry-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            target = root / spec["flagship_lean_files"][1]  # SeamLoop.lean
            orig = target.read_text(encoding="utf-8")

            for token in ("sorry", "admit", "native_decide"):
                _write_text(target, orig + f"\ntheorem injected_{token} : True := by {token}\n")
                report = cff.evaluate_freeze(root, strict_post_surgery=False)
                self.assertFalse(report["ok"], f"failed to reject injected {token}")
                self.assertGreaterEqual(report["flagship_scan"]["forbidden_hits_total"], 1)
                self.assertTrue(any(token in err for err in report["base_errors"]))

    def test_strict_post_surgery_clean_pass_and_hollow_firewall_catch(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-strict-test-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)

            # Clean synthetic repo passes BOTH default and --strict-post-surgery via CLI under -O
            proc_ok = subprocess.run(
                [sys.executable, "-B", "-O", str(CHECKER_PATH), "--repo-root", str(root), "--strict-post-surgery"],
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stdout)
            rep_ok = json.loads(proc_ok.stdout)
            self.assertTrue(rep_ok["ok"])
            self.assertTrue(rep_ok["post_surgery_ready"])
            self.assertEqual(rep_ok["post_surgery_gaps"], [])

            # Inject hollow `fun _ : Unit => True` into MasterSpine.lean
            ms_path = root / spec["flagship_lean_files"][0]
            ms_path.write_text(
                ms_path.read_text(encoding="utf-8")
                + "\ntheorem hollow_fw : (fun _ : Unit => True) () := trivial\n",
                encoding="utf-8",
            )

            # Default mode exits 0 with post_surgery_ready == False
            proc_def = subprocess.run(
                [sys.executable, "-B", "-O", str(CHECKER_PATH), "--repo-root", str(root)],
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            self.assertEqual(proc_def.returncode, 0, proc_def.stdout)
            rep_def = json.loads(proc_def.stdout)
            self.assertTrue(rep_def["base_invariants_ok"])
            self.assertFalse(rep_def["post_surgery_ready"])
            self.assertEqual(rep_def["flagship_scan"]["hollow_firewall_hits_total"], 1)

            # --strict-post-surgery exits 1 catching the hollow firewall
            proc_strict = subprocess.run(
                [sys.executable, "-B", "-O", str(CHECKER_PATH), "--repo-root", str(root), "--strict-post-surgery"],
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            self.assertEqual(proc_strict.returncode, 1, proc_strict.stdout)
            rep_strict = json.loads(proc_strict.stdout)
            self.assertFalse(rep_strict["ok"])
            self.assertTrue(any("hollow firewall" in gap for gap in rep_strict["post_surgery_gaps"]))


if __name__ == "__main__":
    unittest.main()
