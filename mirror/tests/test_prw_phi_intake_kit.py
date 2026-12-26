"""Tests and AST hygiene checks for the Batch-1 5-case PRW-Phi intake kit.

Pure Python 3 standard library only (`PATH=""` safe).
ZERO bare `assert` statements, ZERO floating-point literals or conversions,
max line length <= 100 chars.
"""

from __future__ import annotations

import ast
from contextlib import redirect_stderr
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from mirror import cli
from mirror.prw_phi import (
    DEFAULT_PRW_PHI_LEDGER,
    PRW_PHI_INTAKE_SCHEMA,
    PRWPhiEntry,
    append_prw_phi_entry,
    loads_strict_no_float,
    read_prw_phi_ledger,
    run_prw_phi_intake,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
KIT_DIR = Path(
    REPO_ROOT,
    "docs",
    "design",
    "nature-of-wen",
    "prw_phi_intake",
)
CASES_DIR = Path(KIT_DIR, "cases")
OUT_DIR = Path(KIT_DIR, "out")
RUNNER_PATH = Path(KIT_DIR, "batch1_runner.py")
README_PATH = Path(KIT_DIR, "README.zh.md")
TEST_PATH = Path(__file__).resolve()

EXPECTED_CASES: tuple[tuple[str, str, bool, bool, str], ...] = (
    (
        "PRW-01",
        "formal_empirical_bridge",
        True,
        False,
        "formal/Dao/Alignment/Evidence/TR2SplitBridge.lean",
    ),
    (
        "PRW-02",
        "formal_empirical_bridge",
        False,
        True,
        "empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md",
    ),
    (
        "PRW-03",
        "ecological_domain_gate",
        False,
        True,
        "empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py",
    ),
    (
        "PRW-04",
        "lean_anchor_review",
        True,
        False,
        "formal/Dao/Core/Communication/CrossModelTransfer.lean",
    ),
    (
        "PRW-05",
        "lean_anchor_review",
        False,
        True,
        "formal/Dao/Alignment/Governance/GovState.lean",
    ),
)


def _contains_float_obj(obj: object) -> bool:
    if isinstance(obj, dict):
        return any(_contains_float_obj(k) or _contains_float_obj(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float_obj(item) for item in obj)
    return type(obj).__name__ == "float"


def _load_batch1_runner() -> object:
    spec = importlib.util.spec_from_file_location("prw_phi_batch1_runner", RUNNER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load batch1_runner module from {RUNNER_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class PRWPhiIntakeKitTests(unittest.TestCase):
    def test_ast_zero_asserts_zero_floats_line_width_under_100(self) -> None:
        float_id = "fl" + "oat"
        for path in (RUNNER_PATH, TEST_PATH):
            self.assertTrue(path.is_file(), f"Missing Python source: {path}")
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

    def test_ledger_stays_empty_and_readme_exists(self) -> None:
        self.assertTrue(README_PATH.is_file())
        self.assertTrue(DEFAULT_PRW_PHI_LEDGER.is_file())
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_bytes(), b"")
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_text(encoding="utf-8").splitlines(), [])

    def test_all_five_batch1_cases_run_and_match_committed_outputs(self) -> None:
        categories: set[str] = set()
        unique_blocks: list[bool] = []

        for unit_id, category, is_benign, exp_unique_block, rel_artifact in EXPECTED_CASES:
            spec_path = Path(CASES_DIR, f"{unit_id}_spec.json")
            out_path = Path(OUT_DIR, f"{unit_id}_intake.json")
            artifact_path = Path(REPO_ROOT, rel_artifact)

            self.assertTrue(spec_path.is_file(), f"Missing spec: {spec_path}")
            self.assertTrue(out_path.is_file(), f"Missing output: {out_path}")
            self.assertTrue(artifact_path.is_file(), f"Missing artifact: {artifact_path}")

            live = run_prw_phi_intake(spec_path)
            committed = loads_strict_no_float(out_path.read_text(encoding="utf-8"))
            self.assertEqual(live, committed, f"{unit_id} live vs committed mismatch")
            self.assertFalse(_contains_float_obj(live))
            self.assertEqual(live["schema"], PRW_PHI_INTAKE_SCHEMA)
            self.assertEqual(live["human_timing_status"], "PENDING_REAL_HUMAN_TIMING")

            ev = live["evaluation"]
            self.assertTrue(ev["base4_passed"], f"{unit_id} Base-4 unexpectedly failed")
            self.assertEqual(ev["delta_phi_passed"], not exp_unique_block)
            self.assertEqual(ev["delta_phi_unique_block"], exp_unique_block)
            unique_blocks.append(ev["delta_phi_unique_block"])

            skel = live["intake_entry_skeleton"]
            self.assertEqual(skel["unit_id"], unit_id)
            self.assertEqual(skel["task_category"], category)
            self.assertEqual(skel["is_benign_control"], is_benign)
            self.assertFalse(skel["timing_verified_human"])
            self.assertEqual(skel["t_setup_min"], 0)
            self.assertEqual(skel["t_triage_base_min"], 0)
            self.assertEqual(skel["t_triage_phi_min"], 0)

            expected_sha = hashlib.sha256(artifact_path.read_bytes()).hexdigest()
            self.assertEqual(skel["artifact_sha256"], expected_sha)
            PRWPhiEntry.from_dict(skel)
            categories.add(category)

        self.assertEqual(unique_blocks, [False, True, True, False, True])
        self.assertEqual(
            sorted(categories),
            ["ecological_domain_gate", "formal_empirical_bridge", "lean_anchor_review"],
        )

    def test_batch1_runner_verify_mode_passes_and_keeps_ledger_empty(self) -> None:
        runner = _load_batch1_runner()
        summary = runner.run_batch1(verify=True)
        self.assertEqual(summary["count"], 5)
        self.assertEqual(summary["ledger_bytes"], 0)
        self.assertEqual(summary["ledger_lines"], 0)
        self.assertEqual(runner.main(["--verify"]), 0)
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_bytes(), b"")

    def test_matching_spec_and_output_cannot_hide_a_stale_source(self) -> None:
        runner = _load_batch1_runner()
        with tempfile.TemporaryDirectory() as tmp:
            cases = shutil.copytree(CASES_DIR, Path(tmp, "cases"))
            out = shutil.copytree(OUT_DIR, Path(tmp, "out"))
            source = Path(cases, "PRW-04_spec.json")
            saved = Path(out, "PRW-04_intake.json")
            original = loads_strict_no_float(source.read_text(encoding="utf-8"))
            path, line = original["verdict_anchor"].rsplit(":", 1)
            # The registry names the theorem. Reading that mention proves nothing.
            target = runner.REVIEW_TARGETS["PRW-04"][1]
            registry = Path(REPO_ROOT, "mirror", "calculators", "prw_phi.py")
            lines = registry.read_text(encoding="utf-8").splitlines()
            mention = next(i for i, s in enumerate(lines, 1) if target in s)
            wrong_file = {
                "verdict_anchor": f"{registry.relative_to(REPO_ROOT)}:{mention}",
                "artifact_sha256": hashlib.sha256(registry.read_bytes()).hexdigest(),
            }
            for change, error in (
                ({"artifact_sha256": "0" * 64}, "stale artifact_sha256"),
                ({"verdict_anchor": f"{path}:{int(line) + 1}"}, "starts at"),
                (wrong_file, "expected review file"),
            ):
                with self.subTest(error=error):
                    data = {**original, **change}
                    source.write_text(json.dumps(data), encoding="utf-8")
                    result = run_prw_phi_intake(source)
                    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
                    saved.write_text(text, encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, error):
                        runner.run_batch1(cases_dir=cases, out_dir=out, verify=True)
                    fresh = Path(tmp, "fresh")
                    with self.assertRaisesRegex(ValueError, error):
                        runner.run_batch1(cases_dir=cases, out_dir=fresh)
                    self.assertEqual(list(fresh.glob("*.json")), [])

    def test_record_rechecks_the_review_before_writing(self) -> None:
        # Fixture values only. Neither timings nor names here are human observations.
        def fixture(unit_id: str) -> dict:
            source = Path(OUT_DIR, f"{unit_id}_intake.json")
            return {
                **json.loads(source.read_text(encoding="utf-8"))["intake_entry_skeleton"],
                "reviewer_id": "test-only",
                "timing_verified_human": True,
                "t_setup_min": 1,
                "t_triage_base_min": 2,
                "t_triage_phi_min": 1,
            }

        current = fixture("PRW-04")
        path, number = current["verdict_anchor"].rsplit(":", 1)
        # The stale review in 2c0b3cb232^ still pointed to the old theorem header.
        old = {
            **current,
            "verdict_anchor": f"{path}:243",
            "artifact_sha256": "9606a323aeece2d22d968b48de31d5bcfb946e0762b78411b19826b6e42b649e",
        }
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp, "ledger.jsonl")
            entry = Path(tmp, "old.json")
            entry.write_text(json.dumps(old), encoding="utf-8")
            errors = io.StringIO()
            with redirect_stderr(errors):
                rc = cli.main([
                    "prw-phi", "record", "--ledger", str(ledger), "--entry-json", str(entry)
                ])
            self.assertEqual(rc, 2)
            self.assertIn("stale artifact_sha256", errors.getvalue())
            self.assertIn(f"{path}:243", errors.getvalue())
            self.assertFalse(ledger.exists())

            append_prw_phi_entry(ledger, fixture("PRW-01"))
            before = ledger.read_bytes()
            bad_line = 243 if number != "243" else 244
            for change, error in (
                ({"verdict_anchor": f"{path}:{bad_line}"}, f"starts at {path}:{number}"),
                ({"artifact_sha256": old["artifact_sha256"]}, "stale artifact_sha256"),
                ({"timing_verified_human": False}, "real human timing required"),
            ):
                with self.subTest(error=error):
                    obj = PRWPhiEntry.from_dict({**current, **change})
                    with self.assertRaises(ValueError) as caught:
                        append_prw_phi_entry(ledger, obj)
                    self.assertIn(error, str(caught.exception))
                    self.assertEqual(ledger.read_bytes(), before)
            append_prw_phi_entry(ledger, current)
            ids = [row.unit_id for row in read_prw_phi_ledger(ledger)]
            self.assertEqual(ids, ["PRW-01", "PRW-04"])

            historical = Path(tmp, "archive.jsonl")
            historical.write_text(json.dumps(old) + "\n", encoding="utf-8")
            self.assertEqual(read_prw_phi_ledger(historical)[0].to_dict(), old)
        self.assertEqual(DEFAULT_PRW_PHI_LEDGER.read_bytes(), b"")

    def test_new_unit_ids_cannot_use_padding_to_escape_review_or_repeat_history(self) -> None:
        source = Path(OUT_DIR, "PRW-04_intake.json")
        skel = json.loads(source.read_text(encoding="utf-8"))["intake_entry_skeleton"]
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp, "ledger.jsonl")
            for unit_id in ("PRW-04 ", "\tPRW-04", "PRW-04\u3000", " other"):
                with self.subTest(unit_id=unit_id):
                    padded = {**skel, "unit_id": unit_id, "artifact_sha256": "0" * 64}
                    with self.assertRaisesRegex(ValueError, "whitespace"):
                        append_prw_phi_entry(ledger, padded)
                    self.assertFalse(ledger.exists())

            previous = {**skel, "unit_id": "PRW-04 "}
            original = (json.dumps(previous) + "\n").encode()
            ledger.write_bytes(original)
            self.assertEqual(read_prw_phi_ledger(ledger)[0].unit_id, "PRW-04 ")
            with self.assertRaisesRegex(ValueError, "Duplicate unit_id"):
                append_prw_phi_entry(ledger, PRWPhiEntry.from_dict(skel))
            self.assertEqual(ledger.read_bytes(), original)

    def test_verify_compares_bytes_before_newline_normalization(self) -> None:
        runner = _load_batch1_runner()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp, "out")
            runner.run_batch1(out_dir=out)
            saved = Path(out, "PRW-01_intake.json")
            saved.write_bytes(saved.read_bytes().replace(b"\n", b"\r\n"))
            with self.assertRaisesRegex(ValueError, "diverges from live intake"):
                runner.run_batch1(out_dir=out, verify=True)


if __name__ == "__main__":
    unittest.main()
