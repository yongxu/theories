"""Unit tests for the Lean Foundation v1 Freeze verifier (`check_foundation_freeze.py`).

Runs cleanly under `python3 -B -O -m unittest tools/research/tests/test_foundation_freeze.py -v`
and verifies `-O` safety, pre/post-surgery invariant live checks, strict gating, and tamper detection.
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


def _write_json(path: Path, payload: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def _write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _mod_to_rel_path(mod_name: str) -> str:
    return "becoming/" + mod_name.replace(".", "/") + ".lean"


def _build_synthetic_repo(root: Path, *, post_surgery_clean: bool = True) -> dict:
    """Build a minimal self-contained repo mirroring the Foundation v1 Freeze contract."""
    spec = copy.deepcopy(json.loads(SPEC_PATH.read_text(encoding="utf-8")))
    _write_json(root / "_process/FOUNDATION-FREEZE-v1.json", spec)
    _write_text(
        root / "_process/FOUNDATION-FREEZE-v1.md",
        "# Lean Foundation v1 Freeze Charter\n\n*AI-written synthetic test charter.*\n",
    )

    # Minimal 08-METHOD.md with ranked open items 1..12
    ranked_lines = [
        '<a id="open-items-ranked"></a>',
        "### Open items, ranked",
        "",
    ]
    for idx in range(1, 13):
        title = spec["open_frontier"]["ranked_open_items_mapping"][str(idx)]["title"]
        ranked_lines.append(f"{idx}. **{title}** (further proof).")
    ranked_lines.extend(["", '<a id="further-proofs"></a>', ""])
    _write_text(root / spec["paths"]["method_chapter"], "\n".join(ranked_lines))

    # Tier C runtime/replay/tamper files
    bar3 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_3_three_tier_contracts")
    tier_c_cfg = bar3["tier_c"]
    (root / tier_c_cfg["runtime_dir"]).mkdir(parents=True, exist_ok=True)
    (root / tier_c_cfg["evidence_replay_dir"]).mkdir(parents=True, exist_ok=True)
    _write_text(root / tier_c_cfg["recognition_auditor"], "# synthetic auditor\n")
    for suite_rel in tier_c_cfg["tamper_suites"]:
        _write_text(root / suite_rel, "# synthetic tamper suite\n")

    # Flagship & surgery-tracked Lean files (plus any required_core_modules)
    bar1 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_1_six_seam_loop")
    bar2 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_2_subtraction_honesty_surgery")
    req_core = list(bar1["required_core_modules"])

    lean_texts: dict[str, str] = {}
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
        lean_texts[rel] = body

    # Tier A: core becoming-verification.json + matching source_paths / source_sha256
    verif_path = root / spec["paths"]["core_verification"]
    lean_base_dir = verif_path.parent.parent
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    mod_entries = []
    for mod in req_core:
        rel_in_lean = _mod_to_rel_path(mod)
        full_src = lean_base_dir / rel_in_lean
        if not full_src.is_file():
            _write_text(full_src, "-- synthetic core module\ntheorem clean_witness : True := trivial\n")
        src_bytes_text = full_src.read_text(encoding="utf-8")
        source_paths[mod] = rel_in_lean
        source_sha256[mod] = _sha256(src_bytes_text)

        decl_names = [f"{mod}.ok"]
        if mod == "Becoming.EndogenousDetectionRace" and post_surgery_clean:
            decl_names.append("Becoming.EndogenousDetectionRace.partC_endogenousDiscovery")
        mod_entries.append(
            {
                "module": mod,
                "spine": True,
                "layer": "core",
                "kernel_checked": True,
                "theorems": len(decl_names),
                "declarations": [{"kind": "theorem", "name": dn} for dn in decl_names],
                "axiom_dependencies": {dn: [] for dn in decl_names},
            }
        )

    market_names = {} if post_surgery_clean else {"Becoming.Coverage.charge": ["charge"]}
    verif = {
        "status": "passed",
        "utc": "20261125T131745.089463Z",
        "toolchain": "leanprover/lean4:v4.29.1",
        "retained_run": "becoming-checks/20261125T131745.089463Z",
        "core_compiles_from_prelude": True,
        "core_modules": req_core,
        "core_closure": req_core,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "market_names": market_names,
        "modules": mod_entries,
    }
    _write_json(verif_path, verif)

    # Tier B: 18 fresh periphery modules (16 Mathlib + 2 non-Mathlib)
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
                "utc": "20261125T132101.151017Z",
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

    return spec


class FoundationFreezeVerifierTest(unittest.TestCase):
    def test_no_assert_statements_in_checker_for_dash_O_safety(self) -> None:
        tree = ast.parse(CHECKER_PATH.read_text(encoding="utf-8"), filename=str(CHECKER_PATH))
        assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(assert_lines, [], f"assert statements found in checker: {assert_lines}")

    def test_live_repo_default_mode_passes_base_invariants(self) -> None:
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
        self.assertEqual(report["base_errors"], [])
        self.assertEqual(report["tier_a_core"]["nonempty_authored_axioms_count"], 0)
        self.assertEqual(report["tier_a_core"]["stale_source_count"], 0)
        self.assertTrue(report["tier_a_core"]["core_compiles_from_prelude"])
        self.assertEqual(report["tier_a_core"]["remaining_unpinned_market_names"], [])
        self.assertEqual(report["tier_b_periphery"]["total"], 18)
        self.assertEqual(report["tier_b_periphery"]["stale_count"], 0)
        self.assertEqual(report["tier_c"]["missing_paths"], [])
        self.assertEqual(report["open_frontier"]["ranked_open_items_missing"], [])
        self.assertEqual(report["open_frontier"]["missing_buckets"], [])
        self.assertEqual(report["open_frontier"]["unresolved_bucket_entry_ids"], [])
        self.assertEqual(report["flagship_scan"]["forbidden_hits_total"], 0)
        self.assertEqual(report["post_surgery_ready"], len(report["post_surgery_gaps"]) == 0)

    def test_live_repo_strict_mode_consistent_with_post_surgery_ready(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(CHECKER_PATH), "--strict-post-surgery"],
            cwd=REPO,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.assertIn(proc.returncode, (0, 1), proc.stderr)
        report = json.loads(proc.stdout)
        self.assertTrue(report["base_invariants_ok"])
        expected_code = 0 if report["post_surgery_ready"] else 1
        self.assertEqual(proc.returncode, expected_code, proc.stdout)
        self.assertEqual(report["ok"], report["post_surgery_ready"])
        self.assertEqual(bool(report["post_surgery_gaps"]), not report["post_surgery_ready"])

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

            verif["modules"][0]["axiom_dependencies"]["Becoming.SeamLoop.ok"] = []
            verif["core_compiles_from_prelude"] = False
            _write_json(verif_path, verif)
            report2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(report2["ok"])
            self.assertTrue(any("core_compiles_from_prelude" in e for e in report2["base_errors"]))

    def test_tamper_tier_a_incomplete_modules_toolchain_or_stale_hash_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-tier-a-audit-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            orig_verif = json.loads(verif_path.read_text(encoding="utf-8"))

            # Empty module dict [{}] + wrong toolchain
            bad1 = copy.deepcopy(orig_verif)
            bad1["toolchain"] = "leanprover/lean4:v4.0.0"
            bad1["modules"] = [{}]
            _write_json(verif_path, bad1)
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["base_invariants_ok"])
            self.assertTrue(any("toolchain" in e for e in rep1["base_errors"]))
            self.assertTrue(any("missing audited entries" in e for e in rep1["base_errors"]))

            # Missing axiom_dependencies entry for declaration
            bad2 = copy.deepcopy(orig_verif)
            bad2["modules"][0]["axiom_dependencies"] = {}
            _write_json(verif_path, bad2)
            rep2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep2["base_invariants_ok"])
            self.assertTrue(any("incomplete declaration axiom_dependencies" in e for e in rep2["base_errors"]))

            # Stale Tier A .lean source hash
            _write_json(verif_path, orig_verif)
            seam_file = root / spec["flagship_lean_files"][1]
            seam_file.write_text(seam_file.read_text(encoding="utf-8") + "\n-- edited\n", encoding="utf-8")
            rep3 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep3["base_invariants_ok"])
            self.assertGreater(rep3["tier_a_core"]["stale_source_count"], 0)

    def test_tamper_stale_duplicate_or_malformed_periphery_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-periph-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            manifest_path = root / spec["paths"]["periphery_manifest"]
            orig_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            lean_root = manifest_path.parent

            # Stale source hash
            target_lean = lean_root / "periph_03/PeriphMod03.lean"
            orig_text = target_lean.read_text(encoding="utf-8")
            target_lean.write_text(orig_text + "\n-- tampered\n", encoding="utf-8")
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["base_invariants_ok"])
            self.assertEqual(rep1["tier_b_periphery"]["stale_count"], 1)
            target_lean.write_text(orig_text, encoding="utf-8")

            # Receipt root replaced by empty JSON list []
            rec0_path = lean_root / orig_manifest["modules"][0]["receipt"]
            orig_rec0 = rec0_path.read_text(encoding="utf-8")
            _write_json(rec0_path, [])
            rep2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep2["base_invariants_ok"])
            self.assertIn("PeriphMod00", rep2["tier_b_periphery"]["stale"])
            rec0_path.write_text(orig_rec0, encoding="utf-8")

            # 18 duplicate copies of one valid manifest entry
            dup_manifest = copy.deepcopy(orig_manifest)
            dup_manifest["modules"] = [copy.deepcopy(orig_manifest["modules"][0]) for _ in range(18)]
            _write_json(manifest_path, dup_manifest)
            rep3 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep3["base_invariants_ok"])
            self.assertTrue(any("duplicate module entry" in e for e in rep3["base_errors"]))

    def test_tamper_tier_c_missing_suite_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-tier-c-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            bar3 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_3_three_tier_contracts")
            suite_file = root / bar3["tier_c"]["tamper_suites"][0]
            suite_file.unlink()

            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertIn(bar3["tier_c"]["tamper_suites"][0], rep["tier_c"]["missing_paths"])

    def test_tamper_open_items_and_bucket_entry_resolution_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-bucket-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            spec_path = root / "_process/FOUNDATION-FREEZE-v1.json"

            # Remove ranked item 12 from BOTH JSON required_ranked_open_items AND mapping: 08-METHOD still enforces it
            bad1 = copy.deepcopy(spec)
            bar4 = next(b for b in bad1["freeze_bar"] if b["id"] == "bar_4_open_frontier_classification")
            bar4["required_ranked_open_items"] = list(range(1, 12))
            del bad1["open_frontier"]["ranked_open_items_mapping"]["12"]
            _write_json(spec_path, bad1)
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["ok"])
            self.assertIn(12, rep1["open_frontier"]["ranked_open_items_missing"])

            # Nonexistent bucket_entry_id on item 4
            bad2 = copy.deepcopy(spec)
            bad2["open_frontier"]["ranked_open_items_mapping"]["4"]["bucket_entry_ids"] = ["NONEXISTENT_ID"]
            _write_json(spec_path, bad2)
            rep2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep2["ok"])
            self.assertTrue(any("unknown bucket_entry_id" in e for e in rep2["base_errors"]))

            # Remove required bucket empirical_crack_maintenance_channel
            bad3 = copy.deepcopy(spec)
            del bad3["open_frontier"]["buckets"]["empirical_crack_maintenance_channel"]
            _write_json(spec_path, bad3)
            rep3 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep3["ok"])
            self.assertIn("empirical_crack_maintenance_channel", rep3["open_frontier"]["missing_buckets"])

    def test_tamper_sorry_admit_native_decide_injection_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-sorry-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            target = root / spec["flagship_lean_files"][1]
            orig = target.read_text(encoding="utf-8")

            for token in ("sorry", "admit", "native_decide"):
                _write_text(target, orig + f"\ntheorem injected_{token} : True := by {token}\n")
                report = cff.evaluate_freeze(root, strict_post_surgery=False)
                self.assertFalse(report["ok"], f"failed to reject injected {token}")
                self.assertGreaterEqual(report["flagship_scan"]["forbidden_hits_total"], 1)
                self.assertTrue(any(token in err for err in report["base_errors"]))

    def test_strict_post_surgery_multiline_hollow_and_comment_only_part_c_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-strict-test-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)

            # Clean synthetic repo passes BOTH default and --strict-post-surgery under -O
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

            # Inject MULTI-LINE hollow firewall into MasterSpine.lean
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_path.write_text(
                ms_orig + "\ntheorem hollow_fw : (fun _ : Unit =>\n  True) () := trivial\n",
                encoding="utf-8",
            )
            rep_ml = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_ml["ok"])
            self.assertEqual(rep_ml["flagship_scan"]["hollow_firewall_hits_total"], 1)
            self.assertTrue(any("hollow firewall" in g for g in rep_ml["post_surgery_gaps"]))
            ms_path.write_text(ms_orig, encoding="utf-8")

            # Replace Part C declaration with comment-only "-- Part C still pending"
            edr_path = root / spec["flagship_lean_files"][6]
            _write_text(edr_path, "-- Part C still pending: endogenousDiscovery\ntheorem other : True := trivial\n")
            rep_part_c = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_part_c["ok"])
            self.assertFalse(rep_part_c["flagship_scan"]["part_c_promoted"])
            self.assertTrue(any("Part C" in g for g in rep_part_c["post_surgery_gaps"]))


if __name__ == "__main__":
    unittest.main()
