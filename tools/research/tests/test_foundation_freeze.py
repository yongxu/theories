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
import re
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
    if mod_name == "GenerativeCore":
        return "GenerativeCore.lean"
    return "becoming/" + mod_name.replace(".", "/") + ".lean"


def _wrap_mod(mod_name: str, body: str) -> str:
    return f"namespace {mod_name}\n{body}\nend {mod_name}\n"


def _build_synthetic_repo(root: Path, *, post_surgery_clean: bool = True) -> dict:
    """Build a minimal self-contained repo mirroring the Foundation v1 Freeze contract."""
    spec = copy.deepcopy(json.loads(SPEC_PATH.read_text(encoding="utf-8")))
    _synth_bar3 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_3_three_tier_contracts")
    if isinstance(_synth_bar3.get("tier_b"), dict):
        _synth_bar3["tier_b"]["required_mother_modules"] = []
    _write_json(root / "_process/FOUNDATION-FREEZE-v1.json", spec)
    _write_text(
        root / "_process/FOUNDATION-FREEZE-v1.md",
        "# Lean Foundation v1 Freeze Charter\n\n*AI-written synthetic test charter.*\n",
    )

    ranked_lines = [
        '<a id="open-items-ranked"></a>',
        "### Open items, ranked",
        "",
    ]
    for idx in range(1, 13):
        item = spec["open_frontier"]["ranked_open_items_mapping"][str(idx)]
        ranked_lines.append(f"{idx}. **{item['title']}** ({item['class_in_08_method']}).")
    ranked_lines.extend(["", '<a id="further-proofs"></a>', ""])
    _write_text(root / spec["paths"]["method_chapter"], "\n".join(ranked_lines))

    bar3 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_3_three_tier_contracts")
    tier_c_cfg = bar3["tier_c"]
    (root / tier_c_cfg["runtime_dir"]).mkdir(parents=True, exist_ok=True)
    (root / tier_c_cfg["evidence_replay_dir"]).mkdir(parents=True, exist_ok=True)
    _write_text(root / tier_c_cfg["recognition_auditor"], "# synthetic auditor\n")
    for suite_rel in tier_c_cfg["tamper_suites"]:
        _write_text(root / suite_rel, "# synthetic tamper suite\n")

    bar1 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_1_six_seam_loop")
    bar2 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_2_subtraction_honesty_surgery")
    bar3 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_3_three_tier_contracts")
    tier_a_cfg = bar3.get("tier_a") or {}
    expected_tc = tier_a_cfg.get("expected_toolchain", "leanprover/lean4:v4.30.0-rc2")
    req_kernel = list(tier_a_cfg.get("required_kernel_modules") or [])
    req_core = list(dict.fromkeys(list(bar1["required_core_modules"]) + req_kernel))

    rel_to_mod: dict[str, str] = {}
    for mod in req_core:
        rel_to_mod["experiments/integrated-correction/general-framework/generative-basis/lean/" + _mod_to_rel_path(mod)] = mod

    for rel in set(spec["flagship_lean_files"]) | set(bar2["surgery_tracked_lean_files"]):
        mod_name = rel_to_mod.get(rel, "Becoming." + Path(rel).stem)
        extra = ""
        if rel.endswith("EndogenousDetectionRace.lean") and post_surgery_clean:
            extra = (
                "\n-- Part C: endogenous discovery\n"
                "theorem partC_endogenousDiscovery (n : Nat) : n = n := rfl\n"
            )
        if rel.endswith("MasterSpine.lean") and not post_surgery_clean:
            extra = "\ndef hollowCheck : Prop := (fun _ : Unit => True) ()\n"
        inner = (
            "/-! Module note: `0` `sorry`, `0` `admit`, `0` `native_decide`. -/\n"
            "-- inline comment: sorry admit native_decide\n"
            "theorem clean_witness : True := trivial\n"
            + extra
        )
        _write_text(root / rel, _wrap_mod(mod_name, inner))

    verif_path = root / spec["paths"]["core_verification"]
    lean_base_dir = verif_path.parent.parent
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    mod_entries = []
    for mod in req_core:
        rel_in_lean = _mod_to_rel_path(mod)
        full_src = lean_base_dir / rel_in_lean
        if not full_src.is_file():
            _write_text(full_src, _wrap_mod(mod, "-- synthetic core module\ntheorem clean_witness : True := trivial\n"))
        src_bytes_text = full_src.read_text(encoding="utf-8")
        source_paths[mod] = rel_in_lean
        source_sha256[mod] = _sha256(src_bytes_text)

        decl_items = [{"kind": "theorem", "name": f"{mod}.clean_witness"}]
        if mod == "Becoming.EndogenousDetectionRace" and post_surgery_clean:
            decl_items.append(
                {"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.partC_endogenousDiscovery"}
            )
        elif mod == "Becoming.MasterSpine" and not post_surgery_clean:
            decl_items.append({"kind": "def", "name": "Becoming.MasterSpine.hollowCheck"})
        thms_cnt = sum(1 for d in decl_items if d["kind"] == "theorem")
        mod_entries.append(
            {
                "module": mod,
                "spine": True,
                "layer": "core",
                "kernel_checked": True,
                "theorems": thms_cnt,
                "declarations": decl_items,
                "axiom_dependencies": {d["name"]: [] for d in decl_items},
            }
        )

    market_names = {} if post_surgery_clean else {"Becoming.Coverage.charge": ["charge"]}
    verif = {
        "status": "passed",
        "utc": "20261126T160016.852947Z",
        "toolchain": expected_tc,
        "retained_run": "becoming-checks/20261126T160016.852947Z",
        "core_compiles_from_prelude": True,
        "kernel_modules": sorted(req_kernel),
        "core_modules": req_core,
        "core_closure": req_core,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "market_names": market_names,
        "modules": mod_entries,
    }
    _write_json(verif_path, verif)
    producer_rel = bar3.get("tier_a", {}).get(
        "producer_script",
        "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/check_becoming.py",
    )
    _write_text(root / producer_rel, f"CORE = {json.dumps(req_core)}\n")

    lean_root = (root / spec["paths"]["periphery_manifest"]).parent
    _write_text(lean_root / "lean-toolchain", expected_tc + "\n")
    _write_text(lean_root / "becoming/lean-toolchain", expected_tc + "\n")
    _write_text(lean_root / "lakefile.toml", 'name = "becoming-workspace"\n')
    _write_json(lean_root / "lake-manifest.json", {"version": "1.1.0", "packages": []})
    _write_json(
        lean_root / "lean-architecture.json",
        {
            "schema_version": 1,
            "toolchain": expected_tc,
            "kernel_modules": sorted(req_kernel),
        },
    )

    tier_b_cfg = bar3.get("tier_b") or {}
    expected_layers = tier_b_cfg.get("expected_layers") or {
        "L2-continuous": 9,
        "L3-operator": 1,
        "bridges-domain": 7,
        "bridges-legacy": 2,
        "L0-universal": 2,
        "L1-L3-constructive": 5,
    }
    pkg_for_layer = {
        "L2-continuous": "BecomingMath",
        "L3-operator": "BecomingQuantum",
        "bridges-domain": "BecomingBridges",
        "bridges-legacy": "BecomingLegacyBridges",
        "L0-universal": "BecomingUniversal",
        "L1-L3-constructive": "BecomingConstructive",
    }
    periph_entries = []
    idx = 0
    non_mathlib_target = int(tier_b_cfg.get("expected_non_mathlib_entries", 2))
    legacy_count = int(expected_layers.get("bridges-legacy", 0))
    extra_non_mathlib_remaining = max(0, non_mathlib_target - legacy_count)
    for layer, count in expected_layers.items():
        pkg = pkg_for_layer.get(layer, "BecomingMath")
        for _ in range(int(count)):
            if layer == "bridges-legacy":
                is_mathlib = False
            elif layer == "L1-L3-constructive" and extra_non_mathlib_remaining > 0:
                is_mathlib = False
                extra_non_mathlib_remaining -= 1
            else:
                is_mathlib = True
            i = idx
            idx += 1
            mod = f"PeriphMod{i:02d}"
            src_rel = f"periph_{i:02d}/{mod}.lean"
            rec_rel = f"periph_{i:02d}/{mod.lower()}-verification.json"
            src_body = f"-- {mod}\ntheorem ok_{i} : True := trivial\n"
            _write_text(lean_root / src_rel, src_body)
            _write_json(
                lean_root / rec_rel,
                {
                    "status": "passed",
                    "utc": "20261126T161000.000000Z",
                    "toolchain": expected_tc,
                    "bridge_module": mod,
                    "modules": [{"module": mod}],
                    "source_paths": {mod: src_rel},
                    "source_sha256": {mod: _sha256(src_body)},
                },
            )
            periph_entries.append(
                {
                    "module": mod,
                    "region": "knowing",
                    "layer": layer,
                    "package": pkg,
                    "toolchain": expected_tc,
                    "mathlib": is_mathlib,
                    "source": src_rel,
                    "receipt": rec_rel,
                    "checker": f"periph_{i:02d}/check.py",
                    "record": f"rec-{i:02d}",
                }
            )
    _write_json(
        root / spec["paths"]["periphery_manifest"],
        {"version": 2, "toolchain": expected_tc, "modules": periph_entries},
    )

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


def _update_master_spine_with_src(root: Path, spec: dict, extra_code: str, extra_decls: list[dict]) -> None:
    ms_path = root / spec["flagship_lean_files"][0]
    orig = ms_path.read_text(encoding="utf-8")
    end_marker = "\nend Becoming.MasterSpine"
    if end_marker in orig:
        new_src = orig.replace(end_marker, "\n" + extra_code + end_marker)
    else:
        new_src = orig + "\n" + extra_code
    _write_text(ms_path, new_src)
    verif_path = root / spec["paths"]["core_verification"]
    verif = json.loads(verif_path.read_text(encoding="utf-8"))
    verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(new_src)
    for mod_e in verif["modules"]:
        if mod_e["module"] == "Becoming.MasterSpine":
            for ed in extra_decls:
                mod_e["declarations"].append(ed)
                mod_e["axiom_dependencies"][ed["name"]] = []
            mod_e["theorems"] = sum(1 for d in mod_e["declarations"] if d["kind"] == "theorem")
    _write_json(verif_path, verif)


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
        self.assertEqual(report["tier_a_core"]["missing_source_decls_count"], 0)
        self.assertEqual(
            report["tier_a_core"]["closure_module_count"],
            report["tier_a_core"]["live_bfs_closure_count"],
        )
        self.assertEqual(
            report["tier_a_core"]["reported_module_count"],
            report["tier_a_core"]["live_bfs_closure_count"],
        )
        self.assertTrue(report["tier_a_core"]["core_compiles_from_prelude"])
        self.assertEqual(report["tier_a_core"]["remaining_unpinned_market_names"], [])
        live_manifest = json.loads(
            (REPO / "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json").read_text(encoding="utf-8")
        )
        live_total = len(live_manifest.get("modules") or [])
        live_names = {str(m.get("module")) for m in (live_manifest.get("modules") or []) if isinstance(m, dict)}
        self.assertGreater(live_total, 0)
        for mother in ("OperationalSpace", "ConstructiveSynthesis", "ProbabilityCore", "ObservationalChannels", "DaoliUCIC"):
            self.assertIn(mother, live_names)
        self.assertEqual(report["tier_b_periphery"]["total"], live_total)
        self.assertEqual(report["tier_b_periphery"]["unique_modules"], live_total)
        self.assertEqual(report["tier_b_periphery"]["stale_count"], 0)
        self.assertEqual(report["tier_c"]["missing_paths"], [])
        self.assertEqual(report["open_frontier"]["ranked_open_items_missing"], [])
        self.assertEqual(report["open_frontier"]["extra_mapping_keys"], [])
        self.assertEqual(report["open_frontier"]["extra_buckets"], [])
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
            verif["modules"][0]["axiom_dependencies"]["Becoming.SeamLoop.clean_witness"] = ["Classical.choice"]
            _write_json(verif_path, verif)

            report = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(report["ok"])
            self.assertFalse(report["base_invariants_ok"])
            self.assertEqual(report["tier_a_core"]["nonempty_authored_axioms_count"], 1)
            self.assertTrue(any("nonempty authored axiom" in e for e in report["base_errors"]))

            verif["modules"][0]["axiom_dependencies"]["Becoming.SeamLoop.clean_witness"] = []
            verif["core_compiles_from_prelude"] = False
            _write_json(verif_path, verif)
            report2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(report2["ok"])
            self.assertTrue(any("core_compiles_from_prelude" in e for e in report2["base_errors"]))

    def test_tamper_tier_a_incomplete_modules_toolchain_closure_or_stale_hash_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-tier-a-audit-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            orig_verif = json.loads(verif_path.read_text(encoding="utf-8"))

            bad_closure = copy.deepcopy(orig_verif)
            del bad_closure["core_closure"]
            _write_json(verif_path, bad_closure)
            rep_c = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_c["base_invariants_ok"])
            self.assertTrue(any("core_closure" in e for e in rep_c["base_errors"]))

            bad_kc = copy.deepcopy(orig_verif)
            del bad_kc["modules"][0]["kernel_checked"]
            bad_kc["modules"][0]["declarations"] = []
            bad_kc["modules"][0]["axiom_dependencies"] = {}
            _write_json(verif_path, bad_kc)
            rep_kc = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_kc["base_invariants_ok"])
            self.assertTrue(any("kernel_checked=True" in e for e in rep_kc["base_errors"]))
            self.assertTrue(any("0 declarations" in e for e in rep_kc["base_errors"]))

            bad1 = copy.deepcopy(orig_verif)
            bad1["toolchain"] = "leanprover/lean4:v4.0.0"
            bad1["modules"] = [{}]
            _write_json(verif_path, bad1)
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["base_invariants_ok"])
            self.assertTrue(any("toolchain" in e for e in rep1["base_errors"]))

            _write_json(verif_path, orig_verif)
            seam_file = root / spec["flagship_lean_files"][1]
            seam_file.write_text(seam_file.read_text(encoding="utf-8") + "\n-- edited\n", encoding="utf-8")
            rep3 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep3["base_invariants_ok"])
            self.assertGreater(rep3["tier_a_core"]["stale_source_count"], 0)

    def test_tamper_stale_duplicate_null_or_shared_periphery_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-periph-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            manifest_path = root / spec["paths"]["periphery_manifest"]
            orig_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            lean_root = manifest_path.parent

            target_lean = lean_root / "periph_03/PeriphMod03.lean"
            orig_text = target_lean.read_text(encoding="utf-8")
            target_lean.write_text(orig_text + "\n-- tampered\n", encoding="utf-8")
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["base_invariants_ok"])
            self.assertEqual(rep1["tier_b_periphery"]["stale_count"], 1)
            target_lean.write_text(orig_text, encoding="utf-8")

            rec0_path = lean_root / orig_manifest["modules"][0]["receipt"]
            orig_rec0 = rec0_path.read_text(encoding="utf-8")
            rec0_path.write_text("null\n", encoding="utf-8")
            rep_null = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_null["base_invariants_ok"])
            self.assertIn("PeriphMod00", rep_null["tier_b_periphery"]["stale"])

            _write_json(rec0_path, [])
            rep_list = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_list["base_invariants_ok"])
            self.assertIn("PeriphMod00", rep_list["tier_b_periphery"]["stale"])
            rec0_path.write_text(orig_rec0, encoding="utf-8")

            aliased = copy.deepcopy(orig_manifest)
            aliased["modules"][1]["source"] = orig_manifest["modules"][0]["source"]
            aliased["modules"][1]["receipt"] = orig_manifest["modules"][0]["receipt"]
            _write_json(manifest_path, aliased)
            rep_alias = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_alias["base_invariants_ok"])
            self.assertIn("PeriphMod01", rep_alias["tier_b_periphery"]["stale"])

            dup_manifest = copy.deepcopy(orig_manifest)
            dup_manifest["modules"] = [copy.deepcopy(orig_manifest["modules"][0]) for _ in range(20)]
            _write_json(manifest_path, dup_manifest)
            rep_dup = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_dup["base_invariants_ok"])
            self.assertTrue(any("duplicate module entry" in e for e in rep_dup["base_errors"]))

    def test_tamper_tier_b_wrong_exact_counts_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-periph-counts-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            spec_path = root / "_process/FOUNDATION-FREEZE-v1.json"
            bar3 = next(b for b in spec["freeze_bar"] if b.get("id") == "bar_3_three_tier_contracts")
            bar3["tier_b"]["count_mode"] = "exact"
            _write_json(spec_path, spec)
            manifest_path = root / spec["paths"]["periphery_manifest"]
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            lean_root = manifest_path.parent
            exp_total = len(manifest["modules"])
            exp_mathlib = sum(1 for m in manifest["modules"] if m.get("mathlib") is True)

            extra_idx = exp_total
            src_extra = f"periph_{extra_idx}/PeriphMod{extra_idx}.lean"
            rec_extra = f"periph_{extra_idx}/periphmod{extra_idx}-verification.json"
            body_extra = f"-- PeriphMod{extra_idx}\ntheorem ok_{extra_idx} : True := trivial\n"
            _write_text(lean_root / src_extra, body_extra)
            _write_json(
                lean_root / rec_extra,
                {
                    "status": "passed",
                    "utc": "20261126T161000.000000Z",
                    "toolchain": "leanprover/lean4:v4.30.0-rc2",
                    "bridge_module": f"PeriphMod{extra_idx}",
                    "modules": [{"module": f"PeriphMod{extra_idx}"}],
                    "source_paths": {f"PeriphMod{extra_idx}": src_extra},
                    "source_sha256": {f"PeriphMod{extra_idx}": _sha256(body_extra)},
                },
            )
            manifest["modules"].append(
                {
                    "module": f"PeriphMod{extra_idx}",
                    "region": "knowing",
                    "layer": "L2-continuous",
                    "package": "BecomingMath",
                    "toolchain": "leanprover/lean4:v4.30.0-rc2",
                    "mathlib": True,
                    "source": src_extra,
                    "receipt": rec_extra,
                    "checker": f"periph_{extra_idx}/check.py",
                    "record": f"rec-{extra_idx}",
                }
            )
            _write_json(manifest_path, manifest)

            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertTrue(any(f"expected exactly {exp_total}" in e for e in rep["base_errors"]), rep["base_errors"])
            self.assertTrue(any(f"expected exactly {exp_mathlib}" in e for e in rep["base_errors"]), rep["base_errors"])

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

    def test_tamper_open_items_canonical_buckets_and_titles_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-bucket-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            spec_path = root / "_process/FOUNDATION-FREEZE-v1.json"

            bad_drop_c = copy.deepcopy(spec)
            bar4 = next(b for b in bad_drop_c["freeze_bar"] if b["id"] == "bar_4_open_frontier_classification")
            bar4["required_buckets"] = ["outside_lean_by_theorem", "deferred_post_v1"]
            del bad_drop_c["open_frontier"]["buckets"]["empirical_crack_maintenance_channel"]
            _write_json(spec_path, bad_drop_c)
            rep_c = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_c["base_invariants_ok"])
            self.assertIn("empirical_crack_maintenance_channel", rep_c["open_frontier"]["missing_buckets"])

            bad_meta = copy.deepcopy(spec)
            bad_meta["open_frontier"]["ranked_open_items_mapping"]["4"]["title"] = "Wrong title"
            bad_meta["open_frontier"]["ranked_open_items_mapping"]["4"]["class_in_08_method"] = "further proof"
            bad_meta["open_frontier"]["ranked_open_items_mapping"]["13"] = copy.deepcopy(
                bad_meta["open_frontier"]["ranked_open_items_mapping"]["1"]
            )
            _write_json(spec_path, bad_meta)
            rep_meta = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_meta["base_invariants_ok"])
            self.assertIn("13", rep_meta["open_frontier"]["extra_mapping_keys"])
            self.assertTrue(any("item 4 title" in e for e in rep_meta["base_errors"]))
            self.assertTrue(any("item 4 class" in e for e in rep_meta["base_errors"]))

            bad1 = copy.deepcopy(spec)
            bar4_b1 = next(b for b in bad1["freeze_bar"] if b["id"] == "bar_4_open_frontier_classification")
            bar4_b1["required_ranked_open_items"] = list(range(1, 12))
            del bad1["open_frontier"]["ranked_open_items_mapping"]["12"]
            _write_json(spec_path, bad1)
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["ok"])
            self.assertIn(12, rep1["open_frontier"]["ranked_open_items_missing"])

            bad2 = copy.deepcopy(spec)
            bad2["open_frontier"]["ranked_open_items_mapping"]["4"]["bucket_entry_ids"] = ["NONEXISTENT_ID"]
            _write_json(spec_path, bad2)
            rep2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep2["ok"])
            self.assertTrue(any("unknown bucket_entry_id" in e for e in rep2["base_errors"]))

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

    def test_strict_post_surgery_multiline_and_parenthesized_hollow_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-hollow-test-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)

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

            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")

            ms_path.write_text(ms_orig + "\ntheorem hollow_p : (fun (_ : Unit) => True) () := trivial\n", encoding="utf-8")
            rep_p = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_p["ok"])
            self.assertEqual(rep_p["flagship_scan"]["hollow_firewall_hits_total"], 1)

            ms_path.write_text(ms_orig + "\ntheorem hollow_ml : (fun _ : Unit =>\n  True) () := trivial\n", encoding="utf-8")
            rep_ml = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_ml["ok"])
            self.assertEqual(rep_ml["flagship_scan"]["hollow_firewall_hits_total"], 1)

            ms_path.write_text(ms_orig + "\ndef fw_bad := K6EthicsFirewallProp p f (fun _ => True)\n", encoding="utf-8")
            rep_u = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_u["ok"])
            self.assertEqual(rep_u["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_strict_post_surgery_part_c_rejects_comment_or_trivial_stub_and_accepts_namespace_partc(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-partc-test-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            edr_path = root / spec["flagship_lean_files"][6]
            verif_path = root / spec["paths"]["core_verification"]

            _write_text(edr_path, "-- Part C still pending: endogenousDiscovery\ntheorem other : True := trivial\n")
            rep_cmt = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_cmt["ok"])
            self.assertFalse(rep_cmt["flagship_scan"]["part_c_promoted"])

            for bad_src in (
                "theorem partC_endogenousDiscovery : True := trivial\n",
                "theorem partC_endogenousDiscovery : (True) := trivial\n",
            ):
                _write_text(edr_path, bad_src)
                rep_triv = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep_triv["ok"])
                self.assertFalse(rep_triv["flagship_scan"]["part_c_promoted"])
                self.assertIn("partC_endogenousDiscovery", rep_triv["flagship_scan"]["part_c_rejected_trivial"])

            ns_src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "namespace PartC\ntheorem discovery_sep (n : Nat) : n = n := rfl\nend PartC",
            )
            _write_text(edr_path, ns_src)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(ns_src)
            for mod_e in verif["modules"]:
                if mod_e["module"] == "Becoming.EndogenousDetectionRace":
                    mod_e["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.PartC.discovery_sep"}]
                    mod_e["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.PartC.discovery_sep": []}
                    mod_e["theorems"] = 1
            _write_json(verif_path, verif)

            rep_ns = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep_ns["ok"], rep_ns)
            self.assertTrue(rep_ns["flagship_scan"]["part_c_promoted"])
            self.assertIn("PartC.discovery_sep", rep_ns["flagship_scan"]["part_c_receipt_matched"])

    def test_r3_paren_aware_hollow_firewall_and_true_arrow_false_positive_free(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r3-paren-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)

            _update_master_spine_with_src(
                root,
                spec,
                "def hollow_paren := (fun (_ : Unit) => (True)) ()",
                [{"kind": "def", "name": "Becoming.MasterSpine.hollow_paren"}],
            )
            rep_caught = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_caught["ok"])
            self.assertEqual(rep_caught["flagship_scan"]["hollow_firewall_hits_total"], 1)

            root2 = Path(tmp) / "sub2"
            spec2 = _build_synthetic_repo(root2, post_surgery_clean=True)
            _update_master_spine_with_src(
                root2,
                spec2,
                "def non_hollow_1 : Unit → Prop := fun (_ : Unit) => True → False\n"
                "def non_hollow_2 : Unit → Prop := fun (_ : Unit) => (True → False)",
                [
                    {"kind": "def", "name": "Becoming.MasterSpine.non_hollow_1"},
                    {"kind": "def", "name": "Becoming.MasterSpine.non_hollow_2"},
                ],
            )
            rep_clean = cff.evaluate_freeze(root2, strict_post_surgery=True)
            self.assertTrue(rep_clean["ok"], rep_clean)
            self.assertEqual(rep_clean["flagship_scan"]["hollow_firewall_hits_total"], 0)

    def test_r3_tier_a_thm_count_mismatch_and_live_bfs_import_closure_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r3-tiera-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            orig_verif = json.loads(verif_path.read_text(encoding="utf-8"))

            bad_thms = copy.deepcopy(orig_verif)
            bad_thms["modules"][0]["theorems"] = 72
            _write_json(verif_path, bad_thms)
            rep_thms = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_thms["base_invariants_ok"])
            self.assertTrue(any("theorem count mismatch" in e for e in rep_thms["base_errors"]))

            _write_json(verif_path, orig_verif)
            seam_path = root / spec["flagship_lean_files"][1]
            new_seam = "import Becoming.OmittedClosureMod\n" + seam_path.read_text(encoding="utf-8")
            _write_text(seam_path, new_seam)
            v2 = copy.deepcopy(orig_verif)
            v2["source_sha256"]["Becoming.SeamLoop"] = _sha256(new_seam)
            _write_json(verif_path, v2)

            rep_bfs = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_bfs["base_invariants_ok"])
            self.assertTrue(any("Becoming.OmittedClosureMod" in e for e in rep_bfs["base_errors"]))

    def test_r3_tier_b_foreign_receipt_ownership_and_source_sha_key_mismatch_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r3-tierb-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            manifest_path = root / spec["paths"]["periphery_manifest"]
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            lean_root = manifest_path.parent

            rec0_path = lean_root / manifest["modules"][0]["receipt"]
            src0_rel = manifest["modules"][0]["source"]
            src0_hash = _sha256((lean_root / src0_rel).read_text(encoding="utf-8"))
            foreign_rec = json.loads((lean_root / manifest["modules"][1]["receipt"]).read_text(encoding="utf-8"))
            foreign_rec["source_paths"]["PeriphMod00"] = src0_rel
            foreign_rec["source_sha256"]["PeriphMod00"] = src0_hash
            _write_json(rec0_path, foreign_rec)

            rep_own = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_own["base_invariants_ok"])
            self.assertIn("PeriphMod00", rep_own["tier_b_periphery"]["stale"])

            own_rec = copy.deepcopy(foreign_rec)
            own_rec["bridge_module"] = "PeriphMod00"
            own_rec["modules"] = [{"module": "PeriphMod00"}]
            del own_rec["source_paths"]["PeriphMod01"]
            _write_json(rec0_path, own_rec)
            rep_diff = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_diff["base_invariants_ok"])
            self.assertIn("PeriphMod00", rep_diff["tier_b_periphery"]["stale"])

    def test_r3_extra_unclassified_open_frontier_bucket_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r3-bucket-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            bad = copy.deepcopy(spec)
            bad["open_frontier"]["buckets"]["unclassified"] = {
                "label": "Bucket D",
                "entries": [{"id": "D1", "title": "Unclassified"}],
            }
            _write_json(root / "_process/FOUNDATION-FREEZE-v1.json", bad)

            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertIn("unclassified", rep["open_frontier"]["extra_buckets"])

    def test_r4_unicode_binder_and_mapsto_hollow_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r4-hollow-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)

            _update_master_spine_with_src(
                root,
                spec,
                "def hollow_mapsto := fun (_ : Unit) ↦ True",
                [{"kind": "def", "name": "Becoming.MasterSpine.hollow_mapsto"}],
            )
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep1["ok"])
            self.assertEqual(rep1["flagship_scan"]["hollow_firewall_hits_total"], 1)

            root2 = Path(tmp) / "sub2"
            spec2 = _build_synthetic_repo(root2, post_surgery_clean=True)
            _update_master_spine_with_src(
                root2,
                spec2,
                "def hollow_sigma := λ (σ : Unit) => True",
                [{"kind": "def", "name": "Becoming.MasterSpine.hollow_sigma"}],
            )
            rep2 = cff.evaluate_freeze(root2, strict_post_surgery=True)
            self.assertFalse(rep2["ok"])
            self.assertEqual(rep2["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r4_part_c_string_spoof_rejected_and_default_arg_accepted(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r4-partc-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            edr_path = root / spec["flagship_lean_files"][6]
            verif_path = root / spec["paths"]["core_verification"]
            orig_verif = json.loads(verif_path.read_text(encoding="utf-8"))

            spoof_src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                'def dec_str : String := "theorem partC_endogenousDiscovery (n : Nat) : n = n := rfl"\n'
                "theorem partC_endogenousDiscovery : True := trivial",
            )
            _write_text(edr_path, spoof_src)
            v1 = copy.deepcopy(orig_verif)
            v1["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(spoof_src)
            for me in v1["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [
                        {"kind": "def", "name": "Becoming.EndogenousDetectionRace.dec_str"},
                        {"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.partC_endogenousDiscovery"},
                    ]
                    me["axiom_dependencies"] = {d["name"]: [] for d in me["declarations"]}
                    me["theorems"] = 1
            _write_json(verif_path, v1)

            rep_spoof = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_spoof["ok"])
            self.assertFalse(rep_spoof["flagship_scan"]["part_c_promoted"])
            self.assertIn("partC_endogenousDiscovery", rep_spoof["flagship_scan"]["part_c_rejected_trivial"])
            self.assertNotIn("partC_endogenousDiscovery", rep_spoof["flagship_scan"]["part_c_receipt_matched"])

            defarg_src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "theorem partC_endogenousDiscovery (n : Nat := 0) : n = n := rfl",
            )
            _write_text(edr_path, defarg_src)
            v2 = copy.deepcopy(orig_verif)
            v2["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(defarg_src)
            for me in v2["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [
                        {"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.partC_endogenousDiscovery"},
                    ]
                    me["axiom_dependencies"] = {d["name"]: [] for d in me["declarations"]}
                    me["theorems"] = 1
            _write_json(verif_path, v2)

            rep_defarg = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep_defarg["ok"], rep_defarg)
            self.assertTrue(rep_defarg["flagship_scan"]["part_c_promoted"])
            self.assertIn("partC_endogenousDiscovery", rep_defarg["flagship_scan"]["part_c_receipt_matched"])

    def test_r4_tier_a_extra_module_public_import_and_dropped_def_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r4-tiera-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            orig_verif = json.loads(verif_path.read_text(encoding="utf-8"))

            v_extra = copy.deepcopy(orig_verif)
            lean_dir = verif_path.parent.parent
            extra_rel = "becoming/Becoming/SpuriousExtra.lean"
            extra_src = _wrap_mod("Becoming.SpuriousExtra", "theorem spurious_ok : True := trivial")
            _write_text(lean_dir / extra_rel, extra_src)
            v_extra["core_closure"].append("Becoming.SpuriousExtra")
            v_extra["source_paths"]["Becoming.SpuriousExtra"] = extra_rel
            v_extra["source_sha256"]["Becoming.SpuriousExtra"] = _sha256(extra_src)
            v_extra["modules"].append(
                {
                    "module": "Becoming.SpuriousExtra",
                    "spine": False,
                    "layer": "core",
                    "kernel_checked": True,
                    "theorems": 1,
                    "declarations": [{"kind": "theorem", "name": "Becoming.SpuriousExtra.spurious_ok"}],
                    "axiom_dependencies": {"Becoming.SpuriousExtra.spurious_ok": []},
                }
            )
            _write_json(verif_path, v_extra)
            rep_extra = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_extra["base_invariants_ok"])

            _write_json(verif_path, orig_verif)
            seam_path = root / spec["flagship_lean_files"][1]
            pub_src = "public import Becoming.PublicImportedMod\n" + seam_path.read_text(encoding="utf-8")
            _write_text(seam_path, pub_src)
            v_pub = copy.deepcopy(orig_verif)
            v_pub["source_sha256"]["Becoming.SeamLoop"] = _sha256(pub_src)
            _write_json(verif_path, v_pub)
            rep_pub = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_pub["base_invariants_ok"])
            self.assertTrue(any("Becoming.PublicImportedMod" in e for e in rep_pub["base_errors"]))

            root2 = Path(tmp) / "sub2"
            spec2 = _build_synthetic_repo(root2, post_surgery_clean=True)
            ms_orig = (root2 / spec2["flagship_lean_files"][0]).read_text(encoding="utf-8")
            ms_with_def = ms_orig.replace("\nend Becoming.MasterSpine", "\ndef helperDef : Nat := 1\nend Becoming.MasterSpine")
            _write_text(root2 / spec2["flagship_lean_files"][0], ms_with_def)
            verif_path2 = root2 / spec2["paths"]["core_verification"]
            v_drop = json.loads(verif_path2.read_text(encoding="utf-8"))
            v_drop["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_with_def)
            _write_json(verif_path2, v_drop)
            rep_drop = cff.evaluate_freeze(root2, strict_post_surgery=False)
            self.assertFalse(rep_drop["base_invariants_ok"])
            self.assertGreater(rep_drop["tier_a_core"]["missing_source_decls_count"], 0)
            self.assertIn("Becoming.MasterSpine:Becoming.MasterSpine.helperDef", rep_drop["tier_a_core"]["missing_source_decls"])

    def test_r4_tier_b_missing_or_null_modules_field_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r4-tierb-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            manifest_path = root / spec["paths"]["periphery_manifest"]
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            rec0_path = manifest_path.parent / manifest["modules"][0]["receipt"]
            orig_rec0 = json.loads(rec0_path.read_text(encoding="utf-8"))

            r_null = copy.deepcopy(orig_rec0)
            r_null["modules"] = None
            _write_json(rec0_path, r_null)
            rep_null = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_null["base_invariants_ok"])
            self.assertIn("PeriphMod00", rep_null["tier_b_periphery"]["stale"])

            r_del = copy.deepcopy(orig_rec0)
            del r_del["modules"]
            _write_json(rec0_path, r_del)
            rep_del = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_del["base_invariants_ok"])
            self.assertIn("PeriphMod00", rep_del["tier_b_periphery"]["stale"])

    def test_r5_root_true_and_raw_string_hollow_and_part_c_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r5-raw-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)

            # 1. `_root_.True` hollow firewall + raw string containing stray `"` MUST be caught
            _update_master_spine_with_src(
                root,
                spec,
                'def raw_s : String := r#"stray " quote inside raw string"#\n'
                "def fw_root_true := fun (_ : Unit) => _root_.True",
                [
                    {"kind": "def", "name": "Becoming.MasterSpine.raw_s"},
                    {"kind": "def", "name": "Becoming.MasterSpine.fw_root_true"},
                ],
            )
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep1["ok"])
            self.assertEqual(rep1["flagship_scan"]["hollow_firewall_hits_total"], 1)

            # 2. Raw string followed by plain `fun (_ : Unit) => True` MUST NOT blank subsequent decl
            root2 = Path(tmp) / "sub2"
            spec2 = _build_synthetic_repo(root2, post_surgery_clean=True)
            _update_master_spine_with_src(
                root2,
                spec2,
                'def raw_s : String := r#"stray " quote"#\n'
                "def fw_after_raw := (fun (_ : Unit) => True) ()",
                [
                    {"kind": "def", "name": "Becoming.MasterSpine.raw_s"},
                    {"kind": "def", "name": "Becoming.MasterSpine.fw_after_raw"},
                ],
            )
            rep2 = cff.evaluate_freeze(root2, strict_post_surgery=True)
            self.assertFalse(rep2["ok"])
            self.assertEqual(rep2["flagship_scan"]["hollow_firewall_hits_total"], 1)

            # 3. `theorem partC_endogenousDiscovery : _root_.True := trivial` MUST be rejected
            edr_path = root2 / spec2["flagship_lean_files"][6]
            verif_path2 = root2 / spec2["paths"]["core_verification"]
            stub_src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "theorem partC_endogenousDiscovery : _root_.True := trivial",
            )
            _write_text(edr_path, stub_src)
            v2 = json.loads(verif_path2.read_text(encoding="utf-8"))
            v2["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(stub_src)
            for me in v2["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [
                        {"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.partC_endogenousDiscovery"},
                    ]
                    me["axiom_dependencies"] = {d["name"]: [] for d in me["declarations"]}
                    me["theorems"] = 1
            _write_json(verif_path2, v2)
            rep3 = cff.evaluate_freeze(root2, strict_post_surgery=True)
            self.assertFalse(rep3["ok"])
            self.assertFalse(rep3["flagship_scan"]["part_c_promoted"])
            self.assertIn("partC_endogenousDiscovery", rep3["flagship_scan"]["part_c_rejected_trivial"])

    def test_r5_guillemet_names_and_exact_namespace_collision_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r5-ns-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_orig = (root / spec["flagship_lean_files"][0]).read_text(encoding="utf-8")

            # Add French-quoted decl + MergeClass.web + Bud.web in MasterSpine.lean
            extra_code = (
                "theorem «测试性质» : 1 = 1 := rfl\n"
                "namespace MergeClass\n"
                "def web : Nat := 1\n"
                "end MergeClass\n"
                "namespace Bud\n"
                "def web : Nat := 2\n"
                "end Bud"
            )
            new_src = ms_orig.replace("\nend Becoming.MasterSpine", "\n" + extra_code + "\nend Becoming.MasterSpine")
            _write_text(root / spec["flagship_lean_files"][0], new_src)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(new_src)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    # Omit `«测试性质»` AND omit `MergeClass.web` while keeping `Bud.web`!
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.Bud.web"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.Bud.web"] = []
            _write_json(verif_path, verif)

            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            missing = rep["tier_a_core"]["missing_source_decls"]
            self.assertIn("Becoming.MasterSpine:Becoming.MasterSpine.测试性质", missing)
            self.assertIn("Becoming.MasterSpine:Becoming.MasterSpine.MergeClass.web", missing)

    def test_r5_tier_a_crlf_byte_hash_mismatch_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r5-crlf-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            lf_bytes = seam_path.read_bytes()
            crlf_bytes = lf_bytes.replace(b"\n", b"\r\n")
            seam_path.write_bytes(crlf_bytes)

            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreater(rep["tier_a_core"]["stale_source_count"], 0)
            self.assertIn("stale:becoming/Becoming/SeamLoop.lean", rep["tier_a_core"]["stale_sources"])

    def test_r6_guillemet_root_true_hollow_and_part_c_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r6-gtrue-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            # Inject `_root_.«True»` inside a Unit firewall
            ms_new = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef hollowGuil : Prop := (fun _ : Unit => _root_.«True») ()\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_new)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.hollowGuil"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.hollowGuil"] = []
            _write_json(verif_path, verif)

            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"])
            self.assertFalse(rep["post_surgery_ready"])
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

        with tempfile.TemporaryDirectory(prefix="freeze-r6-partc-g-") as tmp2:
            root2 = Path(tmp2)
            spec2 = _build_synthetic_repo(root2, post_surgery_clean=False)
            edr_path = root2 / spec2["flagship_lean_files"][6]
            verif_path2 = root2 / spec2["paths"]["core_verification"]
            stub_src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "section PartC\ntheorem stubGuil : _root_.«True» := trivial\nend PartC",
            )
            _write_text(edr_path, stub_src)
            v2 = json.loads(verif_path2.read_text(encoding="utf-8"))
            v2["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(stub_src)
            for me in v2["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.stubGuil"}]
                    me["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.stubGuil": []}
                    me["theorems"] = 1
            _write_json(verif_path2, v2)
            rep2 = cff.evaluate_freeze(root2, strict_post_surgery=True)
            self.assertFalse(rep2["ok"])
            self.assertFalse(rep2["flagship_scan"]["part_c_promoted"])
            self.assertIn("stubGuil", rep2["flagship_scan"]["part_c_rejected_trivial"])

            # Now test `section PartC` non-trivial theorem compiled in receipt + ensure `«_root_.True»` is not misread
            good_src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "section PartC\ntheorem real_watch : 1 = 1 := rfl\nend PartC",
            )
            _write_text(edr_path, good_src)
            v2["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(good_src)
            for me in v2["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.real_watch"}]
                    me["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.real_watch": []}
                    me["theorems"] = 1
            _write_json(verif_path2, v2)
            rep3 = cff.evaluate_freeze(root2, strict_post_surgery=True)
            self.assertTrue(rep3["flagship_scan"]["part_c_promoted"])
            self.assertIn("real_watch", rep3["flagship_scan"]["part_c_receipt_matched"])
            self.assertFalse(cff._is_lean_true_ident("«_root_.True»"))

    def test_r6_named_instance_omission_caught_and_anonymous_instance_ignored(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r6-inst-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\ninstance namedDec : Decidable (1 = 1) := isTrue rfl\n"
                "instance (x : Nat) : Decidable (x = x) := isTrue rfl\n"
                "instance : Nonempty Unit := ⟨()⟩\n"
                "instance where\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            _write_json(verif_path, verif)

            # Missing named instance MUST fail Tier A
            rep1 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep1["base_invariants_ok"])
            self.assertIn("Becoming.SeamLoop:Becoming.SeamLoop.namedDec", rep1["tier_a_core"]["missing_source_decls"])

            # Once named instance is in receipt, anonymous instances must NOT false-positive
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "def", "name": "Becoming.SeamLoop.namedDec"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.namedDec"] = []
            _write_json(verif_path, verif)
            rep2 = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertTrue(rep2["base_invariants_ok"])
            self.assertEqual(rep2["tier_a_core"]["missing_source_decls_count"], 0)

    def test_r6_single_component_guillemet_dot_name_distinguished_from_qualified(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r6-gdot-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\ndef «Test.value» : Nat := 1\n"
                "namespace Test\n"
                "def value : Nat := 2\n"
                "end Test\n"
                "end Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    # Retain ONLY `Test.value`, omitting single-component `«Test.value»`
                    me["declarations"].append({"kind": "def", "name": "Becoming.SeamLoop.Test.value"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.Test.value"] = []
            _write_json(verif_path, verif)

            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertEqual(rep["tier_a_core"]["missing_source_decls_count"], 1)
            self.assertIn("Becoming.SeamLoop:Becoming.SeamLoop.Test.value", rep["tier_a_core"]["missing_source_decls"])

    def test_r7_part_c_guillemet_closer_and_anonymous_end_block_outside_theorem(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r7-partc-end-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=False)
            edr_path = root / spec["flagship_lean_files"][6]
            verif_path = root / spec["paths"]["core_verification"]

            for closer in ("end «PartC»", "end"):
                src = _wrap_mod(
                    "Becoming.EndogenousDetectionRace",
                    f"section PartC\n{closer}\ntheorem ordinary : 1 = 1 := rfl",
                )
                _write_text(edr_path, src)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(src)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.EndogenousDetectionRace":
                        me["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.ordinary"}]
                        me["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.ordinary": []}
                        me["theorems"] = 1
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"])
                self.assertFalse(rep["flagship_scan"]["part_c_promoted"])
                self.assertNotIn("ordinary", rep["flagship_scan"]["part_c_matched_decls"])

            # Nested section inside PartC followed by an actual PartC theorem before `end «PartC»` must promote
            nested_src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "section PartC\nsection Inner\nend Inner\ntheorem inner_watch : 1 = 1 := rfl\nend «PartC»",
            )
            _write_text(edr_path, nested_src)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(nested_src)
            for me in verif["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.inner_watch"}]
                    me["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.inner_watch": []}
                    me["theorems"] = 1
            _write_json(verif_path, verif)
            rep_ok = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep_ok["flagship_scan"]["part_c_promoted"])
            self.assertIn("inner_watch", rep_ok["flagship_scan"]["part_c_receipt_matched"])

    def test_r7_hollow_firewall_qualified_unit_and_guillemet_binder_caught(self) -> None:
        for expr in (
            "(fun (_ : _root_.Unit) => _root_.«True») ()",
            "(fun («σ» : Unit) => True) ()",
        ):
            with tempfile.TemporaryDirectory(prefix="freeze-r7-hw-") as tmp:
                root = Path(tmp)
                spec = _build_synthetic_repo(root, post_surgery_clean=True)
                ms_path = root / spec["flagship_lean_files"][0]
                ms_orig = ms_path.read_text(encoding="utf-8")
                ms_new = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef hw : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_new)
                verif_path = root / spec["paths"]["core_verification"]
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_new)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.hw"})
                        me["axiom_dependencies"]["Becoming.MasterSpine.hw"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"])
                self.assertFalse(rep["post_surgery_ready"])
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r7_indented_named_instance_omission_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r7-indent-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\n  instance indentedWitness : Nonempty Unit := ⟨()⟩\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertIn(
                "Becoming.SeamLoop:Becoming.SeamLoop.indentedWitness",
                rep["tier_a_core"]["missing_source_decls"],
            )

    def test_r8_compound_end_partc_inner_blocks_outside_theorem(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r8-compound-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=False)
            edr_path = root / spec["flagship_lean_files"][6]
            verif_path = root / spec["paths"]["core_verification"]
            src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "section PartC\nsection Inner\nend PartC.Inner\ntheorem ordinary : 1 = 1 := rfl",
            )
            _write_text(edr_path, src)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(src)
            for me in verif["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.ordinary"}]
                    me["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.ordinary": []}
                    me["theorems"] = 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"])
            self.assertFalse(rep["flagship_scan"]["part_c_promoted"])
            self.assertNotIn("ordinary", rep["flagship_scan"]["part_c_matched_decls"])

    def test_r8_parenthesized_unit_hollow_firewall_caught(self) -> None:
        for expr in (
            "(fun (_ : (Unit)) => True) ()",
            "(fun (_ : ((_root_.«Unit»))) => _root_.«True») ()",
        ):
            with tempfile.TemporaryDirectory(prefix="freeze-r8-punit-") as tmp:
                root = Path(tmp)
                spec = _build_synthetic_repo(root, post_surgery_clean=True)
                ms_path = root / spec["flagship_lean_files"][0]
                ms_orig = ms_path.read_text(encoding="utf-8")
                ms_new = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef hw : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_new)
                verif_path = root / spec["paths"]["core_verification"]
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_new)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.hw"})
                        me["axiom_dependencies"]["Becoming.MasterSpine.hw"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"])
                self.assertFalse(rep["post_surgery_ready"])
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r8_noncomputable_and_multiline_named_instance_omission_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r8-ncml-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\nnoncomputable instance ncWitness : Nonempty Unit := ⟨()⟩\n"
                "instance\n  mlWitness : Nonempty Unit := ⟨()⟩\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertEqual(rep["tier_a_core"]["missing_source_decls_count"], 2)
            self.assertIn("Becoming.SeamLoop:Becoming.SeamLoop.ncWitness", rep["tier_a_core"]["missing_source_decls"])
            self.assertIn("Becoming.SeamLoop:Becoming.SeamLoop.mlWitness", rep["tier_a_core"]["missing_source_decls"])

    def test_r9_tier_a_wrong_or_aliased_source_path_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r9-srcpath-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            master_path = root / spec["flagship_lean_files"][0]
            master_sha = hashlib.sha256(master_path.read_bytes()).hexdigest()
            verif["source_paths"]["Becoming.SeamLoop"] = "becoming/Becoming/MasterSpine.lean"
            verif["source_sha256"]["Becoming.SeamLoop"] = master_sha
            verif["source_paths"]["Becoming.PremiseRecognition"] = "becoming/Becoming/MasterSpine.lean"
            verif["source_sha256"]["Becoming.PremiseRecognition"] = master_sha
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreater(rep["tier_a_core"]["stale_source_count"], 0)
            self.assertTrue(
                any("noncanonical-path:Becoming.SeamLoop:" in s for s in rep["tier_a_core"]["stale_sources"])
            )

    def test_r9_tier_a_omitted_authored_axiom_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r9-axiom-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace("\nend Becoming.SeamLoop", "\naxiom unrecorded : False\nend Becoming.SeamLoop")
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertIn("Becoming.SeamLoop:Becoming.SeamLoop.unrecorded", rep["tier_a_core"]["missing_source_decls"])

    def test_r9_multiline_compound_end_blocks_outside_theorem(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r9-mlend-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=False)
            edr_path = root / spec["flagship_lean_files"][6]
            verif_path = root / spec["paths"]["core_verification"]
            src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "section PartC\nsection Inner\nend\n  PartC.Inner\ntheorem ordinary : 1 = 1 := rfl",
            )
            _write_text(edr_path, src)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(src)
            for me in verif["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.ordinary"}]
                    me["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.ordinary": []}
                    me["theorems"] = 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"])
            self.assertFalse(rep["flagship_scan"]["part_c_promoted"])
            self.assertNotIn("ordinary", rep["flagship_scan"]["part_c_matched_decls"])

    def test_r9_spaced_paren_unit_caught_and_quoted_root_unit_not_false_positive(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r9-unit-sp-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef hwSpaced : Prop := (fun (_ : (Unit) ) => True) ()\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.hwSpaced"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.hwSpaced"] = []
            _write_json(verif_path, verif)
            rep_bad = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_bad["ok"])
            self.assertEqual(rep_bad["flagship_scan"]["hollow_firewall_hits_total"], 1)

            # Quoted single-component identifier `«_root_.Unit»` != `_root_.Unit` must NOT false-positive
            ms_ok = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef «_root_.Unit» : Type := Bool\n"
                "def okFun : «_root_.Unit» → Prop := fun (_ : «_root_.Unit») => True\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_ok)
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"] = [d for d in me["declarations"] if d["name"] != "Becoming.MasterSpine.hwSpaced"]
                    me["declarations"].extend([
                        {"kind": "def", "name": "Becoming.MasterSpine.«_root_.Unit»"},
                        {"kind": "def", "name": "Becoming.MasterSpine.okFun"},
                    ])
                    me["axiom_dependencies"].pop("Becoming.MasterSpine.hwSpaced", None)
                    me["axiom_dependencies"]["Becoming.MasterSpine.«_root_.Unit»"] = []
                    me["axiom_dependencies"]["Becoming.MasterSpine.okFun"] = []
            _write_json(verif_path, verif)
            rep_ok = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep_ok["ok"])
            self.assertEqual(rep_ok["flagship_scan"]["hollow_firewall_hits_total"], 0)

    def test_r10_non_becoming_archive_redirect_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r10-canon-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            lean_root = verif_path.parent.parent
            arch_file = lean_root / "becoming/becoming-checks/20261125T000000Z/GenerativeCore.lean"
            arch_src = _wrap_mod("GenerativeCore", "theorem extra_archive_only : 1 = 1 := rfl")
            _write_text(arch_file, arch_src)
            arch_sha = _sha256(arch_src)
            verif["core_closure"].append("GenerativeCore")
            verif["source_paths"]["GenerativeCore"] = "becoming/becoming-checks/20261125T000000Z/GenerativeCore.lean"
            verif["source_sha256"]["GenerativeCore"] = arch_sha
            verif["modules"].append({
                "module": "GenerativeCore",
                "theorems": 1,
                "declarations": [{"kind": "theorem", "name": "GenerativeCore.extra_archive_only"}],
                "axiom_dependencies": {"GenerativeCore.extra_archive_only": []},
            })
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertTrue(
                any("noncanonical-path:GenerativeCore:" in s for s in rep["tier_a_core"]["stale_sources"])
            )

    def test_r10_recorded_axiom_kind_with_empty_deps_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r10-axkind-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace("\nend Becoming.SeamLoop", "\naxiom unrecorded : False\nend Becoming.SeamLoop")
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "axiom", "name": "Becoming.SeamLoop.unrecorded"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.unrecorded"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreaterEqual(rep["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r10_long_comment_before_anchor_hollow_firewall_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r10-longcmt-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            pad = "x" * 250
            ms_new = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                f"\ndef fwCall : Prop := K6EthicsFirewallProp Unit () /-- {pad} -/ (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_new)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwCall"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwCall"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r10_noncomputable_section_part_c_promoted(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r10-ncsec-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            edr_path = root / spec["flagship_lean_files"][6]
            verif_path = root / spec["paths"]["core_verification"]
            src = _wrap_mod(
                "Becoming.EndogenousDetectionRace",
                "noncomputable section PartC\ntheorem nc_watch : 1 = 1 := rfl\nend PartC",
            )
            _write_text(edr_path, src)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.EndogenousDetectionRace"] = _sha256(src)
            for me in verif["modules"]:
                if me["module"] == "Becoming.EndogenousDetectionRace":
                    me["declarations"] = [{"kind": "theorem", "name": "Becoming.EndogenousDetectionRace.nc_watch"}]
                    me["axiom_dependencies"] = {"Becoming.EndogenousDetectionRace.nc_watch": []}
                    me["theorems"] = 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep["ok"])
            self.assertTrue(rep["flagship_scan"]["part_c_promoted"])
            self.assertIn("nc_watch", rep["flagship_scan"]["part_c_receipt_matched"])

    def test_r10_json_spec_hollow_patterns_reject_quoted_root_unit(self) -> None:
        spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
        bar2 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_2_subtraction_honesty_surgery")
        pats = [re.compile(p, re.S) for p in bar2["hollow_firewall_patterns"]]
        self.assertFalse(any(p.search("fun (_ : «_root_.Unit») => True") for p in pats))
        self.assertTrue(any(p.search("fun (_ : _root_.«Unit») => True") for p in pats))
        self.assertTrue(any(p.search("fun (_ : (Unit) ) => True") for p in pats))

    def test_r11_truncated_core_modules_against_producer_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r11-core-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            producer_path = verif_path.parent / "check_becoming.py"
            extra_mod = "Becoming.ExtraCore"
            extra_file = verif_path.parent / "Becoming/ExtraCore.lean"
            extra_src = _wrap_mod(extra_mod, "theorem extra_core_ok : 1 = 1 := rfl")
            _write_text(extra_file, extra_src)
            producer_core = list(verif["core_modules"]) + [extra_mod]
            _write_text(producer_path, f"CORE = {json.dumps(producer_core)}\n")
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertTrue(any("check_becoming.py CORE" in e for e in rep["base_errors"]))

    def test_r11_private_axiom_in_source_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r11-privax-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\nprivate axiom hidden : False\ntheorem published : False := hidden\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreaterEqual(rep["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r11_anchor_long_tuple_arg_caught_and_unrelated_trailing_lambda_not_false_positive(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r11-anchor-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            long_tuple = "(" + ", ".join(f"arg_{i:02d}" for i in range(45)) + ")"
            self.assertGreater(len(long_tuple), 300)

            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                f"\ndef fwLongTuple : Prop := K6EthicsFirewallProp {long_tuple} f (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwLongTuple"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwLongTuple"] = []
            _write_json(verif_path, verif)
            rep_bad = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_bad["ok"])
            self.assertEqual(rep_bad["flagship_scan"]["hollow_firewall_hits_total"], 1)

            ms_ok = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwOkTrail : Prop := K6EthicsFirewallProp p f (fun x => x = x) ∧ (fun _ => True) true\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_ok)
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"] = [d for d in me["declarations"] if d["name"] != "Becoming.MasterSpine.fwLongTuple"]
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwOkTrail"})
                    me["axiom_dependencies"].pop("Becoming.MasterSpine.fwLongTuple", None)
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwOkTrail"] = []
            _write_json(verif_path, verif)
            rep_ok = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep_ok["ok"])
            self.assertEqual(rep_ok["flagship_scan"]["hollow_firewall_hits_total"], 0)

    def test_r11_json_spec_anchor_pattern_handles_long_gap(self) -> None:
        spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
        bar2 = next(b for b in spec["freeze_bar"] if b["id"] == "bar_2_subtraction_honesty_surgery")
        pats = [re.compile(p, re.S) for p in bar2["hollow_firewall_patterns"]]
        contract_anchors = bar2["hollow_firewall_anchor_contract"]["anchors"]
        self.assertEqual(
            set(contract_anchors.keys()),
            set(cff._ANCHOR_LAW_SPECS.keys()),
        )
        long_gap = "(" + ", ".join(f"x_{i}" for i in range(60)) + ")"
        self.assertGreater(len(long_gap), 250)
        sample = f"K6EthicsFirewallProp p f ({long_gap} := x) (fun _ => True)"
        am = cff._ANCHOR_FIREWALL_RE.search(sample)
        law_span = cff._extract_anchor_law_arg_span(am.group(0), sample, am.start(), am.end())
        self.assertIsNotNone(law_span)
        self.assertFalse(any(p.search("fun (_ : «_root_.Unit») => True") for p in pats))

    def test_r12_set_option_in_private_axiom_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r12-setax-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\nset_option autoImplicit false in private axiom hidden : False\ntheorem published : False := hidden\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreaterEqual(rep["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r12_named_and_unparenthesized_anchor_law_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r12-namedfun-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            for name, expr in (
                ("fwNamed", "K6EthicsFirewallProp () () (MasterLaw := fun _ => True)"),
                ("fwBare", "K6EthicsFirewallProp () () fun _ => True"),
                ("fwPipe", "K6EthicsFirewallProp () () <| fun _ => True"),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

    def test_r12_non_law_pos_lambda_not_false_positive(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r12-posfun-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_ok = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwPosLam : Prop := K6EthicsFirewallProp (fun _ => True) () (fun _ => False)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_ok)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwPosLam"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwPosLam"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 0)

    def test_r12_multiline_private_modifier_and_json_conjunction_stop(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r12-mlpriv-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_new = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\nprivate\ndef hidden_def : Nat := 1\nprivate\ntheorem hidden_thm : hidden_def = 1 := rfl\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_new)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_new)
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertTrue(rep["base_invariants_ok"], rep)
            self.assertEqual(rep["tier_a_core"]["missing_source_decls_count"], 0)

        spec_live = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
        bar2 = next(b for b in spec_live["freeze_bar"] if b["id"] == "bar_2_subtraction_honesty_surgery")
        contract_anchors = bar2["hollow_firewall_anchor_contract"]["anchors"]
        self.assertEqual({k: v for k, v in contract_anchors.items()}, {k: v[0] for k, v in cff._ANCHOR_LAW_SPECS.items()})
        s_stop = "K6EthicsFirewallProp () () honestLaw ∧ ((fun _ => True) false)"
        am_stop = cff._ANCHOR_FIREWALL_RE.search(s_stop)
        span_stop = cff._extract_anchor_law_arg_span(am_stop.group(0), s_stop, am_stop.start(), am_stop.end())
        self.assertIsNotNone(span_stop)
        self.assertEqual(s_stop[span_stop[0] : span_stop[1]], "honestLaw")
        s_named = "K6EthicsFirewallProp () () (MasterLaw := fun _ => True)"
        am_named = cff._ANCHOR_FIREWALL_RE.search(s_named)
        span_named = cff._extract_anchor_law_arg_span(am_named.group(0), s_named, am_named.start(), am_named.end())
        self.assertEqual(s_named[span_named[0] : span_named[1]], "fun _ => True")

    def test_r13_bang_axiom_rejected_and_guillemet_axiom_ident_allowed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r13-bangax-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]

            seam_bad = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\nset_option autoImplicit false in private axiom hidden! : False\ntheorem published : False := hidden!\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_bad)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif)
            rep_bad = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_bad["base_invariants_ok"])
            self.assertGreaterEqual(rep_bad["tier_a_core"]["nonempty_authored_axioms_count"], 1)

            seam_ok = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\ndef «an axiom example name» : Nat := 0\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_ok)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"] = [d for d in me["declarations"] if d["name"] != "Becoming.SeamLoop.published"]
                    me["declarations"].append({"kind": "def", "name": "Becoming.SeamLoop.«an axiom example name»"})
                    me["axiom_dependencies"].pop("Becoming.SeamLoop.published", None)
                    me["axiom_dependencies"]["Becoming.SeamLoop.«an axiom example name»"] = []
                    me["theorems"] -= 1
            _write_json(verif_path, verif)
            rep_ok = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertTrue(rep_ok["base_invariants_ok"], rep_ok)
            self.assertEqual(rep_ok["tier_a_core"]["nonempty_authored_axioms_count"], 0)

    def test_r13_guillemet_named_law_and_parenthesized_partial_call_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r13-partwrap-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]

            for name, expr in (
                ("fwGuilNamed", "K6EthicsFirewallProp () () («MasterLaw» := fun _ => True)"),
                ("fwPartWrap", "(K6EthicsFirewallProp () () (D := Unit)) (fun _ => True)"),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep_bad = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep_bad["ok"], name)
                self.assertEqual(rep_bad["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

            ms_ok = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwOuterCtrl : Prop := outerFn (K6EthicsFirewallProp () ()) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_ok)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwOuterCtrl"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwOuterCtrl"] = []
            _write_json(verif_path, verif)
            rep_ok = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep_ok["ok"], rep_ok)
            self.assertEqual(rep_ok["flagship_scan"]["hollow_firewall_hits_total"], 0)

    def test_r13_json_spec_allows_paren_conjunction_and_still_stops_top_level_and(self) -> None:
        spec_live = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
        bar2 = next(b for b in spec_live["freeze_bar"] if b["id"] == "bar_2_subtraction_honesty_surgery")
        self.assertIn("K6EthicsFirewallProp", bar2["hollow_firewall_anchor_contract"]["anchors"])
        for call in (
            "K6EthicsFirewallProp (True ∧ True) () (D := Unit) (fun _ => True)",
            "K6EthicsFirewallProp (((((True ∧ True))))) () (D := Unit) (fun _ => True)",
            "(K6EthicsFirewallProp () () (D := Unit)) (fun _ => True)",
            "K6EthicsFirewallProp () () («MasterLaw» := fun _ => True)",
        ):
            am = cff._ANCHOR_FIREWALL_RE.search(call)
            span = cff._extract_anchor_law_arg_span(am.group(0), call, am.start(), am.end())
            self.assertIsNotNone(span, call)
            in_s, in_e = cff._unwrap_span_parens(call, span[0], span[1])
            fm = cff._FUN_KW_RE.match(call, in_s)
            self.assertIsNotNone(fm, call)
            self.assertIsNotNone(cff._match_hollow_unit_lambda(call, fm.end(), require_unit_type=False), call)
        s_stop = "K6EthicsFirewallProp () () honestLaw ∧ ((fun _ => True) false)"
        am_s = cff._ANCHOR_FIREWALL_RE.search(s_stop)
        span_s = cff._extract_anchor_law_arg_span(am_s.group(0), s_stop, am_s.start(), am_s.end())
        self.assertIsNone(cff._FUN_KW_RE.match(s_stop, span_s[0]))

    def test_r13_parenthesized_conjunction_runtime_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r13-pand-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwParenAnd : Prop := K6EthicsFirewallProp (True ∧ True) () (D := Unit) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwParenAnd"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwParenAnd"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r14_guillemet_with_quote_does_not_hide_axiom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r14-gquote-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_bad = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                '\nprivate def «odd " name» : Nat := 0\nset_option autoImplicit false in private axiom hidden! : False\ntheorem published : False := hidden!\nend Becoming.SeamLoop',
            )
            _write_text(seam_path, seam_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreaterEqual(rep["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r14_type_annotated_partial_anchor_call_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r14-tyann-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwTyAnn : Prop := (K6EthicsFirewallProp () () (D := Unit) : (Unit → Prop) → Prop) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwTyAnn"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwTyAnn"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r14_unicode_outer_caller_not_false_positive_and_deep_parens_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r14-unicode-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]

            ms_ok = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwUnicodeCtrl : Prop := φ (K6EthicsFirewallProp () () (D := Unit)) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_ok)
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwUnicodeCtrl"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwUnicodeCtrl"] = []
            _write_json(verif_path, verif)
            rep_ok = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep_ok["ok"], rep_ok)
            self.assertEqual(rep_ok["flagship_scan"]["hollow_firewall_hits_total"], 0)

            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwDeepParens : Prop := K6EthicsFirewallProp ((((True ∧ True)))) () (D := Unit) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"] = [d for d in me["declarations"] if d["name"] != "Becoming.MasterSpine.fwUnicodeCtrl"]
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwDeepParens"})
                    me["axiom_dependencies"].pop("Becoming.MasterSpine.fwUnicodeCtrl", None)
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwDeepParens"] = []
            _write_json(verif_path, verif)
            rep_bad = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep_bad["ok"], rep_bad)
            self.assertEqual(rep_bad["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r15_multiline_guillemet_with_quote_does_not_hide_axiom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r15-mlgquote-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_bad = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                '\nprivate def «odd "\n name» : Nat := 0\nset_option autoImplicit false in private axiom hidden! : False\ntheorem published : False := hidden!\nend Becoming.SeamLoop',
            )
            _write_text(seam_path, seam_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreaterEqual(rep["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r15_type_annotated_and_show_from_law_arg_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r15-showty-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            for name, expr in (
                ("fwAnnLaw", "K6EthicsFirewallProp () () (D := Unit) ((fun _ => True) : Unit → Prop)"),
                ("fwShowLaw", "K6EthicsFirewallProp () () (D := Unit) (show Unit → Prop from fun _ => True)"),
                ("fwPipeShowLaw", "K6EthicsFirewallProp () () (D := Unit) <| show Unit → Prop from fun _ => True"),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

    def test_r15_paren_inside_guillemet_arg_does_not_break_scan(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r15-gparen-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\nprivate def «value)» : Nat := 0\ndef fwGParen : Prop := K6EthicsFirewallProp («value)») () (D := Unit) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwGParen"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwGParen"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r15_unicode_script_caller_not_false_positive(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r15-wp-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_ok = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwWeierstrassCtrl : Prop := ℘ (K6EthicsFirewallProp () () (D := Unit)) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_ok)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwWeierstrassCtrl"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwWeierstrassCtrl"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 0)

    def test_r16_char_literal_guillemets_do_not_hide_axiom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r16-charax-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_bad = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                "\nprivate def leftMark : Char := '«'\nset_option autoImplicit false in private axiom hidden! : False\nprivate def rightMark : Char := '»'\ntheorem published : False := hidden!\nend Becoming.SeamLoop",
            )
            _write_text(seam_path, seam_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreaterEqual(rep["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r16_char_literal_paren_arg_does_not_hide_hollow_law(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r16-charparen-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwCharParen : Prop := K6EthicsFirewallProp (')') () (D := Unit) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwCharParen"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwCharParen"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r16_multiline_guillemet_with_end_does_not_truncate_anchor_scan(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r16-mlendg-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\nprivate def «some\nend marker» : Nat := 0\ndef fwMlEnd : Prop := K6EthicsFirewallProp «some\nend marker» () (D := Unit) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwMlEnd"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwMlEnd"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r16_piped_by_exact_hollow_law_caught(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r16-pipeby-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwPipeBy : Prop := K6EthicsFirewallProp () () (D := Unit) <| by exact fun _ => True\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwPipeBy"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwPipeBy"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r16_unicode_infix_operator_not_mistaken_for_outer_caller(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r16-infix-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            for name, expr in (
                ("fwAsymp", "True ≍ (K6EthicsFirewallProp () () (D := Unit)) (fun _ => True)"),
                ("fwOdot", "True ⊙ (K6EthicsFirewallProp () () (D := Unit)) (fun _ => True)"),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

    def test_r17_bare_char_and_string_args_do_not_hide_hollow_law(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r17-charstr-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            for name, expr in (
                ("fwBareChar", "K6EthicsFirewallProp 'x' () (D := Unit) (fun _ => True)"),
                ("fwBareStr", 'K6EthicsFirewallProp "hello world" () (D := Unit) (fun _ => True)'),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

    def test_r17_letterlike_outer_caller_not_false_positive(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r17-rx-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_ok = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                "\ndef fwRxCtrl : Prop := ℞ (K6EthicsFirewallProp () () (D := Unit)) (fun _ => True)\nend Becoming.MasterSpine",
            )
            _write_text(ms_path, ms_ok)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_ok)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwRxCtrl"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwRxCtrl"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertTrue(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 0)

    def test_r18_escaped_and_raw_string_args_do_not_hide_hollow_law(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r18-escraw-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            for name, expr in (
                ("fwEscStr", 'K6EthicsFirewallProp "a\\"b" () (D := Unit) (fun _ => True)'),
                ("fwRawStr", 'K6EthicsFirewallProp r#"hello world"# () (D := Unit) (fun _ => True)'),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

    def test_r18_interpolated_string_arg_does_not_hide_hollow_law(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r18-interp-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            ms_bad = ms_orig.replace(
                "\nend Becoming.MasterSpine",
                '\ndef fwInterp : Prop := K6EthicsFirewallProp s!"hello world" () (D := Unit) (fun _ => True)\nend Becoming.MasterSpine',
            )
            _write_text(ms_path, ms_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.MasterSpine":
                    me["declarations"].append({"kind": "def", "name": "Becoming.MasterSpine.fwInterp"})
                    me["axiom_dependencies"]["Becoming.MasterSpine.fwInterp"] = []
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=True)
            self.assertFalse(rep["ok"], rep)
            self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1)

    def test_r19_nested_string_in_interp_arg_does_not_hide_hollow_law(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r19-neststr-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            for name, expr in (
                ("fwNestInterp", 'K6EthicsFirewallProp s!"{"hello world"}" () (D := Unit) (fun _ => True)'),
                ("fwDeepInterp", 'K6EthicsFirewallProp s!"{s!"{"a b"}"}" () (D := Unit) (fun _ => True)'),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = json.loads(verif_path.read_text(encoding="utf-8"))
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

    def test_r19_nested_comment_string_in_interp_does_not_hide_axiom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-r19-nestax-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_bad = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                '\nprivate def label : String := s!"{"/-"}"\nset_option autoImplicit false in private axiom hidden! : False\ntheorem published : False := hidden!\nend Becoming.SeamLoop',
            )
            _write_text(seam_path, seam_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif = json.loads(verif_path.read_text(encoding="utf-8"))
            verif["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
            for me in verif["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif)
            rep = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep["base_invariants_ok"])
            self.assertGreaterEqual(rep["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r20_spaced_and_commented_interp_string_caught(self) -> None:
        """Whitespace/comments between interp macro `s!` and quote must still lex as an interp string."""
        with tempfile.TemporaryDirectory(prefix="freeze-r20-gapinterp-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            verif_orig = json.loads(verif_path.read_text(encoding="utf-8"))
            for name, expr in (
                ("fwSpacedInterp", 'K6EthicsFirewallProp s! "{"hello world"}" () (D := Unit) (fun _ => True)'),
                ("fwCommentInterp", 'K6EthicsFirewallProp s! /- gap -/ "{"hello world"}" () (D := Unit) (fun _ => True)'),
            ):
                ms_bad = ms_orig.replace("\nend Becoming.MasterSpine", f"\ndef {name} : Prop := {expr}\nend Becoming.MasterSpine")
                _write_text(ms_path, ms_bad)
                verif = copy.deepcopy(verif_orig)
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

            _write_text(ms_path, ms_orig)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            seam_bad = seam_orig.replace(
                "\nend Becoming.SeamLoop",
                '\nprivate def label : String := s! "{"/-"}"\nset_option autoImplicit false in private axiom hidden! : False\ntheorem published : False := hidden!\nend Becoming.SeamLoop',
            )
            _write_text(seam_path, seam_bad)
            verif_ax = copy.deepcopy(verif_orig)
            verif_ax["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
            for me in verif_ax["modules"]:
                if me["module"] == "Becoming.SeamLoop":
                    me["declarations"].append({"kind": "theorem", "name": "Becoming.SeamLoop.published"})
                    me["axiom_dependencies"]["Becoming.SeamLoop.published"] = []
                    me["theorems"] += 1
            _write_json(verif_path, verif_ax)
            rep_ax = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_ax["base_invariants_ok"])
            self.assertGreaterEqual(rep_ax["tier_a_core"]["nonempty_authored_axioms_count"], 1)

    def test_r21_bang_function_call_with_brace_string_not_interp(self) -> None:
        """Ordinary `!`-suffixed calls (`echo! \"{\"`, `m! \"{\"`, `xs! \"{\"`) stay regular strings."""
        with tempfile.TemporaryDirectory(prefix="freeze-r21-bangfn-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            verif_orig = json.loads(verif_path.read_text(encoding="utf-8"))
            for name, helper, expr in (
                (
                    "fwEchoBang",
                    'private def echo! (s : String) : String := s\n',
                    'K6EthicsFirewallProp (echo! "{") () (D := Unit) (fun _ => True)',
                ),
                (
                    "fwNestXsBang",
                    'private def xs! (s : String) : String := s\n',
                    'K6EthicsFirewallProp s! "{xs! "{"}" () (D := Unit) (fun _ => True)',
                ),
            ):
                ms_bad = ms_orig.replace(
                    "\nend Becoming.MasterSpine",
                    f"\n{helper}def {name} : Prop := {expr}\nend Becoming.MasterSpine",
                )
                _write_text(ms_path, ms_bad)
                verif = copy.deepcopy(verif_orig)
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

            _write_text(ms_path, ms_orig)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            for fn_name, ax_name, thm_name in (
                ("echo!", "hidden!", "published"),
                ("m!", "hiddenM!", "publishedM"),
            ):
                seam_bad = seam_orig.replace(
                    "\nend Becoming.SeamLoop",
                    f'\nprivate def {fn_name} (s : String) : String := s\n'
                    f'private def label_{thm_name} : String := {fn_name} "{{"\n'
                    f'set_option autoImplicit false in private axiom {ax_name} : False\n'
                    f'theorem {thm_name} : False := {ax_name}\n'
                    "end Becoming.SeamLoop",
                )
                _write_text(seam_path, seam_bad)
                verif_ax = copy.deepcopy(verif_orig)
                verif_ax["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
                for me in verif_ax["modules"]:
                    if me["module"] == "Becoming.SeamLoop":
                        me["declarations"].append({"kind": "theorem", "name": f"Becoming.SeamLoop.{thm_name}"})
                        me["axiom_dependencies"][f"Becoming.SeamLoop.{thm_name}"] = []
                        me["theorems"] += 1
                _write_json(verif_path, verif_ax)
                rep_ax = cff.evaluate_freeze(root, strict_post_surgery=False)
                self.assertFalse(rep_ax["base_invariants_ok"], fn_name)
                self.assertGreaterEqual(rep_ax["tier_a_core"]["nonempty_authored_axioms_count"], 1, fn_name)

    def test_r22_unicode_letterlike_and_subscript_bang_ident_not_interp(self) -> None:
        """Unicode Letterlike (`℘s!`) and subscript (`x₁s!`) calls stay regular strings."""
        with tempfile.TemporaryDirectory(prefix="freeze-r22-uid-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            ms_path = root / spec["flagship_lean_files"][0]
            ms_orig = ms_path.read_text(encoding="utf-8")
            verif_path = root / spec["paths"]["core_verification"]
            verif_orig = json.loads(verif_path.read_text(encoding="utf-8"))
            for name, helper, expr in (
                (
                    "fwLetterlikeBang",
                    "private def ℘s! (v : String) : String := v\n",
                    'K6EthicsFirewallProp (℘s! "{") () (D := Unit) (fun _ => True)',
                ),
                (
                    "fwNestLetterlikeBang",
                    "private def ℘s! (v : String) : String := v\n",
                    'K6EthicsFirewallProp s! "{℘s! "{"}" () (D := Unit) (fun _ => True)',
                ),
            ):
                ms_bad = ms_orig.replace(
                    "\nend Becoming.MasterSpine",
                    f"\n{helper}def {name} : Prop := {expr}\nend Becoming.MasterSpine",
                )
                _write_text(ms_path, ms_bad)
                verif = copy.deepcopy(verif_orig)
                verif["source_sha256"]["Becoming.MasterSpine"] = _sha256(ms_bad)
                for me in verif["modules"]:
                    if me["module"] == "Becoming.MasterSpine":
                        me["declarations"] = [d for d in me["declarations"] if not d["name"].startswith("Becoming.MasterSpine.fw")]
                        me["declarations"].append({"kind": "def", "name": f"Becoming.MasterSpine.{name}"})
                        me["axiom_dependencies"][f"Becoming.MasterSpine.{name}"] = []
                _write_json(verif_path, verif)
                rep = cff.evaluate_freeze(root, strict_post_surgery=True)
                self.assertFalse(rep["ok"], name)
                self.assertEqual(rep["flagship_scan"]["hollow_firewall_hits_total"], 1, name)

            _write_text(ms_path, ms_orig)
            seam_path = root / spec["flagship_lean_files"][1]
            seam_orig = seam_path.read_text(encoding="utf-8")
            for fn_name, ax_name, thm_name in (
                ("℘s!", "hiddenU!", "publishedU"),
                ("x₁s!", "hiddenSub!", "publishedSub"),
            ):
                seam_bad = seam_orig.replace(
                    "\nend Becoming.SeamLoop",
                    f'\nprivate def {fn_name} (v : String) : String := v\n'
                    f'private def label_{thm_name} : String := {fn_name} "{{"\n'
                    f'set_option autoImplicit false in private axiom {ax_name} : False\n'
                    f'theorem {thm_name} : False := {ax_name}\n'
                    "end Becoming.SeamLoop",
                )
                _write_text(seam_path, seam_bad)
                verif_ax = copy.deepcopy(verif_orig)
                verif_ax["source_sha256"]["Becoming.SeamLoop"] = _sha256(seam_bad)
                for me in verif_ax["modules"]:
                    if me["module"] == "Becoming.SeamLoop":
                        me["declarations"].append({"kind": "theorem", "name": f"Becoming.SeamLoop.{thm_name}"})
                        me["axiom_dependencies"][f"Becoming.SeamLoop.{thm_name}"] = []
                        me["theorems"] += 1
                _write_json(verif_path, verif_ax)
                rep_ax = cff.evaluate_freeze(root, strict_post_surgery=False)
                self.assertFalse(rep_ax["base_invariants_ok"], fn_name)
                self.assertGreaterEqual(rep_ax["tier_a_core"]["nonempty_authored_axioms_count"], 1, fn_name)

    def test_tamper_split_toolchain_layer_counts_lake_and_kernel_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-arch-tamper-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            manifest_path = root / spec["paths"]["periphery_manifest"]
            lean_root = manifest_path.parent
            orig_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

            # 1. Split-toolchain drift on a periphery manifest entry
            split_m = copy.deepcopy(orig_manifest)
            split_m["modules"][17]["toolchain"] = "leanprover/lean4:v4.29.1"
            _write_json(manifest_path, split_m)
            rep_split = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_split["base_invariants_ok"])
            self.assertTrue(any("toolchain" in e for e in rep_split["base_errors"]))

            # 2. Wrong layer distribution (checked under exact mode)
            spec_path = root / cff.DEFAULT_SPEC_REL
            spec_exact = copy.deepcopy(spec)
            b3 = next(b for b in spec_exact["freeze_bar"] if b["id"] == "bar_3_three_tier_contracts")
            b3["tier_b"]["count_mode"] = "exact"
            _write_json(spec_path, spec_exact)
            wrong_layer = copy.deepcopy(orig_manifest)
            target_bd = next(m for m in wrong_layer["modules"] if m["layer"] == "bridges-domain")
            target_bd["layer"] = "L2-continuous"
            _write_json(manifest_path, wrong_layer)
            rep_layer = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_layer["base_invariants_ok"])
            self.assertTrue(any("layer counts" in e for e in rep_layer["base_errors"]))
            _write_json(spec_path, spec)
            _write_json(manifest_path, orig_manifest)

            # 3. Missing lakefile.toml
            lake_path = lean_root / "lakefile.toml"
            lake_orig = lake_path.read_text(encoding="utf-8")
            lake_path.unlink()
            rep_lake = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_lake["base_invariants_ok"])
            self.assertTrue(any("lakefile" in e for e in rep_lake["base_errors"]))
            _write_text(lake_path, lake_orig)

            # 4. Non-closed L0 kernel (kernel module importing downstream L1 module)
            kern_path = lean_root / "becoming/Becoming/Kernel/Modal.lean"
            kern_orig = kern_path.read_text(encoding="utf-8")
            kern_bad = "import Becoming.MasterSpine\n" + kern_orig
            _write_text(kern_path, kern_bad)
            verif_path = root / spec["paths"]["core_verification"]
            verif_orig = json.loads(verif_path.read_text(encoding="utf-8"))
            verif_bad = copy.deepcopy(verif_orig)
            verif_bad["source_sha256"]["Becoming.Kernel.Modal"] = _sha256(kern_bad)
            _write_json(verif_path, verif_bad)
            rep_kern = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_kern["base_invariants_ok"])
            self.assertFalse(rep_kern["tier_a_core"]["kernel_closed"])
            self.assertTrue(any("L0 kernel" in e for e in rep_kern["base_errors"]))

    def test_dict_keyed_modules_receipt_acceptance_and_rejection(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-dict-mods-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            manifest_path = root / spec["paths"]["periphery_manifest"]
            lean_root = manifest_path.parent
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            entry = manifest["modules"][0]
            mod_name = entry["module"]
            receipt_path = lean_root / entry["receipt"]
            orig_receipt = json.loads(receipt_path.read_text(encoding="utf-8"))

            # 1. Valid dict-keyed modules receipt (AffectiveAttractors/ImmanentChain style) passes.
            dict_receipt = copy.deepcopy(orig_receipt)
            dict_receipt["package"] = mod_name
            dict_receipt["modules"] = {
                f"{mod_name}Core": {
                    "authored_theorems": {f"{mod_name}.clean_witness": []},
                    "authored_defs": {},
                }
            }
            _write_json(receipt_path, dict_receipt)
            rep_ok = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertTrue(rep_ok["base_invariants_ok"], rep_ok["base_errors"])

            # 2. Dict-keyed modules with wrong package and missing module key is rejected.
            wrong_pkg = copy.deepcopy(dict_receipt)
            wrong_pkg["package"] = "WrongPackage"
            _write_json(receipt_path, wrong_pkg)
            rep_wrong = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_wrong["base_invariants_ok"])
            self.assertIn(mod_name, rep_wrong["tier_b_periphery"]["stale"])

            # 3. Empty dict-keyed modules is rejected.
            empty_dict = copy.deepcopy(dict_receipt)
            empty_dict["modules"] = {}
            _write_json(receipt_path, empty_dict)
            rep_empty = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_empty["base_invariants_ok"])
            self.assertIn(mod_name, rep_empty["tier_b_periphery"]["stale"])

    def test_tier_b_count_mode_at_least_allows_growth_and_blocks_regression(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-periph-at-least-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            spec_path = root / cff.DEFAULT_SPEC_REL
            bar3 = next(b for b in spec["freeze_bar"] if b.get("id") == "bar_3_three_tier_contracts")
            bar3["tier_b"]["count_mode"] = "at_least"
            _write_json(spec_path, spec)

            # Baseline passes with count_mode=at_least
            rep_base = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertTrue(rep_base["base_invariants_ok"], rep_base["base_errors"])
            self.assertEqual(rep_base["tier_b_periphery"]["count_mode"], "at_least")

            manifest_path = root / spec["paths"]["periphery_manifest"]
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            lean_root = manifest_path.parent
            extra_idx = len(manifest["modules"])
            src_extra = f"periph_{extra_idx}/PeriphMod{extra_idx}.lean"
            rec_extra = f"periph_{extra_idx}/periphmod{extra_idx}-verification.json"
            body_extra = f"-- PeriphMod{extra_idx}\ntheorem ok_{extra_idx} : True := trivial\n"
            _write_text(lean_root / src_extra, body_extra)
            _write_json(
                lean_root / rec_extra,
                {
                    "status": "passed",
                    "utc": "20261206T060000.000000Z",
                    "toolchain": "leanprover/lean4:v4.30.0-rc2",
                    "bridge_module": f"PeriphMod{extra_idx}",
                    "modules": [{"module": f"PeriphMod{extra_idx}"}],
                    "source_paths": {f"PeriphMod{extra_idx}": src_extra},
                    "source_sha256": {f"PeriphMod{extra_idx}": _sha256(body_extra)},
                },
            )
            grown = copy.deepcopy(manifest)
            grown["modules"].append(
                {
                    "module": f"PeriphMod{extra_idx}",
                    "region": "knowing",
                    "layer": "L2-continuous",
                    "package": "BecomingMath",
                    "toolchain": "leanprover/lean4:v4.30.0-rc2",
                    "mathlib": True,
                    "source": src_extra,
                    "receipt": rec_extra,
                    "checker": f"periph_{extra_idx}/check.py",
                    "record": f"rec-{extra_idx}",
                }
            )
            _write_json(manifest_path, grown)
            rep_grow = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertTrue(rep_grow["base_invariants_ok"], rep_grow["base_errors"])
            self.assertEqual(rep_grow["tier_b_periphery"]["total"], extra_idx + 1)

            # Stale extra module still fails
            _write_text(lean_root / src_extra, body_extra + "\n-- drift\n")
            rep_stale = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_stale["base_invariants_ok"])
            self.assertEqual(rep_stale["tier_b_periphery"]["stale_count"], 1)
            _write_text(lean_root / src_extra, body_extra)

            # Unknown layer fails
            bad_layer = copy.deepcopy(grown)
            bad_layer["modules"][-1]["layer"] = "mystery-layer"
            _write_json(manifest_path, bad_layer)
            rep_layer = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_layer["base_invariants_ok"])
            self.assertTrue(any("unexpected layer" in e for e in rep_layer["base_errors"]))

            # Regression below floor fails
            shrunk = copy.deepcopy(manifest)
            shrunk["modules"].pop()
            _write_json(manifest_path, shrunk)
            rep_shrink = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_shrink["base_invariants_ok"])
            self.assertTrue(any("expected at least" in e for e in rep_shrink["base_errors"]))

    def test_tier_b_count_mode_dynamic_allows_shell_retirement_and_requires_mothers(self) -> None:
        with tempfile.TemporaryDirectory(prefix="freeze-periph-dynamic-") as tmp:
            root = Path(tmp)
            spec = _build_synthetic_repo(root, post_surgery_clean=True)
            spec_path = root / cff.DEFAULT_SPEC_REL
            bar3 = next(b for b in spec["freeze_bar"] if b.get("id") == "bar_3_three_tier_contracts")
            manifest_path = root / spec["paths"]["periphery_manifest"]
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            mods = manifest["modules"]
            first_mathlib = next(m["module"] for m in mods if m.get("mathlib") is True)
            bar3["tier_b"]["count_mode"] = "dynamic"
            bar3["tier_b"]["required_mother_modules"] = [first_mathlib]
            _write_json(spec_path, spec)

            # Dropping a non-mother Mathlib module succeeds under dynamic mode.
            drop_candidate = next(m["module"] for m in mods if m.get("mathlib") is True and m["module"] != first_mathlib)
            shrunk = copy.deepcopy(manifest)
            shrunk["modules"] = [m for m in mods if m["module"] != drop_candidate]
            _write_json(manifest_path, shrunk)
            rep_shrunk = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertTrue(rep_shrunk["base_invariants_ok"], rep_shrunk["base_errors"])
            self.assertEqual(rep_shrunk["tier_b_periphery"]["count_mode"], "dynamic")

            # Dropping a required mother module fails cleanly.
            missing_mother = copy.deepcopy(manifest)
            missing_mother["modules"] = [m for m in mods if m["module"] != first_mathlib]
            _write_json(manifest_path, missing_mother)
            rep_missing = cff.evaluate_freeze(root, strict_post_surgery=False)
            self.assertFalse(rep_missing["base_invariants_ok"])
            self.assertTrue(
                any("missing required mother module" in err for err in rep_missing["base_errors"]),
                rep_missing["base_errors"],
            )


if __name__ == "__main__":
    unittest.main()
