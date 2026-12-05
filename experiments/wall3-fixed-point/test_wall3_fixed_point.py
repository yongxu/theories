#!/usr/bin/env python3
"""Black-box acceptance and negative-tamper test suite for W3F1 Wall 3 Fixed Point (M1).

Pure Python stdlib, `-B -O`-safe (zero bare `assert` statements).
Never edits product/Lean/daoli/daoli-wasm files; tests observable repository
invariants, M1 census & boundary artifacts, freeze hashes, and cross-session
disjointness.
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
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_ROOT = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
DAOLI_WASM_ROOT = REPO_ROOT / "daoli-wasm"
CENSUS_PATH = HERE / "wall3_census.json"
VERIFIER_PATH = HERE / "verify_wall3_fixed_point.py"

FROZEN_KERNEL_WASM_BYTES = 155753
FROZEN_KERNEL_WASM_SHA256 = "ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa"
FROZEN_KERNEL_FILES_SHA256: dict[str, str] = {
    "daoli-wasm/crates/daoli-kernel-wasm/Cargo.toml": "518d90f6ce8823a7b4e15b6e895d8acaba118b2059b2a519e0685392c58f364b",
    "daoli-wasm/crates/daoli-kernel-wasm/build.rs": "11e7aa8a66ca1a64feca379f1461d9d986c287a6b9574a1ca9fde3ccd1a894a9",
    "daoli-wasm/crates/daoli-kernel-wasm/src/lib.rs": "552a23d73c22b3348d72be3ccf47ed8f7f2675039447c4ed7eaed9336b2ee82f",
    "daoli-wasm/crates/daoli-kernel/Cargo.toml": "1014479563c915245229e308e683b516baade712c082e9fb219eb8d472a9feab",
    "daoli-wasm/crates/daoli-kernel/src/budget.rs": "b7ac4fdcd0469a57468f03a03b7095a35eb831596201da2e658b9a152e3ba8ad",
    "daoli-wasm/crates/daoli-kernel/src/check.rs": "02858566e057dd8f59ac81f679dde516f1a76cf1cd74fb85914c09d171ebed16",
    "daoli-wasm/crates/daoli-kernel/src/dcert.rs": "33585bdb3bf963d3c82d5fcc8281379270937a69dcfcf8b727ef888d16c35064",
    "daoli-wasm/crates/daoli-kernel/src/decimal.rs": "6b2f8f13ac13f34e3422127124696038641a99ca5d17414cebeb221075847e2f",
    "daoli-wasm/crates/daoli-kernel/src/env.rs": "20e2b859c6a268109d09c8643680d3807d4dbf85a0969ae9e2b2e1cb9b12efc3",
    "daoli-wasm/crates/daoli-kernel/src/error.rs": "d1829f414686ee33f9094a4a07efd35f470955ef0fb918bde089359a7fe2eaa6",
    "daoli-wasm/crates/daoli-kernel/src/lean_export.rs": "af0087224cd8e1eee813ab425a2d251d427049e2a8186044f2c22365899bce22",
    "daoli-wasm/crates/daoli-kernel/src/level.rs": "34b9809dae2d0ab7562cdb0279e3f0e055cd3ea1bec8aa05e35a01374e508cc2",
    "daoli-wasm/crates/daoli-kernel/src/lib.rs": "58f8b2db970f79eb0daa36d09532750344ee35eaa00e680ef35cc8d2b2608f9c",
    "daoli-wasm/crates/daoli-kernel/src/sha256.rs": "c46bc2571e1bad14cde4a2dbce9fec7f38af4048e36bd2a263cf86d325e62c5c",
    "daoli-wasm/crates/daoli-kernel/src/taint.rs": "030e4e25ceff3bd99fdd4558fefda7b25d79a862fab09c8b73731dbb14a0e09f",
    "daoli-wasm/crates/daoli-kernel/src/term.rs": "1f78427e37466746375db8ec62443c35cf149998dcd78d409b9cd31d1d2b0885",
    "daoli-wasm/crates/daoli-kernel/tests/audit_a1_a7_regressions.rs": "3c8eed2ef70c1590356e464c87a8ce74ae1bf4d287f5eb68bc64d3c91356d96b",
    "daoli-wasm/crates/daoli-kernel/tests/k_atk_suite.rs": "f03ae449c898ba88c9bcf2600cecb7c22ce7ec6cdc0742f51b9e532cd8835ac7",
}

EXPECTED_WALL3_PACKAGES = frozenset({
    "BecomingKernel",
    "BecomingSpine",
    "Becoming",
    "DaoliGrammar",
    "StructuralBasis",
    "BoundaryCalculus",
    "CompilerTarget",
    "DaoliUCIC",
    "DaoliL2",
    "CharacterPolymorphism",
})

EXPECTED_WALL3_DIRS: dict[str, str] = {
    "daoli-grammar": "DaoliGrammar",
    "structural-basis": "StructuralBasis",
    "boundary-calculus": "BoundaryCalculus",
    "compiler-target": "CompilerTarget",
    "daoli-ucic-metatheory": "DaoliUCIC",
    "daoli-l2": "DaoliL2",
    "character-polymorphism": "CharacterPolymorphism",
    "daoli-grammar-host-bridge": "DaoliGrammarHostBridge",
}

EXPECTED_KERNEL_CORE_FILES = (
    "Becoming/Prelude.lean",
    "Becoming/CoreHelpers.lean",
    "Becoming/Kernel/Modal.lean",
    "Becoming/Kernel/PredicateIteration.lean",
    "Becoming/Kernel/DissipativeOpen.lean",
    "Becoming/Kernel/Enriched.lean",
    "Becoming/Kernel/Diagonal.lean",
    "Becoming/Kernel/FiniteCounting.lean",
)

EXPECTED_HOST_ONLY_MODULES = (
    "DaoliGrammarHostBridge",
    "CharacterPolymorphism.InformationBounds",
    "CompilerTarget.Periphery",
    "DaoliNativePeriphery",
    "DaoliNativeSynthesis",
    "DaoliL2Periphery",
)

EXPECTED_WALL4_MARKERS = (
    "Becoming.Kernel.Diagonal",
    "OpenSlot",
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    return _sha256_bytes(path.read_bytes())


def _git_changed_files() -> set[str]:
    changed: set[str] = set()
    try:
        diff_out = subprocess.check_output(
            ["git", "-C", str(REPO_ROOT), "diff", "--name-only", "main...HEAD"],
            text=True,
        )
        for line in diff_out.splitlines():
            s = line.strip()
            if s:
                changed.add(s)
    except subprocess.CalledProcessError:
        pass
    st_out = subprocess.check_output(
        ["git", "-C", str(REPO_ROOT), "status", "--porcelain", "--untracked-files=all"],
        text=True,
    )
    for line in st_out.splitlines():
        if len(line) >= 4:
            p = line[3:].strip()
            if " -> " in p:
                p = p.split(" -> ")[-1].strip()
            if p:
                changed.add(p)
    return changed


def _collect_live_wall3_lean_files() -> set[str]:
    paths: set[str] = set()
    for rel_dir in EXPECTED_WALL3_DIRS:
        base = LEAN_ROOT / rel_dir
        for fp in base.rglob("*.lean"):
            if any(part in {".lake", "history", "__pycache__"} for part in fp.parts):
                continue
            paths.add(fp.relative_to(REPO_ROOT).as_posix())
    for rel_file in EXPECTED_KERNEL_CORE_FILES:
        fp = LEAN_ROOT / "becoming" / rel_file
        if fp.is_file():
            paths.add(fp.relative_to(REPO_ROOT).as_posix())
    return paths


def _extract_module_records(census: dict[str, Any]) -> list[dict[str, Any]]:
    raw = census.get("modules")
    if raw is None:
        raw = census.get("lean_modules")
    records: list[dict[str, Any]] = []
    if isinstance(raw, list):
        for item in raw:
            if isinstance(item, dict):
                records.append(item)
    elif isinstance(raw, dict):
        for key, item in raw.items():
            if isinstance(item, dict):
                rec = dict(item)
                rec.setdefault("module", key)
                records.append(rec)
    packages = census.get("packages") or census.get("wall3_packages")
    if isinstance(packages, dict):
        for pkg_name, pkg_obj in packages.items():
            if isinstance(pkg_obj, dict):
                mods = pkg_obj.get("modules")
                if isinstance(mods, list):
                    for item in mods:
                        if isinstance(item, dict):
                            rec = dict(item)
                            rec.setdefault("package", pkg_name)
                            records.append(rec)
    elif isinstance(packages, list):
        for pkg_obj in packages:
            if isinstance(pkg_obj, dict):
                pkg_name = pkg_obj.get("name") or pkg_obj.get("package")
                mods = pkg_obj.get("modules")
                if isinstance(mods, list):
                    for item in mods:
                        if isinstance(item, dict):
                            rec = dict(item)
                            if pkg_name:
                                rec.setdefault("package", pkg_name)
                            records.append(rec)
    return records


def _extract_boundary_label(rec: dict[str, Any]) -> str:
    for key in (
        "boundary",
        "wall_boundary",
        "wall_classification",
        "classification",
        "wall_scope",
        "scope",
        "tier",
    ):
        val = rec.get(key)
        if isinstance(val, str) and val.strip():
            return val.strip().lower()
    return ""


def _is_internal_wall3_label(label: str) -> bool:
    if not label:
        return False
    if any(tok in label for tok in ("external", "host_lean_only", "wall4", "wall_4", "excluded", "periphery")):
        return False
    return any(tok in label for tok in ("wall3_internal", "wall_3_internal", "internal", "core", "wall3_core"))


def _is_host_lean_only_label(label: str) -> bool:
    return any(tok in label for tok in ("host_lean_only", "wall3_external", "wall_3_external", "external"))


def _is_wall4_excluded_label(label: str) -> bool:
    return any(tok in label for tok in ("wall4", "wall_4", "excluded", "stratified"))


def validate_census_contract(census: dict[str, Any], live_files: set[str]) -> list[str]:
    """Black-box semantic contract validator for M1 `wall3_census.json`."""
    errors: list[str] = []
    if not isinstance(census, dict):
        return ["census root must be a JSON object"]

    if not census.get("schema_version"):
        errors.append("missing schema_version")

    raw_text = json.dumps(census, ensure_ascii=False)
    if "HarmonyAesthetics" in raw_text or "harmony-aesthetics-lab" in raw_text:
        errors.append("HarmonyAesthetics disjointness violation in census")

    records = _extract_module_records(census)
    if not records:
        errors.append("census contains zero module records")
        return errors

    covered_packages: set[str] = set()
    pkg_container = census.get("packages") or census.get("wall3_packages")
    if isinstance(pkg_container, dict):
        covered_packages.update(str(k) for k in pkg_container)
    elif isinstance(pkg_container, list):
        for item in pkg_container:
            if isinstance(item, dict):
                name = item.get("name") or item.get("package")
                if name:
                    covered_packages.add(str(name))
            elif isinstance(item, str):
                covered_packages.add(item)

    covered_paths: set[str] = set()
    by_module_name: dict[str, list[dict[str, Any]]] = {}
    for rec in records:
        pkg = rec.get("package")
        if isinstance(pkg, str) and pkg:
            covered_packages.add(pkg)
        mod = rec.get("module") or rec.get("name") or ""
        if isinstance(mod, str) and mod:
            by_module_name.setdefault(mod, []).append(rec)

        for pfield in ("path", "file", "source", "rel_path"):
            pval = rec.get(pfield)
            if isinstance(pval, str) and pval.endswith(".lean"):
                norm = pval.lstrip("./")
                if norm.startswith("experiments/"):
                    covered_paths.add(norm)
                else:
                    covered_paths.add(
                        f"experiments/integrated-correction/general-framework/generative-basis/lean/{norm}"
                    )

        if "imports" not in rec or not isinstance(rec.get("imports"), list):
            errors.append(f"module {mod or rec}: missing list field 'imports'")
        if "axiom_policy" not in rec or not isinstance(rec.get("axiom_policy"), str):
            errors.append(f"module {mod or rec}: missing string field 'axiom_policy'")
        if not any(
            k in rec
            for k in (
                "constructors",
                "type_constructors",
                "operators",
                "combinators",
                "declarations",
                "exports",
                "exported_declarations",
            )
        ):
            errors.append(f"module {mod or rec}: missing exported constructors/operators/declarations")
        if not _extract_boundary_label(rec):
            errors.append(f"module {mod or rec}: missing boundary classification")

    missing_pkgs = sorted(EXPECTED_WALL3_PACKAGES - covered_packages)
    if missing_pkgs:
        errors.append(f"missing Wall 3 packages: {missing_pkgs}")

    missing_files = sorted(live_files - covered_paths)
    if missing_files:
        errors.append(f"incomplete Wall 3 .lean file coverage ({len(missing_files)} missing): {missing_files[:10]}")

    # Wall 4 exclusion checks: Becoming.Kernel.Diagonal and OpenSlot must never be Wall 3 internal.
    diag_recs = by_module_name.get("Becoming.Kernel.Diagonal", [])
    if not diag_recs:
        errors.append("Becoming.Kernel.Diagonal missing from census")
    else:
        for rec in diag_recs:
            lbl = _extract_boundary_label(rec)
            if _is_internal_wall3_label(lbl) or not _is_wall4_excluded_label(lbl):
                errors.append(f"Becoming.Kernel.Diagonal must be classified as Wall 4 excluded, got {lbl!r}")

    wall4_blob = json.dumps(
        {
            k: census.get(k)
            for k in ("wall4_excluded", "wall_4_excluded", "boundaries", "wall_classification", "exclusions")
            if k in census
        },
        ensure_ascii=False,
    )
    if "OpenSlot" not in raw_text or "Diagonal" not in raw_text:
        errors.append("Wall 4 exclusion markers ('Diagonal' and 'OpenSlot') must be explicitly recorded")
    if "OpenSlot" in wall4_blob or any(
        "OpenSlot" in json.dumps(r, ensure_ascii=False) and _is_wall4_excluded_label(_extract_boundary_label(r))
        for r in records
    ):
        pass
    else:
        # Also allow OpenSlot recorded inside module-level wall4_symbols / excluded_symbols
        has_openslot_wall4 = any(
            "OpenSlot" in json.dumps(r.get("wall4_symbols") or r.get("excluded_symbols") or r.get("wall4_exclusions") or "", ensure_ascii=False)
            for r in records
        )
        if not has_openslot_wall4:
            errors.append("OpenSlot must be explicitly tracked under Wall 4 exclusions")

    # Wall 3 external (host_lean_only) separation checks.
    for ext_mod in EXPECTED_HOST_ONLY_MODULES:
        recs = by_module_name.get(ext_mod, [])
        if not recs:
            errors.append(f"Wall 3 external module missing from census: {ext_mod}")
            continue
        for rec in recs:
            lbl = _extract_boundary_label(rec)
            if _is_internal_wall3_label(lbl) or not _is_host_lean_only_label(lbl):
                errors.append(f"{ext_mod} must be separated as host_lean_only / wall3_external, got {lbl!r}")

    # Check daoli-wasm & daoli-kernel freeze tracking.
    wasm_section = census.get("daoli_wasm") or census.get("daoli_wasm_crates") or census.get("wasm_crates")
    if not wasm_section:
        errors.append("missing daoli-wasm crate inventory in census")
    else:
        wasm_blob = json.dumps(wasm_section, ensure_ascii=False)
        if "daoli-kernel" not in wasm_blob:
            errors.append("daoli-kernel missing from census daoli_wasm section")
        if FROZEN_KERNEL_WASM_SHA256 not in raw_text:
            errors.append("frozen daoli-kernel SHA-256 missing from census")

    return errors


class Wall3FixedPointAcceptanceTests(unittest.TestCase):
    def test_zero_bare_asserts_and_pure_stdlib_in_test_and_verifier(self) -> None:
        stdlib_names = getattr(sys, "stdlib_module_names", frozenset())
        targets = [Path(__file__).resolve()]
        if VERIFIER_PATH.is_file():
            targets.append(VERIFIER_PATH)
        for path in targets:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    f"Bare `assert` forbidden for -B -O safety in {path.name}:{getattr(node, 'lineno', '?')}",
                )
                if stdlib_names:
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            top = alias.name.split(".")[0]
                            self.assertIn(top, stdlib_names, f"Non-stdlib import {top} in {path.name}")
                    elif isinstance(node, ast.ImportFrom) and node.module:
                        top = node.module.split(".")[0]
                        if top != "__future__":
                            self.assertIn(top, stdlib_names, f"Non-stdlib import {top} in {path.name}")

    def test_zero_lean_files_in_wall3_fixed_point_dir(self) -> None:
        disk_lean = sorted(p.relative_to(REPO_ROOT).as_posix() for p in HERE.rglob("*.lean"))
        self.assertEqual(disk_lean, [], f"Forbidden .lean files in experiments/wall3-fixed-point/: {disk_lean}")
        tracked_lean = subprocess.check_output(
            ["git", "-C", str(REPO_ROOT), "ls-files", "experiments/wall3-fixed-point/*.lean", "experiments/wall3-fixed-point/**/*.lean"],
            text=True,
        ).splitlines()
        self.assertEqual(tracked_lean, [], f"Forbidden tracked .lean files: {tracked_lean}")

    def test_single_active_lakefile_repo_wide(self) -> None:
        tracked = set(
            subprocess.check_output(
                ["git", "-C", str(REPO_ROOT), "ls-files", "*lakefile*"],
                text=True,
            ).splitlines()
        )
        expected = {
            "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
            "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-mathlib-pin/sources/lakefile.lean",
        }
        self.assertEqual(tracked, expected, f"Unexpected lakefile set: {sorted(tracked)}")
        untracked_tomls = [
            p.relative_to(REPO_ROOT).as_posix()
            for p in REPO_ROOT.rglob("lakefile.toml")
            if ".lake" not in p.relative_to(REPO_ROOT).parts
            and ".claude" not in p.relative_to(REPO_ROOT).parts
        ]
        self.assertEqual(
            untracked_tomls,
            ["experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml"],
            f"Found extra lakefile.toml on disk: {untracked_tomls}",
        )

    def test_daoli_kernel_freeze_hash_invariance(self) -> None:
        actual_files = {
            p.relative_to(REPO_ROOT).as_posix()
            for p in (
                list((DAOLI_WASM_ROOT / "crates/daoli-kernel").rglob("*"))
                + list((DAOLI_WASM_ROOT / "crates/daoli-kernel-wasm").rglob("*"))
            )
            if p.is_file()
        }
        self.assertEqual(
            actual_files,
            set(FROZEN_KERNEL_FILES_SHA256),
            "daoli-kernel / daoli-kernel-wasm file set changed",
        )
        for rel, expected_sha in sorted(FROZEN_KERNEL_FILES_SHA256.items()):
            actual_sha = _sha256_file(REPO_ROOT / rel)
            self.assertEqual(actual_sha, expected_sha, f"Frozen daoli-kernel file modified: {rel}")

        term_rs = (DAOLI_WASM_ROOT / "crates/daoli-kernel/src/term.rs").read_text(encoding="utf-8")
        for ctor in ("Sort(", "Var(", "Const(", "Pi {", "Lam {", "App(", "Let {"):
            self.assertIn(ctor, term_rs, f"Missing frozen Term constructor {ctor}")
        for role in ("Any,", "Premise,", "Witness,", "Domain,", "Value,", "Proof,", "Motive,", "Elim,"):
            self.assertIn(role, term_rs, f"Missing frozen RoleSlot variant {role}")

        built_wasm = DAOLI_WASM_ROOT / "target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm"
        if built_wasm.is_file():
            raw = built_wasm.read_bytes()
            self.assertEqual(len(raw), FROZEN_KERNEL_WASM_BYTES, "daoli_kernel_wasm.wasm byte size drift")
            self.assertEqual(_sha256_bytes(raw), FROZEN_KERNEL_WASM_SHA256, "daoli_kernel_wasm.wasm SHA-256 drift")

        # Negative tamper check: 1-byte mutation must invalidate frozen SHA-256.
        sample_bytes = bytearray((DAOLI_WASM_ROOT / "crates/daoli-kernel/src/lib.rs").read_bytes())
        sample_bytes[0] ^= 0x01
        self.assertNotEqual(
            _sha256_bytes(bytes(sample_bytes)),
            FROZEN_KERNEL_FILES_SHA256["daoli-wasm/crates/daoli-kernel/src/lib.rs"],
        )

    def test_frozen_becoming_and_foundation_freeze_untouched(self) -> None:
        changed = _git_changed_files()
        forbidden = sorted(
            p for p in changed
            if p.startswith("experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/")
            or p == "_process/FOUNDATION-FREEZE-v1.json"
        )
        self.assertEqual(forbidden, [], f"Frozen Becoming core or freeze charter modified: {forbidden}")

    def test_harmony_aesthetics_disjointness(self) -> None:
        changed = _git_changed_files()
        collisions = sorted(
            p for p in changed
            if "HarmonyAesthetics" in p or "harmony-aesthetics-lab" in p
        )
        self.assertEqual(collisions, [], f"Cross-session HA1 path collision: {collisions}")

    def test_wall3_census_schema_coverage_and_boundaries(self) -> None:
        self.assertTrue(
            CENSUS_PATH.is_file(),
            f"M1 deliverable missing: {CENSUS_PATH.relative_to(REPO_ROOT)} has not landed yet",
        )
        census = json.loads(CENSUS_PATH.read_text(encoding="utf-8"))
        live_files = _collect_live_wall3_lean_files()
        errors = validate_census_contract(census, live_files)
        self.assertEqual(errors, [], f"Wall 3 census contract errors: {errors}")

    def test_wall3_census_negative_tampers_rejected(self) -> None:
        self.assertTrue(
            CENSUS_PATH.is_file(),
            f"M1 deliverable missing: {CENSUS_PATH.relative_to(REPO_ROOT)} has not landed yet",
        )
        census = json.loads(CENSUS_PATH.read_text(encoding="utf-8"))
        live_files = _collect_live_wall3_lean_files()
        self.assertEqual(validate_census_contract(census, live_files), [])

        # 1. Dropped Wall 3 module -> <100% coverage must fail.
        dropped = copy.deepcopy(census)
        if isinstance(dropped.get("modules"), list) and dropped["modules"]:
            dropped["modules"] = [
                m for m in dropped["modules"]
                if m.get("module") not in {"StructuralBasis.MinimalGenerators", "MinimalGenerators"}
                and "MinimalGenerators.lean" not in str(m.get("path") or m.get("file") or m.get("source") or "")
            ]
        elif isinstance(dropped.get("modules"), dict):
            for k in list(dropped["modules"]):
                if "MinimalGenerators" in k:
                    del dropped["modules"][k]
        self.assertTrue(validate_census_contract(dropped, live_files), "Dropped module tamper was not rejected")

        # 2. Wall 4 (Becoming.Kernel.Diagonal) misclassified as Wall 3 internal must fail.
        wall4_leak = copy.deepcopy(census)
        for rec in _extract_module_records(wall4_leak):
            if rec.get("module") == "Becoming.Kernel.Diagonal" or rec.get("name") == "Becoming.Kernel.Diagonal":
                for key in ("boundary", "wall_boundary", "wall_classification", "classification", "wall_scope", "scope"):
                    if key in rec:
                        rec[key] = "wall3_internal"
        # Mutate in-place inside census structure as well when modules is a list/dict
        if isinstance(wall4_leak.get("modules"), list):
            for rec in wall4_leak["modules"]:
                if isinstance(rec, dict) and rec.get("module") == "Becoming.Kernel.Diagonal":
                    for key in ("boundary", "wall_boundary", "wall_classification", "classification", "wall_scope", "scope"):
                        if key in rec:
                            rec[key] = "wall3_internal"
        elif isinstance(wall4_leak.get("modules"), dict) and "Becoming.Kernel.Diagonal" in wall4_leak["modules"]:
            rec = wall4_leak["modules"]["Becoming.Kernel.Diagonal"]
            for key in ("boundary", "wall_boundary", "wall_classification", "classification", "wall_scope", "scope"):
                if key in rec:
                    rec[key] = "wall3_internal"
        self.assertTrue(validate_census_contract(wall4_leak, live_files), "Wall 4 leak tamper was not rejected")

        # 3. Wall 3 external (DaoliGrammarHostBridge) misclassified as Wall 3 internal must fail.
        ext_leak = copy.deepcopy(census)
        if isinstance(ext_leak.get("modules"), list):
            for rec in ext_leak["modules"]:
                if isinstance(rec, dict) and rec.get("module") == "DaoliGrammarHostBridge":
                    for key in ("boundary", "wall_boundary", "wall_classification", "classification", "wall_scope", "scope"):
                        if key in rec:
                            rec[key] = "wall3_internal"
        elif isinstance(ext_leak.get("modules"), dict) and "DaoliGrammarHostBridge" in ext_leak["modules"]:
            rec = ext_leak["modules"]["DaoliGrammarHostBridge"]
            for key in ("boundary", "wall_boundary", "wall_classification", "classification", "wall_scope", "scope"):
                if key in rec:
                    rec[key] = "wall3_internal"
        self.assertTrue(validate_census_contract(ext_leak, live_files), "External host_lean_only leak was not rejected")

        # 4. HarmonyAesthetics leakage into census must fail.
        ha_leak = copy.deepcopy(census)
        ha_leak["harmony_injection"] = "HarmonyAesthetics"
        self.assertTrue(validate_census_contract(ha_leak, live_files), "HarmonyAesthetics injection was not rejected")

    def test_verify_wall3_fixed_point_census_only_cli(self) -> None:
        self.assertTrue(
            VERIFIER_PATH.is_file(),
            f"M1 deliverable missing: {VERIFIER_PATH.relative_to(REPO_ROOT)} has not landed yet",
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(VERIFIER_PATH), "--census-only"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"verify_wall3_fixed_point.py --census-only failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )


if __name__ == "__main__":
    unittest.main()
