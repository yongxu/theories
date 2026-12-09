"""Guardrail test preventing Lean 4-way manifest drift (Row SH1 / Window A).

Enforces that `lakefile.toml`, `lean-architecture.json`, `periphery-manifest.json`, and
active verified directories under `experiments/integrated-correction/general-framework/generative-basis/lean/`
stay synchronized on every landing. Pure Python stdlib (`-O`-safe, no Lean invocation).
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import unittest

REPO = Path(__file__).resolve().parents[3]
LEAN_ROOT = REPO / "experiments/integrated-correction/general-framework/generative-basis/lean"
LAKEFILE = LEAN_ROOT / "lakefile.toml"
ARCH_FILE = LEAN_ROOT / "lean-architecture.json"
MANIFEST_FILE = LEAN_ROOT / "periphery-manifest.json"

# Core/foundation Lake libraries audited by check_becoming.py (not periphery-manifest.json).
CORE_LAKE_LIBS = frozenset({
    "GenerativeCore",
    "RelationalRenewal",
    "InquirySufficiency",
    "ScientificInquiryNecessity",
    "SupportNecessity",
    "BecomingKernel",
    "BecomingSpine",
    "Becoming",
})

# Pre-spine October legacy folders and standalone non-periphery tracks with historical receipts.
# Do NOT add new frontier packages here — register new packages in lakefile.toml,
# lean-architecture.json, and periphery-manifest.json instead.
FROZEN_LEGACY_RECEIPT_DIRS = frozenset({
    "acquired-perspective",
    "becoming-spec-check",
    "conditional",
    "deeper",
    "encounter-entry",
    "inquiry-root",
    "learning",
    "naturalism",
    "systems-complexity",
    "universal-ethics",
})

# Cleared to empty in HC-TRAIN-6A once P7 (8983883962) and SH1 Window A (0bca5966e3)
# landed together on main. Zero exemptions remain; NEVER add new packages here.
PENDING_P7_LEDGER_SYNC_LIBS: frozenset[str] = frozenset()
PENDING_P7_LEDGER_SYNC_DIRS: frozenset[str] = frozenset()

# Cleared to empty in LU1 (5 Dec): all subpackages including DaoliUCIC and DaoliGrammar
# now register in the single root lakefile.toml and 4-way ledger. NEVER add exemptions here.
STANDALONE_SUBPACKAGE_DIRS: frozenset[str] = frozenset()

# Frozen historical pre-LU1 experiment directories containing .lean files, plus the unified
# Lean workspace and fuzz fixtures. NEVER add new experiment Lean directories here.
ALLOWED_EXPERIMENT_LEAN_PREFIXES: tuple[str, ...] = (
    "experiments/integrated-correction/",
    "experiments/daoli-kernel-verification/fuzz/",
    "experiments/continuation-after-handoff/",
    "experiments/empirical-closed-loop/",
    "experiments/market-generativity/",
    "experiments/recipient-value-learning/",
    "experiments/shared-encounter/",
    "experiments/shared-grammar-coordination/",
    "experiments/shared-renewal-capability/",
    "experiments/valuation-development/",
    "experiments/wenli-reading-transfer/",
)

# Non-package directories under lean/ that intentionally hold .lean files without a receipt.
# Do NOT add new package directories here.
NON_PACKAGE_LEAN_DIRS: frozenset[str] = frozenset({
    "becoming-spec",
    "periphery-mathlib-pin",
})


def _parse_lake_libs(text: str) -> list[tuple[str, str]]:
    """Return (name, srcDir) pairs for every [[lean_lib]] block in lakefile.toml."""
    libs: list[tuple[str, str]] = []
    for block in text.split("[[lean_lib]]")[1:]:
        name_m = re.search(r'(?m)^name\s*=\s*"([^"]+)"', block)
        src_m = re.search(r'(?m)^srcDir\s*=\s*"([^"]+)"', block)
        if name_m and src_m:
            libs.append((name_m.group(1), src_m.group(1)))
    return libs


class LeanManifestSyncTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.lake_libs = _parse_lake_libs(LAKEFILE.read_text(encoding="utf-8"))
        cls.arch = json.loads(ARCH_FILE.read_text(encoding="utf-8"))
        cls.manifest = json.loads(MANIFEST_FILE.read_text(encoding="utf-8"))

    def test_lakefile_libs_are_registered_in_architecture_and_periphery(self) -> None:
        arch_libs: set[str] = set()
        for layer_info in self.arch["layers"].values():
            arch_libs.update(layer_info.get("lake_libs") or [])

        manifest_src_dirs = {
            entry["source"].split("/", 1)[0]
            for entry in self.manifest["modules"]
            if "/" in entry.get("source", "")
        }

        missing_from_arch: list[str] = []
        missing_from_manifest: list[str] = []
        for lib_name, src_dir in self.lake_libs:
            # External experiment studies (srcDir outside lean/) and convenience views like BecomingSpine
            if src_dir.startswith("..") or lib_name == "BecomingSpine":
                continue
            if lib_name in PENDING_P7_LEDGER_SYNC_LIBS:
                continue
            if lib_name not in arch_libs:
                missing_from_arch.append(f"{lib_name} ({src_dir})")
            if lib_name not in CORE_LAKE_LIBS:
                top_dir = src_dir.split("/", 1)[0]
                if top_dir not in manifest_src_dirs:
                    missing_from_manifest.append(f"{lib_name} ({src_dir})")

        self.assertEqual(
            missing_from_arch,
            [],
            f"lakefile.toml libs missing from lean-architecture.json: {missing_from_arch}",
        )
        self.assertEqual(
            missing_from_manifest,
            [],
            f"lakefile.toml periphery libs missing from periphery-manifest.json: {missing_from_manifest}",
        )

    def test_active_verified_lean_dirs_are_registered(self) -> None:
        lake_top_dirs = {
            src_dir.split("/", 1)[0]
            for _, src_dir in self.lake_libs
            if not src_dir.startswith("..")
        }
        manifest_top_dirs = {
            entry["source"].split("/", 1)[0]
            for entry in self.manifest["modules"]
            if "/" in entry.get("source", "")
        }

        unregistered_lake: list[str] = []
        unregistered_manifest: list[str] = []
        for entry in sorted(LEAN_ROOT.iterdir()):
            if not entry.is_dir():
                continue
            name = entry.name
            if name in {".lake", "history", "becoming"} or name in FROZEN_LEGACY_RECEIPT_DIRS or name in STANDALONE_SUBPACKAGE_DIRS:
                continue
            has_verif = bool(list(entry.glob("*verification.json")))
            has_lean = any(entry.rglob("*.lean"))
            if not has_verif and (not has_lean or name in NON_PACKAGE_LEAN_DIRS):
                continue
            # lakefile.toml coverage is 100% strict with zero exemptions.
            if name not in lake_top_dirs:
                unregistered_lake.append(name)
            if name not in manifest_top_dirs and name not in PENDING_P7_LEDGER_SYNC_DIRS:
                unregistered_manifest.append(name)

        self.assertEqual(
            unregistered_lake,
            [],
            f"Active verified lean/ dirs missing from lakefile.toml: {unregistered_lake}",
        )
        self.assertEqual(
            unregistered_manifest,
            [],
            f"Active verified lean/ dirs missing from periphery-manifest.json: {unregistered_manifest}",
        )

    def test_manifest_entries_exist_and_match_architecture_layers(self) -> None:
        layers = self.arch["layers"]
        seen_modules: set[str] = set()
        for entry in self.manifest["modules"]:
            mod = entry["module"]
            self.assertNotIn(mod, seen_modules, f"Duplicate manifest module: {mod}")
            seen_modules.add(mod)

            layer = entry["layer"]
            self.assertIn(layer, layers, f"{mod}: unknown layer {layer!r}")
            arch_mods = set(layers[layer].get("modules") or [])
            self.assertIn(
                mod,
                arch_mods,
                f"{mod}: registered in periphery-manifest.json ({layer}) but missing from lean-architecture.json",
            )

            for field in ("source", "receipt", "checker"):
                rel = entry.get(field)
                self.assertIsInstance(rel, str, f"{mod}: missing {field}")
                self.assertTrue(
                    (LEAN_ROOT / rel).is_file(),
                    f"{mod}: {field} path does not exist: {rel}",
                )


    def test_standalone_subpackages_are_self_contained_and_verified(self) -> None:
        for dirname in sorted(STANDALONE_SUBPACKAGE_DIRS):
            pkg = LEAN_ROOT / dirname
            self.assertTrue(pkg.is_dir(), f"Missing standalone subpackage dir: {dirname}")
            lakefile = pkg / "lakefile.toml"
            self.assertTrue(lakefile.is_file(), f"{dirname}: missing standalone lakefile.toml")
            self.assertIn("[[lean_lib]]", lakefile.read_text(encoding="utf-8"))
            self.assertTrue((pkg / "lean-toolchain").is_file(), f"{dirname}: missing lean-toolchain")
            receipts = sorted(pkg.glob("*verification.json"))
            self.assertEqual(len(receipts), 1, f"{dirname}: expected 1 verification receipt, got {receipts}")
            receipt = json.loads(receipts[0].read_text(encoding="utf-8"))
            self.assertFalse(receipt.get("errors"), f"{dirname}: receipt has errors: {receipt.get('errors')}")
            if "passed" in receipt:
                self.assertTrue(receipt.get("passed"), f"{dirname}: receipt passed != true")
                self.assertEqual(receipt.get("unsafe_declarations"), 0, f"{dirname}: unsafe declarations > 0")
                sha_map = receipt.get("source_sha256") or {}
            else:
                self.assertEqual(receipt.get("axiom_profile"), [], f"{dirname}: expected 0-axiom profile []")
                self.assertGreater(receipt.get("theorem_count", 0), 0, f"{dirname}: theorem_count must be > 0")
                flagships = receipt.get("flagship_theorems") or {}
                self.assertTrue(flagships, f"{dirname}: missing flagship_theorems audit map")
                non_empty_ax = {k: v for k, v in flagships.items() if v}
                self.assertEqual(non_empty_ax, {}, f"{dirname}: flagship theorems have unexpected axioms: {non_empty_ax}")
                sha_map = receipt.get("file_sha256") or {}
            self.assertTrue(sha_map, f"{dirname}: receipt missing source/file SHA-256 map")
            for rel, expected_sha in sha_map.items():
                f = pkg / rel
                self.assertTrue(f.is_file(), f"{dirname}: missing hashed file {rel}")
                actual_sha = hashlib.sha256(f.read_bytes()).hexdigest()
                self.assertEqual(actual_sha, expected_sha, f"{dirname}: SHA-256 mismatch on {rel}")

    def test_no_package_cycles_or_reverse_cross_layer_imports(self) -> None:
        layer_rank = {
            "L0-kernel": 0,
            "L1-discrete": 1,
            "L0-universal": 2,
            "L2-continuous": 3,
            "L3-operator": 4,
            "L1-L3-constructive": 5,
            "bridges-domain": 6,
            "bridges-legacy": 7,
        }
        lib_to_layer: dict[str, str] = {}
        for lname, info in self.arch["layers"].items():
            if lname not in layer_rank:
                continue
            for lib in info.get("lake_libs") or []:
                if lib not in lib_to_layer or layer_rank[lname] < layer_rank[lib_to_layer[lib]]:
                    lib_to_layer[lib] = lname
        kernel_mods = set(self.arch.get("kernel_modules") or [])
        mod_to_lib: dict[str, str] = {}
        mod_to_layer: dict[str, str] = {}
        files: list[tuple[str, str, str, Path]] = []
        for lib_name, src_dir in self.lake_libs:
            if lib_name in {"BecomingSpine", "BecomingKernel", "FallibleInquiry"} or src_dir.startswith(".."):
                continue
            sdir = (LEAN_ROOT / src_dir).resolve()
            if not sdir.is_dir():
                continue
            if src_dir in {".", "deeper", "inquiry-root", "inquiry-root/sufficiency", "conditional", "conditional/renewal"}:
                fp = sdir / (lib_name + ".lean")
                if fp.is_file():
                    mod_to_lib[lib_name] = lib_name
                    mod_to_layer[lib_name] = lib_to_layer[lib_name]
                    files.append((lib_name, lib_to_layer[lib_name], lib_name, fp))
                continue
            for fp in sorted(sdir.rglob("*.lean")):
                if any(p in {".lake", "history", "__pycache__"} or p.endswith("-runs") for p in fp.parts):
                    continue
                mod = ".".join(fp.relative_to(sdir).with_suffix("").parts)
                eff_lib = "BecomingKernel" if mod in kernel_mods else lib_name
                eff_layer = "L0-kernel" if mod in kernel_mods else lib_to_layer[lib_name]
                mod_to_lib[mod] = eff_lib
                mod_to_layer[mod] = eff_layer
                files.append((eff_lib, eff_layer, mod, fp))

        adj: dict[str, set[str]] = {}
        reverse_edges: list[str] = []
        for lib_name, layer, mod, fp in files:
            adj.setdefault(lib_name, set())
            for line in fp.read_text(encoding="utf-8").splitlines():
                m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
                if not m:
                    continue
                imp = m.group(1)
                if imp in mod_to_lib:
                    dst_lib = mod_to_lib[imp]
                    dst_layer = mod_to_layer[imp]
                    if dst_lib != lib_name:
                        adj[lib_name].add(dst_lib)
                    if (
                        layer != "bridges-legacy"
                        and dst_layer != "bridges-legacy"
                        and layer_rank[dst_layer] > layer_rank[layer]
                    ):
                        reverse_edges.append(f"{lib_name}:{mod}({layer})->{dst_lib}:{imp}({dst_layer})")

        self.assertEqual(reverse_edges, [], f"Non-legacy reverse imports: {reverse_edges}")

        index = 0
        indices: dict[str, int] = {}
        lowlink: dict[str, int] = {}
        stack: list[str] = []
        on_stack: set[str] = set()
        sccs: list[list[str]] = []

        def strongconnect(v: str) -> None:
            nonlocal index
            indices[v] = lowlink[v] = index
            index += 1
            stack.append(v)
            on_stack.add(v)
            for w in adj.get(v, ()):
                if w not in indices:
                    strongconnect(w)
                    lowlink[v] = min(lowlink[v], lowlink[w])
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            if lowlink[v] == indices[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on_stack.remove(w)
                    comp.append(w)
                    if w == v:
                        break
                if len(comp) > 1:
                    sccs.append(sorted(comp))

        for node in sorted(adj):
            if node not in indices:
                strongconnect(node)
        self.assertEqual(sccs, [], f"Package SCC cycles detected: {sccs}")

    def test_single_active_lakefile_repo_wide(self) -> None:
        tracked = subprocess.check_output(
            ["git", "-C", str(REPO), "ls-files", "*lakefile*"],
            text=True,
        ).splitlines()
        expected = {
            "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
            "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-mathlib-pin/sources/lakefile.lean",
            "formal/core-isolated/lakefile.toml",
            "formal/lakefile.toml",
        }
        self.assertEqual(
            set(tracked),
            expected,
            f"Repo must have strictly ONE active legacy lakefile.toml plus authorized formal/ green-channel lakefiles; found: {sorted(tracked)}",
        )

    def test_no_unregistered_experiment_lean_islands(self) -> None:
        tracked = subprocess.check_output(
            ["git", "-C", str(REPO), "ls-files", "experiments/*.lean", "experiments/**/*.lean"],
            text=True,
        ).splitlines()
        rogue = [
            p for p in tracked
            if not any(p.startswith(prefix) for prefix in ALLOWED_EXPERIMENT_LEAN_PREFIXES)
        ]
        self.assertEqual(
            rogue,
            [],
            f"Unregistered .lean files found outside unified Lean workspace: {rogue}",
        )

if __name__ == "__main__":
    unittest.main()
