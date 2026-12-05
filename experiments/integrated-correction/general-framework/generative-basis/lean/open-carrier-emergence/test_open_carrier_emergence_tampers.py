#!/usr/bin/env python3
"""Pure-Python `-B -O`-safe static hygiene and tamper unit tests for `OpenCarrierEmergence`.

Verifies EVERY static hygiene invariant without invoking `lean` or `lake`:
- `module_checker.strict_scan_split` & `scan_package_module` parity against legacy scanner
- Zero `Mathlib`, `Std`, `Lean`, or L2/L3 imports (directly or transitively)
- Zero forbidden Lean tokens (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`,
  `implemented_by`, `debug.skipKernelTC`, `lemma`, `class`, `private`, `partial`, `macro`,
  `macro_rules`, `syntax`, `elab`, `elab_rules`, `run_cmd`, `initialize`, unnamed `instance`,
  discarded `have _ :=`)
- Zero hardcoded user home paths and zero `MARKET_WORDS` in ANY declaration name
- Strictly import-only root barrel `OpenCarrierEmergence.lean`
- Execution of all `source_mutation` cases from `tampers.json` via `module_checker.run_tamper_suite`
  (zero Lean subprocesses)
- Zero bare `assert` statements across package Python scripts (-O-safe).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
BECOMING_DIR = LEAN_ROOT / "becoming"
for p in (HERE, LEAN_ROOT, BECOMING_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402
import check_open_carrier_emergence as checker  # noqa: E402

FORBIDDEN_EXTRA_KEYWORDS = (
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "unsafe",
    "native_decide",
    "implemented_by",
    "lemma",
    "class",
    "private",
    "partial",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "run_cmd",
    "initialize",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
)
DISCARDED_HAVE_RE = re.compile(r"\bhave\s+_\s*(?::[^:=\n]+)?\s*:=")
UNNAMED_INSTANCE_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:scoped|local|public)?\s*instance\b(?:\s*[:(\[{])"
)
UNSCOPED_NOTATION_RE = re.compile(r"(?m)^\s*(?:local\s+)?notation\b")
ALL_MODULES = [*checker.SUBMODULES, "OpenCarrierEmergence"]


class OpenCarrierEmergenceStaticHygieneTests(unittest.TestCase):
    def _mod_path(self, mod: str) -> Path:
        return HERE / (mod.replace(".", "/") + ".lean")

    def test_01_all_sources_exist_and_no_standalone_lakefile(self) -> None:
        self.assertFalse((HERE / "lakefile.toml").exists())
        for mod in ALL_MODULES:
            self.assertTrue(self._mod_path(mod).is_file(), f"Missing module source: {mod}")
        self.assertTrue((HERE / "tampers.json").is_file())
        self.assertTrue((HERE / "check_open_carrier_emergence.py").is_file())

    def test_02_strict_scan_and_zero_forbidden_tokens_or_market_words(self) -> None:
        user_prefix = "/" + "Users/"
        for mod in ALL_MODULES:
            path = self._mod_path(mod)
            raw_bytes = path.read_bytes()
            src = raw_bytes.decode("utf-8")
            self.assertNotIn(user_prefix, src, f"Hardcoded home path in {mod}")
            code = mc.strict_code_only(src)

            for kw in FORBIDDEN_EXTRA_KEYWORDS:
                self.assertIsNone(
                    re.search(rf"\b{kw}\b", code),
                    f"Forbidden keyword `{kw}` found in {mod}",
                )
            self.assertNotIn("debug.skipKernelTC", code, f"debug.skipKernelTC found in {mod}")
            self.assertIsNone(
                UNNAMED_INSTANCE_RE.search(code),
                f"Unnamed instance found in {mod}",
            )
            self.assertIsNone(
                DISCARDED_HAVE_RE.search(code),
                f"Discarded `have _ :=` found in {mod}",
            )
            self.assertIsNone(
                UNSCOPED_NOTATION_RE.search(code),
                f"Notation declaration found in {mod}",
            )

            is_root = mod == "OpenCarrierEmergence"
            reg, priv = mc.scan_package_module(
                mod,
                raw_bytes,
                expect_import_only=is_root,
                allow_private=False,
                ban_metaprogramming=True,
                allow_unscoped_notation=False,
            )
            self.assertEqual(priv, [], f"Unexpected private declarations in {mod}")
            if is_root:
                self.assertEqual(reg, [], "Root barrel must declare zero constants")
            else:
                self.assertGreater(len(reg), 0, f"Empty declaration scan in {mod}")
                for item in reg:
                    words = set(core.name_words(item["name"]))
                    bad = sorted(words & core.MARKET_WORDS)
                    self.assertEqual(bad, [], f"Market word in {item['name']}: {bad}")
                req = checker.REQUIRED_DECLARATIONS.get(mod, ())
                reg_names = {item["name"] for item in reg}
                for req_name in req:
                    self.assertIn(req_name, reg_names, f"Missing required declaration {req_name} in {mod}")

    def test_03_zero_axiom_import_isolation_no_mathlib_or_std(self) -> None:
        idx = mc._clean_module_index()
        for mod in ALL_MODULES:
            self.assertEqual(idx.get(mod), [self._mod_path(mod)], f"Index mismatch for {mod}")
        ext_map = mc.check_package_isolation(
            idx,
            package_modules=ALL_MODULES,
            zero_axiom_modules=checker.ZERO_AXIOM_MODULES,
            isolation_rules=checker.ISOLATION_RULES,
            mathlib=False,
            mpaths=[],
        )
        for mod, exts in ext_map.items():
            self.assertEqual(exts, [], f"Unexpected external imports in {mod}: {exts}")

    def test_04_tampers_json_schema_and_all_source_mutations_rejected(self) -> None:
        spec = json.loads((HERE / "tampers.json").read_text(encoding="utf-8"))
        self.assertEqual(spec.get("target"), "OpenCarrierEmergence")
        cases = spec.get("cases", [])
        self.assertGreater(len(cases), 0)
        kinds = {c.get("kind") for c in cases}
        for req_kind in ("olean_freshness", "source_mutation", "lean_positive", "lean_negative"):
            self.assertIn(req_kind, kinds, f"tampers.json missing required kind {req_kind}")
        for case in cases:
            if "source_rel" in case:
                self.assertTrue(
                    (HERE / case["source_rel"]).is_file(),
                    f"Missing source_rel in tamper {case.get('name')}: {case['source_rel']}",
                )

        # Execute ALL source_mutation cases through module_checker.run_tamper_suite (0 Lean calls!)
        src_mut_cases = [c for c in cases if c.get("kind") == "source_mutation"]
        self.assertGreaterEqual(len(src_mut_cases), 8)
        with tempfile.TemporaryDirectory(prefix="oce-tamp-") as td:
            sub_tampers = Path(td) / "source_mutations.json"
            sub_tampers.write_text(
                json.dumps({"target": "OpenCarrierEmergence", "cases": src_mut_cases}),
                encoding="utf-8",
            )
            res = mc.run_tamper_suite(
                sub_tampers,
                here=HERE,
                package_modules=ALL_MODULES,
                zero_axiom_modules=checker.ZERO_AXIOM_MODULES,
                isolation_rules=checker.ISOLATION_RULES,
                expect_empty_root_barrel=True,
                target="OpenCarrierEmergence",
                mathlib=False,
                mpaths_override=[],
            )
        self.assertEqual(res["passed"], len(src_mut_cases))
        self.assertEqual(res["tamper_count"], len(src_mut_cases))

    def test_05_zero_bare_assert_and_zero_user_paths_in_python_files(self) -> None:
        user_prefix = "/" + "Users/"
        for py_path in (
            HERE / "check_open_carrier_emergence.py",
            HERE / "test_open_carrier_emergence_tampers.py",
        ):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, src, f"Hardcoded home path in {py_path.name}")
            tree = ast.parse(src, filename=str(py_path))
            asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {py_path.name} at lines {asserts}")

    def test_06_module_checker_regression_self_test(self) -> None:
        mc.regression_self_test(target="OpenCarrierEmergence")


if __name__ == "__main__":
    unittest.main()
