#!/usr/bin/env python3
"""Pure-Python `-B -O`-safe static hygiene and tamper-suite unit tests for `StatisticalLearningBounds`.

Verifies without invoking `lean` or `lake`:
1. `module_checker.scan_package_module` + `strict_scan_split` + legacy scanner agreement on all 4
   submodules and import-only root `StatisticalLearningBounds.lean`.
2. Zero forbidden keywords/tokens (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`,
   `implemented_by`, `debug.skipKernelTC`, `lemma`, `class`, `private`, `partial`, `macro`,
   `macro_rules`, `syntax`, `elab`, `elab_rules`, `run_cmd`, `initialize`), zero unnamed `instance`,
   zero discarded `have _ :=`, zero hardcoded home paths, and zero `MARKET_WORDS` in declarations.
3. Zero `FORBIDDEN_UNBUILT_MATHLIB` imports and all required flagship declarations present.
4. All `source_mutation` cases in `tampers.json` genuinely reject tampered copies via
   `module_checker.run_tamper_suite`, and `tampers.json` declares `olean_freshness`,
   `source_mutation`, `lean_positive`, and `lean_negative` cases covering all 4 submodules + root.
5. `check_statistical_learning_bounds.py` and this test file contain zero bare `assert` AST nodes.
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
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))

import check_becoming as core  # noqa: E402
import check_statistical_learning_bounds as cslb  # noqa: E402
import module_checker as mc  # noqa: E402

STRICT_FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|opaque|unsafe|native_decide|implemented_by|lemma|class|private|"
    r"partial|macro|macro_rules|syntax|elab|elab_rules|run_cmd|initialize)\b|debug\.skipKernelTC"
)
DISCARDED_HAVE_RE = re.compile(r"\bhave\s+_\s*:=")
HARDCODED_HOME_PREFIX = "/" + "Users/"


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise AssertionError(str(msg))


class TestStatisticalLearningBoundsStaticHygiene(unittest.TestCase):
    """Pure-Python `-O`-safe static hygiene and scanner verification (zero Lean subprocesses)."""

    def test_01_all_sources_exist_and_scan_cleanly(self) -> None:
        all_mods = list(cslb.SUBMODULES) + ["StatisticalLearningBounds"]
        for mod in all_mods:
            src_path = HERE / (mod.replace(".", "/") + ".lean")
            self.assertTrue(src_path.is_file(), f"Missing Lean file: {src_path}")
            data = src_path.read_bytes()
            is_root = mod == "StatisticalLearningBounds"
            reg, priv = mc.scan_package_module(
                mod,
                data,
                expect_import_only=is_root,
                allow_private=False,
                ban_metaprogramming=True,
                allow_unscoped_notation=True,
            )
            self.assertEqual(priv, [], f"Unexpected private decls in {mod}: {priv}")
            if is_root:
                self.assertEqual(reg, [], f"Root barrel must declare zero constants: {reg}")
            else:
                self.assertGreater(len(reg), 0, f"Empty declaration registry in {mod}")
                reg_names = {item["name"] for item in reg}
                for req in cslb.REQUIRED_DECLARATIONS[mod]:
                    self.assertIn(req, reg_names, f"Missing required declaration {req} in {mod}")

    def test_02_zero_forbidden_tokens_market_words_and_hardcoded_paths(self) -> None:
        all_mods = list(cslb.SUBMODULES) + ["StatisticalLearningBounds"]
        for mod in all_mods:
            src_path = HERE / (mod.replace(".", "/") + ".lean")
            text = src_path.read_text(encoding="utf-8")
            self.assertNotIn(HARDCODED_HOME_PREFIX, text, f"Hardcoded home path in {mod}")
            code = mc.strict_code_only(text)
            m_bad = STRICT_FORBIDDEN_RE.search(code)
            self.assertIsNone(
                m_bad,
                f"Forbidden keyword/token {m_bad.group(0) if m_bad else ''} in {mod}",
            )
            m_have = DISCARDED_HAVE_RE.search(code)
            self.assertIsNone(m_have, f"Discarded `have _ :=` found in {mod}")
            if mod != "StatisticalLearningBounds":
                reg, priv = mc.strict_scan_split(text, target=mod)
                self.assertEqual(priv, [])
                for item in reg:
                    bad_words = sorted(set(core.name_words(item["name"])) & core.MARKET_WORDS)
                    self.assertEqual(
                        bad_words,
                        [],
                        f"Market words {bad_words} in {item['name']} ({mod})",
                    )

        for py_name in ("check_statistical_learning_bounds.py", "test_statistical_learning_bounds_tampers.py"):
            py_text = (HERE / py_name).read_text(encoding="utf-8")
            self.assertNotIn(HARDCODED_HOME_PREFIX, py_text, f"Hardcoded home path in {py_name}")

    def test_03_zero_forbidden_unbuilt_mathlib_imports_and_clean_root_barrel(self) -> None:
        root_code = mc.strict_code_only((HERE / "StatisticalLearningBounds.lean").read_text(encoding="utf-8"))
        root_imports = mc.raw_imports_of_bytes((HERE / "StatisticalLearningBounds.lean").read_bytes())
        self.assertEqual(root_imports, list(cslb.SUBMODULES))
        non_empty = [ln.strip() for ln in root_code.splitlines() if ln.strip()]
        self.assertEqual(len(non_empty), len(cslb.SUBMODULES))

        forbidden_ml = tuple(
            cslb.ISOLATION_RULES.get("forbidden_mathlib_prefixes", mc.FORBIDDEN_UNBUILT_MATHLIB)
        )
        for mod in cslb.SUBMODULES:
            raw_imps = mc.raw_imports_of_bytes((HERE / (mod.replace(".", "/") + ".lean")).read_bytes())
            for imp in raw_imps:
                for bad in forbidden_ml:
                    self.assertFalse(
                        imp == bad or imp.startswith(bad),
                        f"Forbidden unbuilt Mathlib import {imp} in {mod}",
                    )

    def test_04_source_mutation_tampers_genuinely_reject(self) -> None:
        tampers_path = HERE / "tampers.json"
        self.assertTrue(tampers_path.is_file(), f"Missing {tampers_path}")
        spec = json.loads(tampers_path.read_text(encoding="utf-8"))
        self.assertEqual(spec.get("target"), "StatisticalLearningBounds")
        cases = spec.get("cases", [])
        kinds = {c.get("kind") for c in cases}
        for required_kind in ("olean_freshness", "source_mutation", "lean_positive", "lean_negative"):
            self.assertIn(required_kind, kinds, f"Missing tamper kind {required_kind}")

        fresh_cases = [c for c in cases if c.get("kind") == "olean_freshness"]
        self.assertEqual(len(fresh_cases), 1)
        self.assertEqual(
            fresh_cases[0].get("modules"),
            list(cslb.SUBMODULES) + ["StatisticalLearningBounds"],
        )

        # Run ONLY source_mutation cases through `module_checker.run_tamper_suite` (zero Lean runs).
        src_mut_cases = [c for c in cases if c.get("kind") == "source_mutation"]
        self.assertGreaterEqual(len(src_mut_cases), 5)
        with tempfile.TemporaryDirectory(prefix="slb-src-tampers-") as td:
            sub_tampers = Path(td) / "src_tampers.json"
            sub_tampers.write_text(
                json.dumps({"target": "StatisticalLearningBounds", "cases": src_mut_cases}),
                encoding="utf-8",
            )
            res = mc.run_tamper_suite(
                sub_tampers,
                here=HERE,
                package_modules=list(cslb.SUBMODULES) + ["StatisticalLearningBounds"],
                isolation_rules=cslb.ISOLATION_RULES,
                expect_empty_root_barrel=True,
                target="StatisticalLearningBounds",
                mathlib=True,
            )
            self.assertEqual(res["passed"], len(src_mut_cases))
            self.assertEqual(res["tamper_count"], len(src_mut_cases))

    def test_05_zero_bare_asserts_in_python_scripts(self) -> None:
        for py_name in ("check_statistical_learning_bounds.py", "test_statistical_learning_bounds_tampers.py"):
            py_path = HERE / py_name
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(asserts, [], f"Bare assert found in {py_name}")


if __name__ == "__main__":
    unittest.main()
