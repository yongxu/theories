#!/usr/bin/env python3
"""Pure-Python `-B -O`-safe static hygiene & tamper tests for `RobustInternalModelStability`.

Invokes ZERO Lean/Lake subprocesses. Verifies:
1. All 4 submodules and the import-only root barrel pass `module_checker.scan_package_module`
   with `allow_private=False`, `ban_metaprogramming=True`, and `allow_unscoped_notation=False`.
2. Zero forbidden keywords (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`,
   `implemented_by`, `debug.skipKernelTC`, `lemma`, `class`, `private`, `partial`, `macro`,
   `macro_rules`, `syntax`, `elab`, `elab_rules`, `run_cmd`, `initialize`) or discarded
   `have _ :=` joins anywhere in stripped Lean code.
3. Zero `check_becoming.MARKET_WORDS` in any scanned declaration name across the package.
4. Zero hardcoded macOS user-home paths in any `.lean`, `.py`, or `.json` file.
5. Zero bare `assert` statements in `check_robust_internal_model_stability.py` or this test file.
6. All required flagship declarations in `check_robust_internal_model_stability.REQUIRED_DECLARATIONS`
   exist in their respective submodule registries.
7. `tampers.json` covers all 4 tamper kinds (`source_mutation`, `lean_positive`, `lean_negative`,
   `olean_freshness`) across all 4 submodules + root barrel, and every `source_mutation` tamper
   genuinely triggers rejection under `module_checker`.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
BECOMING_DIR = LEAN_ROOT / "becoming"
for p in (str(HERE), str(LEAN_ROOT), str(BECOMING_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import check_becoming as core  # noqa: E402
import module_checker as mc  # noqa: E402
import check_robust_internal_model_stability as pkg_checker  # noqa: E402

STRICT_FORBIDDEN_KW_RE = re.compile(
    r"\b(?:sorry|admit|axiom|opaque|unsafe|native_decide|implemented_by|"
    r"lemma|class|private|partial|macro|macro_rules|syntax|elab|elab_rules|"
    r"run_cmd|initialize)\b|debug\.skipKernelTC"
)
DISCARDED_HAVE_RE = re.compile(r"\bhave\s+_\s*:=")

PACKAGE_MODULES = list(pkg_checker.SUBMODULES) + ["RobustInternalModelStability"]


def _module_file(mod: str) -> Path:
    return HERE / (mod.replace(".", "/") + ".lean")


class TestRobustInternalModelStabilityStaticAndTampers(unittest.TestCase):
    def test_01_all_modules_pass_strict_package_scan(self) -> None:
        for mod in PACKAGE_MODULES:
            path = _module_file(mod)
            self.assertTrue(path.is_file(), f"Missing module file {path}")
            is_root = mod == "RobustInternalModelStability"
            reg, priv = mc.scan_package_module(
                mod,
                path.read_bytes(),
                expect_import_only=is_root,
                allow_private=False,
                ban_metaprogramming=True,
                allow_unscoped_notation=False,
            )
            self.assertEqual(priv, [], f"Unexpected private declarations in {mod}: {priv}")
            if is_root:
                self.assertEqual(reg, [], "Root barrel must declare zero constants")
            else:
                self.assertGreater(len(reg), 0, f"Submodule {mod} has zero declarations")

    def test_02_zero_forbidden_keywords_and_discarded_haves(self) -> None:
        for mod in PACKAGE_MODULES:
            src = _module_file(mod).read_text(encoding="utf-8")
            code = mc.strict_code_only(src)
            hit = STRICT_FORBIDDEN_KW_RE.search(code)
            self.assertIsNone(
                hit,
                f"Forbidden keyword {hit.group(0)!r} found in {mod}" if hit else "",
            )
            disc = DISCARDED_HAVE_RE.search(code)
            self.assertIsNone(
                disc,
                f"Discarded 'have _ :=' found in {mod}" if disc else "",
            )

    def test_03_zero_market_words_in_declaration_names(self) -> None:
        for mod in pkg_checker.SUBMODULES:
            src = _module_file(mod).read_text(encoding="utf-8")
            pub, priv = mc.strict_scan_split(src, target=mod)
            for item in [*pub, *priv]:
                words = set(core.name_words(item["name"])) & core.MARKET_WORDS
                self.assertEqual(
                    words,
                    set(),
                    f"Forbidden MARKET_WORDS {sorted(words)} in {mod}::{item['name']}",
                )

    def test_04_required_flagship_declarations_present(self) -> None:
        for mod, reqs in pkg_checker.REQUIRED_DECLARATIONS.items():
            src = _module_file(mod).read_text(encoding="utf-8")
            pub, _ = mc.strict_scan_split(src, target=mod)
            names = {item["name"] for item in pub}
            missing = [n for n in reqs if n not in names]
            self.assertEqual(missing, [], f"Missing required declarations in {mod}: {missing}")

    def test_05_zero_hardcoded_user_paths(self) -> None:
        forbidden = "/" + "Users/"
        for path in sorted(HERE.rglob("*")):
            if path.is_file() and path.suffix in (".lean", ".py", ".json") and not path.name.endswith("-verification.json"):
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(
                    forbidden,
                    text,
                    f"Hardcoded user path found in {path.relative_to(HERE)}",
                )

    def test_06_zero_bare_asserts_in_python_scripts(self) -> None:
        for py_path in sorted(HERE.glob("*.py")):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            assert_lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(
                assert_lines,
                [],
                f"Bare assert statement(s) at lines {assert_lines} in {py_path.name}",
            )

    def test_07_tampers_json_schema_and_source_mutations_reject(self) -> None:
        tampers_path = HERE / "tampers.json"
        self.assertTrue(tampers_path.is_file(), "Missing tampers.json")
        spec = json.loads(tampers_path.read_text(encoding="utf-8"))
        self.assertEqual(spec.get("target"), "RobustInternalModelStability")
        cases = spec.get("cases", [])
        self.assertIsInstance(cases, list)
        self.assertGreater(len(cases), 0)

        kinds = {c.get("kind") for c in cases}
        self.assertTrue(
            {"olean_freshness", "source_mutation", "lean_positive", "lean_negative"} <= kinds,
            f"tampers.json missing required tamper kinds; saw {sorted(kinds)}",
        )

        freshness_mods: set[str] = set()
        for c in cases:
            if c.get("kind") == "olean_freshness":
                freshness_mods.update(c.get("modules", []))
        self.assertEqual(
            freshness_mods,
            set(PACKAGE_MODULES),
            f"olean_freshness must cover all modules; saw {sorted(freshness_mods)}",
        )

        source_mut_cases = [c for c in cases if c.get("kind") == "source_mutation"]
        self.assertGreaterEqual(len(source_mut_cases), 5)
        for case in source_mut_cases:
            cname = str(case["name"])
            check_mode = str(case.get("check", "scan"))
            mod = str(case["module"])
            expect_err = str(case.get("expect_error", ""))
            mutation = case["mutation"]
            if case.get("source_rel"):
                orig = (HERE / str(case["source_rel"])).read_text(encoding="utf-8")
            else:
                orig = ""
            mutated = mc._apply_source_mutation(orig, mutation)

            raised_msg: str | None = None
            try:
                if check_mode == "scan":
                    mc.scan_package_module(
                        mod,
                        mutated.encode("utf-8"),
                        expect_import_only=(mod == "RobustInternalModelStability"),
                        allow_private=False,
                        ban_metaprogramming=True,
                        allow_unscoped_notation=False,
                    )
                elif check_mode == "env_audit":
                    mc.audit_package_environment(
                        mutated,
                        case["registry"],
                        target=mod,
                        allowed_axioms=mc.STANDARD_AXIOMS,
                    )
                else:
                    self.fail(f"Unsupported pure-Python source_mutation mode {check_mode!r} in {cname}")
            except (ValueError, RuntimeError, core.audit_support.VerificationError) as exc:
                raised_msg = str(exc)

            self.assertIsNotNone(raised_msg, f"source_mutation case {cname!r} was NOT rejected")
            if expect_err:
                self.assertRegex(
                    raised_msg or "",
                    expect_err,
                    f"source_mutation {cname!r} error mismatch",
                )

    def test_08_scanner_rejects_negative_hygiene_tampers(self) -> None:
        bad_cases = [
            ("theorem bad : True := by sorry\n", r"Disallowed token"),
            ("axiom bogus : False\n", r"Disallowed token"),
            ("opaque hidden : Nat\n", r"Disallowed token"),
            ("unsafe def bad : Nat := 0\n", r"Disallowed token"),
            ("theorem bad : True := by native_decide\n", r"Disallowed token"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"Disallowed metaprogramming/partial"),
            ("instance : Inhabited Nat := ⟨0⟩\n", r"Unnamed instance"),
            ("theorem ok : True := trivial\nprivate theorem p : True := trivial\n", r"Private declarations disallowed"),
            ("def secretPrice : Nat := 0\n", r"Disallowed market words"),
        ]
        for src, pat in bad_cases:
            with self.assertRaisesRegex(
                (ValueError, RuntimeError, core.audit_support.VerificationError), pat
            ):
                mc.scan_package_module(
                    "RobustInternalModelStability.TamperProbe",
                    src.encode("utf-8"),
                    expect_import_only=False,
                    allow_private=False,
                    ban_metaprogramming=True,
                    allow_unscoped_notation=False,
                )

    def test_09_mathlib_imports_allowed_and_no_l3_imports(self) -> None:
        forbidden_pkg = pkg_checker.ISOLATION_RULES["package_forbidden_prefixes"]
        for mod in PACKAGE_MODULES:
            imps = mc.raw_imports_of_bytes(_module_file(mod).read_bytes())
            for imp in imps:
                for bad in mc.FORBIDDEN_UNBUILT_MATHLIB:
                    self.assertFalse(
                        imp == bad or imp.startswith(bad),
                        f"Forbidden unbuilt Mathlib import {imp!r} in {mod}",
                    )
                for bad_pkg in forbidden_pkg:
                    self.assertFalse(
                        imp == bad_pkg or imp.startswith(bad_pkg + "."),
                        f"Forbidden L3 import {imp!r} in {mod}",
                    )


if __name__ == "__main__":
    unittest.main()
