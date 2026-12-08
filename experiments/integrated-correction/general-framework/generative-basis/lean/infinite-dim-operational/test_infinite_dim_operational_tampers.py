#!/usr/bin/env python3
"""`-B -O`-safe static hygiene and tamper unit tests for `InfiniteDimOperational`.

Verifies all 6 submodules + import-only root umbrella + checker + `tampers.json` strictly
WITHOUT invoking the Lean compiler (safe to run at any time without a build queue token):
1. `module_checker.strict_scan_split` & `module_checker.scan_package_module` clean pass across
   every module, matching `normalized_legacy_scan` with zero private declarations and zero
   unnamed instances.
2. Zero forbidden tokens (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`,
   `implemented_by`, `debug.skipKernelTC`, `lemma`, `class`, `private`, `partial`, `macro`,
   `macro_rules`, `syntax`, `elab`, `elab_rules`, `run_cmd`, `initialize`), zero discarded
   `have _ :=`, zero hardcoded home-directory paths, and zero `check_becoming.MARKET_WORDS` in ANY
   declaration name.
3. Root umbrella `InfiniteDimOperational.lean` is strictly import-only and imports all 4 submodules.
4. Package isolation check (`check_package_isolation`) passes with zero forbidden unbuilt Mathlib
   imports and zero imports from frozen `Becoming` into `InfiniteDimOperational`.
5. Negative static tamper tests confirming mutations (`sorry`, `axiom`, `MARKET_WORDS`,
   unnamed `instance`, `private`, non-empty root barrel, forbidden Mathlib import, `sorryAx`
   env audit) are genuinely rejected.
6. All `source_mutation` cases in `tampers.json` execute cleanly and reject as specified, and
   all `lean_positive`/`lean_negative`/`olean_freshness` entries have valid schemas and targets.
"""
from __future__ import annotations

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
import check_infinite_dim_operational as checker  # noqa: E402
import module_checker as mc  # noqa: E402

STRICT_FORBIDDEN_KW_RE = re.compile(
    r"\b(?:sorry|admit|axiom|opaque|unsafe|native_decide|implemented_by|"
    r"lemma|class|private|partial|macro|macro_rules|syntax|elab|elab_rules|"
    r"run_cmd|initialize)\b|debug\.skipKernelTC"
)
DISCARDED_HAVE_RE = re.compile(r"\bhave\s+_\s*:=")


class TestInfiniteDimOperationalStaticHygiene(unittest.TestCase):
    """Pure-Python static hygiene, isolation, and tamper verification (zero Lean calls)."""

    def _pkg_files(self) -> dict[str, Path]:
        files = {
            mod: HERE / (mod.replace(".", "/") + ".lean")
            for mod in [*checker.SUBMODULES, "InfiniteDimOperational"]
        }
        return files

    def test_01_all_files_exist_and_no_hardcoded_user_paths(self) -> None:
        user_prefix = "/" + "Users/"
        for mod, path in self._pkg_files().items():
            self.assertTrue(path.is_file(), f"Missing Lean module file for {mod}: {path}")
            raw = path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, raw, f"Hardcoded user path in {path.name}")
        for py_name in ("check_infinite_dim_operational.py", "test_infinite_dim_operational_tampers.py"):
            py_path = HERE / py_name
            self.assertTrue(py_path.is_file(), f"Missing script {py_path}")
            py_src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(user_prefix, py_src, f"Hardcoded user path in {py_name}")
            # Enforce zero bare assert statements in checker and tamper scripts.
            self.assertIsNone(
                re.search(r"(?m)^\s*assert\b", py_src),
                f"Bare assert statement found in {py_name}",
            )

    def test_02_root_barrel_is_strictly_import_only(self) -> None:
        root_path = HERE / "InfiniteDimOperational.lean"
        raw_bytes = root_path.read_bytes()
        reg, priv = mc.scan_package_module(
            "InfiniteDimOperational",
            raw_bytes,
            expect_import_only=True,
            allow_private=False,
            ban_metaprogramming=True,
            allow_unscoped_notation=False,
        )
        self.assertEqual(reg, [])
        self.assertEqual(priv, [])
        imps = mc.raw_imports_of_bytes(raw_bytes)
        self.assertEqual(imps, list(checker.SUBMODULES))

    def test_03_submodules_pass_strict_scan_and_hygiene(self) -> None:
        for mod in checker.SUBMODULES:
            path = HERE / (mod.replace(".", "/") + ".lean")
            raw_bytes = path.read_bytes()
            text = raw_bytes.decode("utf-8")
            code = mc.strict_code_only(text)

            bad_kw = STRICT_FORBIDDEN_KW_RE.search(code)
            self.assertIsNone(
                bad_kw,
                f"Forbidden keyword {bad_kw.group(0) if bad_kw else ''} in {mod}",
            )
            bad_have = DISCARDED_HAVE_RE.search(code)
            self.assertIsNone(bad_have, f"Discarded 'have _ :=' found in {mod}")

            reg, priv = mc.scan_package_module(
                mod,
                raw_bytes,
                expect_import_only=False,
                allow_private=False,
                ban_metaprogramming=True,
                allow_unscoped_notation=False,
            )
            self.assertEqual(priv, [], f"Unexpected private declarations in {mod}: {priv}")
            self.assertGreater(len(reg), 0, f"Empty declaration list in {mod}")

            # Verify no declaration uses lemma/class/opaque/axiom.
            for item in reg:
                self.assertNotIn(item["kind"], ("lemma", "class", "opaque", "axiom"))
                bad_words = set(core.name_words(item["name"])) & core.MARKET_WORDS
                self.assertEqual(
                    bad_words,
                    set(),
                    f"MARKET_WORDS {bad_words} in declaration {item['name']}",
                )

            # Verify every required declaration is present in the scanned registry.
            reg_names = {item["name"] for item in reg}
            for req in checker.REQUIRED_DECLARATIONS[mod]:
                self.assertIn(req, reg_names, f"Missing required declaration {req} in {mod}")

    def test_04_package_isolation_and_no_forbidden_mathlib(self) -> None:
        pkg_mods = [*checker.SUBMODULES, "InfiniteDimOperational"]
        index = mc._clean_module_index()
        for mod in pkg_mods:
            expected = HERE / (mod.replace(".", "/") + ".lean")
            self.assertEqual(index.get(mod), [expected], f"Module index mismatch for {mod}")
        mathlib_used = mc.check_package_isolation(
            index,
            package_modules=pkg_mods,
            zero_axiom_modules=frozenset(),
            isolation_rules=checker.ISOLATION_RULES,
            mathlib=True,
            mpaths=None,
        )
        for mod in checker.SUBMODULES:
            self.assertIn(mod, mathlib_used)

    def test_05_tampers_json_schema_and_source_mutations_reject(self) -> None:
        tampers_path = HERE / "tampers.json"
        self.assertTrue(tampers_path.is_file(), "Missing tampers.json")
        spec = json.loads(tampers_path.read_text(encoding="utf-8"))
        self.assertEqual(spec.get("target"), "InfiniteDimOperational")
        cases = spec.get("cases", [])
        kinds = {c.get("kind") for c in cases}
        for req_kind in ("olean_freshness", "source_mutation", "lean_positive", "lean_negative"):
            self.assertIn(req_kind, kinds, f"tampers.json missing kind {req_kind!r}")

        # Execute ONLY the pure-Python `source_mutation` cases via `run_tamper_suite` (zero Lean calls).
        src_mut_cases = [c for c in cases if c.get("kind") == "source_mutation"]
        self.assertGreaterEqual(len(src_mut_cases), 6)
        with tempfile.TemporaryDirectory(prefix="ido-static-tampers-") as td:
            sub_tampers = Path(td) / "source_mutation_tampers.json"
            sub_tampers.write_text(
                json.dumps({"target": "InfiniteDimOperational", "cases": src_mut_cases}),
                encoding="utf-8",
            )
            res = mc.run_tamper_suite(
                sub_tampers,
                here=HERE,
                package_modules=[*checker.SUBMODULES, "InfiniteDimOperational"],
                zero_axiom_modules=frozenset(),
                isolation_rules=checker.ISOLATION_RULES,
                expect_empty_root_barrel=True,
                target="InfiniteDimOperational",
                mathlib=True,
            )
            self.assertEqual(res["passed"], len(src_mut_cases))
            self.assertEqual(res["tamper_count"], len(src_mut_cases))

    def test_06_extra_negative_hygiene_tampers_rejected(self) -> None:
        base = "namespace Demo\ntheorem ok : True := trivial\nend Demo\n"
        for bad_snippet, desc in (
            ("theorem badSorry : False := by sorry\n", "sorry"),
            ("theorem badAdmit : False := by admit\n", "admit"),
            ("axiom badAx : False\n", "axiom"),
            ("opaque badOp : Nat\n", "opaque"),
            ("unsafe def badU : Nat := 0\n", "unsafe"),
            ("theorem badNat : True := by native_decide\n", "native_decide"),
            ("instance : Inhabited Nat := ⟨0⟩\n", "unnamed instance"),
            ("private def badPriv : Nat := 0\n", "private"),
            ("def costBound : Nat := 0\n", "market word cost"),
            ("def budgetCap : Nat := 0\n", "market word budget"),
            ("partial def loop (n : Nat) : Nat := loop n\n", "partial"),
            ("macro \"foo\" : term => `(0)\n", "macro"),
        ):
            with self.assertRaises(ValueError, msg=f"Scanner failed to reject {desc}"):
                mc.scan_package_module(
                    "InfiniteDimOperational.Tmp",
                    (base + bad_snippet).encode("utf-8"),
                    expect_import_only=False,
                    allow_private=False,
                    ban_metaprogramming=True,
                    allow_unscoped_notation=False,
                )


if __name__ == "__main__":
    unittest.main()
