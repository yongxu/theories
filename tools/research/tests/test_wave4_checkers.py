"""Regression tests for Wave 4 Lean checkers (`module_checker`, `check_observational_channels`, `check_real_dynamics`)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

REPO = Path(__file__).resolve().parents[3]
LEAN_ROOT = REPO / "experiments/integrated-correction/general-framework/generative-basis/lean"
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean"

for folder in ("observational-channels", "real-dynamics"):
    folder_str = str(LEAN_ROOT / folder)
    if folder_str not in sys.path:
        sys.path.insert(0, folder_str)

import check_observational_channels as b4_chk  # noqa: E402
import check_real_dynamics as b3_chk  # noqa: E402
import module_checker as mc  # noqa: E402


class Wave4CheckersRegressionTest(unittest.TestCase):
    CHECKERS = (mc,)

    def test_builtin_self_tests(self) -> None:
        self.assertTrue(callable(b4_chk.main))
        self.assertTrue(callable(b3_chk.main))
        mc.regression_self_test()

    def test_named_declarations_outside_package_namespace(self) -> None:
        src = (
            "namespace ExternalNs\n"
            "public instance instExternalNat : Inhabited Nat := ⟨0⟩\n"
            "public theorem custom.eq_1 : True := trivial\n"
            "lemma namedLemma : True := trivial\n"
            "class Foo where\n  value : Nat\n"
            "end ExternalNs\n"
        )
        expected = [
            {"kind": "instance", "name": "ExternalNs.instExternalNat"},
            {"kind": "theorem", "name": "ExternalNs.custom.eq_1"},
            {"kind": "lemma", "name": "ExternalNs.namedLemma"},
            {"kind": "class", "name": "ExternalNs.Foo"},
        ]
        for mod in self.CHECKERS:
            decls = mod.strict_scan(src)
            self.assertEqual(decls, expected)
            self.assertEqual(mod.normalized_legacy_scan(src)["declarations"], decls)

    def test_rejects_disallowed_and_unnamed_syntax(self) -> None:
        bad_sources = (
            "private opaque foo : Nat",
            "opaque market_price : Nat",
            "instance : Inhabited Nat := ⟨0⟩",
            "public instance : Inhabited Nat := ⟨0⟩",
            "open Nat in\nvariable {α : Type} in\ninstance [Inhabited α] : Inhabited α := ⟨default⟩",
            "noncomputable\nscoped[S] instance : Inhabited Bool := ⟨true⟩",
            "attribute [default_instance]\ninstance (n : Nat) : Inhabited Bool := ⟨true⟩",
            "def bangChar : Bool := !'\"'.isAlpha\naxiom sneakyAfterBang : False\ntheorem ok : True := trivial\n",
        )
        for mod in self.CHECKERS:
            for src in bad_sources:
                with self.assertRaises(ValueError):
                    mod.strict_scan(src)
        with self.assertRaises(mc.core.audit_support.VerificationError):
            mc.normalized_legacy_scan(
                "def bangChar : Bool := !'\"'.isAlpha\naxiom sneakyAfterBang : False\ntheorem ok : True := trivial\n"
            )

    @unittest.skipUnless(LEAN_BIN.is_file(), "Lean v4.30.0-rc2 binary not present")
    def test_unreceipted_non_private_dependency_triggers_environment_audit(self) -> None:
        with tempfile.TemporaryDirectory(prefix="wave4-unreceipted-pub-") as tmp:
            root = Path(tmp)
            for helper in ("becoming/check_becoming.py", "audit_support.py"):
                path = root / helper
                path.parent.mkdir(exist_ok=True)
                path.symlink_to(LEAN_ROOT / helper)
            dep_src = "structure Box where\n  val : Nat\n  deriving Repr\ntheorem depPub : True := trivial\n"
            (root / "DepMod.lean").write_text(dep_src, encoding="utf-8")
            (root / "TargetMod.lean").write_text("import DepMod\ntheorem targetOk : True := depPub\n", encoding="utf-8")
            receipt_path = root / "receipt.json"
            with (
                mock.patch.object(mc, "LEAN_ROOT", root),
                mock.patch.multiple(mc.core, LEAN_ROOT=root, CORE=(), OUT=root, CACHE=root / "cache",
                                    LOCKS=root / "locks", SLOTS=root / "slots"),
                mock.patch.dict(os.environ, LEAN=str(LEAN_BIN)),
            ):
                with self.assertRaisesRegex(ValueError, r"Unaccounted non-registry constant|Undeclared or unnamed typeclass instance"):
                    mc.run_module_check(
                        target="TargetMod", here=root, receipt_path=receipt_path, retained_dir=root / "runs",
                        scope="Unreceipted non-private deriving Repr fixture", caller_file=Path(__file__),
                        mathlib=False, allowed_axioms=mc.STANDARD_AXIOMS, allow_unreceipted_deps=True, strict_env_audit=False,
                        argv=[],
                    )

            clean_dep_src = "theorem depPub : True := trivial\n"
            (root / "DepMod.lean").write_text(clean_dep_src, encoding="utf-8")
            with (
                mock.patch.object(mc, "LEAN_ROOT", root),
                mock.patch.multiple(mc.core, LEAN_ROOT=root, CORE=(), OUT=root, CACHE=root / "cache",
                                    LOCKS=root / "locks", SLOTS=root / "slots"),
                mock.patch.dict(os.environ, LEAN=str(LEAN_BIN)),
            ):
                mc.run_module_check(
                    target="TargetMod", here=root, receipt_path=receipt_path, retained_dir=root / "runs",
                    scope="Unreceipted non-private dependency fixture", caller_file=Path(__file__),
                    mathlib=False, allowed_axioms=mc.ZERO_AXIOMS, allow_unreceipted_deps=True, strict_env_audit=False,
                    argv=[],
                )
            receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
            self.assertEqual(receipt["status"], "passed")
            self.assertEqual(receipt["unreceipted_dependencies"], ["DepMod"])
            self.assertIn("DepMod", receipt["unreceipted_environment_audits"])
            target, dep = receipt["modules"]
            self.assertNotIn("environment_audit", receipt)
            self.assertNotIn("environment_constants", target)
            self.assertEqual(dep["environment_constants"], receipt["unreceipted_environment_audits"]["DepMod"]["module_constants"])

    @unittest.skipUnless(LEAN_BIN.is_file(), "Lean v4.30.0-rc2 binary not present")
    def test_unreceipted_dependency_private_environment_audit(self) -> None:
        with tempfile.TemporaryDirectory(prefix="wave4-unreceipted-") as tmp:
            root = Path(tmp)
            for helper in ("becoming/check_becoming.py", "audit_support.py"):
                path = root / helper
                path.parent.mkdir(exist_ok=True)
                path.symlink_to(LEAN_ROOT / helper)
            dep_src = "private theorem depPriv : True := trivial\ntheorem depPub : True := depPriv\n"
            (root / "DepMod.lean").write_text(dep_src, encoding="utf-8")
            (root / "TargetMod.lean").write_text("import DepMod\ntheorem targetOk : True := depPub\n", encoding="utf-8")
            receipt_path = root / "receipt.json"
            with (
                mock.patch.object(mc, "LEAN_ROOT", root),
                mock.patch.multiple(mc.core, LEAN_ROOT=root, CORE=(), OUT=root, CACHE=root / "cache",
                                    LOCKS=root / "locks", SLOTS=root / "slots"),
                mock.patch.dict(os.environ, LEAN=str(LEAN_BIN)),
            ):
                mc.run_module_check(
                    target="TargetMod", here=root, receipt_path=receipt_path, retained_dir=root / "runs",
                    scope="Unreceipted private declaration fixture", caller_file=Path(__file__),
                    mathlib=False, allowed_axioms=mc.ZERO_AXIOMS, allow_unreceipted_deps=True, strict_env_audit=False,
                    argv=[],
                )

            receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
            self.assertEqual(receipt["status"], "passed")
            self.assertEqual(receipt["unreceipted_dependencies"], ["DepMod"])
            self.assertEqual(receipt["not_audited_by_name"]["private"], [])
            self.assertEqual(receipt["not_audited_by_name"]["unreceipted_private"], {"DepMod": ["depPriv"]})
            summary = receipt["unreceipted_environment_audits"]["DepMod"]
            self.assertEqual(summary["source_private_declarations"], 1)
            target, dep = receipt["modules"]
            self.assertNotIn("environment_audit", receipt)
            self.assertNotIn("environment_constants", target)
            self.assertEqual(dep["module"], "DepMod")
            self.assertEqual(dep["environment_constants"], summary["module_constants"])
            log = (root / receipt["retained_run"] / "DepModEnvAudit.log").read_text(encoding="utf-8")
            public, private = mc.strict_scan_split(dep_src)
            count = summary["module_constants"]
            tampered = log.replace(f"ENV_AUDIT_DONE COUNT={count}",
                                   "ENV_CONST\t_private.DepMod.0.sneaky\t[]\tfalse\ttrue\tfalse\n"
                                   f"ENV_AUDIT_DONE COUNT={count + 1}")
            with self.assertRaisesRegex(ValueError, r"unclassified private constant.*_private\.DepMod\.0\.sneaky"):
                mc.audit_environment(tampered, public, target="DepMod", private_registry=private)

    def test_lean_kernel_env_audit_fixtures(self) -> None:
        if not LEAN_BIN.is_file():
            self.skipTest("Lean v4.30.0-rc2 binary not present")
        with tempfile.TemporaryDirectory(prefix="wave4-checker-test-") as tmp:
            work = Path(tmp)
            env = {**os.environ, "LEAN_PATH": str(work)}
            imp_src = (
                "def impRec : Nat → Nat\n"
                "  | 0 => 1\n"
                "  | n + 1 => impRec n\n"
            )
            (work / "ImpMod.lean").write_text(imp_src, encoding="utf-8")
            p_imp = subprocess.run(
                [str(LEAN_BIN), "-o", "ImpMod.olean", "ImpMod.lean"],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
            )
            self.assertEqual(p_imp.returncode, 0, p_imp.stdout)

            child_src = (
                "import ImpMod\n"
                "namespace Evil\n"
                "public theorem foo.eq_1 : True := trivial\n"
                "end Evil\n"
                "namespace Becoming.InterfaceBits\n"
                "public instance instFixtureNat : Inhabited Nat := ⟨0⟩\n"
                "theorem use_imp : impRec 0 = 1 := by simp [impRec]\n"
                "end Becoming.InterfaceBits\n"
            )
            (work / "InterfaceBits.lean").write_text(child_src, encoding="utf-8")
            p_child = subprocess.run(
                [str(LEAN_BIN), "-o", "InterfaceBits.olean", "InterfaceBits.lean"],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
            )
            self.assertEqual(p_child.returncode, 0, p_child.stdout)

            driver = (
                "import Lean\nimport InterfaceBits\nopen Lean Elab Command\n\n"
                "#eval show CommandElabM Unit from do\n"
                "  let env ← getEnv\n"
                "  let some idx := env.getModuleIdx? `InterfaceBits | throwError \"missing module\"\n"
                "  let mut count : Nat := 0\n"
                "  for (n, _) in env.constants.map₁.toList do\n"
                "    if env.getModuleIdxFor? n == some idx then\n"
                "      count := count + 1\n"
                "      let axs ← liftCoreM <| Lean.collectAxioms n\n"
                "      let isInst ← liftCoreM <| Lean.Meta.isInstance n\n"
                "      let dr ← liftCoreM <| findDeclarationRanges? n\n"
                "      let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false\n"
                "      IO.println s!\"ENV_CONST\\t{n}\\t{axs.toList}\\t{isInst}\\t{dr.isSome}\\t{eqStemImp}\"\n"
                "  IO.println s!\"ENV_AUDIT_DONE COUNT={count}\"\n"
            )
            (work / "FixtureEnvAudit.lean").write_text(driver, encoding="utf-8")
            p_env = subprocess.run(
                [str(LEAN_BIN), "FixtureEnvAudit.lean"],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
            )
            self.assertEqual(p_env.returncode, 0, p_env.stdout)

            reg = mc.strict_scan(child_src)
            self.assertEqual(reg, mc.normalized_legacy_scan(child_src)["declarations"])
            summary = mc.audit_environment(p_env.stdout, reg, target="InterfaceBits")
            self.assertGreaterEqual(summary["module_constants"], 3)

            # Omitting either Evil.foo.eq_1 or instFixtureNat must make audit_environment reject!
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    p_env.stdout, [d for d in reg if d["name"] != "Evil.foo.eq_1"], target="InterfaceBits"
                )
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    p_env.stdout,
                    [d for d in reg if d["name"] != "Becoming.InterfaceBits.instFixtureNat"],
                    target="InterfaceBits",
                )


if __name__ == "__main__":
    unittest.main()
