#!/usr/bin/env python3
"""Isolated 9-case negative-fixture suite for Dao.Test.Axioms & check_architecture.py.

Never mutates active `formal/Dao/`. Uses temporary directories and `formal/lakew env lean`
on tiny Init-only fixtures (safe under `python3 -B -O`, zero bare `assert` statements).
"""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL_DIR = HERE.parents[0]
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import check_anchor_registry as car  # noqa: E402
import check_architecture as arch  # noqa: E402


def _make_minimal_repo(root: Path) -> None:
    """Create a tiny valid repo fixture accepted by check_architecture.py."""
    files = {
        "THEWAY.md": "# Way\nPure prose only.\n",
        "formal/README.md": "# Formal\nMinimal fixture.\n",
        "formal/layers.toml": """\
[meta]
height = 4
phase = 3
one_way_bridge_suffixes = ["Mechanistic", "Substrate"]

[policy]
zero_axiom_prefixes = ["Dao.Core", "Dao.Alignment.Theory"]
exclude_zero_axiom = ["Dao.Core.Meta"]
quarantined_modules = ["Dao.Alignment.QuarMod"]
zero_axiom_modules = []
legacy_inj_eq_exempt = []
optional_targets = []

[policy.prefix_tiers]
"Dao.Core" = "spine"
"Dao.Alignment.Theory" = "spine"
"Dao.Alignment.QuarMod" = "quarantined"

[[declaration_contracts]]
name = "Dao.Core.Leaf.okThm"
max_axioms = []
kind = "spine_api"

[[ranks]]
rank = 0
name = "Core"
prefixes = ["Dao.Core"]
init_only = true
zero_axioms = true
allow_lean_import_in = ["Dao.Core.Meta"]

[[ranks]]
rank = 1
name = "Analysis"
prefixes = ["Dao.Analysis"]
init_only = false
zero_axioms = false

[[ranks]]
rank = 2
name = "Domains"
prefixes = ["Dao.Learning"]
init_only = false
zero_axioms = false
forbid_cross_import_unless_bridge = true

[[ranks]]
rank = 3
name = "Systemic"
prefixes = ["Dao.Alignment"]
init_only = false
zero_axioms = false

[test]
prefixes = ["Dao.Test"]

[tools]
prefixes = ["Dao.Tools"]
allow_lean_import = true
forbid_import_from_ranks = true
""",
        "formal/lakefile.toml": """\
name = "dao"
version = "0.1.0"
defaultTargets = ["DaoCore", "DaoAnalysis", "DaoLearning", "DaoAlignment"]

[[lean_lib]]
name = "DaoCore"
roots = ["Dao.Core"]
globs = ["Dao.Core", "Dao.Core.+"]

[[lean_lib]]
name = "DaoAnalysis"
roots = ["Dao.Analysis"]
globs = ["Dao.Analysis", "Dao.Analysis.+"]

[[lean_lib]]
name = "DaoLearning"
roots = ["Dao.Learning"]
globs = ["Dao.Learning", "Dao.Learning.+"]

[[lean_lib]]
name = "DaoAlignment"
roots = ["Dao.Alignment"]
globs = ["Dao.Alignment", "Dao.Alignment.Theory.+"]

[[lean_lib]]
name = "DaoQuarantined"
roots = ["Dao.Alignment.QuarMod"]

[[lean_lib]]
name = "DaoTools"
roots = ["Dao.Tools.PhiExport"]
""",
        "formal/core-isolated/lakefile.toml": """\
name = "daoCoreIsolated"
version = "0.1.0"
srcDir = ".."
defaultTargets = ["DaoCore", "DaoZeroAxiomDomains"]

[[lean_lib]]
name = "DaoCore"
roots = ["Dao.Core"]
globs = ["Dao.Core", "Dao.Core.+"]

[[lean_lib]]
name = "DaoZeroAxiomDomains"
roots = ["Dao.Alignment.QuarMod", "Dao.Alignment.Theory.Sub"]
""",
        "formal/Dao/Core.lean": "import Dao.Core.Leaf\n",
        "formal/Dao/Core/Leaf.lean": "namespace Dao.Core.Leaf\ntheorem okThm : True := trivial\nend Dao.Core.Leaf\n",
        "formal/Dao/Analysis.lean": "-- empty barrel\n",
        "formal/Dao/Learning.lean": "-- empty barrel\n",
        "formal/Dao/Alignment.lean": "import Dao.Alignment.Theory.Sub\n",
        "formal/Dao/Alignment/Theory/Sub.lean": "namespace Dao.Alignment.Theory.Sub\ndef x : Nat := 0\nend Dao.Alignment.Theory.Sub\n",
        "formal/Dao/Alignment/QuarMod.lean": "namespace Dao.Alignment.QuarMod\ndef q : Nat := 1\nend Dao.Alignment.QuarMod\n",
        "formal/Dao/Tools/PhiExport.lean": "namespace Dao.Tools.PhiExport\ndef main : IO Unit := pure ()\nend Dao.Tools.PhiExport\n",
        "formal/Dao/Test/Axioms.lean": """\
import Dao.Core
import Dao.Analysis
import Dao.Learning
import Dao.Alignment
import Dao.Alignment.QuarMod
-- BEGIN POLICY_SPEC
private def policy : PolicySpec := {
  zeroAxiomPrefixes := #[
    "Dao.Core",
    "Dao.Alignment.Theory"
  ]
  excludeZeroAxiom := #[
    "Dao.Core.Meta"
  ]
  quarantinedModules := #[
    "Dao.Alignment.QuarMod"
  ]
  zeroAxiomModules := #[]
  legacyInjEqExempt := #[]
  declarationContracts := #[
    { name := `Dao.Core.Leaf.okThm, maxAxioms := #[] }
  ]
}
-- END POLICY_SPEC
run_cmd do
  let env ← Lean.getEnv
  let _ := env.getModuleIdxFor? `x
  let _ ← Lean.collectAxioms `x
""",
    }
    for rel, content in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")


def _run_lean_audit_snippet(lean_body: str) -> subprocess.CompletedProcess[str]:
    """Run an isolated Init+Lean metaprogramming check in `formal/` via `./lakew env lean --stdin`."""
    preamble = """\
import Lean

private def checkFixture
    (targetMod : String)
    (legacyExempt : Bool)
    (contracts : Array (Lean.Name × Array Lean.Name)) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let mut injEqPropext : Nat := 0
  let mut bad : Array String := #[]
  for (n, _) in env.constants do
    let modName :=
      match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if modName.toString != targetMod then continue
    if n.toString.endsWith "checkFixture" || n.toString.endsWith "checkFixture._unsafe_rec" then continue
    let axioms ← Lean.collectAxioms n
    if axioms.contains ``sorryAx then
      bad := bad.push s!"sorryAx:{n}"
    else if legacyExempt then
      if n.toString.endsWith ".injEq" then
        if axioms.any (· != ``propext) then
          bad := bad.push s!"injEq_leak:{n}"
        else if axioms.contains ``propext then
          injEqPropext := injEqPropext + 1
      else unless axioms.isEmpty do
        bad := bad.push s!"zero_leak:{n}"
    else unless axioms.isEmpty do
      bad := bad.push s!"strict_leak:{n}"
  if legacyExempt && injEqPropext == 0 then
    bad := bad.push "anti_rot_ratchet"
  for (cname, maxAx) in contracts do
    if !env.contains cname then
      bad := bad.push s!"missing_contract:{cname}"
    else
      let axioms ← Lean.collectAxioms cname
      if axioms.contains ``sorryAx then
        bad := bad.push s!"contract_sorry:{cname}"
      else if axioms.any (fun ax => !maxAx.contains ax) then
        bad := bad.push s!"contract_leak:{cname}"
  unless bad.isEmpty do
    throwError (String.intercalate "\\n" bad.toList)
"""
    src = preamble + "\n" + lean_body + "\n"
    return subprocess.run(
        [str(FORMAL_DIR / "lakew"), "env", "lean", "--stdin"],
        cwd=str(FORMAL_DIR),
        input=src,
        text=True,
        capture_output=True,
        timeout=60,
    )


class AxiomAuditNegativeTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        _make_minimal_repo(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_baseline_fixture_passes(self) -> None:
        errs = arch.check_repo(self.root, check_index=False)
        self.assertEqual(errs, [], "\n".join(errs))

    # 1. Unregistered .lean file on disk fails disk-to-barrel lock.
    def test_01_unregistered_lean_on_disk_fails(self) -> None:
        ghost = self.root / "formal/Dao/Core/Unregistered.lean"
        ghost.write_text("namespace Dao.Core.Unregistered\ndef g : Nat := 0\nend Dao.Core.Unregistered\n", encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(
            any("disk-to-barrel lock failed" in e and "Dao.Core.Unregistered" in e for e in errs),
            errs,
        )

    # 2. Constructive -> Classical.choice leak fails.
    def test_02_constructive_classical_choice_leak_fails(self) -> None:
        proc = _run_lean_audit_snippet("""\
noncomputable def badClassical : Nat := Classical.choice ⟨0⟩
run_cmd checkFixture "_stdin" false #[]
""")
        self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("strict_leak:badClassical", proc.stdout + proc.stderr)

    # 3. .injEq propext leak in non-exempt module fails.
    def test_03_injeq_propext_leak_fails(self) -> None:
        proc = _run_lean_audit_snippet("""\
inductive LeakyTag where
  | mk (a b : Nat)
run_cmd checkFixture "_stdin" false #[]
""")
        self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("strict_leak:LeakyTag.mk.injEq", proc.stdout + proc.stderr)

    # 4. Custom axiom fails.
    def test_04_custom_axiom_fails(self) -> None:
        proc = _run_lean_audit_snippet("""\
axiom customCheat : False
theorem badThm : False := customCheat
run_cmd checkFixture "_stdin" false #[]
""")
        self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("strict_leak:badThm", proc.stdout + proc.stderr)

    # 5. Deleted contracted theorem fails.
    def test_05_deleted_contracted_theorem_fails(self) -> None:
        proc = _run_lean_audit_snippet("""\
def present : Nat := 1
run_cmd checkFixture "_stdin" false #[( `NoSuchTheorem, #[] )]
""")
        self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("missing_contract:NoSuchTheorem", proc.stdout + proc.stderr)

    # 6. Sub-module policy widening fails (zero-axiom imports Mathlib or Tier 1/2 imports quarantined).
    def test_06_submodule_policy_widening_fails(self) -> None:
        sub = self.root / "formal/Dao/Alignment/Theory/Sub.lean"
        sub.write_text(
            "import Mathlib.Data.Nat.Basic\n"
            "import Dao.Alignment.QuarMod\n"
            "namespace Dao.Alignment.Theory.Sub\ndef x : Nat := 0\nend Dao.Alignment.Theory.Sub\n",
            encoding="utf-8",
        )
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("forbidden Mathlib import" in e for e in errs), errs)
        self.assertTrue(any("quarantined module 'Dao.Alignment.QuarMod'" in e for e in errs), errs)

    # 7. layers.toml / core-isolated / PolicySpec drift fails.
    def test_07_three_way_config_drift_fails(self) -> None:
        axioms = self.root / "formal/Dao/Test/Axioms.lean"
        axioms.write_text(
            axioms.read_text(encoding="utf-8").replace(
                '"Dao.Alignment.Theory"\n', ""
            ),
            encoding="utf-8",
        )
        iso = self.root / "formal/core-isolated/lakefile.toml"
        iso.write_text(
            iso.read_text(encoding="utf-8").replace(', "Dao.Alignment.Theory.Sub"', ""),
            encoding="utf-8",
        )
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("PolicySpec.zeroAxiomPrefixes drifts" in e for e in errs), errs)
        self.assertTrue(any("DaoZeroAxiomDomains.roots drifts" in e for e in errs), errs)

    # 8. legacyInjEqExempt anti-rot ratchet AND stale audit manifest both fail.
    def test_08_legacy_ratchet_and_stale_manifest_fail(self) -> None:
        proc = _run_lean_audit_snippet("""\
def pureNoInjEq : Nat := 42
run_cmd checkFixture "_stdin" true #[]
""")
        self.assertNotEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("anti_rot_ratchet", proc.stdout + proc.stderr)

        # Stale SHA audit manifest fails check_anchor_registry --require-fresh-audit.
        lean_rel = "formal/Dao/Core/Leaf.lean"
        manifest = self.root / "audit.json"
        manifest.write_text(json.dumps({"sources_sha256": {lean_rel: "0" * 64}}), encoding="utf-8")
        spec = self.root / "wen/spec/s.json"
        spec.parent.mkdir(parents=True, exist_ok=True)
        spec.write_text('{"a": "Dao.Core.Leaf.okThm"}', encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()):
            rc = car.main(["--root", str(self.root), "--audit-manifest", str(manifest), "--require-fresh-audit"])
        self.assertEqual(rc, 1)

    # 9. Proof weakening axioms passes (max_axioms = [Classical.choice], actual = #[]).
    def test_09_proof_weakening_axioms_passes(self) -> None:
        proc = _run_lean_audit_snippet("""\
theorem weakened : True := trivial
run_cmd checkFixture "_stdin" false #[( `weakened, #[``Classical.choice] )]
""")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
