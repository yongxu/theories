#!/usr/bin/env python3
"""Isolated negative-fixture suite for Dao.Test.Axioms & check_architecture.py.

The pinned Lean toolchain builds the real sweep and tiny fixture modules under a
temporary root. No writes to `formal/Dao/` or its build tree, no Mathlib imports.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL_DIR = HERE.parents[0]
sys.path.insert(0, str(HERE))

import check_anchor_registry as car  # noqa: E402
import check_architecture as arch  # noqa: E402
import sync_formal_docs as sfd  # noqa: E402


def _make_minimal_repo(root: Path) -> None:
    """Create a tiny valid repo fixture accepted by check_architecture.py."""
    files = {
        "THEWAY.md": "# Way\nPure prose only.\n",
        "formal/lean-toolchain": "leanprover/lean4:v4.30.0-rc2\n",
        "formal/core-isolated/lean-toolchain": "leanprover/lean4:v4.30.0-rc2\n",
        "formal/README.md": "# Formal\nMinimal fixture.\n",
        "formal/layers.toml": """\
[meta]
height = 4
phase = 3
one_way_bridge_suffixes = ["Mechanistic", "Substrate"]

[policy]
zero_axiom_prefixes = ["Dao.Core", "Dao.Alignment.Theory"]
exclude_zero_axiom = ["Dao.Core.Meta"]
quarantined_modules = ["Dao.Alignment.Quarantined.QuarMod"]
optional_targets = []

[policy.prefix_tiers]
"Dao.Core" = "spine"
"Dao.Core.Meta" = "extension"
"Dao.Core.Models" = "extension"
"Dao.Core.Models.Light" = "spine"
"Dao.Alignment.Theory" = "spine"
"Dao.Alignment.Quarantined" = "quarantined"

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
globs = ["Dao.Alignment.Quarantined.+"]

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
globs = ["Dao.Alignment.Theory.+"]
""",
        "formal/Dao/Core.lean": "import Dao.Core.Spine\nimport Dao.Core.Models.Extra\n",
        "formal/Dao/Core/Spine.lean": "import Dao.Core.Kernel\nimport Dao.Core.Leaf\nimport Dao.Core.Models.Light\n",
        "formal/Dao/Core/Kernel.lean": "import Dao.Core.Kernel.Base\n",
        "formal/Dao/Core/Kernel/Base.lean": "import Dao.Core.Meta\n",
        "formal/Dao/Core/Meta.lean": "import Lean\n",
        "formal/Dao/Core/Models/Extra.lean": "-- extension\n",
        "formal/Dao/Core/Models/Light.lean": "-- nested spine override\n",
        "formal/Dao/Core/Leaf.lean": "namespace Dao.Core.Leaf\ntheorem okThm : True := trivial\nend Dao.Core.Leaf\n",
        "formal/Dao/Analysis.lean": "-- empty barrel\n",
        "formal/Dao/Learning.lean": "-- empty barrel\n",
        "formal/Dao/Alignment.lean": "import Dao.Alignment.Theory.Sub\n",
        "formal/Dao/Alignment/Theory/Sub.lean": "namespace Dao.Alignment.Theory.Sub\ndef x : Nat := 0\nend Dao.Alignment.Theory.Sub\n",
        "formal/Dao/Alignment/Quarantined/QuarMod.lean": "namespace Dao.Alignment.Quarantined.QuarMod\ndef q : Nat := 1\nend Dao.Alignment.Quarantined.QuarMod\n",
        "formal/Dao/Tools/PhiExport.lean": "namespace Dao.Tools.PhiExport\ndef main : IO Unit := pure ()\nend Dao.Tools.PhiExport\n",
        "formal/Dao/Test/Axioms.lean": """\
import Dao.Core
import Dao.Analysis
import Dao.Learning
import Dao.Alignment
import Dao.Alignment.Quarantined.QuarMod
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
    "Dao.Alignment.Quarantined.QuarMod"
  ]
  declarationContracts := #[
    { name := `Dao.Core.Leaf.okThm, maxAxioms := #[] }
  ]
}

run_cmd Dao.Test.Audit.audit policy
-- END POLICY_SPEC
""",
    }
    for rel, content in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")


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

    def test_core_isolated_toolchain_parity(self) -> None:
        iso_tc = self.root / "formal/core-isolated/lean-toolchain"
        iso_tc.unlink()
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("missing formal/core-isolated/lean-toolchain" in e for e in errs), errs)

        iso_tc.write_text("leanprover/lean4:v4.99.0\n", encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("toolchain mismatch" in e for e in errs), errs)

    def test_extended_forbidden_tokens_and_tool_exemptions(self) -> None:
        leaf = self.root / "formal/Dao/Core/Leaf.lean"
        original_leaf = leaf.read_text(encoding="utf-8")
        snippets = {
            "implemented_by": "@[implemented_by foo]\ndef bar : Nat := 0\n",
            "extern": '@[extern "c_foo"]\ndef bar : Nat := 0\n',
            "partial": "partial def bar : Nat := bar\n",
            "opaque": "opaque bar : Nat\n",
            "ofReduceBool": "def bar := Lean.ofReduceBool\n",
            "trustCompiler": "def bar := Lean.trustCompiler\n",
        }
        for token, snippet in snippets.items():
            with self.subTest(token=token):
                leaf.write_text(original_leaf + snippet, encoding="utf-8")
                errs = arch.check_repo(self.root, check_index=False)
                self.assertTrue(
                    any(f"forbidden Core token '{token}'" in e for e in errs),
                    (token, errs),
                )
        leaf.write_text(original_leaf, encoding="utf-8")

        # Tooling/test modules stay exempt from partial, while base tokens remain forbidden.
        tool = self.root / "formal/Dao/Tools/PhiExport.lean"
        original_tool = tool.read_text(encoding="utf-8")
        tool.write_text(original_tool + "partial def helper (n : Nat) : Nat := helper n\n", encoding="utf-8")
        self.assertEqual(arch.check_repo(self.root, check_index=False), [])
        tool.write_text(original_tool + "axiom badTool : False\n", encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("forbidden Dao token 'axiom'" in e for e in errs), errs)
        tool.write_text(original_tool, encoding="utf-8")

        axioms = self.root / "formal/Dao/Test/Axioms.lean"
        original_axioms = axioms.read_text(encoding="utf-8")
        axioms.write_text(original_axioms + "\nprivate partial def loop (n : Nat) : Nat := loop n\n", encoding="utf-8")
        self.assertEqual(arch.check_repo(self.root, check_index=False), [])
        axioms.write_text(original_axioms + "\naxiom badTest : False\n", encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("forbidden Dao token 'axiom'" in e for e in errs), errs)

    def test_header_keeps_duplicate_names_and_ignores_literal_imports(self) -> None:
        src = (
            "module prelude public meta import«Dao».Core.Leaf import Dao.«Core».Leaf\n"
            "meta import all /- nested /- import Fake -/ -/\n  Dao.Core.«Models».Light\n"
            "def «name with import Fake» := '\"'\n"
            'def msg := "quoted \\\" import Fake" -- import Fake\n'
            'def raw := r#"quote " import Fake"#\n'
        )
        cleaned = arch.scrub_lean_comments_and_strings(src)
        self.assertEqual(len(cleaned), len(src))
        self.assertEqual(arch.import_lines(cleaned), {
            1: ["Dao.Core.Leaf", "Dao.Core.Leaf"],
            3: ["Dao.Core.Models.Light"],
        })

    def test_core_entry_points_required_even_with_stale_imports(self) -> None:
        for module in ("Kernel", "Spine", "Meta"):
            with self.subTest(module=module):
                path = self.root / f"formal/Dao/Core/{module}.lean"
                source = path.read_text(encoding="utf-8")
                path.unlink()
                errs = arch.check_repo(self.root, check_index=False)
                path.write_text(source, encoding="utf-8")
                self.assertTrue(any(f"missing required Core module 'Dao.Core.{module}'" in e for e in errs), errs)

    def test_full_barrel_cannot_mask_missing_light_modules(self) -> None:
        core = self.root / "formal/Dao/Core"
        (core / "Kernel.lean").write_text("import Dao.Core.Meta\n", encoding="utf-8")
        (core / "Spine.lean").write_text(
            "import Dao.Core.Kernel\nimport Dao.Core.Kernel.Base\nimport Dao.Core.Leaf\n", encoding="utf-8"
        )
        with core.with_suffix(".lean").open("a", encoding="utf-8") as f:
            f.write("import Dao.Core.Models.Light\n")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertEqual(len(errs), 2, errs)
        self.assertIn("'Dao.Core.Kernel' does not reach 'Dao.Core.Kernel.Base'", errs[0])
        self.assertIn("'Dao.Core.Spine' does not reach 'Dao.Core.Models.Light'", errs[1])

    def test_core_transitive_leaks_point_to_the_crossing_edges(self) -> None:
        core = self.root / "formal/Dao/Core"
        (core / "Kernel/Base.lean").write_text(
            "import Dao.Core.Meta import Dao.Core.Leaf\n", encoding="utf-8"
        )
        (core / "Leaf.lean").write_text(
            "module\n/- import Dao.Core -/\nmeta import all /- split -/\n  Dao.Core.«Models».Extra\n",
            encoding="utf-8",
        )
        errs = arch.check_repo(self.root, check_index=False)
        self.assertEqual(len(errs), 2, errs)
        self.assertIn("Kernel/Base.lean:1:", errs[0])
        self.assertIn("imports 'Dao.Core.Leaf' outside barrel 'Dao.Core.Kernel'", errs[0])
        self.assertIn("Leaf.lean:4:", errs[1])
        self.assertIn("imports 'Dao.Core.Models.Extra' outside barrel 'Dao.Core.Spine'", errs[1])

    def test_core_entry_point_cycle_fails_even_when_closure_matches(self) -> None:
        base = self.root / "formal/Dao/Core/Kernel/Base.lean"
        base.write_text("import Dao.Core.Meta\nimport\n Dao.Core.Kernel\n", encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        cycle = "cyclic import in Dao: Dao.Core.Kernel -> Dao.Core.Kernel.Base -> Dao.Core.Kernel"
        self.assertTrue(any(cycle in e for e in errs), errs)

    def test_kernel_tier_cannot_silently_exclude_a_leaf(self) -> None:
        path = self.root / "formal/layers.toml"
        source = path.read_text(encoding="utf-8")
        override = '[policy.prefix_tiers]\n"Dao.Core.Kernel.Base" = "extension"'
        path.write_text(source.replace("[policy.prefix_tiers]", override), encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("prefix_tiers must classify 'Dao.Core.Kernel.Base' as 'spine'" in e for e in errs), errs)

    def test_require_explicit_spine_rejects_prefix_inheritance(self) -> None:
        path = self.root / "formal/layers.toml"
        source = path.read_text(encoding="utf-8")
        enabled = source.replace("optional_targets = []", "optional_targets = []\nrequire_explicit_spine = true")
        path.write_text(enabled, encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(
            any("module 'Dao.Core.Kernel.Base' inherited 'spine' from prefix 'Dao.Core'" in e for e in errs),
            errs,
        )
        self.assertTrue(
            any("module 'Dao.Alignment.Theory.Sub' inherited 'spine' from prefix 'Dao.Alignment.Theory'" in e for e in errs),
            errs,
        )
        self.assertTrue(
            any("module 'Dao.Analysis' has unclassified or invalid prefix_tiers entry None" in e for e in errs),
            errs,
        )
        self.assertTrue(
            any("exact 'spine' entry 'Dao.Alignment.Theory' in [policy.prefix_tiers] does not match" in e for e in errs),
            errs,
        )
        explicit = enabled.replace(
            '"Dao.Alignment.Theory" = "spine"',
            '"Dao.Core.Kernel" = "spine"\n'
            '"Dao.Core.Kernel.Base" = "spine"\n'
            '"Dao.Core.Spine" = "spine"\n'
            '"Dao.Core.Leaf" = "spine"\n'
            '"Dao.Analysis" = "extension"\n'
            '"Dao.Learning" = "extension"\n'
            '"Dao.Alignment" = "extension"\n'
            '"Dao.Alignment.Theory" = "extension"\n'
            '"Dao.Alignment.Theory.Sub" = "spine"',
        )
        path.write_text(explicit, encoding="utf-8")
        errs_ok = arch.check_repo(self.root, check_index=False)
        self.assertEqual(errs_ok, [], "\n".join(errs_ok))

        # Stale spine key for a non-existent module is rejected.
        stale = explicit.replace(
            '"Dao.Alignment.Theory.Sub" = "spine"',
            '"Dao.Alignment.Theory.Sub" = "spine"\n"Dao.Core.Ghost" = "spine"',
        )
        path.write_text(stale, encoding="utf-8")
        errs_stale = arch.check_repo(self.root, check_index=False)
        self.assertTrue(
            any("exact 'spine' entry 'Dao.Core.Ghost'" in e for e in errs_stale),
            errs_stale,
        )

    def test_unmatched_zero_axiom_module_defaults_to_extension_in_index(self) -> None:
        path = self.root / "formal/layers.toml"
        source = path.read_text(encoding="utf-8")
        # Remove the Dao.Alignment.Theory tier entry so Dao.Alignment.Theory.Sub is unmatched.
        unmatched = source.replace('"Dao.Alignment.Theory" = "spine"\n', "")
        path.write_text(unmatched, encoding="utf-8")
        index_md = sfd.generate_index(self.root)
        self.assertIn(
            "| [`Dao.Alignment.Theory.Sub`](Dao/Alignment/Theory/Sub.lean) | — | — | 0-ax strict `#[]` | — | extension | — |",
            index_md,
        )

    def test_live_layers_toml_enables_require_explicit_spine(self) -> None:
        with (FORMAL_DIR / "layers.toml").open("rb") as f:
            live = tomllib.load(f)
        self.assertIs(live.get("policy", {}).get("require_explicit_spine"), True)

    def test_spine_uses_rank_zero_and_only_the_exact_meta_exception(self) -> None:
        path = self.root / "formal/layers.toml"
        source = path.read_text(encoding="utf-8")
        source = source.replace('prefixes = ["Dao.Core"]', 'prefixes = ["Dao.Core", "Dao.Other"]')
        source = source.replace("[policy.prefix_tiers]", '[policy.prefix_tiers]\n"Dao.Other" = "spine"')
        path.write_text(source, encoding="utf-8")
        (self.root / "formal/Dao/Other.lean").write_text("-- rank zero\n", encoding="utf-8")
        core = self.root / "formal/Dao/Core"
        (core / "Meta").mkdir()
        (core / "Meta/Extra.lean").write_text("-- extension\n", encoding="utf-8")
        with (core / "Spine.lean").open("a", encoding="utf-8") as f:
            f.write("import Dao.Core.Meta.Extra\n")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("'Dao.Core.Spine' does not reach 'Dao.Other'" in e for e in errs), errs)
        self.assertTrue(any("imports 'Dao.Core.Meta.Extra' outside barrel 'Dao.Core.Spine'" in e for e in errs), errs)

    # 1. Unregistered .lean file on disk fails disk-to-barrel lock.
    def test_01_unregistered_lean_on_disk_fails(self) -> None:
        ghost = self.root / "formal/Dao/Core/Unregistered.lean"
        ghost.write_text("namespace Dao.Core.Unregistered\ndef g : Nat := 0\nend Dao.Core.Unregistered\n", encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(
            any("disk-to-barrel lock failed" in e and "Dao.Core.Unregistered" in e for e in errs),
            errs,
        )

    # 6. Sub-module policy widening fails (zero-axiom imports Mathlib or Tier 1/2 imports quarantined).
    def test_06_submodule_policy_widening_fails(self) -> None:
        sub = self.root / "formal/Dao/Alignment/Theory/Sub.lean"
        sub.write_text(
            "import Mathlib.Data.Nat.Basic\n"
            "import Dao.Alignment.Quarantined.QuarMod\n"
            "namespace Dao.Alignment.Theory.Sub\ndef x : Nat := 0\nend Dao.Alignment.Theory.Sub\n",
            encoding="utf-8",
        )
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("forbidden Mathlib import" in e for e in errs), errs)
        self.assertTrue(any("quarantined module 'Dao.Alignment.Quarantined.QuarMod'" in e for e in errs), errs)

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
            iso.read_text(encoding="utf-8").replace(
                'globs = ["Dao.Alignment.Theory.+"]',
                'globs = ["Dao.Alignment.Quarantined.+"]',
            ),
            encoding="utf-8",
        )
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("PolicySpec.zeroAxiomPrefixes drifts" in e for e in errs), errs)
        self.assertTrue(any("DaoZeroAxiomDomains globs miss" in e for e in errs), errs)
        self.assertTrue(any("publishes quarantined modules" in e for e in errs), errs)

    def test_quarantine_namespace_and_glob_guards(self) -> None:
        # Unregistered file inside Quarantined/ is rejected.
        extra = self.root / "formal/Dao/Alignment/Quarantined/Extra.lean"
        extra.write_text("namespace Dao.Alignment.Quarantined.Extra\ndef y : Nat := 0\nend Dao.Alignment.Quarantined.Extra\n", encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("must be listed in formal/layers.toml [policy].quarantined_modules" in e for e in errs), errs)
        extra.unlink()

        # Manual enumeration of >5 Dao.Alignment.Theory.<Mod> entries in lakefile.toml is rejected.
        lake = self.root / "formal/lakefile.toml"
        orig = lake.read_text(encoding="utf-8")
        manual = ", ".join(f'"Dao.Alignment.Theory.M{i}"' for i in range(6))
        lake.write_text(orig.replace('"Dao.Alignment.Theory.+"', manual), encoding="utf-8")
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("manual enumeration of 6 Dao.Alignment.Theory.<Module>" in e for e in errs), errs)
        self.assertTrue(any("DaoAlignment.globs must include 'Dao.Alignment.Theory.+'" in e for e in errs), errs)
        lake.write_text(orig, encoding="utf-8")

    def test_policy_commented_or_duplicated_entries_fail(self) -> None:
        path = self.root / "formal/Dao/Test/Axioms.lean"
        source = path.read_text(encoding="utf-8")
        contract = "{ name := `Dao.Core.Leaf.okThm, maxAxioms := #[] }"
        prefix = '"Dao.Core",'
        for entry, replacement, field in (
            (contract, "-- " + contract, "declarationContracts"),
            (contract, "/- /- disabled -/ " + contract + " -/", "declarationContracts"),
            (contract, contract + ",\n    " + contract, "declarationContracts"),
            (prefix, "-- " + prefix, "zeroAxiomPrefixes"),
            (prefix, prefix + "\n    " + prefix, "zeroAxiomPrefixes"),
            ('"Dao.Core.Meta"', '-- "Dao.Core.Meta"', "excludeZeroAxiom"),
            ('"Dao.Alignment.Quarantined.QuarMod"', '-- "Dao.Alignment.Quarantined.QuarMod"', "quarantinedModules"),
        ):
            with self.subTest(replacement=replacement):
                path.write_text(source.replace(entry, replacement), encoding="utf-8")
                errs = arch.check_repo(self.root, check_index=False)
                self.assertTrue(any(f"PolicySpec.{field} drifts" in e for e in errs), errs)

    def test_policy_inactive_or_ambiguous_block_fails(self) -> None:
        path = self.root / "formal/Dao/Test/Axioms.lean"
        source = path.read_text(encoding="utf-8")
        begin, end = "-- BEGIN POLICY_SPEC", "-- END POLICY_SPEC"
        commented = source.replace(begin, "/-\n" + begin).replace(end, end + "\n-/")
        # A marker ending before the command used to leave room for a pipeline
        # that silently cleared the contracts before the audit received them.
        call = "run_cmd Dao.Test.Audit.audit policy"
        discard = "  |> fun (p : PolicySpec) => { p with declarationContracts := #[] }"
        detached = source.replace(f"{call}\n{end}", f"{end}\n{discard}\n{call}")
        for edit, diagnostic in (
            (commented, "active PolicySpec"),
            (source.replace("run_cmd", "-- run_cmd"), "missing audit invocation"),
            (detached, "drifts from layers.toml"),
            (source.replace(call, f"{discard}\n{call}"), "drifts from layers.toml"),
            (begin + "\n" + source, "ambiguous BEGIN/END"),
            (source + "  " + end + "\n", "ambiguous BEGIN/END"),
        ):
            with self.subTest(diagnostic=diagnostic):
                path.write_text(edit, encoding="utf-8")
                errs = arch.check_repo(self.root, check_index=False)
                self.assertTrue(any(diagnostic in e for e in errs), errs)

    def test_policy_duplicate_toml_names_fail(self) -> None:
        path = self.root / "formal/layers.toml"
        source = path.read_text(encoding="utf-8")
        for edit, field in (
            (source.replace('["Dao.Core",', '["Dao.Core", "Dao.Core",'), "zero_axiom_prefixes"),
            (source + '\n[[declaration_contracts]]\nname = "Dao.Core.Leaf.okThm"\n', "declaration_contracts"),
            (source.replace("max_axioms = []", 'max_axioms = ["propext", "propext"]'), "max_axioms"),
        ):
            with self.subTest(field=field):
                path.write_text(edit, encoding="utf-8")
                errs = arch.check_repo(self.root, check_index=False)
                self.assertTrue(any("duplicate" in e and field in e for e in errs), errs)

    def test_policy_required_if_lean_or_contracts_remain(self) -> None:
        layers = self.root / "formal/layers.toml"
        renamed = layers.read_text(encoding="utf-8").replace("[policy", "[renamed")
        renamed += '\n[[declaration_contracts]]\nname = "Dao.Core.Leaf.okThm"\n'
        legacy = renamed.replace("[[declaration_contracts]]", "[[old_contracts]]")
        axioms = self.root / "formal/Dao/Test/Axioms.lean"
        axioms.write_text(
            axioms.read_text(encoding="utf-8").replace("{ name :=", "-- { name :="),
            encoding="utf-8",
        )
        for lean in (True, False):
            if not lean:
                axioms.unlink()
            for contracts in (True, False):
                with self.subTest(lean=lean, contracts=contracts):
                    layers.write_text(renamed if contracts else legacy, encoding="utf-8")
                    expected = ["formal/layers.toml:1: missing [policy] table"] if lean or contracts else []
                    self.assertEqual(arch.check_repo(self.root), expected)

    def test_policy_malformed_tables_diagnosed_before_index_or_print(self) -> None:
        for source, field in (
            ("policy = false", "[policy]"),
            ("[[policy]]", "[policy]"),
            ("[policy]\nprefix_tiers = false", "[policy.prefix_tiers]"),
            ('[policy]\nrequire_explicit_spine = "yes"', "require_explicit_spine"),
            ("[policy]\nzero_axiom_prefixes = 7", "zero_axiom_prefixes"),
            ("[policy]\n[declaration_contracts]", "declaration_contracts"),
            ("[policy]\n[[declaration_contracts]]\nmax_axioms = []", "missing name in [[declaration_contracts]]"),
        ):
            with self.subTest(source=source):
                (self.root / "formal/layers.toml").write_text(source, encoding="utf-8")
                errors = arch.check_repo(self.root)
                self.assertEqual(len(errors), 1)
                self.assertIn(field, errors[0])
                with contextlib.redirect_stderr(io.StringIO()) as stderr:
                    self.assertEqual(arch.main(["--root", str(self.root), "--print-policy"]), 1)
                self.assertEqual(stderr.getvalue().strip(), errors[0])

    def test_policy_print_uses_toml_and_leaves_lean_untouched(self) -> None:
        path = self.root / "formal/Dao/Test/Axioms.lean"
        source = path.read_text(encoding="utf-8")
        body = source.split("-- BEGIN POLICY_SPEC\n")[1].split("-- END POLICY_SPEC")[0]
        layers = self.root / "formal/layers.toml"
        layers.write_text(
            layers.read_text(encoding="utf-8").replace("max_axioms = []", 'max_axioms = ["Classical.choice"]'),
            encoding="utf-8",
        )
        errs = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("PolicySpec.declarationContracts drifts" in e for e in errs), errs)
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(arch.main(["--root", str(self.root), "--print-policy"]), 0)
        self.assertEqual(output.getvalue(), body.replace("#[]", "#[``Classical.choice]"))
        self.assertEqual(path.read_text(encoding="utf-8"), source)

    def test_legacy_exemptions_rejected(self) -> None:
        path = self.root / "formal/layers.toml"
        text = path.read_text(encoding="utf-8")
        path.write_text(text.replace("[policy]", '[policy]\nlegacy_inj_eq_exempt = ["Dao.Core.Leaf"]'),
                        encoding="utf-8")
        errors = arch.check_repo(self.root, check_index=False)
        self.assertTrue(any("legacy_inj_eq_exempt" in error for error in errors), errors)

    def test_stale_manifest_fails(self) -> None:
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


class LeanAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        source = FORMAL_DIR / "Dao/Test/Audit.lean"
        cls.compile_module(FORMAL_DIR, source)

    @classmethod
    def lean(cls, *args: str, source: str | None = None) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["lean", *args], input=source, text=True, capture_output=True, timeout=60,
            cwd=FORMAL_DIR, env={**os.environ, "LEAN_PATH": str(cls.root)},
        )

    @classmethod
    def compile_module(cls, root: Path, path: Path) -> None:
        target = cls.root / path.relative_to(root).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        proc = cls.lean("-R", str(root), "-o", str(target), str(path))
        if proc.returncode != 0:
            raise RuntimeError(proc.stdout + proc.stderr)

    def audit(self, body: str, *, rank: str = "Core", name: str | None = None,
              allowed: tuple[str, ...] = (), error: str | None = None) -> None:
        # A real import exercises getModuleIdxFor? even for private and generated names.
        path = self.root / f"Dao/{rank.replace('.', '/')}/Fixture.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body + "\n", encoding="utf-8")
        self.compile_module(self.root, path)
        policy = arch.render_policy_spec({
            "policy": {"zero_axiom_prefixes": ["Dao.Core"], "exclude_zero_axiom": ["Dao.Core.Meta"]},
            "declaration_contracts": [{"name": name, "max_axioms": list(allowed)}] if name else [],
        })
        driver = (
            f"import Dao.Test.Audit\nimport Dao.{rank}.Fixture\nopen Dao.Test.Audit\n"
            + policy
        )
        proc = self.lean("--stdin", source=driver)
        output = proc.stdout + proc.stderr
        if error is None:
            self.assertEqual(proc.returncode, 0, output)
            self.assertIn("sweep PASS", output)
        else:
            self.assertNotEqual(proc.returncode, 0, output)
            self.assertIn(error, output)

    def test_dependency_uses_values_not_signatures_or_discarded_terms(self) -> None:
        driver = """import Dao.Test.Audit
namespace Dao.Example
def target : Nat := 17
def direct := target
def via := direct
private def bridge := target
def withPrivate := bridge
def mentioned (_ : target = target) := true
def discarded : Nat := let spare := target; 2
def ignored : Nat := (fun _ : Nat => 2) target
def ignoredTwo : Nat := (fun _ _ : Nat => 2) 0 target
def ignoredViaLet : Nat := (let f := fun _ _ : Nat => 2; f) 0 target
structure Label where
  value : Nat
def constructed : Label := ⟨0⟩
def throughType (_ : Label) := 0
run_cmd do
  let env ← Lean.getEnv
  for src in [``direct, ``via, ``withPrivate] do
    unless Dao.Test.Audit.valueDependsOn env src ``target do
      throwError "lost a genuine body dependency in {src}"
  for src in [``mentioned, ``discarded, ``ignored, ``ignoredTwo, ``ignoredViaLet] do
    if Dao.Test.Audit.valueDependsOn env src ``target then
      throwError "counted a mention or unused value in {src}"
  unless Dao.Test.Audit.valueDependsOn env ``constructed ``Label do
    throwError "missed an actual constructor"
  if Dao.Test.Audit.valueDependsOn env ``throughType ``Label then
    throwError "a binder type is not a construction"
end Dao.Example
"""
        proc = self.lean("--stdin", source=driver)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_meta_ownership_is_independent_of_namespace(self) -> None:
        path = self.root / "Dao/Core/Meta.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("namespace Outside\ndef tool : Nat := 0\nend Outside\n", encoding="utf-8")
        self.compile_module(self.root, path)
        self.audit("import Dao.Core.Meta\ndef consumer := Outside.tool",
                   error="Dao.Core.Meta leak in Dao.Core.Fixture (consumer)")

    def test_meta_is_one_module_not_a_subtree(self) -> None:
        self.audit("theorem extra : True = True := propext Iff.rfl", rank="Core.Meta",
                   error="Strict-#[] violation in Dao.Core.Meta.Fixture (extra)")

    def test_classical_choice_leak_fails(self) -> None:
        self.audit("noncomputable def badClassical : Nat := Classical.choice ⟨0⟩",
                   error="Strict-#[] violation in Dao.Core.Fixture (badClassical)")

    def test_generated_injeq_leak_fails(self) -> None:
        self.audit("inductive LeakyTag where\n  | mk (a b : Nat)",
                   error="Strict-#[] violation in Dao.Core.Fixture (LeakyTag.mk.injEq)")

    def test_custom_axiom_fails(self) -> None:
        self.audit("axiom customCheat : False\ntheorem badThm : False := customCheat",
                   error="Strict-#[] violation in Dao.Core.Fixture (badThm)")

    def test_deleted_contracted_theorem_fails(self) -> None:
        self.audit("def present : Nat := 1", name="NoSuchTheorem",
                   error="Missing contracted declaration: NoSuchTheorem")

    def test_contract_can_be_stricter_than_module(self) -> None:
        body = "noncomputable def selected : Nat := Classical.choice ⟨0⟩"
        self.audit(body, rank="Analysis", name="selected", error="Contract violation for selected")
        self.audit(body, rank="Analysis", name="selected", allowed=("Classical.choice",))

    def test_fewer_axioms_than_allowed_passes(self) -> None:
        self.audit("theorem constructive : True := trivial", name="constructive",
                   allowed=("Classical.choice",))

    def test_unsafe_partial_implemented_by_extern_fail(self) -> None:
        self.audit("unsafe def badUnsafe : Nat := 0",
                   error="Unsafe declaration in Dao.Core.Fixture (badUnsafe)")
        self.audit("partial def badPartial (n : Nat) : Nat := badPartial n",
                   error="Partial declaration in Dao.Core.Fixture (badPartial._unsafe_rec)")
        self.audit(
            "def implTarget : Nat := 1\n@[implemented_by implTarget]\ndef badImpl : Nat := 0",
            error="implemented_by declaration in Dao.Core.Fixture (badImpl -> implTarget)",
        )
        self.audit(
            '@[extern "c_bad_extern"]\ndef badExtern (n : Nat) : Nat := n',
            error="extern declaration in Dao.Core.Fixture (badExtern)",
        )

    def test_safe_recursive_defs_pass_audit(self) -> None:
        core_rec = """
def structRec : Nat → Nat
  | 0 => 0
  | n + 1 => structRec n + 1

mutual
  def evenStruct : Nat → Bool
    | 0 => true
    | n + 1 => oddStruct n
  def oddStruct : Nat → Bool
    | 0 => false
    | n + 1 => evenStruct n
end

def withWhere (k : Nat) (xs : List Nat) : Nat :=
  go xs
where
  go : List Nat → Nat
    | [] => k
    | y :: rest => y + go rest

def withLetRec (xs : List Nat) : Nat :=
  let rec go : List Nat → Nat
    | [] => 0
    | y :: rest => y + go rest
  go xs

private def privStruct : Nat → Nat
  | 0 => 0
  | n + 1 => privStruct n + 1

abbrev recAbbrev : Nat → Nat
  | 0 => 0
  | n + 1 => recAbbrev n + 1
"""
        self.audit(core_rec, rank="Core")
        # Confirm Lean 4.30+ actually emitted partial ._unsafe_rec auxiliaries so the test is non-vacuous.
        probe = (
            "import Dao.Core.Fixture\nimport Lean\n"
            "run_cmd do\n"
            "  let env ← Lean.getEnv\n"
            "  for n in [`structRec._unsafe_rec, `evenStruct._unsafe_rec, `oddStruct._unsafe_rec, `withWhere.go._unsafe_rec] do\n"
            "    match env.find? n with\n"
            "    | some info => unless info.isPartial do throwError \"expected isPartial on {n}\"\n"
            "    | none => throwError \"missing expected {n}\"\n"
        )
        proc = self.lean("--stdin", source=probe)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

        analysis_wf = """
def wfRec (n : Nat) : Nat :=
  if h : n = 0 then 0 else wfRec (n / 2)
termination_by n

mutual
  def evenWf (n : Nat) : Bool :=
    if h : n = 0 then true else oddWf (n - 1)
  termination_by n
  def oddWf (n : Nat) : Bool :=
    if h : n = 0 then false else evenWf (n - 1)
  termination_by n
end

def outerWf (n : Nat) : Nat :=
  go n 0
where
  go (k acc : Nat) : Nat :=
    if h : k = 0 then acc else go (k / 2) (acc + 1)
  termination_by k

inductive Expr where
  | lit : Nat → Expr
  | add : Expr → Expr → Expr
  deriving BEq, Repr
"""
        self.audit(analysis_wf, rank="Analysis")

    def test_partial_mutual_private_nested_and_spoofed_unsafe_rec_fail(self) -> None:
        self.audit(
            "partial def badPartial (n : Nat) : Nat := badPartial n",
            rank="Analysis",
            error="Partial declaration in Dao.Analysis.Fixture (badPartial._unsafe_rec)",
        )
        self.audit(
            "mutual\n  partial def badA (n : Nat) : Nat := badB n\n  partial def badB (n : Nat) : Nat := badA n\nend",
            error="Partial declaration in Dao.Core.Fixture (badA._unsafe_rec)",
        )
        self.audit(
            "private partial def privBad (n : Nat) : Nat := privBad n",
            error="Partial declaration in Dao.Core.Fixture (",
        )
        self.audit(
            "partial def outerBad (n : Nat) : Nat := go n\nwhere\n  go (k : Nat) : Nat := go k",
            error="Partial declaration in Dao.Core.Fixture (outerBad.go._unsafe_rec)",
        )
        # Spoofing a ._unsafe_rec name alongside a safe parent must still be rejected.
        self.audit(
            "def fakeParent : Nat := 0\npartial def fakeParent._unsafe_rec (n : Nat) : Nat := fakeParent._unsafe_rec n",
            error="Partial declaration in Dao.Core.Fixture (fakeParent._unsafe_rec._unsafe_rec)",
        )
        self.audit(
            "def fakeParent : Nat := 0\nunsafe def fakeParent._unsafe_rec : Nat := 0",
            error="Unsafe declaration in Dao.Core.Fixture (fakeParent._unsafe_rec)",
        )

    def test_meta_leak_checked_in_non_core_strict_and_quarantined(self) -> None:
        meta_path = self.root / "Dao/Core/Meta.lean"
        meta_path.parent.mkdir(parents=True, exist_ok=True)
        meta_path.write_text("namespace Outside\ndef tool : Nat := 0\nend Outside\n", encoding="utf-8")
        self.compile_module(self.root, meta_path)
        for mod, extra_policy in (
            ("Dao.Alignment.Theory.Fixture", {
                "zero_axiom_prefixes": ["Dao.Core", "Dao.Alignment.Theory"],
                "exclude_zero_axiom": ["Dao.Core.Meta"],
            }),
            ("Dao.Alignment.Quarantined.Fixture", {
                "zero_axiom_prefixes": ["Dao.Core"],
                "exclude_zero_axiom": ["Dao.Core.Meta"],
                "quarantined_modules": ["Dao.Alignment.Quarantined.Fixture"],
            }),
        ):
            with self.subTest(mod=mod):
                path = self.root / (mod.replace(".", "/") + ".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("import Dao.Core.Meta\ndef consumer := Outside.tool\n", encoding="utf-8")
                self.compile_module(self.root, path)
                policy = arch.render_policy_spec({"policy": extra_policy, "declaration_contracts": []})
                driver = f"import Dao.Test.Audit\nimport {mod}\nopen Dao.Test.Audit\n" + policy
                proc = self.lean("--stdin", source=driver)
                output = proc.stdout + proc.stderr
                self.assertNotEqual(proc.returncode, 0, output)
                self.assertIn(f"Dao.Core.Meta leak in {mod} (consumer)", output)


if __name__ == "__main__":
    unittest.main(verbosity=2)
