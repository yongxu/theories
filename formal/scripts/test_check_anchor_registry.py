#!/usr/bin/env python3
"""Tests for `check_anchor_registry.py` (stdlib `unittest`, safe under `python3 -B -O`)."""
from __future__ import annotations

import contextlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE))

import check_anchor_registry as car  # noqa: E402

FIXTURE_LEAN = """\
/-! Module doc mentioning `theorem ghost` which must not be indexed. -/
namespace Dao.Core.Persistence

-- theorem commentedOut : True := trivial

structure OrderedScale (V : Type u) where
  zero : V
  add : V → V → V
  le : V → V → Prop
  leRefl : ∀ a, le a a

inductive Phase where
  | rising
  | falling (n : Nat)
  deriving Repr

/-- A docstring. -/
theorem neutralPairGfpViability : True := trivial

@[simp] private def helper (n : Nat) : Nat := n

end Dao.Core.Persistence
"""

FIXTURE_AXIOMS = """\
import Dao.Core
import Dao.Test.Audit
namespace Dao.Test.Axioms
run_cmd Dao.Test.Audit.audit policy
end Dao.Test.Axioms
"""

FIXTURE_AUDIT = """\
namespace Dao.Test.Audit
def audit (policy : PolicySpec) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  for (n, _) in env.constants do
    let _ := env.getModuleIdxFor? n
    let _ ← Lean.collectAxioms n
end Dao.Test.Audit
"""

FIXTURE_PROOF = """\
namespace Wen4TraceSoundness
theorem runGlyphSeqAppend : True := trivial
end Wen4TraceSoundness
"""

FIXTURE_SPEC = {
    "anchors": [
        "Dao.Core.Persistence.neutralPairGfpViability",
        "Dao.Core.OrderedScale.le",
        "Dao.Core.Persistence.Phase.falling",
        "Dao.Core.Persistence.helper",
        "Dao.Core.Persistence",
        "Wen4TraceSoundness.runGlyphSeqAppend",
    ]
}
FIXTURE_MJS = "const OPS = { '量': { anchor: 'Dao.Core.Persistence.OrderedScale.zero' } };\n"
FIXTURE_RS = """\
pub fn anchor() -> &'static str {
    "Dao.Core.Persistence.neutralPairGfpViability"
}

#[cfg(test)]
mod tests {
    #[test]
    fn rejects_malformed() {
        let bad = "Dao.Core.Persistence.notADeclaration";
        assert!(bad.len() > 0);
    }
}

#[cfg(test)]
use core::fmt::Write; // "Dao.Core.Persistence.alsoSkipped"

pub fn after() -> &'static str {
    "Dao.Core.Persistence.helper"
}
"""


def run(root: Path, *extra: str) -> tuple[int, str]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = car.main(["--root", str(root), *extra])
    return rc, buf.getvalue()


def make_fixture(root: Path) -> None:
    files = {
        "formal/Dao/Core/Persistence.lean": FIXTURE_LEAN,
        "formal/Dao/Test/Axioms.lean": FIXTURE_AXIOMS,
        "formal/Dao/Test/Audit.lean": FIXTURE_AUDIT,
        "wen/proofs/Wen4TraceSoundness.lean": FIXTURE_PROOF,
        "wen/spec/fixture.json": json.dumps(FIXTURE_SPEC, indent=2),
        "wen/web/fixture.mjs": FIXTURE_MJS,
        "wen/crates/fixture/src/lib.rs": FIXTURE_RS,
    }
    for rel, text in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


class FixtureTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        make_fixture(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_positive_resolution_kinds(self) -> None:
        rc, out = run(self.root)
        self.assertEqual(rc, 0, out)
        self.assertIn("anchor-registry: PASS", out)
        by_anchor = {e["anchor"]: e for e in car.check(self.root)["resolved"]}
        expect = {
            "Dao.Core.Persistence.neutralPairGfpViability": ("theorem", "exact"),
            "Dao.Core.OrderedScale.le": ("field", "module_elided"),
            "Dao.Core.Persistence.Phase.falling": ("constructor", "exact"),
            "Dao.Core.Persistence.helper": ("def", "exact"),
            "Dao.Core.Persistence": ("module", "module"),
            "Wen4TraceSoundness.runGlyphSeqAppend": ("theorem", "exact"),
            "Dao.Core.Persistence.OrderedScale.zero": ("field", "exact"),
        }
        self.assertEqual(set(by_anchor), set(expect))
        for anchor, (kind, resolution) in expect.items():
            self.assertEqual((by_anchor[anchor]["kind"], by_anchor[anchor]["resolution"]), (kind, resolution), anchor)
        self.assertEqual(by_anchor["Dao.Core.OrderedScale.le"]["lean_name"], "Dao.Core.Persistence.OrderedScale.le")
        self.assertTrue(by_anchor["Dao.Core.Persistence.neutralPairGfpViability"]["axioms_registered"])
        self.assertEqual(by_anchor["Dao.Core.Persistence.neutralPairGfpViability"]["axiom_status"], "sweep_covered_static")
        self.assertEqual(by_anchor["Wen4TraceSoundness.runGlyphSeqAppend"]["axiom_status"], "resolved")

    def test_comments_are_not_declarations(self) -> None:
        index = car.build_index(self.root)
        self.assertNotIn("Dao.Core.Persistence.ghost", index.decls)
        self.assertNotIn("Dao.Core.Persistence.commentedOut", index.decls)
        self.assertNotIn("Dao.Core.Persistence.Phase.deriving", index.decls)

    def test_unregistered_def_warns_and_strict_fails(self) -> None:
        axioms_path = self.root / "formal/Dao/Test/Axioms.lean"
        axioms_path.write_text("namespace Dao.Test.Axioms\nend Dao.Test.Axioms\n", encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 0)
        self.assertIn("WARNING not covered by formal/Dao/Test/Axioms.lean sweep: Dao.Core.Persistence.helper", out)
        rc, out = run(self.root, "--strict-axioms")
        self.assertEqual(rc, 1)
        self.assertIn("ERROR not covered by formal/Dao/Test/Axioms.lean sweep: Dao.Core.Persistence.helper", out)

    def test_shared_audit_requires_the_call_and_the_implementation(self) -> None:
        driver = self.root / "formal/Dao/Test/Axioms.lean"
        check = driver.with_name("Audit.lean")
        self.assertTrue(car.load_sweep_coverage(self.root)[0])
        driver.write_text(FIXTURE_AXIOMS.replace("run_cmd", "-- run_cmd"), encoding="utf-8")
        self.assertFalse(car.load_sweep_coverage(self.root)[0])
        driver.write_text(FIXTURE_AXIOMS, encoding="utf-8")
        check.write_text(FIXTURE_AUDIT.replace("let _ ← Lean", "-- let _ ← Lean"), encoding="utf-8")
        self.assertFalse(car.load_sweep_coverage(self.root)[0])
        check.unlink()
        self.assertFalse(car.load_sweep_coverage(self.root)[0])

    def test_import_only_module_cannot_resurrect_an_old_namespace(self) -> None:
        core = self.root / "formal/Dao/Core"
        base = core / "Kernel"
        base.mkdir(exist_ok=True)
        (base / "Read.lean").write_text(
            "namespace Dao.Core.Kernel.Read\ntheorem answer : True := trivial\nend Dao.Core.Kernel.Read\n",
            encoding="utf-8",
        )
        (core / "Kernel.lean").write_text(
            "/- imports only -/\nimport Dao.Core.Kernel.Read\n", encoding="utf-8",
        )
        index = car.build_index(self.root)
        self.assertEqual(index.resolve("Dao.Core.Kernel"), ("module", "Dao.Core.Kernel"))
        self.assertEqual(index.resolve("Dao.Core.answer"), ("module_elided", "Dao.Core.Kernel.Read.answer"))
        self.assertIsNone(index.resolve("Dao.Core.Read.answer"))

    def test_multi_segment_module_elided_and_tie_stays_unresolved(self) -> None:
        nested = self.root / "formal/Dao/Core/Kernel/SubMod.lean"
        nested.parent.mkdir(parents=True, exist_ok=True)
        nested.write_text(
            "namespace Dao.Core.Kernel.SubMod\n"
            "theorem deepLaw : True := trivial\n"
            "end Dao.Core.Kernel.SubMod\n",
            encoding="utf-8",
        )
        idx = car.build_index(self.root)
        self.assertEqual(
            idx.resolve("Dao.Core.deepLaw"),
            ("module_elided", "Dao.Core.Kernel.SubMod.deepLaw"),
        )
        # Adding a second module with the same trailing symbol makes it ambiguous -> unresolved.
        twin = self.root / "formal/Dao/Core/Other/Twin.lean"
        twin.parent.mkdir(parents=True, exist_ok=True)
        twin.write_text(
            "namespace Dao.Core.Other.Twin\n"
            "theorem deepLaw : True := trivial\n"
            "end Dao.Core.Other.Twin\n",
            encoding="utf-8",
        )
        idx2 = car.build_index(self.root)
        self.assertIsNone(idx2.resolve("Dao.Core.deepLaw"))

    def test_audit_manifest_fresh_vs_stale(self) -> None:
        import hashlib
        lean_rel = "formal/Dao/Core/Persistence.lean"
        sha = hashlib.sha256((self.root / lean_rel).read_bytes()).hexdigest()
        manifest = self.root / "audit_manifest.json"
        manifest.write_text(json.dumps({"sources_sha256": {lean_rel: sha}}), encoding="utf-8")
        rep = car.check(self.root, audit_manifest=manifest)
        by_anchor = {e["anchor"]: e for e in rep["resolved"]}
        self.assertEqual(by_anchor["Dao.Core.Persistence.neutralPairGfpViability"]["axiom_status"], "kernel_audited")
        self.assertFalse(rep["audit_manifest_stale"])
        # Tamper manifest digest -> falls back honestly to sweep_covered_static and flags stale.
        manifest.write_text(json.dumps({"sources_sha256": {lean_rel: "0" * 64}}), encoding="utf-8")
        rc, out = run(self.root, "--audit-manifest", str(manifest), "--require-fresh-audit")
        self.assertEqual(rc, 1)
        self.assertIn("ERROR audit manifest is stale", out)
        rep2 = car.check(self.root, audit_manifest=manifest)
        by_anchor2 = {e["anchor"]: e for e in rep2["resolved"]}
        self.assertEqual(by_anchor2["Dao.Core.Persistence.neutralPairGfpViability"]["axiom_status"], "sweep_covered_static")

    def test_tamper_anchor_fails(self) -> None:
        spec = self.root / "wen/spec/fixture.json"
        spec.write_text(spec.read_text(encoding="utf-8").replace("OrderedScale.le", "OrderedScale.lt"), encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 1)
        self.assertIn("UNRESOLVED Dao.Core.OrderedScale.lt  <- wen/spec/fixture.json:", out)
        self.assertIn("anchor-registry: FAIL (unresolved=1,", out)

    def test_tamper_lean_side_fails(self) -> None:
        lean = self.root / "formal/Dao/Core/Persistence.lean"
        lean.write_text(lean.read_text(encoding="utf-8").replace("| falling", "| fallen"), encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 1)
        self.assertIn("UNRESOLVED Dao.Core.Persistence.Phase.falling", out)

    def test_single_quote_is_not_a_lean_prime(self) -> None:
        found = car.scan_consumers(self.root)
        self.assertIn("Dao.Core.Persistence.OrderedScale.zero", found)
        self.assertNotIn("Dao.Core.Persistence.OrderedScale.zero'", found)
        (self.root / "wen/spec/prime.json").write_text('{"a": "Wen4TraceSoundness.runGlyphSeqAppend\'"}', encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 1)
        self.assertIn("UNRESOLVED Wen4TraceSoundness.runGlyphSeqAppend'", out)

    def test_rust_cfg_test_items_are_skipped(self) -> None:
        found = car.scan_consumers(self.root)
        self.assertNotIn("Dao.Core.Persistence.notADeclaration", found)
        self.assertNotIn("Dao.Core.Persistence.alsoSkipped", found)
        self.assertIn("wen/crates/fixture/src/lib.rs:2", found["Dao.Core.Persistence.neutralPairGfpViability"])
        self.assertIn("wen/crates/fixture/src/lib.rs:18", found["Dao.Core.Persistence.helper"])
        # The same malformed name outside a test item still fails the gate.
        rs = self.root / "wen/crates/fixture/src/lib.rs"
        rs.write_text(rs.read_text(encoding="utf-8") + '\npub const BAD: &str = "Dao.Core.Persistence.notADeclaration";\n',
                      encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 1)
        self.assertIn("UNRESOLVED Dao.Core.Persistence.notADeclaration  <- wen/crates/fixture/src/lib.rs:21", out)

    def test_allowlist_reports_but_does_not_resolve(self) -> None:
        spec = self.root / "wen/spec/canon.json"
        spec.write_text('{"a": "Dao.Core.Carrier", "b": "Dao.Core.OrderedScale.one"}', encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 0, out)
        self.assertIn("ALLOWLISTED [abstract_canon_marker] Dao.Core.Carrier:", out)
        self.assertIn("ALLOWLISTED [unmapped_yet] Dao.Core.OrderedScale.one:", out)
        report = car.check(self.root)
        self.assertNotIn("Dao.Core.Carrier", {e["anchor"] for e in report["resolved"]})
        self.assertEqual({e["anchor"]: e["category"] for e in report["allowlisted"]},
                         {"Dao.Core.Carrier": "abstract_canon_marker", "Dao.Core.OrderedScale.one": "unmapped_yet"})
        # A near-miss of an allowlisted name is not allowlisted.
        spec.write_text('{"a": "Dao.Core.Carier"}', encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 1)
        self.assertIn("UNRESOLVED Dao.Core.Carier", out)

    def test_allowlist_entry_that_resolves_is_stale(self) -> None:
        lean = self.root / "formal/Dao/Core/Persistence.lean"
        lean.write_text(lean.read_text(encoding="utf-8").replace("  le : V → V → Prop\n", "  le : V → V → Prop\n  one : V\n"),
                        encoding="utf-8")
        (self.root / "wen/spec/one.json").write_text('{"a": "Dao.Core.OrderedScale.one"}', encoding="utf-8")
        rc, out = run(self.root)
        self.assertEqual(rc, 0, out)
        self.assertIn("WARNING stale allowlist entry: Dao.Core.OrderedScale.one now resolves to "
                      "Dao.Core.Persistence.OrderedScale.one", out)
        self.assertNotIn("ALLOWLISTED [unmapped_yet] Dao.Core.OrderedScale.one", out)

    def test_write_registry_is_canonical(self) -> None:
        rc, _ = run(self.root, "--write-registry")
        self.assertEqual(rc, 0)
        path = self.root / car.REGISTRY_REL
        first = path.read_bytes()
        run(self.root, "--write-registry")
        self.assertEqual(first, path.read_bytes())
        data = json.loads(first)
        names = [e["anchor"] for e in data["anchors"]]
        self.assertEqual(names, sorted(names))
        self.assertEqual(data["unresolved"], [])
        self.assertEqual(data["allowlisted"], [])
        self.assertNotIn("lean_anchor_registry", json.dumps(data["anchors"]))


class RepoTests(unittest.TestCase):
    """Checks against the real Lean sources (read-only; tampering happens on a temp copy)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.index = car.build_index(REPO)

    def test_axioms_sweep_covers_all_rank_barrels(self) -> None:
        has_sweep, imports = car.load_sweep_coverage(REPO)
        self.assertTrue(has_sweep)
        for barrel in ("Dao.Core", "Dao.Analysis", "Dao.Learning", "Dao.Alignment"):
            self.assertIn(barrel, imports)
        self.assertIn("Dao.Alignment.Quarantined.OssCommitSplitBridge", imports)

    def test_known_anchors_resolve(self) -> None:
        cases = {
            "Dao.Core.Kernel.Observation.agreeRefutesClosedCert": ("exact", "Dao.Core.Kernel.Observation.agreeRefutesClosedCert"),
            "Dao.Core.OrderedScale.le": ("module_elided", "Dao.Core.Dissipation.OrderedScale.OrderedScale.le"),
            "Dao.Core.ParamIndep.notEntails": ("module_elided", "Dao.Core.Kernel.Boundaries.ParamIndep.notEntails"),
            "Wen4TraceSoundness.runGlyphSeqAppend": ("exact", "Wen4TraceSoundness.runGlyphSeqAppend"),
            "Dao.Analysis.Probability.RationalInterval": ("module", "Dao.Analysis.Probability.RationalInterval"),
        }
        for anchor, expected in cases.items():
            self.assertEqual(self.index.resolve(anchor), expected, anchor)
        for missing in (
            "Dao.Core.OrderedScale.lt",
            "Dao.Core.Kernel.Observation.refine",
            "Dao.Core.Observation.agreeRefutesClosedCert",
            "Dao.Core.CausalPosetAndFeedback.CausalEventNet",
            "Dao.Core.Structure.CausalPoset.cyclicFeedbackSmallGainUniqueFixedPoint",
        ):
            self.assertIsNone(self.index.resolve(missing), missing)

    def test_repo_gate_passes_with_recorded_allowlist(self) -> None:
        report = car.check(REPO)
        self.assertEqual(report["unresolved"], [])
        unmapped = sorted(e["anchor"] for e in report["allowlisted"] if e["category"] == car.UNMAPPED_YET)
        self.assertEqual(unmapped, ["Dao.Core.OrderedScale.one", "Dao.Core.OrderedScale.sub"])
        for name in car.ALLOWLIST:
            self.assertIsNone(self.index.resolve(name), f"{name} resolves; drop it from ALLOWLIST")
        for fixed in (
            "Dao.Core.Structure.CausalPoset.CausalEventNet",
            "SeedMachineSoundness.FocusStack",
            "Dao.Core.Kernel.Observation.FiberSplit",
            "Dao.Core.Kernel.Observation.Closed",
            "Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad",
            "Dao.Core.Kernel.Observation.wideningRefinesSeparates",
            "Dao.Core.Kernel.Openness.endogenousGenesisOfAgreeWitness",
        ):
            self.assertEqual(self.index.resolve(fixed), ("exact", fixed))

    def test_tamper_real_anchor_on_copy(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(REPO / "formal/Dao", root / "formal/Dao")
            shutil.copytree(REPO / "wen/proofs", root / "wen/proofs")
            spec = root / "wen/spec/anchors.json"
            spec.parent.mkdir(parents=True)
            spec.write_text('{"lean_anchor": "Dao.Core.Kernel.Openness.endogenousSigmaGenesis"}', encoding="utf-8")
            self.assertEqual(run(root)[0], 0)
            spec.write_text('{"lean_anchor": "Dao.Core.Kernel.Openness.endogenousSigmaGenesiz"}', encoding="utf-8")
            rc, out = run(root)
            self.assertEqual(rc, 1)
            self.assertIn("UNRESOLVED Dao.Core.Kernel.Openness.endogenousSigmaGenesiz", out)


if __name__ == "__main__":
    unittest.main(verbosity=2)
