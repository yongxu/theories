"""Tests for pure-topological core_layers generation (`EXACT_LEAN=0`, `-O`-safe)."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

from tools.research import core_layers


class CoreLayersTest(unittest.TestCase):
    def test_live_core_layers_complete_and_rule2_safe(self) -> None:
        outputs = core_layers.render(core_layers.ROOT)
        self.assertIn(core_layers.OUT_JSON, outputs)
        self.assertIn(core_layers.OUT_MD, outputs)
        data = json.loads(outputs[core_layers.OUT_JSON])
        bdir = core_layers.ROOT / core_layers.BECOMING_DIR
        live_count = len(list(bdir.rglob("*.lean")))
        self.assertEqual(data["core_summary"]["total_becoming_modules"], live_count)
        self.assertGreaterEqual(data["core_summary"]["kernel_subgroup_count"], 6)
        self.assertGreater(data["core_summary"]["layer_counts"].get("standalone_unmapped_yet", 0), 0)
        self.assertGreater(data["core_summary"]["layer_counts"].get("witnesses_and_instances", 0), 0)

        modules_by_name = {m["module"]: m for m in data["modules"]}
        nonzero_modules = [m for m in data["modules"] if m["record_bindings"] > 0]
        self.assertGreater(len(nonzero_modules), 0, "live Becoming modules must have nonzero record_bindings")
        for mod in (
            "Becoming.Prelude",
            "Becoming.Frame",
            "Becoming.Viability",
            "Becoming.EvaluativeIndependence",
            "Becoming.Optimum",
            "Becoming.Kernel.Modal",
        ):
            self.assertIn(mod, modules_by_name)
            self.assertGreater(
                modules_by_name[mod]["record_bindings"],
                0,
                f"{mod} should have nonzero record_bindings",
            )

        unbound_leaves = data["legacy_debt_audit"]["unbound_zero_importer_leaves"]
        self.assertLess(
            len(unbound_leaves),
            data["core_summary"]["zero_importer_pure_leaves"],
            "bound zero-importer leaves must not be counted as unbound",
        )
        self.assertIsNone(
            next(
                (m for m in data["legacy_debt_audit"]["monoliths_over_3500_loc"] if m["module"] == "Becoming.Optimum"),
                None,
            ),
            "Wave 2 Optimum.lean split should remove Becoming.Optimum from monoliths_over_3500_loc",
        )
        self.assertNotIn("| `Becoming.Optimum` |", outputs[core_layers.OUT_MD])
        for submod in (
            "Becoming.Optimum.Base",
            "Becoming.Optimum.Exchange",
            "Becoming.Optimum.MultiTaker",
            "Becoming.Optimum.LevelsAndCourses",
            "Becoming.Optimum.Horizon",
            "Becoming.Optimum.StandingLaws",
        ):
            self.assertIn(submod, modules_by_name)
            self.assertLessEqual(modules_by_name[submod]["loc"], 3500)

        self.assertEqual(
            outputs,
            core_layers.render(core_layers.ROOT),
            "core_layers.render must be deterministic",
        )
        self.assertIn("standalone_unmapped_yet", outputs[core_layers.OUT_MD])
        self.assertIn("Becoming.Kernel.Modal", outputs[core_layers.OUT_MD])

    def test_proof_binding_extraction_variants_and_history_exclusion(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bdir = root / core_layers.BECOMING_DIR
            (bdir / "Kernel").mkdir(parents=True)
            (bdir / "Frame.lean").write_text("namespace Becoming.Frame\nend Becoming.Frame\n", encoding="utf-8")
            (bdir / "Viability.lean").write_text(
                "import Becoming.Frame\nnamespace Becoming.Viability\nend Becoming.Viability\n",
                encoding="utf-8",
            )
            (bdir / "Kernel" / "Modal.lean").write_text("namespace Becoming.Kernel.Modal\nend Becoming.Kernel.Modal\n", encoding="utf-8")
            (bdir / "RegroupingSelection.lean").write_text("namespace Becoming.RegroupingSelection\nend Becoming.RegroupingSelection\n", encoding="utf-8")
            (bdir / "Standalone.lean").write_text("namespace Becoming.Standalone\nend Becoming.Standalone\n", encoding="utf-8")

            root_lean = root / core_layers.BECOMING_ROOT_LEAN
            root_lean.write_text(
                "\n".join([
                    "import Becoming.Frame",
                    "import Becoming.Viability",
                    "import Becoming.Kernel.Modal",
                    "import Becoming.RegroupingSelection",
                    "import Becoming.Standalone",
                ]) + "\n",
                encoding="utf-8",
            )
            (root / core_layers.BECOMING_RECEIPT).write_text(
                json.dumps({"utc": "20261208T000000Z", "toolchain": "leanprover/lean4:v4.30.0-rc2", "modules": []}),
                encoding="utf-8",
            )
            (root / core_layers.PERIPHERY_MANIFEST).write_text(
                json.dumps({"modules": []}),
                encoding="utf-8",
            )

            rdir = root / core_layers.RECORDS_DIR
            rdir.mkdir(parents=True)
            prefix = core_layers.BECOMING_DIR
            records = {
                "r1-source-dedup.json": {
                    "proof_bindings": [
                        {"source": f"{prefix}/Frame.lean", "sha256_pointer": "/source_sha256/Becoming.Frame"},
                        {"source": f"{prefix}/Frame.lean", "sha256_pointer": "/source_sha256/Becoming.Frame"},
                    ]
                },
                "r2-nested-norm.json": {
                    "proof_bindings": [
                        {"source": f"./{prefix}\\Kernel\\Modal.lean".replace("/", "\\")},
                    ]
                },
                "r3-file-path-module.json": {
                    "proof_bindings": [
                        {"file": "Becoming/Viability.lean"},
                        {"path": "Becoming/Frame.lean"},
                        {"module": "Becoming.Viability"},
                    ]
                },
                "r4-sha-pointer-and-decls.json": {
                    "proof_bindings": [
                        {"sha256_pointer": "/source_sha256/Becoming.Kernel.Modal"},
                        {"declarations": ["Becoming.Kernel.Modal.Box", "Becoming.Frame.detProcess"]},
                    ]
                },
                "r5-history-source-ignored.json": {
                    "proof_bindings": [
                        {
                            "source": "experiments/integrated-correction/general-framework/generative-basis/lean/history/preserved-evidence/becoming/becoming/20261013T125626.097616Z/Becoming.RegroupingSelection.lean",
                            "sha256_pointer": "/source_sha256/Becoming.RegroupingSelection",
                        }
                    ]
                },
                "r6-periphery-ignored.json": {
                    "proof_bindings": [
                        {
                            "source": "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Core.lean",
                            "sha256_pointer": "/source_sha256/Becoming.Standalone",
                            "declarations": ["Becoming.Standalone.thm"],
                        }
                    ]
                },
                "r7-live-source-archived-receipt.json": {
                    "proof_bindings": [
                        {
                            "source": f"{prefix}/Viability.lean",
                            "receipt": "experiments/integrated-correction/general-framework/generative-basis/lean/history/preserved-evidence/becoming/becoming/20261018T201753.515165Z/verification.json",
                            "sha256_pointer": "/source_sha256/Becoming.Viability",
                        }
                    ]
                },
            }
            for fname, payload in records.items():
                (rdir / fname).write_text(json.dumps(payload), encoding="utf-8")

            outputs = core_layers.render(root)
            data = json.loads(outputs[core_layers.OUT_JSON])
            by_mod = {m["module"]: m for m in data["modules"]}

            # Frame: r1 (deduped), r3 (path), r4 (declarations) -> 3
            self.assertEqual(by_mod["Becoming.Frame"]["record_bindings"], 3)
            # Viability: r3 (file+module deduped), r7 (live source + archived receipt) -> 2
            self.assertEqual(by_mod["Becoming.Viability"]["record_bindings"], 2)
            # Kernel.Modal: r2 (normalized nested source), r4 (sha256_pointer + declarations deduped) -> 2
            self.assertEqual(by_mod["Becoming.Kernel.Modal"]["record_bindings"], 2)
            # RegroupingSelection: only history/ source in r5 -> 0
            self.assertEqual(by_mod["Becoming.RegroupingSelection"]["record_bindings"], 0)
            # Standalone: only periphery source in r6 -> 0
            self.assertEqual(by_mod["Becoming.Standalone"]["record_bindings"], 0)
            # Unbound zero-importer leaves should be exactly RegroupingSelection and Standalone
            self.assertEqual(
                data["legacy_debt_audit"]["unbound_zero_importer_leaves"],
                ["Becoming.RegroupingSelection", "Becoming.Standalone"],
            )


if __name__ == "__main__":
    unittest.main()
