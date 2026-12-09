#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unit, hygiene, tamper, and determinism tests for IEO1."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_ieo_lab as runner  # noqa: E402
import sim_ieo_loop as sim  # noqa: E402


class IterativeEpistemicOrderLabTests(unittest.TestCase):
    def test_hygiene_zero_bare_asserts_no_user_paths_gates_from_spec(self) -> None:
        forbidden = "/" + "Users/"
        py_files = sorted(HERE.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 3)
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [], path.name)
            self.assertNotIn(forbidden, src, path.name)
        for doc_name in ("FREEZE-SPEC.json", "PROTOCOL.md", "RESULTS.md"):
            doc_path = HERE / doc_name
            if doc_path.is_file():
                self.assertNotIn(forbidden, doc_path.read_text(encoding="utf-8"), doc_name)

        spec = runner.load_spec(verify_hashes=False)
        run_src = (HERE / "run_ieo_lab.py").read_text(encoding="utf-8")
        for gate_name in spec["gates"]:
            self.assertIn(f'g["{gate_name}"]', run_src, f"Gate {gate_name} not read from FREEZE-SPEC.json")
        self.assertNotIn("FROZEN_GATES", run_src)

    def test_blind_start_defaults(self) -> None:
        state = sim.EpistemicState(d_channels=8)
        self.assertTrue(state.locus_open)
        self.assertEqual(state.order_mode, "myopic")
        self.assertEqual(state.membrane_mode, "unshielded")
        self.assertEqual(state.support, set())
        self.assertEqual(state.blocked_channels, set())
        self.assertEqual(state.sustainer_channels, set())

    def test_deterministic_smoke_all_six_mechanisms(self) -> None:
        spec = runner.load_spec(verify_hashes=False)
        hp = spec["hyperparams"]

        r1a = sim.run_h1_trial(101, "ieo_fast_bootstrap", hp["ieo_h1"])
        r1b = sim.run_h1_trial(101, "ieo_fast_bootstrap", hp["ieo_h1"])
        self.assertEqual(r1a, r1b)

        r2a = sim.run_h2_trial(202, "pair_residual_guided_ieo", hp["ieo_h2"])
        r2s = sim.run_h2_trial(202, "single_coord_probe_only", hp["ieo_h2"])
        self.assertEqual(r2a["recovered"], 1.0)
        self.assertEqual(r2s["recovered"], 0.0)

        r3o = sim.run_h3_trial(303, "open_locus_revising", hp["ieo_h3"])
        r3d = sim.run_h3_trial(303, "dogma_sealed_locked", hp["ieo_h3"])
        self.assertEqual(r3o["phase1_survived"], 1.0)
        self.assertEqual(r3d["phase1_survived"], 1.0)

        r4p = sim.run_h4_trial(404, "verifiable_residual_pair", hp["ieo_h4"])
        r4s = sim.run_h4_trial(404, "solo_unilateral", hp["ieo_h4"])
        self.assertGreaterEqual(r4p["survived"], r4s["survived"])

        r5c = sim.run_h5_trial(505, "clean_open_locus", hp["ieo_h5"])
        r5w = sim.run_h5_trial(505, "high_corrupt_premature_wall", hp["ieo_h5"])
        self.assertIn(r5c["survived"], (0.0, 1.0))
        self.assertIn(r5w["false_belief_lockin"], (0.0, 1.0))

        r6t = sim.run_h6_trial(606, "three_way_probe_ieo", hp["ieo_h6"])
        r6p = sim.run_h6_trial(606, "pair_probe_only_max2", hp["ieo_h6"])
        self.assertEqual(r6t["recovered"], 1.0)
        self.assertEqual(r6p["recovered"], 0.0)

    def test_freeze_tamper_rejected(self) -> None:
        orig = runner.SPEC_PATH
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "FREEZE-SPEC.json"
            spec = json.loads(orig.read_text(encoding="utf-8"))
            spec["frozen_file_sha256"] = {"PROTOCOL.md": "0" * 64}
            bad.write_text(json.dumps(spec), encoding="utf-8")
            runner.SPEC_PATH = bad
            try:
                with self.assertRaises(ValueError):
                    runner.load_spec(verify_hashes=True)
            finally:
                runner.SPEC_PATH = orig

    def test_report_integrity_when_present(self) -> None:
        if not runner.REPORT_PATH.is_file():
            self.skipTest("results/report.json not generated yet")
        report = json.loads(runner.REPORT_PATH.read_text(encoding="utf-8"))
        self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(report["qualia_claim"], "PARAM_INDEP_UNDECIDABLE")
        ids = [h["hypothesis_id"] for h in report["hypotheses"]]
        self.assertEqual(ids, ["IEO_H1", "IEO_H2", "IEO_H3", "IEO_H4", "IEO_H5", "IEO_H6"])
        for h in report["hypotheses"]:
            self.assertIn(h["verdict"], ("PASS", "DEFEATED"))


if __name__ == "__main__":
    unittest.main()
