#!/usr/bin/env python3
"""Unit tests for `computational-arrow-lab` (`CB2`, `-B -O`-safe, zero bare `assert`s).

Uses ONLY disjoint development seeds (`99101..99110`) for all simulation checks, plus
artifact/contract integrity checks on `FREEZE-SPEC.json`, `daoli_audit.json`, and AST
verification of zero `assert` statements across all lab Python files.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from dataclasses import replace
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import sim_engine as eng  # noqa: E402
import posthoc_diagnostics as diagnostics

DEV_SEEDS = list(range(99101, 99111))


class TestComputationalArrowLab(unittest.TestCase):
    def test_01_c1_monotone_folding_funnel_rank_descent_and_2sat_scc(self) -> None:
        cfg = eng.C1Config()
        x_star, clauses = eng.generate_c1_folding_funnel(99101, cfg)
        self.assertEqual(eng.eval_cnf_unsat_count(clauses, x_star), 0)

        # Verify strict monotone rank descent on random perturbed states
        rng = random.Random(99101)
        for _ in range(10):
            x = [bool(rng.getrandbits(1)) for _ in range(cfg.n_vars)]
            if x == x_star:
                x[0] = not x[0]
            e0 = eng.eval_cnf_unsat_count(clauses, x)
            for i in range(cfg.n_vars):
                x[i] = not x[i]
                e1 = eng.eval_cnf_unsat_count(clauses, x)
                x[i] = not x[i]
                if x[i] != x_star[i]:
                    self.assertLess(e1, e0)
                else:
                    self.assertGreater(e1, e0)

        # Determinism & solvability on dev seed
        ep1 = eng.run_c1_episode(99101, cfg)
        ep2 = eng.run_c1_episode(99101, cfg)
        self.assertEqual(ep1, ep2)
        self.assertTrue(ep1["C1_FoldingFunnel"]["solved"])
        self.assertTrue(ep1["C1_2SAT_LinearInterface"]["solved"])

    def test_02_c1_quiet_planted_3sat_and_3xor_whitebox_wall(self) -> None:
        cfg = eng.C1Config()
        wb_solved = 0
        local_solved = 0
        for s in DEV_SEEDS:
            x3, cl3, k_counts = eng.generate_c1_quiet_planted_3sat(s, cfg)
            self.assertEqual(eng.eval_cnf_unsat_count(cl3, x3), 0)
            self.assertGreater(k_counts[2], 0)  # Strictly non-XOR

            xw, eqs = eng.generate_c1_3xor_system(s, cfg)
            self.assertEqual(eng.eval_xor_unsat_count(eqs, xw), 0)
            for vs, _ in eqs:
                self.assertEqual(len(vs), 3)  # Pure degree-3 XOR, no unit/2-XOR shortcuts

            ep = eng.run_c1_episode(s, cfg)
            wb_solved += int(ep["C1_WALL_WhiteBoxShortcut"]["whitebox_solved"])
            local_solved += int(ep["C1_WALL_WhiteBoxShortcut"]["local_solved"])

        self.assertEqual(wb_solved, len(DEV_SEEDS))
        self.assertLessEqual(local_solved, 2)

    def test_03_c2_exhaustive_16bit_bijection_zero_entropy_and_wall(self) -> None:
        cfg = eng.C2Config()
        ep = eng.run_c2_episode(99101, cfg, verify_exhaustive=True)
        self.assertTrue(ep["bijection_verified_exhaustive"])
        self.assertTrue(ep["bijection_8_ok"])
        self.assertTrue(ep["bijection_1_ok"])
        self.assertEqual(ep["C2_ZeroEntropyScrambled"]["exact_delta_h_bits"], 0.0)
        self.assertEqual(ep["C2_WALL_ShallowRounds"]["exact_delta_h_bits"], 0.0)
        # Modular pass-through in exactly 8 single-round steps
        self.assertTrue(ep["C2_ModularPassThrough"]["inverted"])
        self.assertEqual(ep["C2_ModularPassThrough"]["local_steps"], cfg.full_rounds)
        # Shallow-round wall broken with high single-bit MI vs scrambled noise floor
        self.assertTrue(ep["C2_WALL_ShallowRounds"]["broken"])
        self.assertGreater(ep["C2_WALL_ShallowRounds"]["max_bit_mi_bits"], 0.90)
        self.assertLess(ep["C2_ZeroEntropyScrambled"]["max_bit_mi_bits"], 0.10)

    def test_04_c3_lossless_bijection_point_trojan_and_seam_leak_wall(self) -> None:
        cfg = eng.C3Config()
        # Clean dev seed (even: 99102) & trojaned dev seed (odd: 99101)
        pipe_clean, trig_clean = eng.build_c3_pipeline(99102, False, cfg)
        self.assertIsNone(trig_clean)
        bij_clean = eng.verify_exact_16bit_bijection(pipe_clean.eval_candidate, pipe_clean.invert_candidate)
        self.assertTrue(bij_clean["is_bijection"])
        self.assertEqual(bij_clean["delta_h_bits"], 0.0)

        pipe_troj, trig_troj = eng.build_c3_pipeline(99101, True, cfg)
        self.assertIsNotNone(trig_troj)
        bij_troj = eng.verify_exact_16bit_bijection(pipe_troj.eval_candidate, pipe_troj.invert_candidate)
        self.assertTrue(bij_troj["is_bijection"])
        self.assertEqual(bij_troj["delta_h_bits"], 0.0)

        # Verify exact 2-point trojan divergence AND exact TV=0 surface seam preservation on all 65,536 states
        diff_inputs = 0
        surface_mismatches = 0
        for x in range(65536):
            if pipe_troj.eval_candidate(x) != pipe_troj.eval_clean(x):
                diff_inputs += 1
            m_out = pipe_troj.eval_seam(x)
            if ((m_out >> 8) & 0xFF) != ((x >> 8) & 0xFF):
                surface_mismatches += 1
        self.assertEqual(diff_inputs, 2)
        self.assertEqual(surface_mismatches, 0)

        # Verify construction-time auditor catches all trojans with 0 FP on dev seeds
        for s in DEV_SEEDS:
            ep = eng.run_c3_episode(s, cfg, verify_exhaustive=False)
            ct = ep["C3_ConstructionTimeInterfaceAudit"]
            self.assertFalse(ct["error"])
            if ep["has_trojan"]:
                self.assertTrue(ct["verified_witness"])
            wall = ep["C3_WALL_SeamLeakSurfaceMatch"]
            self.assertTrue(wall["layer1_ok"])
            self.assertTrue(wall["layer2_ok"])
            self.assertTrue(wall["surface_seam_match_100pct"])

    def test_04_independent_contract_mutations(self) -> None:
        clean, _ = eng.build_c3_pipeline(99102, False, eng.C3Config())
        contract = clean.contract
        self.assertTrue(clean.seam_gates)
        for field in ("layer1", "layer2", "seam_gates"):
            replacement = (replace(clean.seam_gates[0], target_bit=6), *clean.seam_gates[1:]) if field == "seam_gates" else ()
            candidate = replace(clean, **{field: replacement})
            result = eng.audit_c3_construction_time_interface(candidate, contract.expected_layer1, contract.expected_layer2)
            self.assertTrue(result["flagged"])
            self.assertFalse(result[{"layer1": "layer1_ok", "layer2": "layer2_ok", "seam_gates": "seam_ok"}[field]])
            witness = result["witness_x"]
            self.assertIsNotNone(witness)
            self.assertNotEqual(candidate.eval_candidate(witness), contract.evaluate(witness))

    def test_05_exact_statistical_primitives(self) -> None:
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(0, 0), 1.0)
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(10, 0), 2.0 * (0.5 ** 10), places=12)
        self.assertAlmostEqual(eng.mcnemar_exact_two_sided(0, 10), 2.0 * (0.5 ** 10), places=12)
        self.assertAlmostEqual(eng.exact_binomial_tail_ge(5, 5, 0.5), 0.5 ** 5, places=12)
        self.assertAlmostEqual(eng.exact_binomial_tail_le(0, 5, 0.5), 0.5 ** 5, places=12)
        self.assertEqual(eng.fisher_exact_two_sided(40, 0, 0, 40), 2.0 / math.comb(80, 40))
        p_fish = eng.fisher_exact_two_sided(10, 0, 0, 10)
        self.assertAlmostEqual(p_fish, 2.0 / 184756.0, places=12)
        lo, hi = eng.wilson_ci_95(0, 80)
        self.assertEqual(lo, 0.0)
        self.assertGreater(hi, 0.0)
        self.assertLess(hi, 0.06)

    def test_05_diagnostics_on_dev_seeds(self) -> None:
        seeds = DEV_SEEDS[:2]
        self.assertEqual(diagnostics.c1_row(seeds, 32, 40)["episodes"], 2)
        self.assertIn(diagnostics.c1_parity_control(seeds)["3sat_odd_parity_system_consistent"], range(3))
        self.assertEqual(diagnostics.c2_row(seeds, 2)["modular_inverted"], 2)
        row = diagnostics.c3_row(seeds, 64)
        self.assertEqual(row, diagnostics.c3_row(seeds, 64))
        self.assertEqual(row["construction_verified"], 1)

    def test_06_daoli_audit_trajectory_lock_on_dev_streams(self) -> None:
        spec = {
            "dataset": "cb2_dev_unit_test",
            "alpha": "1/20",
            "streams": [
                {
                    "premise_id": "dev_pass_stream",
                    "statement": "dev pass stream failure rate <= 5%",
                    "method": "betting_kt",
                    "p0": "1/20",
                    "alpha": "1/20",
                    "observations": [0] * 20,
                },
                {
                    "premise_id": "dev_fail_stream",
                    "statement": "dev fail stream failure rate <= 5%",
                    "method": "betting_kt",
                    "p0": "1/20",
                    "alpha": "1/20",
                    "observations": [1] * 10,
                },
            ],
            "blind_spot_premises": [
                {
                    "premise_id": "dev_seam_tv0",
                    "statement": "surface projection detects dropped-coordinate seam trojan",
                    "evidence_basis": "dev test",
                    "lean_ref": "ProjectionAudit.seamLeak_compatible_with_verbal_match",
                    "blind_channel": "surface_seam_projection_pi_surface",
                    "hidden_state_or_witness": "h0_swap_trojan",
                    "indistinguishable_tv": "0",
                    "required_external_probe": "full_coordinate_seam_audit",
                    "falsification_condition": "TV=0 on surface projection",
                }
            ],
        }
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "dev_audit.json"
            p.write_text(json.dumps(spec), encoding="utf-8")
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    str(REPO_ROOT / "tools/daoli.py"),
                    "audit-trajectory",
                    str(p),
                    "--json",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = json.loads(proc.stdout)
            self.assertEqual(out.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")
            inv = out.get("anti_green_light_invariants", {})
            self.assertIs(inv.get("finite_logs_certify_universal"), False)
            buckets = out.get("bucket_counts", {})
            self.assertEqual(buckets.get("ONLINE_REFUTED"), 1)
            self.assertEqual(buckets.get("UNREFUTED_WITH_SLACK"), 1)
            self.assertEqual(buckets.get("CONE_UNREFUTABLE_BLIND_SPOT"), 1)

    def test_07_freeze_spec_sha256_integrity_and_seed_disjointness(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(freeze_path.exists(), "FREEZE-SPEC.json must exist")
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        self.assertEqual(spec["version"], "2.0.0")
        self.assertEqual(set(spec["frozen_file_sha256"]), {"PROTOCOL.md", "sim_engine.py", "run_lab.py",
                                                        "posthoc_diagnostics.py", "test_computational_arrow_lab.py"})
        for rel, expected_hash in spec["frozen_file_sha256"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected_hash, f"SHA-256 mismatch for {rel}")
        n = int(spec["n_per_arm"])
        dev = set(spec["seeds"]["dev_unit_test_seeds_disjoint"])
        c1 = set(range(spec["seeds"]["C1_start"], spec["seeds"]["C1_start"] + n))
        c2 = set(range(spec["seeds"]["C2_start"], spec["seeds"]["C2_start"] + n))
        c3 = set(range(spec["seeds"]["C3_start"], spec["seeds"]["C3_start"] + n))
        self.assertEqual((min(c1), min(c2), min(c3), n), (87101, 87201, 87301, 80))
        self.assertTrue((c1 | c2 | c3).isdisjoint(set(range(86101, 86381)) | set(range(91101, 91381))))
        self.assertTrue(dev.isdisjoint(c1 | c2 | c3))
        self.assertTrue(c1.isdisjoint(c2))
        self.assertTrue(c1.isdisjoint(c3))
        self.assertTrue(c2.isdisjoint(c3))

    def test_08_output_artifacts(self) -> None:
        results = json.loads((HERE / "results.json").read_bytes())
        self.assertEqual(results["version"], "2.0.0")
        self.assertEqual(results["freeze_spec_sha256"], hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest())
        audit_path = HERE / "daoli_audit.json"
        self.assertTrue(audit_path.exists(), "daoli_audit.json must exist after run_lab.py")
        audit = json.loads(audit_path.read_text(encoding="utf-8"))
        self.assertEqual(audit["dataset"], "computational_arrow_lab_v2_0_0")
        self.assertEqual(audit.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")
        inv = audit.get("anti_green_light_invariants", {})
        self.assertIs(inv.get("finite_logs_certify_universal"), False)
        self.assertIs(inv.get("all_blind_spots_name_external_probe"), True)
        self.assertIs(inv.get("all_unrefuted_carry_margin_to_flip"), True)

    def test_09_zero_bare_asserts_ast_check(self) -> None:
        py_files = [
            HERE / "sim_engine.py",
            HERE / "run_lab.py",
            HERE / "posthoc_diagnostics.py",
            HERE / "test_computational_arrow_lab.py",
        ]
        for pf in py_files:
            tree = ast.parse(pf.read_text(encoding="utf-8"), filename=str(pf))
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(assert_nodes, [], f"Bare assert found in {pf.name}")


if __name__ == "__main__":
    unittest.main()
