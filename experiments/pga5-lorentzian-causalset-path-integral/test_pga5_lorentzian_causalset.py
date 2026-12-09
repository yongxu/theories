#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe deterministic unit tests for PGA5 Track 2."""
from __future__ import annotations

import ast
import ctypes
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
NEVER_CERTIFIED_BY_FINITE_LOGS = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import lorentzian_causalset_lab as lab  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


class PGA5LorentzianCausalSetTests(unittest.TestCase):
    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        self.assertTrue(NEVER_CERTIFIED_BY_FINITE_LOGS)
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        for py_path in sorted(HERE.glob("*.py")):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)

    def test_c99_werror_clean_compile(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_lib = Path(tmpdir) / "test_compile.dylib"
            cmd = [
                "/usr/bin/clang",
                "-O3",
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-shared",
                "-fPIC",
                str(lab.KERNEL_SRC_PATH),
                "-o",
                str(out_lib),
                "-lm",
            ]
            res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            self.assertEqual(res.returncode, 0, res.stderr)
            self.assertEqual(res.stderr.strip(), "")
            self.assertTrue(out_lib.exists())

    def test_exact_bruteforce_python_agreement_n4_n5(self) -> None:
        variants = ["2D_bare", "2D_eps_0.25", "4D_bare", "4D_eps_0.25"]
        couplings = [0.2, 0.5, 1.0, 2.0, math.pi / 2.0]
        for n in (4, 5):
            py_res = lab.pure_python_bruteforce_partition(n, variants, couplings)
            c_res = lab.run_exact_partition_for_n(n, variants, couplings, include_direct=True)
            self.assertTrue(c_res["oeis_unlabeled_match"])
            self.assertTrue(c_res["oeis_labeled_match"])
            self.assertEqual(py_res["labeled_count"], c_res["labeled_count"])
            self.assertEqual(py_res["kr_le3_count"], c_res["sector_counts"]["kr_h_le_3"])
            self.assertLess(c_res["direct_vs_iso_max_diff"] / c_res["labeled_count"], 1e-13)

            for var in variants:
                for kv in couplings:
                    kk = f"{kv:.6g}"
                    cz = c_res["by_variant"][var][kk]["z_total"]
                    pz = py_res["z_by_variant_coupling"][var][kk]
                    rel_diff = math.hypot(cz[0] - pz[0], cz[1] - pz[1]) / c_res["labeled_count"]
                    self.assertLess(rel_diff, 1e-13, f"N={n} var={var} k={kk}")

    def test_poset_invariants_interval_counts_and_128bit_hi_word(self) -> None:
        # N=96 tests hi 64-bit word (bits 64..95)
        om96, im96 = lab.make_kr2_crystal(96)
        self.assertTrue(lab.verify_poset_axioms(om96, im96))
        obs96 = lab.c_measure_poset(om96, im96)
        self.assertEqual(obs96["height"], 2)
        self.assertEqual(obs96["comp"], 48 * 48)
        self.assertEqual(obs96["n0"], 48 * 48)
        self.assertEqual(obs96["n1"], 0)
        self.assertEqual(obs96["n2"], 0)
        self.assertEqual(obs96["n3"], 0)
        self.assertAlmostEqual(
            lab.c_bdg_action(om96, im96, "2D_bare"), 96.0 - 2.0 * 48.0 * 48.0, places=11
        )
        self.assertAlmostEqual(
            lab.c_bdg_action(om96, im96, "4D_bare"), 96.0 - 48.0 * 48.0, places=11
        )

        # 1D chain on N=24: N_k = 23 - k, S_BD2_bare = 24, S_BD4_bare = 23
        om24 = [0] * 24
        im24 = [0] * 24
        for i in range(24):
            for j in range(i + 1, 24):
                om24[i] |= 1 << j
                im24[j] |= 1 << i
        self.assertTrue(lab.verify_poset_axioms(om24, im24))
        obs24 = lab.c_measure_poset(om24, im24)
        self.assertEqual(obs24["height"], 24)
        self.assertEqual((obs24["n0"], obs24["n1"], obs24["n2"], obs24["n3"]), (23, 22, 21, 20))
        self.assertAlmostEqual(lab.c_bdg_action(om24, im24, "2D_bare"), 24.0, places=12)
        self.assertAlmostEqual(lab.c_bdg_action(om24, im24, "4D_bare"), 23.0, places=12)

        # Verify C99 vs pure-Python action and delta_S_add_link exactness on 2D diamond
        do, di = lab.sprinkle_2d_diamond(16, seed=2026)
        self.assertTrue(lab.verify_poset_axioms(do, di))
        for var in ("2D_bare", "2D_eps_0.25", "4D_bare", "4D_eps_0.25"):
            c_val = lab.c_bdg_action(do, di, var)
            p_val = lab.pure_python_bdg_action(do, di, var)
            self.assertLess(abs(c_val - p_val), 1e-12)

        # Verify delta_s_add_link_c against full action difference on an antichain -> 1 link
        lib = lab._load_c99_kernel()
        ao, ai = [0] * 16, [0] * 16
        ft, coeff, offset = lab.make_bdg_table(16, "4D_eps_0.25")
        ft_c = (ctypes.c_double * 17)(*ft)
        olo, ohi, ilo, ihi = lab._masks_to_c_arrays(ao, ai)
        ds_c = float(lib.delta_s_add_link_c(16, olo, ohi, ilo, ihi, 2, 7, ft_c, coeff))
        ao2, ai2 = list(ao), list(ai)
        ao2[2] |= 1 << 7
        ai2[7] |= 1 << 2
        ds_full = lab.c_bdg_action(ao2, ai2, "4D_eps_0.25") - lab.c_bdg_action(ao, ai, "4D_eps_0.25")
        self.assertLess(abs(ds_c - ds_full), 1e-13)

    def test_sign_reversal_symmetry_no_euclidean_leakage(self) -> None:
        ex6 = lab.run_exact_partition_for_n(6, ["2D_bare", "4D_eps_0.25"], [1.0, 2.0])
        for var in ("2D_bare", "4D_eps_0.25"):
            for kk in ("1", "2"):
                self.assertLess(ex6["by_variant"][var][kk]["sign_flip_abs_diff"], 1e-12)

    def test_preregistration_sha256_and_results_verbatim(self) -> None:
        prereg_bytes = (HERE / "preregistered_predictions.json").read_bytes()
        expected_sha = hashlib.sha256(prereg_bytes).hexdigest()
        prereg = json.loads(prereg_bytes.decode("utf-8"))
        results = json.loads((HERE / "RESULTS.json").read_text(encoding="utf-8"))
        results_md = (HERE / "RESULTS.md").read_text(encoding="utf-8")

        self.assertTrue(results["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(results["preregistered_predictions_sha256"], expected_sha)
        self.assertIn(expected_sha, results_md)
        self.assertEqual(len(results["scored_predictions"]), len(prereg["predictions"]))

        verdicts, _ = lab.evaluate_predictions(
            results["exp_a_exact_partition"],
            results["exp_b_sign_wall"],
            results["exp_c_smearing_and_sd"],
            prereg,
        )
        self.assertEqual(results["verdicts"], verdicts)
        self.assertEqual(
            results["supported_count"] + results["defeated_count"],
            len(prereg["predictions"]),
        )
        for row in results["scored_predictions"]:
            self.assertIn(row["verdict"], ("SUPPORTED", "DEFEATED"))
            self.assertIn(row["id"], results_md)
            self.assertIn(row["verdict"], results_md)


if __name__ == "__main__":
    unittest.main()
