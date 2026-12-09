#!/usr/bin/env python3
"""Unit tests for PGA5 Track 1: Non-Abelian SU(2)/S_3 Gauge Entanglement,
Pinned XXZ Metric, UV QNEC Crossover & Colliding Spinon Shockwaves.
"""
from __future__ import annotations

import ast
import cmath
import ctypes
import hashlib
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import nonabelian_gauge_qnec_lab as lab  # noqa: E402


class TestPGA5NonAbelianGaugeQNEC(unittest.TestCase):
    def test_preregistration_present_and_boundary_locked(self) -> None:
        self.assertTrue(lab.NEVER_CERTIFIED_BY_FINITE_LOGS)
        prereg = json.loads(lab.PREREG_PATH.read_text(encoding="utf-8"))
        self.assertTrue(prereg["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        self.assertEqual(len(prereg["predictions"]), 6)

    def test_c99_wall_wextra_werror_clean_build(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            so_path = Path(td) / "check_wall.dylib"
            cmd = [
                "/usr/bin/clang",
                "-O3",
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-shared",
                "-fPIC",
                str(lab.C_SOURCE),
                "-lm",
                "-o",
                str(so_path),
            ]
            res = subprocess.run(cmd, capture_output=True, text=True, check=False)
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            self.assertEqual(res.stderr.strip(), "")

    def test_code_hygiene_zero_bare_assert_and_zero_home_paths(self) -> None:
        forbidden_tokens = (chr(47) + "Users" + chr(47), chr(47) + "home" + chr(47))
        for p in HERE.iterdir():
            if p.suffix in (".py", ".c", ".json"):
                txt = p.read_text(encoding="utf-8")
                for tok in forbidden_tokens:
                    self.assertNotIn(tok, txt, msg=f"Literal home path found in {p.name}")
            if p.suffix == ".py":
                tree = ast.parse(p.read_text(encoding="utf-8"), filename=p.name)
                bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
                self.assertEqual(bare_asserts, [], msg=f"Bare assert in {p.name} at lines {bare_asserts}")

    def test_su2_gauss_law_unreduced_crosscheck_and_3term_decomposition(self) -> None:
        lib = lab.load_c_kernel()
        hop_table = lab.build_su2_hop_table(1.0)
        chk = lab.su2_unreduced_l4_crosscheck(lib, 1.0, 0.5, 0.5, hop_table)
        self.assertLess(chk["max_H_matrix_diff"], 1e-12)
        self.assertLess(chk["E0_diff"], 1e-12)
        self.assertLess(chk["E1_diff"], 1e-12)

        res4 = lab.su2_solve_single(lib, 4, 1.0, 0.5, 0.5, hop_table, do_entanglement=True)
        ent = res4["entanglement"]
        self.assertLessEqual(ent["split_residual"], 1e-14)
        self.assertGreater(ent["S_nonAbelian"], 0.02)

    def test_s3_and_z2_quantum_double_3term_decomposition(self) -> None:
        lib = lab.load_c_kernel()
        s3 = lab.run_s3_2x2_torus(lib, [0.0, 1.0], 1.0)
        self.assertLess(s3["0.0"]["E7_minus_E0"], 1e-10)
        self.assertGreater(s3["0.0"]["E8_minus_E0"], 0.9)
        self.assertGreater(s3["0.0"]["S_nonAbelian"], 1.0)
        for hk in ("0.0", "1.0"):
            self.assertLessEqual(s3[hk]["split_residual"], 1e-14)
        z2 = lab.run_z2_2x2_torus_control(lib, [0.0], 1.0)
        self.assertEqual(z2["0.0"]["S_nonAbelian"], 0.0)
        self.assertLessEqual(z2["0.0"]["split_residual"], 1e-14)

    def test_pinned_xxz_dmrg_vs_ed_l8(self) -> None:
        lib = lab.load_c_kernel()
        e_ed, s_ed, mi_ed = lab.xxz_ed_pinned(lib, 8, 2.0, 1e-2)
        dw, flat = lab.build_xxz_mpo(8, 2.0, 1e-2)
        e_d, _, _, ent_d, mi_d = lab.run_mps_dmrg_and_mi(lib, 8, 24, 5, dw, flat, [i % 2 for i in range(8)])
        self.assertIsNotNone(mi_d)
        self.assertLess(abs(e_ed - e_d), 1e-8)
        self.assertLess(abs(s_ed - ent_d[3]), 1e-8)
        max_mi_diff = max(abs(mi_ed[i][j] - mi_d[i][j]) for i in range(8) for j in range(8))
        self.assertLess(max_mi_diff, 1e-8)

    def test_tebd2_vs_ed_l8(self) -> None:
        lib = lab.load_c_kernel()
        L = 8
        chi = 24
        delta = 0.5
        x0, sigma, k0 = 3.5, 1.2, 0.8
        t_final, n_steps = 0.2, 40
        dt = t_final / float(n_steps)

        basis = []
        bmap = {}
        for comb in itertools.combinations(range(L), L // 2):
            mask = 0
            for site in comb:
                mask |= 1 << (L - 1 - site)
            bmap[mask] = len(basis)
            basis.append(mask)
        N = len(basis)
        H_ri = (ctypes.c_double * (2 * N * N))()
        for idx, st in enumerate(basis):
            diag = 0.0
            for b in range(L - 1):
                s1 = (st >> (L - 1 - b)) & 1
                s2 = (st >> (L - 2 - b)) & 1
                diag += delta * (0.25 if s1 == s2 else -0.25)
                if s1 != s2:
                    jdx = bmap[st ^ (1 << (L - 1 - b)) ^ (1 << (L - 2 - b))]
                    H_ri[2 * (idx * N + jdx)] += 0.5
            H_ri[2 * (idx * N + idx)] = diag
        evals = (ctypes.c_double * N)()
        evecs = (ctypes.c_double * (2 * N * N))()
        lib.herm_eigh_c(N, H_ri, evals, evecs)

        gs_ed = [complex(evecs[2 * (i * N)], evecs[2 * (i * N) + 1]) for i in range(N)]
        w_site = [math.exp(-0.5 * ((j - x0) / sigma) ** 2) * cmath.exp(1j * k0 * j) for j in range(L)]
        psi0_ed = []
        for idx, st in enumerate(basis):
            amp = 0j
            for j in range(L):
                sz_j = 0.5 if ((st >> (L - 1 - j)) & 1) == 0 else -0.5
                amp += w_site[j] * sz_j
            psi0_ed.append(amp * gs_ed[idx])
        nrm_ed = math.sqrt(sum((a.real * a.real + a.imag * a.imag) for a in psi0_ed))
        psi0_ed = [a / nrm_ed for a in psi0_ed]

        coeffs = [
            sum(complex(evecs[2 * (i * N + m)], -evecs[2 * (i * N + m) + 1]) * psi0_ed[i] for i in range(N))
            for m in range(N)
        ]
        e_ed = sum((abs(coeffs[m]) ** 2) * evals[m] for m in range(N))
        psi_t_ed = [
            sum(coeffs[m] * cmath.exp(-1j * evals[m] * t_final) * complex(evecs[2 * (i * N + m)], evecs[2 * (i * N + m) + 1]) for m in range(N))
            for i in range(N)
        ]
        dim_sub = 1 << (L // 2)
        low_mask = dim_sub - 1
        Cmat = [[0j] * dim_sub for _ in range(dim_sub)]
        for i, st in enumerate(basis):
            Cmat[st >> (L // 2)][st & low_mask] = psi_t_ed[i]
        rho = (ctypes.c_double * (2 * dim_sub * dim_sub))()
        for a in range(dim_sub):
            for b in range(dim_sub):
                acc = sum(Cmat[a][c] * Cmat[b][c].conjugate() for c in range(dim_sub))
                rho[2 * (a * dim_sub + b)] = acc.real
                rho[2 * (a * dim_sub + b) + 1] = acc.imag
        revals = (ctypes.c_double * dim_sub)()
        lib.herm_eigh_c(dim_sub, rho, revals, None)
        s_mid_ed = -sum(v * math.log(v) for v in revals if v > 1e-15)

        dw, flat = lab.build_xxz_mpo(L, delta)
        _, dgs, mgs, _, _ = lab.run_mps_dmrg_and_mi(lib, L, chi, 5, dw, flat, [i % 2 for i in range(L)], compute_mi=False)
        dw_w, flat_w = lab.build_wavepacket_mpo(L, lab.Sz, x0=x0, sigma=sigma, k0=k0)
        dim_wp = (ctypes.c_int * (L + 1))()
        mps_wp = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
        nrm_wp = ctypes.c_double()
        lib.mps_apply_mpo_c(
            L, chi, dgs, mgs, (ctypes.c_int * (L + 1))(*dw_w),
            (ctypes.c_double * len(flat_w))(*flat_w), dim_wp, mps_wp, ctypes.byref(nrm_wp),
        )
        h2_mat = lab.add_m(lab.add_m(lab.kron(lab.Sx, lab.Sx), lab.kron(lab.Sy, lab.Sy)), lab.scale_m(lab.kron(lab.Sz, lab.Sz), delta))
        uh = lab.exph_4x4(lib, h2_mat, -1j * 0.5 * dt)
        uf = lab.exph_4x4(lib, h2_mat, -1j * dt)
        gh = (ctypes.c_double * ((L - 1) * 32))(*[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uh[r][c].real, uh[r][c].imag)])
        gf = (ctypes.c_double * ((L - 1) * 32))(*[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (uf[r][c].real, uf[r][c].imag)])
        c_op2 = (ctypes.c_double * ((L - 1) * 32))(*[x for _ in range(L - 1) for r in range(4) for c in range(4) for x in (h2_mat[r][c].real, h2_mat[r][c].imag)])
        oe = (ctypes.c_double * (2 * (L - 1)))()
        o2 = (ctypes.c_double * (2 * (L - 1)))()
        o3 = (ctypes.c_double * (2 * (L - 2)))()
        fd = (ctypes.c_int * (L + 1))()
        fm = (ctypes.c_double * (L * chi * 2 * chi * 2 * 2))()
        trunc = ctypes.c_double()
        lib.run_tebd2_c(
            L, chi, n_steps, dim_wp, mps_wp, gh, gf,
            2, (ctypes.c_int * 2)(0, n_steps), c_op2, None, oe, o2, o3, fd, fm, ctypes.byref(trunc),
        )
        e_tebd = sum(o2[L - 1 + b] for b in range(L - 1))
        s_mid_tebd = oe[(L - 1) + (L // 2 - 1)]
        self.assertLess(abs(e_tebd - e_ed), 1e-8)
        self.assertLess(abs(s_mid_tebd - s_mid_ed), 1e-8)

    def test_committed_results_receipt_and_score_consistency(self) -> None:
        if not lab.RESULTS_JSON_PATH.is_file():
            self.skipTest("RESULTS.json not generated yet")
        data = json.loads(lab.RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        prereg_sha = hashlib.sha256(lab.PREREG_PATH.read_bytes()).hexdigest()
        self.assertEqual(data["preregistration_sha256"], prereg_sha)
        self.assertTrue(data["NEVER_CERTIFIED_BY_FINITE_LOGS"])
        re_eval = lab.evaluate_predictions(data, data["parameters"])
        self.assertEqual(data["evaluation"], re_eval)
        self.assertEqual(re_eval["supported_count"] + re_eval["defeated_count"], 6)
        self.assertLess(data["runtime_seconds"], 240.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
