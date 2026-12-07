#!/usr/bin/env python3
"""Deterministic numerical trials for finite-G_N null-cone focusing and Mogni's 3 walls (`CFP12`).

Pure Python stdlib, `-B -O -W error`-safe (zero bare `assert`, zero literal home paths).
Tests:
1. Finite-G_N Gaussian null-cone focusing UV damping vs perturbative G_N = 0 breakdown
2. Mogni Wall 1: radial refinement pushes unsubtracted clock spectral floor past every cap C
3. Mogni Wall 2: nonzero shear commutator kappa_comm > sigma^2 + R_kk flips focusing to defocusing
4. Mogni Wall 3: identity-gluing squared norm Tr(I_d) = d diverges on unbounded dimension ladders
   and finite-rank prefixes cannot distinguish bounded vs unbounded Hilbert spaces
"""
from __future__ import annotations

import math
import sys

sys.dont_write_bytecode = True

NEVER_CERTIFIED_BY_FINITE_LOGS = True


def finite_gn_uv_damping_trial(c: float = 0.5, hbar: float = 1.0) -> dict:
    """Compare nullConeGaussianOverlap(k) = exp(-c * G_N * hbar * k^2) for G_N > 0 vs G_N = 0."""
    ks = [1.0, 4.0, 10.0, 25.0]
    g_pos = 0.25
    overlaps_nonpert = [math.exp(-c * g_pos * hbar * (k ** 2)) for k in ks]
    overlaps_pert = [math.exp(-c * 0.0 * hbar * (k ** 2)) for k in ks]
    return {
        "ks": ks,
        "nonpert_overlaps": overlaps_nonpert,
        "pert_overlaps_GN_zero": overlaps_pert,
        "uv_suppressed": overlaps_nonpert[-1] < 1e-12,
        "pert_flat_one": all(abs(v - 1.0) < 1e-15 for v in overlaps_pert),
    }


def mogni_wall1_clock_cap_trial(c0: float = 1.5, cap: float = 40.0) -> dict:
    """Unsubtracted linearized clock lower edge E_min(N) = c0 * N grows unboundedly under radial refinement."""
    ns = [5, 10, 25, 50, 100, 500]
    edges = [c0 * n for n in ns]
    accepted_below_cap = [n for n, e in zip(ns, edges) if e <= cap]
    return {
        "c0": c0,
        "cap": cap,
        "ns": ns,
        "lower_edges": edges,
        "accepted_ns_below_cap": accepted_below_cap,
        "large_N_empty_below_cap": all(e > cap for n, e in zip(ns, edges) if n >= 50),
    }


def mogni_wall2_shear_commutator_trial() -> dict:
    """Effective focusing F_eff = sigma^2 + R_kk - kappa_comm flips negative when kappa_comm > sigma^2 + R_kk."""
    sigma_sq = 0.2
    r_kk = 0.3
    kappas = [0.0, 0.3, 0.5, 1.2, 2.5]
    effective = [sigma_sq + r_kk - k for k in kappas]
    # Note: classical data (sigma_sq, r_kk) stays identical across all kappas!
    return {
        "sigma_sq": sigma_sq,
        "r_kk": r_kk,
        "kappas": kappas,
        "effective_focusing": effective,
        "focuses_at_zero_comm": effective[0] > 0.0,
        "defocuses_past_threshold": effective[-1] < 0.0,
    }


def mogni_wall3_identity_gluing_trial(bound_B: float = 64.0) -> dict:
    """Identity gluing norm squared equals Hilbert dimension Tr(I_d) = d; finite-rank prefixes match up to K."""
    dims = [4, 16, 64, 128, 1024]
    norms = [float(d) for d in dims]
    exceeds = [d for d, n in zip(dims, norms) if n > bound_B]

    # Prefix wall: two sequences of rank projections agree on prefixes 0..K-1 (dim = 2^k) and split at K
    k_prefix = 4
    seq_bounded = [min(2 ** k, 2 ** k_prefix) for k in range(8)]
    seq_unbounded = [2 ** k for k in range(8)]
    agree_on_prefix = seq_bounded[: k_prefix + 1] == seq_unbounded[: k_prefix + 1]
    split_past_prefix = seq_unbounded[-1] > bound_B and seq_bounded[-1] <= bound_B
    return {
        "bound_B": bound_B,
        "dims": dims,
        "gluing_norms_sq": norms,
        "dims_exceeding_B": exceeds,
        "agree_on_prefix": agree_on_prefix,
        "split_past_prefix": split_past_prefix,
    }


def run_all() -> dict:
    return {
        "NEVER_CERTIFIED_BY_FINITE_LOGS": NEVER_CERTIFIED_BY_FINITE_LOGS,
        "finite_gn_uv_damping": finite_gn_uv_damping_trial(),
        "mogni_wall1_clock_cap": mogni_wall1_clock_cap_trial(),
        "mogni_wall2_shear_commutator": mogni_wall2_shear_commutator_trial(),
        "mogni_wall3_identity_gluing": mogni_wall3_identity_gluing_trial(),
    }


if __name__ == "__main__":
    import json

    print(json.dumps(run_all(), indent=2))
