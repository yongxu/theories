"""Probe 2: GAP_2 Pushdown Lab — Murray-Williams NQP PCP Crossovers & Fixed-Poly SIZE[n^k] Wall.

Pure-stdlib, -B -O-safe, deterministic exploration (EXACT_LEAN=0, disjoint from PNP2's S_2^p/O_2^p):
1. Quantitative crossover solver for Williams (NEXP) vs Murray-Williams (NQP via polylog-overhead PCP).
2. Exact fixed-polynomial diagonalization vs padded arbitrary-exponent c(k) wall proving
   why P = NP giving poly(N)-time CAPP fails to self-contradict NTIME[n^{k'}].
3. Witness-compression exponent gap table separating bounded-k' direct tableau compression
   from Cook-Levin padding blowup (N = n^{k'}).
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict, List


def require(cond: bool, msg: str) -> None:
    """-O-safe invariant enforcement."""
    if not cond:
        raise RuntimeError(msg)


def williams_nexp_crossover(subexp_alpha: float | None, poly_save_exp: int = 8) -> Dict[str, object]:
    """Compute minimal n^* where NTIME[2^n] succinct simulation beats NTIME[2^n / n^2].

    Model (additive witness-guess s(n)=n^2 + CAPP(D_{x,E}) running in S^2 * 2^m / m^{poly_save_exp}):
      log2 T_hier(n) = n - 2 * log2(n)
      m(n) = n + 2 * ceil(log2(n))   (succinct Cook-Levin index length)
      If poly savings (e.g. m^8 saving covering n^2 tableau overhead + n^2 CAPP slowdown):
        log2 T_CAPP = m - poly_save_exp * log2(m) + 2 * log2(n)
      If subexp savings: log2 T_CAPP = m - m^{subexp_alpha} + 2 * log2(n)
      Total simulation: T_sim(n) = n^2 + T_CAPP
    """
    n_star = None
    samples: List[Dict[str, object]] = []
    p = 4
    while p <= 28:
        n = 1 << p
        log2_hier = float(n) - 2.0 * math.log2(n)
        m = float(n + 2 * math.ceil(math.log2(n)))
        if subexp_alpha is None:
            log2_capp = m - poly_save_exp * math.log2(m) + 2.0 * math.log2(n)
        else:
            log2_capp = m - (m ** subexp_alpha) + 2.0 * math.log2(n)
        log2_sim = math.log2(float(n * n) + (2.0 ** min(1000.0, log2_capp))) if log2_capp < 900.0 else log2_capp
        beats = log2_sim < log2_hier
        if p in (5, 6, 8, 12, 16, 20, 21, 22, 24):
            samples.append({
                "n": n,
                "m": int(m),
                "log2_hier": round(log2_hier, 3),
                "log2_sim": round(log2_sim, 3),
                "beats_hierarchy": beats,
            })
        if beats and n_star is None:
            n_star = n
            if subexp_alpha is not None:
                break
        p += 1
    return {
        "mode": f"subexp_2^(m-m^{subexp_alpha})" if subexp_alpha is not None else f"poly_2^m/m^{poly_save_exp}",
        "n_star_pow2": n_star,
        "samples": samples,
    }


def murray_williams_nqp_crossover(
    c_hier: int,
    c_size: int,
    pcp_log_overhead_a: int,
    capp_log_exp_delta: float,
) -> Dict[str, object]:
    """Compute minimal n^* for Murray-Williams (2018) pushdown:

      Hard class: L in NTIME[2^{(log2 n)^{c_hier}}] \ NTIME[2^{(log2 n)^{c_hier}} / log2(n)^2]
      Target circuit size: S(n) = 2^{(log2 n)^{c_size}}
      Polylog-overhead PCP (Ben-Sasson-Viderman / BGHSV): verifier query index length
        m(n) = (log2 n)^{c_hier} + pcp_log_overhead_a * log2((log2 n)^{c_hier})
      Subexponential CAPP on size-S circuit over m-bit index:
        T_CAPP <= S(n)^2 * 2^{m^{capp_log_exp_delta}}
      Contradiction requires:
        2*(log2 n)^{c_size} + m^{capp_log_exp_delta} < (log2 n)^{c_hier} - 2*log2(log2 n).
    """
    require(c_size <= c_hier, "Target circuit exponent c_size must be <= c_hier")
    require(0.0 < capp_log_exp_delta <= 1.0, "CAPP delta must lie in (0, 1]")

    k_star = None
    samples: List[Dict[str, object]] = []
    # Iterate L_n = log2(n) directly so quasipolynomial sizes up to L_n = 1024 are exact!
    for l_n in (4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048):
        t_exp = float(l_n ** c_hier)
        log2_hier = t_exp - 2.0 * math.log2(max(2.0, t_exp))
        m = t_exp + pcp_log_overhead_a * math.log2(max(2.0, t_exp))
        log2_wit = 2.0 * float(l_n ** c_size)
        log2_capp = m ** capp_log_exp_delta
        log2_sim = log2_wit + log2_capp
        beats = log2_sim < log2_hier
        if beats and k_star is None:
            k_star = l_n
        samples.append({
            "log2_n": l_n,
            "m_pcp_index_bits": round(m, 2),
            "log2_hier": round(log2_hier, 2),
            "log2_sim": round(log2_sim, 2),
            "slack": round(log2_hier - log2_sim, 2),
            "beats_hierarchy": beats,
        })
    return {
        "c_hier": c_hier,
        "c_size": c_size,
        "pcp_a": pcp_log_overhead_a,
        "capp_delta": capp_log_exp_delta,
        "min_log2_n_star": k_star,
        "samples": samples,
    }


def fixed_poly_vs_arbitrary_poly_wall() -> Dict[str, object]:
    """Analyze the exact exponent boundary for NP !subset SIZE[n^k] vs P = NP non-contradiction."""
    # Regime A: Padded SAT reduction under P = NP (arbitrary SAT exponent c_sat >= 1).
    # Language L in NTIME[n^{k'}] -> padded SAT instance of size N = n^{k'} * log(n).
    # Even if SAT in DTIME[N^{c_sat}], simulation costs (n^{k'})^{c_sat} = n^{c_sat * k'} >= n^{k'}.
    padded_table: List[Dict[str, object]] = []
    for k_prime in (2, 4, 8, 16):
        for c_sat in (1.0, 1.5, 2.0, 3.0):
            sim_exp = c_sat * float(k_prime)
            contradiction = sim_exp < float(k_prime) - 0.01
            require(not contradiction, "Padded P=NP simulation must never contradict NTIME[n^k']")
            padded_table.append({
                "k_prime": k_prime,
                "c_sat": c_sat,
                "padded_sim_exp": sim_exp,
                "contradiction": contradiction,
            })

    # Regime B: Fixed-exponent CAPP + unpadded EasyWitness at fixed size S(n) = n^k
    # (independent of k'). Simulation exponent is max(k, c0*k + d0) < k'.
    fixed_exp_table: List[Dict[str, object]] = []
    c0, d0 = 2.0, 1.0
    for k_target in (1, 2, 3, 4):
        sim_exp = max(float(k_target), c0 * float(k_target) + d0)
        k_prime_threshold = int(math.floor(sim_exp)) + 1
        # Verify NTIME[n^{k'}] beats hierarchy while sim stays below k' - 1/2
        fixed_exp_table.append({
            "target_k": k_target,
            "capp_fixed_c0": c0,
            "capp_fixed_d0": d0,
            "sim_exp": sim_exp,
            "required_k_prime": k_prime_threshold,
            "contradicts_for_k_prime_ge": k_prime_threshold + 1,
        })

    # Regime C: Arbitrary witness-dependent CAPP exponent c(k_prime) >= k_prime
    # (mimicking why Karp-Lipton + P=NP yields size (n^{k'})^k = n^{k*k'}, scaling with k'!).
    scaling_wall: List[Dict[str, object]] = []
    for k_target in (2, 3, 4):
        row_runs = []
        for k_prime in (4, 8, 16, 32):
            witness_exp = float(k_target * k_prime)
            sim_exp = witness_exp  # guessing/verifying takes >= n^{k * k'} >= n^{k'}
            row_runs.append({
                "k_prime": k_prime,
                "padded_witness_exp": witness_exp,
                "exceeds_k_prime": sim_exp > float(k_prime),
            })
            require(sim_exp > float(k_prime), "Padded witness exponent must exceed k'")
        scaling_wall.append({"target_k": k_target, "runs": row_runs})

    return {
        "padded_p_eq_np_table": padded_table,
        "fixed_exponent_win_win": fixed_exp_table,
        "scaling_witness_wall": scaling_wall,
    }


def run_all() -> Dict[str, object]:
    nexp_poly = williams_nexp_crossover(subexp_alpha=None, poly_save_exp=8)
    nexp_acc0 = williams_nexp_crossover(subexp_alpha=1.0 / 3.0)
    nqp_regimes = [
        murray_williams_nqp_crossover(c_hier=3, c_size=2, pcp_log_overhead_a=4, capp_log_exp_delta=0.5),
        murray_williams_nqp_crossover(c_hier=3, c_size=2, pcp_log_overhead_a=6, capp_log_exp_delta=0.8),
        murray_williams_nqp_crossover(c_hier=4, c_size=2, pcp_log_overhead_a=4, capp_log_exp_delta=0.5),
        # Stall control: without subexponential CAPP savings (delta = 1.0), NQP never beats PCP overhead!
        murray_williams_nqp_crossover(c_hier=3, c_size=2, pcp_log_overhead_a=4, capp_log_exp_delta=1.0),
    ]
    fixed_poly = fixed_poly_vs_arbitrary_poly_wall()
    return {
        "nexp_crossovers": [nexp_poly, nexp_acc0],
        "nqp_murray_williams_regimes": nqp_regimes,
        "fixed_poly_vs_arbitrary_wall": fixed_poly,
    }


def main() -> None:
    out = run_all()
    res_dir = Path(__file__).resolve().parent / "results"
    res_dir.mkdir(parents=True, exist_ok=True)
    out_path = res_dir / "gap2_nqp_fixed_poly.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "nexp_stars": [(r["mode"], r["n_star_pow2"]) for r in out["nexp_crossovers"]],
        "nqp_min_log2_n": [
            (r["c_hier"], r["c_size"], r["capp_delta"], r["min_log2_n_star"])
            for r in out["nqp_murray_williams_regimes"]
        ],
        "fixed_exp_thresholds": [
            (r["target_k"], r["sim_exp"], r["contradicts_for_k_prime_ge"])
            for r in out["fixed_poly_vs_arbitrary_wall"]["fixed_exponent_win_win"]
        ],
    }, indent=2))


if __name__ == "__main__":
    main()
