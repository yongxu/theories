#!/usr/bin/env python3
"""Pre-registered empirical frontier lab for CB4 (CompositionalDepth), v1.1.0.

Pure Python stdlib, -O safe (zero asserts). Verifies all 9 pre-registered criteria
dynamically (no hardcoded pass status), records BOTH branches of the skewed DV split
(including the honest low-loss branch slack rise wall), verifies exact De Morgan leaves
for Parity_2..4 alongside Khrapchenko for Parity_2..8, verifies Cook ExtRes total steps
(ext_defs + res_steps) <= 20 * n^4, and locks Firewall 1 via `tools/daoli.py audit-trajectory`
using the exact TV=0 finite-prefix tail-switch witness.
"""
from __future__ import annotations

import json
import math
import random
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent

from probe_krw_and_negations import (
    compose_tt,
    dv_risk_sensitive,
    exact_demorgan_leaves_and_depth,
    khrapchenko,
    truth_table,
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def fischer_inverter_simulate(n: int, x_bits: Sequence[int]) -> Tuple[List[int], int, int]:
    """Simulate Markov (1958) / Fischer (1975) exact ceil(log2(n+1))-NOT inverter.

    Returns (output_bits, neg_gates_used, analytic_monotone_gate_estimate).
    """
    r = 0 if n == 0 else math.ceil(math.log2(n + 1))
    w = sum(x_bits)
    monotone_gates = n * (n + 1)
    T = [1 if w >= k else 0 for k in range(n + 2)]

    b = [0] * r
    nb = [0] * r
    neg_gates = 0
    prefix_val = 0
    for j in range(r - 1, -1, -1):
        thresh = prefix_val + (1 << j)
        bit = T[thresh] if thresh <= n else 0
        b[j] = bit
        nb[j] = 1 - bit
        neg_gates += 1
        monotone_gates += (1 << (r - 1 - j)) * 2
        if bit:
            prefix_val += 1 << j

    eq_w = []
    for k in range(n + 1):
        ok = 1
        for j in range(r):
            bit_k = (k >> j) & 1
            ok &= b[j] if bit_k else nb[j]
        eq_w.append(ok)
        monotone_gates += max(1, r - 1)

    out = []
    for i in range(n):
        w_minus_i = w - x_bits[i]
        val = 0
        for k in range(n):
            t_minus = 1 if w_minus_i >= k else 0
            val |= eq_w[k] & t_minus
            monotone_gates += 2
        out.append(val)
        monotone_gates += n * n
    return out, neg_gates, monotone_gates


def probe_cross_block_mutual_info() -> Dict[str, float]:
    """Exact cross-block MI I(X_1; X_2 | XOR_2(MAJ_3(X_1), MAJ_3(X_2)) = 1)."""
    maj3 = truth_table(3, lambda x: 1 if bin(x).count("1") >= 2 else 0)
    valid = [(x1, x2) for x1 in range(8) for x2 in range(8) if (maj3[x1] ^ maj3[x2]) == 1]
    total = len(valid)
    p_joint = 1.0 / total
    mi = sum(p_joint * math.log(p_joint / ((1.0 / 8.0) * (1.0 / 8.0))) for _ in valid)
    return {
        "valid_pairs": total,
        "marginal_entropy_x1": round(math.log(8.0), 6),
        "joint_entropy": round(math.log(total), 6),
        "mutual_info_nats": round(mi, 6),
        "log_2_nats": round(math.log(2.0), 6),
        "abs_diff": round(abs(mi - math.log(2.0)), 12),
    }


def evaluate_dv_both_branches() -> Dict[str, object]:
    """Evaluate one-sided DV conditional drift on BOTH branches {2,3} (high-loss) and {0,1} (low-loss)."""
    pi = [0.70, 0.15, 0.10, 0.05]
    losses = [0.0, 1.0, 2.0, 4.0]
    p_lo = pi[0] + pi[1]
    p_hi = pi[2] + pi[3]
    pi_lo = [pi[0] / p_lo, pi[1] / p_lo]
    l_lo = [losses[0], losses[1]]
    pi_hi = [pi[2] / p_hi, pi[3] / p_hi]
    l_hi = [losses[2], losses[3]]
    thetas = [0.25, 0.5, 1.0, 2.0, 5.0, 10.0]

    hi_rows = []
    lo_rows = []
    for th in thetas:
        v_full = dv_risk_sensitive(pi, losses, th)
        v_hi = dv_risk_sensitive(pi_hi, l_hi, th)
        b_hi = v_full + (1.0 / th) * math.log(1.0 / p_hi)
        s_hi = b_hi - v_hi
        v_lo = dv_risk_sensitive(pi_lo, l_lo, th)
        b_lo = v_full + (1.0 / th) * math.log(1.0 / p_lo)
        s_lo = b_lo - v_lo
        hi_rows.append({
            "theta": th,
            "v_full": round(v_full, 6),
            "v_sub": round(v_hi, 6),
            "bound": round(b_hi, 6),
            "raw_slack": s_hi,
            "slack": round(s_hi, 6),
        })
        lo_rows.append({
            "theta": th,
            "v_full": round(v_full, 6),
            "v_sub": round(v_lo, 6),
            "bound": round(b_lo, 6),
            "raw_slack": s_lo,
            "slack": round(s_lo, 6),
        })
    return {"high_loss_branch_23": hi_rows, "low_loss_branch_01": lo_rows}


def cook_extres_php_refutation(n: int) -> Dict[str, int]:
    """Constructive Cook (1976) Extended-Resolution refutation of PHP_n (n+1 pigeons -> n holes)."""
    next_var = 1
    var_map: Dict[Tuple[int, int, int], int] = {}

    def get_p(level: int, i: int, j: int) -> int:
        nonlocal next_var
        key = (level, i, j)
        if key not in var_map:
            var_map[key] = next_var
            next_var += 1
        return var_map[key]

    for i in range(n + 1):
        for j in range(n):
            get_p(n, i, j)

    known: set = set()
    ext_defs = 0
    res_steps = 0

    def add_axiom(cl: Sequence[int]) -> frozenset:
        fs = frozenset(cl)
        known.add(fs)
        return fs

    def resolve(c1: frozenset, c2: frozenset, pivot: int) -> frozenset:
        nonlocal res_steps
        require(c1 in known and c2 in known, "Resolution premise missing from proof ledger")
        if pivot in c1 and (-pivot) in c2:
            out = (c1 - {pivot}) | (c2 - {-pivot})
        elif (-pivot) in c1 and pivot in c2:
            out = (c1 - {-pivot}) | (c2 - {pivot})
        else:
            raise RuntimeError(f"Invalid resolution on pivot {pivot}: {c1} vs {c2}")
        known.add(out)
        res_steps += 1
        return out

    def add_or_and_ext(q: int, a: int, b: int, c: int) -> None:
        nonlocal next_var, ext_defs
        t = next_var
        next_var += 1
        ext_defs += 2
        c_tb = add_axiom([-t, b])
        c_tc = add_axiom([-t, c])
        c_tbc = add_axiom([t, -b, -c])
        c_qat = add_axiom([-q, a, t])
        add_axiom([q, -a])
        c_qt = add_axiom([q, -t])
        resolve(c_qat, c_tb, t)
        resolve(c_qat, c_tc, t)
        resolve(c_qt, c_tbc, t)

    pigeon_cl: Dict[Tuple[int, int], frozenset] = {}
    hole_cl: Dict[Tuple[int, int, int, int], frozenset] = {}
    for i in range(n + 1):
        pigeon_cl[(n, i)] = add_axiom([get_p(n, i, j) for j in range(n)])
    for j in range(n):
        for i1 in range(n + 1):
            for i2 in range(i1 + 1, n + 1):
                cl = add_axiom([-get_p(n, i1, j), -get_p(n, i2, j)])
                hole_cl[(n, i1, i2, j)] = cl
                hole_cl[(n, i2, i1, j)] = cl

    for m in range(n, 1, -1):
        for i in range(m):
            for j in range(m - 1):
                q = get_p(m - 1, i, j)
                add_or_and_ext(q, get_p(m, i, j), get_p(m, i, m - 1), get_p(m, m, j))

        for i in range(m):
            cur = resolve(pigeon_cl[(m, m)], hole_cl[(m, i, m, m - 1)], get_p(m, m, m - 1))
            for j in range(m - 1):
                q = get_p(m - 1, i, j)
                helper = frozenset([q, -get_p(m, i, m - 1), -get_p(m, m, j)])
                cur = resolve(cur, helper, get_p(m, m, j))
            cur2 = pigeon_cl[(m, i)]
            for j in range(m - 1):
                q = get_p(m - 1, i, j)
                helper = frozenset([q, -get_p(m, i, j)])
                cur2 = resolve(cur2, helper, get_p(m, i, j))
            pigeon_cl[(m - 1, i)] = resolve(cur, cur2, get_p(m, i, m - 1))
            require(
                pigeon_cl[(m - 1, i)] == frozenset(get_p(m - 1, i, j) for j in range(m - 1)),
                f"Unexpected pigeon clause at level {m-1}, i={i}",
            )

        for j in range(m - 1):
            for i1 in range(m):
                for i2 in range(i1 + 1, m):
                    q1 = get_p(m - 1, i1, j)
                    q2 = get_p(m - 1, i2, j)
                    p1j = get_p(m, i1, j)
                    p2j = get_p(m, i2, j)
                    p1L = get_p(m, i1, m - 1)
                    p2L = get_p(m, i2, m - 1)
                    pmj = get_p(m, m, j)
                    c1 = resolve(frozenset([-q1, p1j, pmj]), hole_cl[(m, i2, m, j)], pmj)
                    c2 = resolve(c1, hole_cl[(m, i1, i2, j)], p1j)
                    c3 = resolve(frozenset([-q2, p2j, p2L]), c2, p2j)
                    c4 = resolve(frozenset([-q2, p2j, pmj]), hole_cl[(m, i1, m, j)], pmj)
                    c5 = resolve(c4, hole_cl[(m, i1, i2, j)], p2j)
                    c6 = resolve(frozenset([-q1, p1j, p1L]), c5, p1j)
                    c7 = resolve(c3, hole_cl[(m, i1, i2, m - 1)], p2L)
                    cl = resolve(c6, c7, p1L)
                    require(cl == frozenset([-q1, -q2]), f"Unexpected hole clause: {cl}")
                    hole_cl[(m - 1, i1, i2, j)] = cl
                    hole_cl[(m - 1, i2, i1, j)] = cl

    step1 = resolve(pigeon_cl[(1, 0)], hole_cl[(1, 0, 1, 0)], get_p(1, 0, 0))
    empty = resolve(pigeon_cl[(1, 1)], step1, get_p(1, 1, 0))
    require(empty == frozenset(), "Cook Extended-Resolution failed to derive empty clause!")
    return {
        "n": n,
        "ext_defs": ext_defs,
        "res_steps": res_steps,
        "primitive_steps": ext_defs + res_steps,
        "lean_bound_20n4": 20 * (n ** 4),
        "total_derived": len(known),
        "derived_empty_clause": True,
    }


def compute_all_results(spec: Dict[str, object]) -> Tuple[Dict[str, object], Dict[str, object]]:
    seed_base = int(spec["seed_base"])
    criteria_verdicts: Dict[str, bool] = {}

    # H1: Exact De Morgan/KW leaves for Parity_2..4 AND Khrapchenko == n^2 for Parity_2..8
    expected_exact_leaves = {2: 4, 3: 10, 4: 16}
    parity_checks = []
    h1_ok = True
    for n in range(2, 9):
        tt = truth_table(n, lambda x: bin(x).count("1") & 1)
        khr = khrapchenko(n, tt)
        row: Dict[str, object] = {"n": n, "khrapchenko": khr["bound"], "n_sq": n * n}
        if abs(khr["bound"] - (n * n)) >= 1e-9:
            h1_ok = False
        if n in expected_exact_leaves:
            ex = exact_demorgan_leaves_and_depth(n, tt, max_leaves=16)
            row["exact_min_leaves"] = ex["min_leaves"]
            if ex["min_leaves"] != expected_exact_leaves[n] or ex["min_leaves"] < n * n:
                h1_ok = False
        parity_checks.append(row)
    criteria_verdicts["H1_KW_KHRAP_PARITY"] = h1_ok and len(parity_checks) == 7

    # H2 & W1: Balanced vs Unbalanced compositions
    xor2 = truth_table(2, lambda x: ((x >> 0) ^ (x >> 1)) & 1)
    and2 = truth_table(2, lambda x: ((x >> 0) & (x >> 1)) & 1)
    xor3 = truth_table(3, lambda x: ((x >> 0) ^ (x >> 1) ^ (x >> 2)) & 1)
    maj3 = truth_table(3, lambda x: 1 if bin(x).count("1") >= 2 else 0)
    mux3 = truth_table(3, lambda x: ((x >> 1) if (x & 1) else (x >> 2)) & 1)
    nae3 = truth_table(3, lambda x: 0 if (x == 0 or x == 7) else 1)

    balanced_pairs = [
        ("XOR_2 ⋄ XOR_2", 2, xor2, 2, xor2),
        ("AND_2 ⋄ XOR_2", 2, and2, 2, xor2),
        ("XOR_2 ⋄ MAJ_3", 2, xor2, 3, maj3),
        ("MAJ_3 ⋄ XOR_2", 3, maj3, 2, xor2),
        ("XOR_2 ⋄ MUX_3", 2, xor2, 3, mux3),
        ("XOR_2 ⋄ XOR_3", 2, xor2, 3, xor3),
    ]
    balanced_results = {}
    h2_ok = True
    for name, n, f_tt, m, g_tt in balanced_pairs:
        ctt = compose_tt(n, f_tt, m, g_tt)
        kc = khrapchenko(n * m, ctt)["bound"]
        kf = khrapchenko(n, f_tt)["bound"]
        kg = khrapchenko(m, g_tt)["bound"]
        ratio = kc / (kf * kg)
        if abs(ratio - 1.0) >= 1e-9:
            h2_ok = False
        balanced_results[name] = {"khrap": round(kc, 6), "prod": round(kf * kg, 6), "ratio": round(ratio, 6)}
    criteria_verdicts["H2_BALANCED_COMPOSE_EXACT"] = h2_ok and len(balanced_results) == 6

    unbalanced_pairs = [
        ("XOR_2 ⋄ AND_2", 2, xor2, 2, and2),
        ("XOR_2 ⋄ NAE_3", 2, xor2, 3, nae3),
    ]
    unbalanced_results = {}
    w1_ok = True
    for name, n, f_tt, m, g_tt in unbalanced_pairs:
        ctt = compose_tt(n, f_tt, m, g_tt)
        kc = khrapchenko(n * m, ctt)["bound"]
        kf = khrapchenko(n, f_tt)["bound"]
        kg = khrapchenko(m, g_tt)["bound"]
        ratio = kc / (kf * kg)
        if abs(ratio - 0.8) >= 1e-9:
            w1_ok = False
        unbalanced_results[name] = {"khrap": round(kc, 6), "prod": round(kf * kg, 6), "ratio": round(ratio, 6)}
    criteria_verdicts["W1_UNBALANCED_SKEW_WALL"] = w1_ok and len(unbalanced_results) == 2

    # H3: BOTH branches of DV conditional drift (raw unclipped slack >= -1e-12;
    # high-loss tightens 5.512614 -> 0; low-loss rises 2.774104 -> 2.890118)
    dv_both = evaluate_dv_both_branches()
    hi_rows = dv_both["high_loss_branch_23"]
    lo_rows = dv_both["low_loss_branch_01"]
    hi_raw = [r["raw_slack"] for r in hi_rows]
    lo_raw = [r["raw_slack"] for r in lo_rows]
    h3_ok = (
        len(hi_rows) == 6
        and len(lo_rows) == 6
        and all(math.isfinite(s) and s >= -1e-12 for s in hi_raw + lo_raw)
        and all(hi_raw[i] >= hi_raw[i + 1] - 1e-12 for i in range(len(hi_raw) - 1))
        and abs(hi_raw[0] - 5.512614) < 1e-5
        and abs(hi_raw[-1]) < 1e-5
        and lo_raw[5] > lo_raw[4]  # explicit low-loss branch wall: 2.890118 > 2.774104
    )
    criteria_verdicts["H3_DV_THETA_DRIFT_AND_BRANCH_WALL"] = h3_ok

    # W2: Cross-block correlation wall
    corr_wall = probe_cross_block_mutual_info()
    criteria_verdicts["W2_KRW_CORRELATION_WALL"] = corr_wall["abs_diff"] < 1e-9

    # H4: Constructive Fischer inverter exhaustive verification n = 1..8
    fischer_checks = []
    h4_ok = True
    for n in range(1, 9):
        expected_r = math.ceil(math.log2(n + 1))
        for mask in range(1 << n):
            xb = [(mask >> i) & 1 for i in range(n)]
            out, neg_used, mon_used = fischer_inverter_simulate(n, xb)
            if neg_used != expected_r or out != [1 - b for b in xb]:
                h4_ok = False
        fischer_checks.append({
            "n": n,
            "neg_gates": expected_r,
            "inputs_checked": 1 << n,
            "analytic_monotone_estimate": mon_used,
        })
    criteria_verdicts["H4_FISCHER_INVERTER_EXACT"] = h4_ok and len(fischer_checks) == 8

    # H5: No-PRF vacuum window distinguisher vs Reverse-Markov floor
    vacuum_checks = []
    stream_obs = {}
    h5_ok = True
    for n, r in [(16, 1), (32, 1), (32, 2), (64, 1), (64, 2), (64, 3), (128, 3), (128, 4)]:
        rng = random.Random(seed_base + n * 100 + r)
        trials = 400
        threshold = (1 << r) - 1
        hits = []
        for _ in range(trials):
            bits = [rng.randint(0, 1) for _ in range(n + 1)]
            dec = sum(1 for a, b in zip(bits, bits[1:]) if a == 1 and b == 0)
            hits.append(1 if dec > threshold else 0)
        emp_rate = sum(hits) / trials
        floor = (n - 4 * threshold) / (2 * (n + 1))
        if not (floor > 0.0 and emp_rate >= floor):
            h5_ok = False
        vacuum_checks.append({
            "n": n,
            "r": r,
            "threshold_2r_minus_1": threshold,
            "reverse_markov_floor": round(floor, 4),
            "empirical_distinguish_rate": round(emp_rate, 4),
        })
        stream_obs[f"vacuum_n{n}_r{r}_miss"] = [1 - h for h in hits[:60]]
    criteria_verdicts["H5_NO_PRF_VACUUM_WINDOW"] = h5_ok and len(vacuum_checks) == 8

    # H6: Cook (1976) Extended-Resolution PHP_n polynomial refutation n = 1..7 (total primitive steps <= 20*n^4)
    cook_checks = []
    h6_ok = True
    for n in range(1, 8):
        rec = cook_extres_php_refutation(n)
        if not (rec["derived_empty_clause"] and rec["primitive_steps"] <= rec["lean_bound_20n4"]):
            h6_ok = False
        cook_checks.append(rec)
    criteria_verdicts["H6_COOK_EXTRES_PHP_POLY"] = h6_ok and len(cook_checks) == 7

    # H7: Firewall 1 lock via tools/daoli.py audit-trajectory using exact TV=0 finite-prefix witness
    audit_payload = {
        "dataset": f"compositional_depth_lab_v{str(spec['version']).replace('.', '_')}",
        "alpha": "1/20",
        "streams": [
            {
                "premise_id": name,
                "statement": f"Chain-distinguisher miss rate for {name} stays <= 5% (p0 = 1/20).",
                "method": "betting_kt",
                "p0": "1/20",
                "alpha": "1/20",
                "observations": obs,
            }
            for name, obs in stream_obs.items()
        ],
        "blind_spot_premises": [
            {
                "premise_id": "CB4_FinitePrefix_TailSwitch_TV0",
                "statement": "Finite prefix observations up to horizon T distinguish permanently above-threshold depth traces from traces that collapse at T + 1.",
                "evidence_basis": "prefixOf T (fun _ => c + 1) = prefixOf T (switchAfter T (c + 1) c) gives identical finite-prefix distributions (exact TV = 0) while diverging at T + 1 (CompositionalDepth.finite_depth_prefix_cannot_certify_asymptotic_krw).",
                "lean_ref": "CompositionalDepth.finite_depth_prefix_cannot_certify_asymptotic_krw",
                "blind_channel": "finite_prefix_benchmark_window_0_to_T",
                "hidden_state_or_witness": "always_above_threshold_trace_vs_switchAfter_T_collapse_trace",
                "indistinguishable_tv": "0",
                "required_external_probe": "structural_asymptotic_proof_beyond_finite_prefix_T",
                "falsification_condition": "No prefix-closed classifier or sound finite monitor can separate eternal separation from post-horizon collapse (exact TV = 0 on prefixOf T).",
            }
        ],
    }
    audit_in = HERE / "_tmp_daoli_input.json"
    audit_in.write_text(json.dumps(audit_payload, indent=2) + "\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(REPO_ROOT / "tools/daoli.py"), "audit-trajectory", str(audit_in), "--json"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        require(proc.returncode == 0, f"daoli.py audit-trajectory failed: {proc.stdout}\n{proc.stderr}")
        daoli_audit = json.loads(proc.stdout)
    finally:
        if audit_in.exists():
            audit_in.unlink()

    overall_cert = daoli_audit.get("overall_certification")
    criteria_verdicts["H7_DAOLI_FIREWALL_LOCK"] = overall_cert == "NEVER_CERTIFIED_BY_FINITE_LOGS"

    passed_count = sum(1 for v in criteria_verdicts.values() if v)
    total_count = len(criteria_verdicts)
    overall_status = (
        f"ALL_{total_count}_PRE_REGISTERED_CRITERIA_PASSED"
        if passed_count == total_count
        else f"FAILED_{total_count - passed_count}_OF_{total_count}_CRITERIA"
    )

    results = {
        "lab_id": spec["lab_id"],
        "version": spec["version"],
        "overall_status": overall_status,
        "criteria_verdicts": criteria_verdicts,
        "passed_count": passed_count,
        "total_count": total_count,
        "daoli_overall_certification": overall_cert,
        "H1_parity_khrapchenko": parity_checks,
        "H2_balanced_compositions": balanced_results,
        "W1_unbalanced_skew_wall": unbalanced_results,
        "H3_dv_theta_drift_both_branches": dv_both,
        "W2_krw_correlation_wall": corr_wall,
        "H4_fischer_inverter": fischer_checks,
        "H5_no_prf_vacuum_window": vacuum_checks,
        "H6_cook_extres_php": cook_checks,
    }
    return results, daoli_audit


def validate_results_payload(results: Dict[str, object]) -> None:
    """Strict structural and mathematical validation of a lab results dictionary."""
    require(isinstance(results, dict), "results must be a dict")
    verdicts = results.get("criteria_verdicts")
    require(isinstance(verdicts, dict) and len(verdicts) == 9, "must have all 9 criteria verdicts")
    require(all(v is True for v in verdicts.values()), f"failed criteria: {verdicts}")
    require(results.get("passed_count") == 9 and results.get("total_count") == 9, "count mismatch")
    require(results.get("overall_status") == "ALL_9_PRE_REGISTERED_CRITERIA_PASSED", "bad overall status")
    require(results.get("daoli_overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS", "bad daoli lock")

    h1 = results.get("H1_parity_khrapchenko")
    require(isinstance(h1, list) and len(h1) == 7, "H1 must have 7 rows (n=2..8)")
    for row in h1:
        require(abs(row["khrapchenko"] - row["n_sq"]) < 1e-9, f"H1 mismatch: {row}")
    require(h1[0]["exact_min_leaves"] == 4 and h1[1]["exact_min_leaves"] == 10 and h1[2]["exact_min_leaves"] == 16,
            "H1 exact De Morgan leaves for n=2..4 missing or wrong")

    h2 = results.get("H2_balanced_compositions")
    require(isinstance(h2, dict) and len(h2) == 6, "H2 must have 6 balanced compositions")
    for name, row in h2.items():
        require(abs(row["ratio"] - 1.0) < 1e-6, f"H2 ratio != 1 on {name}")

    w1 = results.get("W1_unbalanced_skew_wall")
    require(isinstance(w1, dict) and len(w1) == 2, "W1 must have 2 unbalanced compositions")
    for name, row in w1.items():
        require(abs(row["ratio"] - 0.8) < 1e-6, f"W1 ratio != 0.8 on {name}")

    h3 = results.get("H3_dv_theta_drift_both_branches")
    require(isinstance(h3, dict), "H3 must record both branches")
    hi = h3.get("high_loss_branch_23")
    lo = h3.get("low_loss_branch_01")
    require(isinstance(hi, list) and len(hi) == 6 and isinstance(lo, list) and len(lo) == 6, "H3 must have 6 thetas per branch")
    for row in hi + lo:
        rs = row.get("raw_slack")
        require(isinstance(rs, (int, float)) and math.isfinite(rs) and rs >= -1e-12, f"H3 raw_slack violation: {row}")
        require(abs(row["slack"] - round(rs, 6)) < 1e-9, f"H3 slack != round(raw_slack, 6): {row}")
        require(abs((row["bound"] - row["v_sub"]) - row["slack"]) < 1e-4, f"H3 bound - v_sub != slack: {row}")
    require(abs(hi[0]["raw_slack"] - 5.512614) < 1e-5 and abs(hi[-1]["raw_slack"]) < 1e-5, "H3 high-loss tightening mismatch")
    require(lo[5]["raw_slack"] > lo[4]["raw_slack"], "H3 low-loss non-monotone branch wall missing")

    w2 = results.get("W2_krw_correlation_wall")
    require(isinstance(w2, dict) and w2.get("abs_diff", 1.0) < 1e-9, "W2 MI mismatch")

    h4 = results.get("H4_fischer_inverter")
    require(isinstance(h4, list) and len(h4) == 8, "H4 must have 8 rows (n=1..8)")

    h5 = results.get("H5_no_prf_vacuum_window")
    require(isinstance(h5, list) and len(h5) == 8, "H5 must have 8 vacuum rows")
    for row in h5:
        require(row["reverse_markov_floor"] > 0.0 and row["empirical_distinguish_rate"] >= row["reverse_markov_floor"],
                f"H5 row failed: {row}")

    h6 = results.get("H6_cook_extres_php")
    require(isinstance(h6, list) and len(h6) == 7, "H6 must have 7 Cook rows (n=1..7)")
    for row in h6:
        require(row["derived_empty_clause"] is True and row["primitive_steps"] <= row["lean_bound_20n4"],
                f"H6 row failed: {row}")


def main() -> None:
    spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
    results, daoli_audit = compute_all_results(spec)
    validate_results_payload(results)
    (HERE / "daoli_audit.json").write_text(json.dumps(daoli_audit, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (HERE / "results.json").write_text(json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "overall_status": results["overall_status"],
        "passed_count": results["passed_count"],
        "daoli_overall_certification": results["daoli_overall_certification"],
        "h3_hi_slack_025_to_10": [
            results["H3_dv_theta_drift_both_branches"]["high_loss_branch_23"][0]["slack"],
            results["H3_dv_theta_drift_both_branches"]["high_loss_branch_23"][-1]["slack"],
        ],
        "h3_lo_slack_5_to_10": [
            results["H3_dv_theta_drift_both_branches"]["low_loss_branch_01"][4]["slack"],
            results["H3_dv_theta_drift_both_branches"]["low_loss_branch_01"][5]["slack"],
        ],
        "cook_php7": results["H6_cook_extres_php"][-1],
    }, indent=2))


if __name__ == "__main__":
    main()
