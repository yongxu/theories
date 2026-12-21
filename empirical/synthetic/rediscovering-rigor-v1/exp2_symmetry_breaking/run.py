"""Exp 2 - Symmetry breaking under a broadcast scalar: does the onset follow gamma_c?

Question (Ren's Turn-5 question, rebuilt per #10 2a/2b, #13 M2, #15 R1/R2):
m identical tanh units f(x) = a * sum_i tanh(w_i . x~) receive ONLY a broadcast
scalar (loss difference under node perturbation; Werfel, Xie & Seung 2005).
No per-unit gradient, no task label, no slot.  The input is real data
(load_digits PCA-10, whitened); the target mixes two regimes:
  regime A (digits 0-4): y = +1 if digit even else -1
  regime B (digits 5-9): y = (1-rho) * [+1 if digit < 7 else -1] + rho * [parity rule]

Theory (math-architect #14, T5.0/T5.1; Saad & Solla 1995; Fukumizu & Amari 2000):
the mean node-perturbation update is the gradient; at the symmetric point
w_i = wbar*(gamma) the Gauss-Newton blocks cancel in the transverse Hessian,
  H_perp = E[r * a * tanh''(wbar.x~) x~ x~^T] + gamma * I,   r = f - y,
so the symmetric point is transversely unstable iff gamma < gamma_c, the root
of lambda_min(M(gamma)) + gamma = 0 with wbar* re-solved at every gamma.
Common exploration noise keeps the symmetric subspace exactly invariant.

This file computes gamma_c BEFORE any training (mode `theory`, frozen into
theory.json and FREEZE-SPEC.json), then sweeps gamma.

Arms
  private_np : exact symmetric init, private per-unit perturbation (primary)
  common_np  : exact symmetric init, common perturbation (sanity: must not split)
  tinybias_gd: 51:49-style init asymmetry, exact full-batch GD, no noise (DE-16 null)
  inhibit_np : private_np + broadcast co-activation penalty beta (comparator only;
               specialisation by design, Jacobs et al. 1991 - DE-03 label)

Usage: python3 -B run.py theory|smoke|dev|freeze|heldout
"""

from __future__ import annotations

import sys
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(EXP_DIR.parent))

import json  # noqa: E402

import numpy as np  # noqa: E402

import common  # noqa: E402

PROTOCOL = {
    "id": "RR1-EXP2-broadcast-scalar-symmetry-breaking",
    "stratum": "author-built",
    "data": "load_digits standardized (fixed split seed 0), PCA-10 on train split, whitened, plus bias input",
    "pca_dim": 10,
    "conditions": [
        {"m": 2, "rho": 0.0},
        {"m": 2, "rho": 0.5},
        {"m": 3, "rho": 0.0},
        {"m": 3, "rho": 0.5},
    ],
    "output_weight": "a = 2/m",
    "init_scale": 0.3,
    "label_noise_sd": 0.1,
    "np_sigma": 0.08,
    "lr": 0.02,
    "lr_final": 0.004,
    "batch": 128,
    "steps": 25000,
    "gd_lr": 0.15,
    "gd_steps": 2500,
    "gamma_grid": {"lo_factor": 0.25, "hi_factor": 4.0, "n": 17, "spacing": "log, centred on theory gamma_c"},
    "spread_threshold": 0.2,
    "noise_floor_max": 0.1,
    "dev_seeds": [1, 2],
    "heldout_seeds": [101, 102, 103, 104, 105, 106, 107, 108, 109, 110],
    "tinybias": [1.01, 0.99, 1.0],
    "inhibit": {"betas": [0.1, 1.0], "gamma_factor": 1.5},
    "shift": {"gamma_factor": 0.5, "condition": 0, "steps": 10000},
    "thresholds": {"F5crit_rel_tol": 0.25, "ordering_min_rel_gap": 0.25},
    "verdict_rules": {
        "onset": "gamma_hat = largest grid gamma whose median (over seeds) final relative spread >= spread_threshold, log-linearly interpolated to the next grid point; NO_ONSET if none, ALWAYS_SPLIT if the largest grid gamma already splits",
        "F5crit": "DEFEATED if in ANY condition |gamma_hat - gamma_c|/gamma_c > F5crit_rel_tol (NO_ONSET/ALWAYS_SPLIT count as misses), or if for any pair of conditions whose theory gamma_c differ by more than ordering_min_rel_gap the empirical order of gamma_hat disagrees; otherwise SUPPORTED",
        "common_sanity": "common_np must keep spread < 1e-6 at every gamma (exact invariance); otherwise IMPLEMENTATION_ERROR",
        "DE16": "tinybias_gd onset reported with the same rule; if it also matches gamma_c the asymmetry SOURCE is irrelevant and only the instability matters (no claim that private noise is a special resource beyond exactly symmetric starts)",
        "F5b": "secondary: at gamma = 0.5 gamma_c (condition m=2, rho=0) flip regime-A targets, continue training; compare regime-B sign accuracy retention private_np (split) vs common_np (forced symmetric), full DE-17 matrices, paired Wilcoxon",
    },
}

CODE_FILES = [EXP_DIR / "run.py", EXP_DIR.parent / "common.py"]


# ----------------------------------------------------------------- data
def make_data():
    X, digits, tr, te = common.load_digits_standardized()
    Xtr = X[tr]
    mu = Xtr.mean(0)
    U, S, Vt = np.linalg.svd(Xtr - mu, full_matrices=False)
    k = PROTOCOL["pca_dim"]
    P = Vt[:k].T / (S[:k] / np.sqrt(len(Xtr)))
    Z = (X - mu) @ P
    Xt = np.concatenate([Z, np.ones((len(Z), 1))], 1)
    return {"X": Xt, "digit": digits, "tr": tr, "te": te}


def targets(digit, rho):
    parity = np.where(digit % 2 == 0, 1.0, -1.0)
    low = np.where(digit < 7, 1.0, -1.0)
    regime_b = digit >= 5
    y = np.where(regime_b, (1 - rho) * low + rho * parity, parity)
    return y, regime_b.astype(int)


# ----------------------------------------------------------------- theory
def sym_objective(w, X, y, m, gamma):
    a = 2.0 / m
    z = X @ w
    t = np.tanh(z)
    r = m * a * t - y
    J = 0.5 * np.mean(r**2) + 0.5 * m * gamma * w @ w
    # gradient of J_sym wrt the shared w
    g = m * (X.T @ (r * a * (1 - t**2)) / len(y) + gamma * w)
    return J, g


def solve_symmetric(X, y, m, gamma, w_start):
    from scipy.optimize import minimize

    res = minimize(sym_objective, w_start, args=(X, y, m, gamma), jac=True, method="L-BFGS-B", options={"gtol": 1e-12, "ftol": 1e-15, "maxiter": 20000})
    return res.x, res


def transverse_matrix(w, X, y, m):
    a = 2.0 / m
    z = X @ w
    t = np.tanh(z)
    r = m * a * t - y
    tpp = -2 * t * (1 - t**2)
    return (X * (r * a * tpp)[:, None]).T @ X / len(y)


def symmetric_mode_hessian(w, X, y, m, gamma):
    a = 2.0 / m
    z = X @ w
    t = np.tanh(z)
    r = m * a * t - y
    tp = 1 - t**2
    tpp = -2 * t * tp
    # Hessian of J_sym along the symmetric direction (per-unit block A + (m-1)B, times m)
    A = (X * (a * a * tp * tp + r * a * tpp)[:, None]).T @ X / len(y)
    B = (X * (a * a * tp * tp)[:, None]).T @ X / len(y)
    return A + (m - 1) * B + gamma * np.eye(X.shape[1])


def g_of_gamma(gamma, X, y, m, w_start):
    w, res = solve_symmetric(X, y, m, gamma, w_start)
    M = transverse_matrix(w, X, y, m)
    lam = np.linalg.eigvalsh(M)[0]
    Hs = symmetric_mode_hessian(w, X, y, m, gamma)
    return lam + gamma, w, {"lambda_min_M": float(lam), "sym_mode_lambda_min": float(np.linalg.eigvalsh(Hs)[0]), "grad_norm": float(np.linalg.norm(res.jac)), "w_norm": float(np.linalg.norm(w))}


def reference_init(seed, D):
    rng = np.random.default_rng(seed)
    return PROTOCOL["init_scale"] * rng.standard_normal(D) / np.sqrt(D)


def mode_theory():
    data = make_data()
    X = data["X"][data["tr"]]
    out = {"conditions": []}
    for cond in PROTOCOL["conditions"]:
        m, rho = cond["m"], cond["rho"]
        y, _ = targets(data["digit"][data["tr"]], rho)
        # scan a coarse log grid, then bisect the sign change of g
        gammas = np.logspace(-5, 0, 61)
        scan = []
        w = reference_init(0, X.shape[1])
        for gam in gammas:
            gval, w, info = g_of_gamma(gam, X, y, m, w)
            scan.append({"gamma": float(gam), "g": float(gval), **info})
        signs = [s["g"] < 0 for s in scan]
        crossings = [i for i in range(len(scan) - 1) if signs[i] and not signs[i + 1]]
        if not crossings:
            out["conditions"].append({**cond, "gamma_c": None, "scan": scan, "note": "no unstable-to-stable crossing"})
            continue
        i = crossings[-1]
        lo, hi = scan[i]["gamma"], scan[i + 1]["gamma"]
        w_lo = w
        for _ in range(60):
            mid = np.sqrt(lo * hi)
            gm, w_lo, _ = g_of_gamma(mid, X, y, m, w_lo)
            if gm < 0:
                lo = mid
            else:
                hi = mid
        gamma_c = float(np.sqrt(lo * hi))
        # uniqueness check of the symmetric solution from several starts
        starts = []
        for s in range(5):
            _, w_s, info = g_of_gamma(gamma_c, X, y, m, reference_init(1000 + s, X.shape[1]))
            starts.append({"seed": 1000 + s, "w_norm": info["w_norm"], "lambda_min_M": info["lambda_min_M"]})
        out["conditions"].append({**cond, "gamma_c": gamma_c, "n_crossings": len(crossings), "scan": scan, "start_check": starts})
        print(json.dumps({**cond, "gamma_c": gamma_c, "n_crossings": len(crossings), "start_w_norms": [s["w_norm"] for s in starts]}))
    out["env"] = common.env_record()
    common.save_json(EXP_DIR / "results" / "theory.json", out)


# ----------------------------------------------------------------- training
def gamma_grid(gamma_c):
    g = PROTOCOL["gamma_grid"]
    return gamma_c * np.logspace(np.log10(g["lo_factor"]), np.log10(g["hi_factor"]), g["n"])


def train(data, cond, gammas, seeds, arm, steps=None, beta=0.0, W_init=None, y_override=None, rng_seed=0):
    """Vectorised over runs r = (seed, gamma).  Returns final W of shape (R, m, D)."""
    m, rho = cond["m"], cond["rho"]
    a = 2.0 / m
    X = data["X"][data["tr"]]
    y = targets(data["digit"][data["tr"]], rho)[0] if y_override is None else y_override
    N, D = X.shape
    S, G = len(seeds), len(gammas)
    R = S * G
    gam = np.tile(np.asarray(gammas, float), S)[:, None, None]
    if W_init is None:
        W = np.zeros((R, m, D))
        for si, s in enumerate(seeds):
            w0 = reference_init(s, D)
            for gi in range(G):
                r = si * G + gi
                if arm == "tinybias_gd":
                    for i in range(m):
                        W[r, i] = w0 * PROTOCOL["tinybias"][i]
                else:
                    W[r, :] = w0
    else:
        W = W_init.copy()
    T = PROTOCOL["steps"] if steps is None else steps
    lr0, lr1, sig, B = PROTOCOL["lr"], PROTOCOL["lr_final"], PROTOCOL["np_sigma"], PROTOCOL["batch"]
    rng = np.random.default_rng(rng_seed)
    if arm == "tinybias_gd":
        XT = X.T  # (D, N)
        T_gd = PROTOCOL["gd_steps"] if steps is None else steps
        lr_gd = PROTOCOL["gd_lr"]
        for _ in range(T_gd):
            Z = (W.reshape(R * m, D) @ XT).reshape(R, m, N)
            Tt = np.tanh(Z)
            r_ = a * Tt.sum(axis=1) - y[None, :]
            coef = (r_[:, None, :] * (a * (1.0 - Tt * Tt))).reshape(R * m, N)
            grad = (coef @ X).reshape(R, m, D) / N
            W -= lr_gd * (grad + gam * W)
        return W
    for step in range(T):
        # Smooth cosine decay to lr_final keeps late Brownian diffusion below spread_threshold
        lr = lr1 + 0.5 * (lr0 - lr1) * (1.0 + np.cos(np.pi * step / max(T - 1, 1)))
        idx = rng.integers(0, N, size=(R, B))
        Xb = X[idx]
        Yb = y[idx] + PROTOCOL["label_noise_sd"] * rng.standard_normal((R, B))
        Z = np.einsum("rbd,rmd->rbm", Xb, W)
        if arm == "common_np":
            xi = np.repeat(rng.standard_normal((R, B, 1)), m, axis=2)
        else:
            xi = rng.standard_normal((R, B, m))
        # Antithetic (two-sided) broadcast-scalar node perturbation: strictly scalar loss diff
        Tp = np.tanh(Z + sig * xi)
        Tm = np.tanh(Z - sig * xi)
        Lp = 0.5 * (a * Tp.sum(-1) - Yb) ** 2
        Lm = 0.5 * (a * Tm.sum(-1) - Yb) ** 2
        if beta > 0:
            iu = np.triu_indices(m, 1)
            Lp = Lp + beta * ((Tp[..., iu[0]] * Tp[..., iu[1]]) ** 2).sum(-1)
            Lm = Lm + beta * ((Tm[..., iu[0]] * Tm[..., iu[1]]) ** 2).sum(-1)
        dL = Lp - Lm
        grad = np.einsum("rb,rbm,rbd->rmd", dL, xi, Xb) / (2.0 * B * sig)
        W -= lr * (grad + gam * W)
    return W


def spread(W):
    m = W.shape[1]
    norms = np.linalg.norm(W, axis=-1).mean(-1)
    best = np.zeros(W.shape[0])
    for i in range(m):
        for j in range(i + 1, m):
            best = np.maximum(best, np.linalg.norm(W[:, i] - W[:, j], axis=-1))
    return best / np.maximum(norms, 1e-12)


def role_metrics(W, data, cond):
    """Mean-ablation interventional KL (unit-variance Gaussian readout) per unit x regime on test."""
    m, rho = cond["m"], cond["rho"]
    a = 2.0 / m
    X = data["X"][data["te"]]
    _, regime = targets(data["digit"][data["te"]], rho)
    Tt = np.tanh(np.einsum("nd,rmd->rnm", X, W))
    mean_t = Tt.mean(1, keepdims=True)
    I = np.zeros((W.shape[0], m, 2))
    for i in range(m):
        diff = a * (Tt[..., i] - mean_t[..., i])  # f - f_{-i}
        for k in range(2):
            I[:, i, k] = 0.5 * np.mean(diff[:, regime == k] ** 2, axis=1)
    p = I / np.maximum(I.sum(-1, keepdims=True), 1e-15)
    H = -(p * np.log(np.maximum(p, 1e-15))).sum(-1) / np.log(2)
    crsi = 1 - H.mean(-1)
    rdi = np.zeros(W.shape[0])
    for i in range(m):
        for j in range(i + 1, m):
            rdi = np.maximum(rdi, 0.5 * np.abs(p[:, i] - p[:, j]).sum(-1))
    return crsi, rdi


def test_mse(W, data, cond):
    m, rho = cond["m"], cond["rho"]
    a = 2.0 / m
    X = data["X"][data["te"]]
    y, _ = targets(data["digit"][data["te"]], rho)
    f = a * np.tanh(np.einsum("nd,rmd->rnm", X, W)).sum(-1)
    return ((f - y[None]) ** 2).mean(1)


def onset(gammas, med_spread):
    th = PROTOCOL["spread_threshold"]
    split = med_spread >= th
    if not split.any():
        return None, "NO_ONSET"
    if split[-1]:
        return float(gammas[-1]), "ALWAYS_SPLIT"
    i = int(np.max(np.where(split)[0]))
    s0, s1 = med_spread[i], med_spread[i + 1]
    lg0, lg1 = np.log(gammas[i]), np.log(gammas[i + 1])
    frac = (s0 - th) / max(s0 - s1, 1e-12)
    return float(np.exp(lg0 + frac * (lg1 - lg0))), "OK"


def sweep(data, theory, seeds, arms, rng_base):
    out = []
    for ci, cond in enumerate(PROTOCOL["conditions"]):
        gc = theory["conditions"][ci]["gamma_c"]
        gammas = gamma_grid(gc)
        for arm in arms:
            t = common.Timer()
            W = train(data, cond, gammas, seeds, arm, rng_seed=rng_base + 1000 * ci + hash_arm(arm))
            sp = spread(W).reshape(len(seeds), len(gammas))
            crsi, rdi = role_metrics(W, data, cond)
            mse = test_mse(W, data, cond)
            med = np.median(sp, axis=0)
            g_hat, status = onset(gammas, med)
            out.append({
                "condition": cond, "arm": arm, "gamma_c": gc, "gammas": gammas.tolist(),
                "spread": sp.tolist(), "median_spread": med.tolist(),
                "crsi": crsi.reshape(len(seeds), -1).tolist(), "rdi": rdi.reshape(len(seeds), -1).tolist(),
                "test_mse": mse.reshape(len(seeds), -1).tolist(),
                "gamma_hat": g_hat, "onset_status": status,
                "rel_error": None if g_hat is None else abs(g_hat - gc) / gc,
                "seconds": t.elapsed(),
            })
            print(json.dumps({"cond": cond, "arm": arm, "gamma_c": gc, "gamma_hat": g_hat, "status": status, "median_spread": [round(x, 3) for x in med], "sec": round(t.elapsed(), 1)}), flush=True)
    return out


def hash_arm(arm):
    return {"private_np": 1, "common_np": 2, "tinybias_gd": 3, "inhibit_np": 4}[arm]


def inhibit_runs(data, theory, seeds, rng_base):
    cond = PROTOCOL["conditions"][0]
    gc = theory["conditions"][0]["gamma_c"]
    gam = [gc * PROTOCOL["inhibit"]["gamma_factor"]]
    res = []
    for beta in [0.0] + PROTOCOL["inhibit"]["betas"]:
        W = train(data, cond, gam, seeds, "private_np", beta=beta, rng_seed=rng_base + int(beta * 1000) + 7)
        crsi, rdi = role_metrics(W, data, cond)
        res.append({"beta": beta, "gamma": gam[0], "spread": spread(W).tolist(), "crsi": crsi.tolist(), "rdi": rdi.tolist(), "test_mse": test_mse(W, data, cond).tolist()})
    return res


def shift_runs(data, theory, seeds, rng_base):
    sh = PROTOCOL["shift"]
    cond = PROTOCOL["conditions"][sh["condition"]]
    gc = theory["conditions"][sh["condition"]]["gamma_c"]
    gam = [gc * sh["gamma_factor"]]
    m = cond["m"]
    a = 2.0 / m
    Xte = data["X"][data["te"]]
    y_te, reg_te = targets(data["digit"][data["te"]], cond["rho"])
    y_tr, reg_tr = targets(data["digit"][data["tr"]], cond["rho"])
    y_shift = np.where(reg_tr == 0, -y_tr, y_tr)
    out = {}
    for arm in ("private_np", "common_np"):
        W1 = train(data, cond, gam, seeds, arm, rng_seed=rng_base + 11 + hash_arm(arm))
        f1 = a * np.tanh(np.einsum("nd,rmd->rnm", Xte, W1)).sum(-1)
        W2 = train(data, cond, gam, seeds, arm, steps=sh["steps"], W_init=W1, y_override=y_shift, rng_seed=rng_base + 13 + hash_arm(arm))
        f2 = a * np.tanh(np.einsum("nd,rmd->rnm", Xte, W2)).sum(-1)
        b_mask = reg_te == 1
        a_mask = reg_te == 0
        rows = []
        for si in range(len(seeds)):
            before_B = np.sign(f1[si, b_mask]) == np.sign(y_te[b_mask])
            after_B = np.sign(f2[si, b_mask]) == np.sign(y_te[b_mask])
            before_A = np.sign(f1[si, a_mask]) == -np.sign(y_te[a_mask])
            after_A = np.sign(f2[si, a_mask]) == -np.sign(y_te[a_mask])
            rows.append({
                "seed": seeds[si],
                "spread_before": float(spread(W1[si : si + 1])[0]),
                "regimeB_acc_before": float(before_B.mean()), "regimeB_acc_after": float(after_B.mean()),
                "regimeA_shifted_acc_after": float(after_A.mean()),
                "DE17_regimeB": common.transition_matrix(before_B, after_B),
                "DE17_regimeA_shifted": common.transition_matrix(before_A, after_A),
            })
        out[arm] = rows
    pr = np.array([r["regimeB_acc_after"] for r in out["private_np"]])
    cm = np.array([r["regimeB_acc_after"] for r in out["common_np"]])
    out["regimeB_retention_wilcoxon_p_private_gt_common"] = common.wilcoxon_one_sided(pr, cm)
    out["gamma"] = gam[0]
    return out


def verdicts(sweep_rows):
    th = PROTOCOL["thresholds"]
    prim = [r for r in sweep_rows if r["arm"] == "private_np"]
    misses = [r for r in prim if r["gamma_hat"] is None or r["onset_status"] != "OK" or r["rel_error"] > th["F5crit_rel_tol"]]
    order_viol = []
    for i in range(len(prim)):
        for j in range(i + 1, len(prim)):
            gi, gj = prim[i]["gamma_c"], prim[j]["gamma_c"]
            if abs(gi - gj) / min(gi, gj) > th["ordering_min_rel_gap"]:
                hi, hj = prim[i]["gamma_hat"], prim[j]["gamma_hat"]
                if hi is None or hj is None or (gi - gj) * (hi - hj) <= 0:
                    order_viol.append([prim[i]["condition"], prim[j]["condition"]])
    common_rows = [r for r in sweep_rows if r["arm"] == "common_np"]
    common_ok = all(max(max(s) for s in r["spread"]) < 1e-6 for r in common_rows)
    tb = [r for r in sweep_rows if r["arm"] == "tinybias_gd"]
    return {
        "F5crit": {
            "verdict": "DEFEATED" if (misses or order_viol) else "SUPPORTED",
            "per_condition": [{"condition": r["condition"], "gamma_c": r["gamma_c"], "gamma_hat": r["gamma_hat"], "status": r["onset_status"], "rel_error": r["rel_error"]} for r in prim],
            "ordering_violations": order_viol,
        },
        "common_sanity": "OK" if common_ok else "IMPLEMENTATION_ERROR",
        "DE16_tinybias": [{"condition": r["condition"], "gamma_hat": r["gamma_hat"], "status": r["onset_status"], "rel_error": r["rel_error"]} for r in tb],
    }


# ----------------------------------------------------------------- modes
def load_theory():
    return json.loads((EXP_DIR / "results" / "theory.json").read_text())


def mode_smoke():
    data = make_data()
    theory = load_theory()
    cond = PROTOCOL["conditions"][0]
    gc = theory["conditions"][0]["gamma_c"]
    t = common.Timer()
    W = train(data, cond, gamma_grid(gc), [0], "private_np", rng_seed=5)
    sec = t.elapsed()
    sp = spread(W)
    n_trainings = len(PROTOCOL["conditions"]) * 3 * len(PROTOCOL["heldout_seeds"])
    est = sec * n_trainings * 1.5 + 4 * sec * len(PROTOCOL["heldout_seeds"])
    print(json.dumps({"seconds_1seed_17gammas": sec, "spread": [round(x, 3) for x in sp], "estimated_heldout_seconds": est}))
    common.save_json(EXP_DIR / "results" / "smoke.json", {"seconds": sec, "spread": sp, "estimate_heldout_seconds": est, "env": common.env_record()})


def mode_dev():
    data = make_data()
    theory = load_theory()
    rows = sweep(data, theory, PROTOCOL["dev_seeds"], ["private_np", "common_np"], rng_base=17)
    floor = {json.dumps(r["condition"]): r["median_spread"][-1] for r in rows if r["arm"] == "private_np"}
    common.save_json(EXP_DIR / "results" / "dev.json", {"rows": rows, "noise_floor_at_4gamma_c": floor, "note": "dev seeds only check the noise floor and runtime; no threshold was moved"})
    print(json.dumps(floor))


def mode_freeze():
    common.write_freeze_spec(
        EXP_DIR, PROTOCOL, CODE_FILES,
        extra={"theory_json_sha256": common.sha256_file(EXP_DIR / "results" / "theory.json"),
               "gamma_c_by_condition": [c["gamma_c"] for c in load_theory()["conditions"]]},
    )
    print("frozen")


def mode_heldout():
    common.check_freeze_spec(EXP_DIR, PROTOCOL, CODE_FILES)
    spec = json.loads((EXP_DIR / "FREEZE-SPEC.json").read_text())
    if spec["theory_json_sha256"] != common.sha256_file(EXP_DIR / "results" / "theory.json"):
        raise SystemExit("theory.json drifted since freeze")
    data = make_data()
    theory = load_theory()
    seeds = PROTOCOL["heldout_seeds"]
    t = common.Timer()
    rows = sweep(data, theory, seeds, ["private_np", "common_np", "tinybias_gd"], rng_base=900)
    inh = inhibit_runs(data, theory, seeds, rng_base=901)
    shift = shift_runs(data, theory, seeds, rng_base=902)
    v = verdicts(rows)
    common.save_json(EXP_DIR / "results" / "heldout.json", {"sweep": rows, "inhibit_comparator": inh, "localized_shift_F5b": shift, "verdicts": v, "seconds": t.elapsed(), "freeze_spec_sha256": common.sha256_file(EXP_DIR / "FREEZE-SPEC.json"), "env": common.env_record()})
    print(json.dumps(v, indent=1))
    print(json.dumps({"F5b_p": shift["regimeB_retention_wilcoxon_p_private_gt_common"]}))


if __name__ == "__main__":
    {"theory": mode_theory, "smoke": mode_smoke, "dev": mode_dev, "freeze": mode_freeze, "heldout": mode_heldout}[sys.argv[1]]()
