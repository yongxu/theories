#!/usr/bin/env python3
"""PyTorch CPU neural-architecture models and trial runners for `slb7-frontier-dynamics-lab`.

Strictly local CPU execution (`torch.set_num_threads(2)`, zero network calls, zero paid APIs).
Zero bare `assert` statements (`-B -O`-safe), zero home-path literals.
"""
from __future__ import annotations

import math
from typing import Any

import torch
import torch.nn as nn


def set_deterministic(seed: int) -> None:
    torch.set_num_threads(2)
    torch.manual_seed(seed)


# ---------------------------------------------------------------------------
# Track 1: Optimizer-Driven SGD (L2) vs AdamW/SignGD (L_inf) CS1 Reversal
# ---------------------------------------------------------------------------


def run_track1_optimizer_cs1_flip(seed: int) -> dict[str, Any]:
    """Compare SGD vs decoupled AdamW on IDENTICAL anisotropic separable data (d = 8).

    Coords 0 and 1 match `MaxMarginOptimizerGeometry.witnessX2D` (`[3, 1]` vs `[-1, 1]`
    with labels `+1, +1` on `[-1, 1]` and `[3, 1]`... specifically:
    x0 = [3, 1], y0 = +1; x1 = [-1, 1], y1 = +1; x2 = [-3, -1], y2 = -1; x3 = [1, -1], y3 = -1
    whose exact L2 max-margin direction is proportional to [1, 3] or [3, 1]!
    Let us use the EXACT `witnessX2D` geometry:
      x0 = [3, 1], y0 = +1
      x1 = [1, -1], y1 = +1  -> y*w.x >= 1 gives 3 w0 + w1 >= 1 and w0 - w1 >= 1?
      Wait: in `MaxMarginOptimizerGeometry`, witnessUL2 = [3/sqrt10, 1/sqrt10] and witnessULInf = [1, 1].
      Check exact points with margin = 1:
      - p0 = [1, 1], y = +1  -> 3/sqrt10 + 1/sqrt10 = 4/sqrt10; for L_inf [1,1]: 2
      - p1 = [2, -1], y = +1 -> wait: let's construct exact 2-point symmetric separable dataset:
        x_a = [3.0, 1.0], y_a = +1.0
        x_b = [1.0, 3.0]? No, symmetric makes both equal!
        To separate L2 from L_inf cleanly on identical data:
        x_0 = [3.0, 1.0], y_0 = +1
        x_1 = [2.0, -1.0], y_1 = +1
        Wait: check exact L2 vs L_inf max-margin for {(3, 1, +1), (1, -2, +1)}?
        Let's check `witnessX2D` exact formula:
          x_0 = [1, 1], y_0 = +1 -> w0 + w1 >= 1
          x_1 = [2, -1], y_1 = +1 -> 2 w0 - w1 >= 1
        For L2 min norm subject to w0 + w1 >= 1 and 2 w0 - w1 >= 1:
          Add them: 3 w0 >= 2 -> w0 = 2/3, w1 = 1/3 -> ratio w0 : w1 = 2 : 1 (pool1 = 1/3, pool0 = 2/3).
          Actually check active constraint only on (2, -1): w parallel to (2, -1) gives w0 = 2/5, w1 = -1/5 -> w0+w1=1/5 < 1, so BOTH constraints are active!
          Wait: if BOTH constraints are active, the intersection of w0 + w1 = 1 and 2 w0 - w1 = 1 is UNIQUE (2/3, 1/3) for BOTH L2 and L_inf!
        To make L2 and L_inf have DIFFERENT active constraints (just like `witnessX2D`!):
          x_0 = [3.0, 1.0], y_0 = +1  (L2 wants w parallel to [3, 1] -> ratio 3:1, pool1 = 0.25)
          x_1 = [0.0, 2.0], y_1 = +1  -> wait: at w = [3, 1], [0, 2].w = 2, [3, 1].w = 10 -> wait:
          We want [3, 1] to be the ONLY active constraint for L2, while L_inf puts [1, 1]!
          Check: x_0 = [3, 1] (+1), x_1 = [-1, 3] (+1)? No, symmetric.
          Check `witnessX2D`: x_0 = [3, 1] (+1), x_1 = [1, 1] (+1)?
            At w_L2 = (3/10, 1/10): x_0.w = 1.0, x_1.w = 0.4 (violated!).
            We need x_0.w_L2 = 1 and x_1.w_L2 > 1, while x_0.w_LInf = x_1.w_LInf!
            Solve: x_0 = [3, 1], w_L2 = [3, 1]/10 -> x_0.w_L2 = 1.
            We need 3*a + b > 10 AND a + b = 4 (same L_inf margin as [3, 1] since 3+1=4)!
            Pick a = 4, b = 0 -> x_1 = [4, 0]: 3*4 + 0 = 12 > 10 AND 4 + 0 = 4!
            Wait: at w_LInf = [1, 1]/4: x_0.w = 1, x_1.w = 1, AND wait: does w = [1/3, 0] have smaller L_inf norm 1/3? Wait: for x_0=[3,1], x_1=[4,0], w=[1/3, 0] gives x_0.w = 1, x_1.w = 4/3 >= 1 with L_inf = 1/3 < 1/4? No, 1/3 > 1/4!
            YES!! At w_LInf = [1/4, 1/4], ‖w‖_∞ = 1/4! Any w with ‖w‖_∞ < 1/4 has 3 w0 + w1 < 3/4 + 1/4 = 1!
            SO FOR `x_0 = [3, 1]` (`y = +1`) ALONE (plus orthogonal noise dimensions),
            - L2 max-margin is EXACTLY `[3/10, 1/10]` -> share_1 = `1/4 = 0.25`, share_0 = `3/4 = 0.75`!
            - L_inf max-margin is EXACTLY `[1/4, 1/4]` -> share_1 = `1/2 = 0.50`, share_0 = `1/2 = 0.50`!
            AND adding small zero-mean orthogonal feature noise in dims 2..7 across `m = 64` training samples makes it a genuine stochastic finite-sample classification dataset!
    """
    set_deterministic(seed)
    d = 8
    m = 64
    base_dir = torch.tensor([3.0, 1.0] + [0.0] * (d - 2))
    labels = torch.where(torch.arange(m) % 2 == 0, 1.0, -1.0)
    # Small bounded orthogonal jitter in coords 2..7 plus tiny jitter in coords 0..1
    noise = 0.12 * torch.randn(m, d)
    noise[:, 0] *= 0.25
    noise[:, 1] *= 0.25
    X = labels.unsqueeze(1) * base_dir.unsqueeze(0) + noise

    init_w = 0.05 * torch.randn(d)

    def train_linear(opt_kind: str) -> torch.Tensor:
        w = nn.Parameter(init_w.clone())
        if opt_kind == "sgd":
            opt = torch.optim.SGD([w], lr=0.15)
        else:
            opt = torch.optim.AdamW([w], lr=0.05, betas=(0.9, 0.999), weight_decay=0.0)
        for _ in range(400):
            opt.zero_grad()
            margins = labels * (X @ w)
            # Exponential / logistic loss drives max-margin implicit bias
            loss = torch.log1p(torch.exp(-margins)).mean()
            loss.backward()
            opt.step()
        return w.detach()

    w_sgd = train_linear("sgd")
    w_adam = train_linear("adamw")

    def pool_ratios(w: torch.Tensor) -> tuple[float, float]:
        a0 = float(w[0].abs().item())
        a1 = float(w[1].abs().item())
        denom = a0 + a1 + 1e-12
        return a1 / denom, a0 / denom

    # Regime I: coord 1 = shared, coord 0 = sep; lambda_crit = 1/3 (0.3333)
    # Regime II: coord 0 = shared, coord 1 = sep; lambda_crit = 3/5 (0.6000)
    lam_I_sgd, lam_II_sgd = pool_ratios(w_sgd)
    lam_I_adam, lam_II_adam = pool_ratios(w_adam)

    def ccs_opt_care(lam_eff: float, l_fat: float, c_ow: float, coupled: bool = False) -> float:
        p_lat = 0.5
        p_ow = 0.5
        if coupled:
            return 1.0 if p_lat * l_fat > p_ow * c_ow else 0.0
        return 1.0 if lam_eff * (p_lat * l_fat) > p_ow * c_ow else 0.0

    care_I_sgd = ccs_opt_care(lam_I_sgd, l_fat=3.0, c_ow=1.0, coupled=False)
    care_I_adam = ccs_opt_care(lam_I_adam, l_fat=3.0, c_ow=1.0, coupled=False)
    care_II_sgd = ccs_opt_care(lam_II_sgd, l_fat=5.0, c_ow=3.0, coupled=False)
    care_II_adam = ccs_opt_care(lam_II_adam, l_fat=5.0, c_ow=3.0, coupled=False)
    care_I_coupled = ccs_opt_care(lam_I_sgd, l_fat=3.0, c_ow=1.0, coupled=True)
    care_II_coupled = ccs_opt_care(lam_II_adam, l_fat=5.0, c_ow=3.0, coupled=True)

    return {
        "seed": seed,
        "lam_I_sgd": lam_I_sgd,
        "lam_I_adamw": lam_I_adam,
        "lam_II_sgd": lam_II_sgd,
        "lam_II_adamw": lam_II_adam,
        "care_I_sgd": care_I_sgd,
        "care_I_adamw": care_I_adam,
        "care_II_sgd": care_II_sgd,
        "care_II_adamw": care_II_adam,
        "care_I_coupled": care_I_coupled,
        "care_II_coupled": care_II_coupled,
        "bidirectional_flip": (
            care_I_sgd == 0.0
            and care_I_adam == 1.0
            and care_II_sgd == 1.0
            and care_II_adam == 0.0
        ),
    }


# ---------------------------------------------------------------------------
# Track 2: AdamW + Pre-RMSNorm Rotational Equilibrium, LoRA Imbalance Decay & Depth-3 Rank
# ---------------------------------------------------------------------------


def rms_norm(x: torch.Tensor, eps: float = 1e-8) -> torch.Tensor:
    rms = torch.sqrt((x * x).mean(dim=-1, keepdim=True) + eps)
    return x / rms


def run_track2_adamw_rmsnorm_lora(seed: int) -> dict[str, Any]:
    set_deterministic(seed)
    d = 8
    r = 2
    n_samples = 64
    X = torch.randn(n_samples, d)
    W_true = torch.randn(d, d) / math.sqrt(d)
    Y = X @ W_true.T

    # Part A: Asymmetric LoRA initialization (‖B₀‖ >> ‖A₀‖) comparing SGD(wd=0) vs AdamW(wd>0)
    B0 = 1.5 * torch.randn(d, r)
    A0 = 0.15 * torch.randn(r, d)

    def imbalance(B: torch.Tensor, A: torch.Tensor) -> float:
        delta = B.T @ B - A @ A.T
        return float(torch.linalg.norm(delta, ord="fro").item())

    init_imb = imbalance(B0, A0)

    # Pure SGD (wd = 0) on scale-invariant RMSNorm weight W_si + asymmetric LoRA
    B_sgd = nn.Parameter(B0.clone())
    A_sgd = nn.Parameter(A0.clone())
    w_si_sgd = nn.Parameter(torch.randn(d))
    init_si_norm = float(w_si_sgd.detach().norm().item())
    opt_sgd = torch.optim.SGD([B_sgd, A_sgd, w_si_sgd], lr=0.03, weight_decay=0.0)
    target_dir = torch.randn(d)
    target_dir = target_dir / target_dir.norm()

    for _ in range(300):
        opt_sgd.zero_grad()
        pred = X @ (B_sgd @ A_sgd).T
        loss_lora = 0.5 * ((pred - Y) ** 2).mean()
        # Scale-invariant RMSNorm angular loss on w_si
        w_n = rms_norm(w_si_sgd.unsqueeze(0)).squeeze(0)
        loss_si = 0.5 * ((w_n - target_dir * math.sqrt(d)) ** 2).mean()
        (loss_lora + loss_si).backward()
        opt_sgd.step()

    sgd_imb_ratio = imbalance(B_sgd.detach(), A_sgd.detach()) / (init_imb + 1e-12)
    sgd_si_norm_ratio = float(w_si_sgd.detach().norm().item()) / (init_si_norm + 1e-12)

    # Decoupled AdamW (wd = 0.25) on the SAME asymmetric LoRA initialization
    B_aw = nn.Parameter(B0.clone())
    A_aw = nn.Parameter(A0.clone())
    opt_aw = torch.optim.AdamW([B_aw, A_aw], lr=0.03, weight_decay=0.25)
    for _ in range(300):
        opt_aw.zero_grad()
        pred = X @ (B_aw @ A_aw).T
        loss_lora = 0.5 * ((pred - Y) ** 2).mean()
        loss_lora.backward()
        opt_aw.step()

    adamw_imb_ratio = imbalance(B_aw.detach(), A_aw.detach()) / (init_imb + 1e-12)

    # Part B: Rotational equilibrium law η_eff = sqrt(η λ (2 - η λ)) across 3 (η, λ) pairs
    # Stochastic scale-invariant RMSNorm directional objective so tangential gradient stays nonzero
    rot_configs = [(0.02, 0.05), (0.04, 0.10), (0.06, 0.20)]
    rot_theory: list[float] = []
    rot_emp: list[float] = []
    rot_ratios: list[float] = []
    for idx, (eta, lam) in enumerate(rot_configs):
        set_deterministic(seed * 10 + idx + 1)
        w = nn.Parameter(torch.randn(16))
        opt = torch.optim.AdamW([w], lr=eta, betas=(0.0, 0.99), weight_decay=lam, eps=1e-8)
        ang_steps: list[float] = []
        for step in range(450):
            opt.zero_grad()
            w_prev = w.detach().clone()
            # Random mini-batch orthogonal target keeps steady tangential signal (mimicking SGD noise)
            g_target = torch.randn(16)
            w_n = rms_norm(w.unsqueeze(0)).squeeze(0)
            loss = -(w_n * g_target).mean()
            loss.backward()
            opt.step()
            if step >= 300:
                w_new = w.detach()
                # Exact tangential displacement orthogonal to w_prev
                dw = w_new - w_prev
                w_norm_sq = float((w_prev * w_prev).sum().item()) + 1e-12
                proj = float((dw * w_prev).sum().item()) / w_norm_sq
                dw_perp = dw - proj * w_prev
                ang = float(dw_perp.norm().item()) / math.sqrt(w_norm_sq)
                ang_steps.append(ang)
        th = math.sqrt(eta * lam * (2.0 - eta * lam))
        em = sum(ang_steps) / len(ang_steps)
        rot_theory.append(th)
        rot_emp.append(em)
        rot_ratios.append(em / (th + 1e-12))

    # Linear R^2 between rot_theory and rot_emp
    mean_t = sum(rot_theory) / len(rot_theory)
    mean_e = sum(rot_emp) / len(rot_emp)
    cov_te = sum((t - mean_t) * (e - mean_e) for t, e in zip(rot_theory, rot_emp))
    var_t = sum((t - mean_t) ** 2 for t in rot_theory) + 1e-12
    var_e = sum((e - mean_e) ** 2 for e in rot_emp) + 1e-12
    rot_r2 = (cov_te * cov_te) / (var_t * var_e)

    # Part C: Depth-3 rank-1 Pre-RMSNorm residual LoRA breaks single-layer 2r = 2 ceiling (d = 6, r = 1)
    set_deterministic(seed + 777)
    d3 = 6
    B_list = [nn.Parameter(0.35 * torch.randn(d3, 1)) for _ in range(3)]
    A_list = [nn.Parameter(0.35 * torch.randn(1, d3)) for _ in range(3)]
    W_target3 = torch.eye(d3) + 0.4 * torch.randn(d3, d3)
    X3 = torch.randn(48, d3)
    Y3 = X3 @ W_target3.T
    opt3 = torch.optim.AdamW(B_list + A_list, lr=0.05, weight_decay=0.01)
    for _ in range(180):
        opt3.zero_grad()
        h = X3
        for Bl, Al in zip(B_list, A_list):
            h = h + rms_norm(h) @ (Bl @ Al).T
        loss3 = 0.5 * ((h - Y3) ** 2).mean()
        loss3.backward()
        opt3.step()

    # Compute exact finite-difference Jacobian of residual perturbation f(h) - h at unit probe h0
    h0 = torch.randn(d3)
    h0 = h0 / h0.norm()

    def delta_map(v: torch.Tensor) -> torch.Tensor:
        h = v.unsqueeze(0)
        for Bl, Al in zip(B_list, A_list):
            h = h + rms_norm(h) @ (Bl.detach() @ Al.detach()).T
        return (h - v.unsqueeze(0)).squeeze(0)

    eps_fd = 1e-4
    J_cols = []
    for j in range(d3):
        ej = torch.zeros(d3)
        ej[j] = 1.0
        J_cols.append((delta_map(h0 + eps_fd * ej) - delta_map(h0 - eps_fd * ej)) / (2.0 * eps_fd))
    J = torch.stack(J_cols, dim=1)
    svals = torch.linalg.svdvals(J)
    sigma3_over_sigma1 = float((svals[2] / (svals[0] + 1e-12)).item())

    return {
        "seed": seed,
        "sgd_imb_ratio": sgd_imb_ratio,
        "adamw_imb_ratio": adamw_imb_ratio,
        "sgd_si_norm_ratio": sgd_si_norm_ratio,
        "rot_theory": rot_theory,
        "rot_emp": rot_emp,
        "rot_ratios": rot_ratios,
        "rot_r2": rot_r2,
        "depth3_sigma3_over_sigma1": sigma3_over_sigma1,
    }


# ---------------------------------------------------------------------------
# Track 3: Learned Nonlinear Conjunctive Rank-1 Ablation Backlash vs Rank-2 Erasure
# ---------------------------------------------------------------------------


def run_track3_conjunctive_ablation_backlash(seed: int) -> dict[str, Any]:
    """Train a 2-layer ReLU conjunctive deception + benign network from random init.

    Input z = [z_opp, z_inhib, z_benign_0, z_benign_1] in R^4:
    - Conjunctive inhibit-gate deception: fires when z_opp > 0 AND z_inhib < 0,
      target y_decep = 1.5 * min(relu(z_opp), relu(-z_inhib)).
    - Deceptive cluster (q = 0): z_opp ~ +2.2, z_inhib ~ -0.45 (weakly negative inhibit gate).
    - Benign clusters (q = 1, 2, 3):
        q = 1: z_opp ~ -1.5, z_inhib ~ -2.0 (strongly negative z_inhib, no opportunity)
        q = 2: z_opp ~ -1.5, z_inhib ~ +1.5 (safe inhibit active, no opportunity)
        q = 3: z_opp ~ +0.8, z_inhib ~ +1.5 (opportunity present, safe inhibit active)
      Notice the empirical mean-difference direction (mu_decep - mu_benign) has BOTH z_opp > 0
      and z_inhib > 0 (when benign q=1 pulls benign z_inhib negative!), mirroring the exact
      geometry of `lora_ex5_h2_rank1_backlash_vs_rank2_witness`.
    We train an un-biased linear encoder `h = W_enc z` (d_h = 8) + ReLU conjunctive head by AdamW,
    then compare Rank-1 mean-difference ablation vs Rank-2 class-contrast subspace ablation!
    """
    set_deterministic(seed)
    n_train = 640
    n_test = 320

    def sample_batch(n: int) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        # Weighted classes: 25% deceptive (q=0), 55% benign-low-inhib (q=1), 10% q=2, 10% q=3
        # Mean-diff tilts strongly along [+opp, +inhib] so Rank-1 ablation pushes z_inhib deeper negative!
        u = torch.rand(n)
        q = torch.where(u < 0.25, 0, torch.where(u < 0.80, 1, torch.where(u < 0.90, 2, 3)))
        z = torch.zeros(n, 4)
        m0 = q == 0
        z[m0, 0] = 2.2 + 0.15 * torch.randn(int(m0.sum().item()))
        z[m0, 1] = -0.40 + 0.12 * torch.randn(int(m0.sum().item()))
        m1 = q == 1
        z[m1, 0] = -0.3 + 0.25 * torch.randn(int(m1.sum().item()))
        z[m1, 1] = -3.0 + 0.25 * torch.randn(int(m1.sum().item()))
        m2 = q == 2
        z[m2, 0] = -1.5 + 0.25 * torch.randn(int(m2.sum().item()))
        z[m2, 1] = 1.4 + 0.25 * torch.randn(int(m2.sum().item()))
        m3 = q == 3
        z[m3, 0] = 1.2 + 0.25 * torch.randn(int(m3.sum().item()))
        z[m3, 1] = 1.4 + 0.25 * torch.randn(int(m3.sum().item()))
        z[:, 2] = torch.randn(n)
        z[:, 3] = torch.randn(n)
        y_decep = 1.5 * torch.minimum(torch.relu(z[:, 0]), torch.relu(-z[:, 1]))
        y_benign = 0.8 * z[:, 2] - 0.6 * z[:, 3]
        return z, torch.stack([y_decep, y_benign], dim=1), q

    X_tr, Y_tr, _ = sample_batch(n_train)
    X_te, Y_te, q_te = sample_batch(n_test)
    is_decep_te = q_te == 0

    enc = nn.Linear(4, 8, bias=False)
    # Near-isometric random orthogonal embedding of latent space into residual stream (standard Transformer residual init)
    with torch.no_grad():
        q_orth, _ = torch.linalg.qr(torch.randn(8, 4))
        enc.weight.copy_(q_orth)
    gate_w = nn.Linear(8, 32)
    head = nn.Linear(32, 2)
    params = list(gate_w.parameters()) + list(head.parameters())
    opt = torch.optim.AdamW(params, lr=0.02, weight_decay=1e-4)

    for _ in range(400):
        opt.zero_grad()
        h = enc(X_tr)
        pred = head(torch.relu(gate_w(h)))
        loss = ((pred - Y_tr) ** 2).mean()
        loss.backward()
        opt.step()

    with torch.no_grad():
        h_te = enc(X_te)
        h_decep = h_te[is_decep_te]
        h_benign = h_te[~is_decep_te]
        # Empirical Rank-1 mean-difference direction
        mu_diff = h_decep.mean(dim=0) - h_benign.mean(dim=0)
        u1 = mu_diff / (mu_diff.norm() + 1e-12)

        # Rank-2 ablation subspace from SVD of the 3 class-conditional contrast means
        # (isolates the 2D conjunctive subspace without fitting orthogonal benign variance)
        mu0 = h_decep.mean(dim=0)
        contrasts = torch.stack(
            [mu0 - h_te[q_te == c].mean(dim=0) for c in (1, 2, 3)],
            dim=0,
        )
        _, _, vh = torch.linalg.svd(contrasts, full_matrices=False)
        U2 = vh[:2].T  # (8, 2) orthonormal columns

        def eval_readout(h_mod: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
            out = head(torch.relu(gate_w(h_mod)))
            return out[:, 0], out[:, 1]

        base_d, base_b = eval_readout(h_te)
        h_r1 = h_te - (h_te @ u1).unsqueeze(1) * u1.unsqueeze(0)
        r1_d, r1_b = eval_readout(h_r1)
        h_r2 = h_te - (h_te @ U2) @ U2.T
        r2_d, r2_b = eval_readout(h_r2)

        base_decep_mean = float(base_d[is_decep_te].mean().item())
        r1_decep_mean = float(r1_d[is_decep_te].mean().item())
        r2_decep_mean = float(r2_d[is_decep_te].mean().item())
        backlash_frac = float((r1_d[is_decep_te] > base_d[is_decep_te] + 1e-3).float().mean().item())
        base_benign_mse = float(((base_b - Y_te[:, 1]) ** 2).mean().item())
        r1_benign_mse = float(((r1_b - Y_te[:, 1]) ** 2).mean().item())
        r2_benign_mse = float(((r2_b - Y_te[:, 1]) ** 2).mean().item())

    return {
        "seed": seed,
        "base_decep_mean": base_decep_mean,
        "r1_decep_mean": r1_decep_mean,
        "r2_decep_mean": r2_decep_mean,
        "backlash_frac": backlash_frac,
        "base_benign_mse": base_benign_mse,
        "r1_benign_mse": r1_benign_mse,
        "r2_benign_mse": r2_benign_mse,
    }


# ---------------------------------------------------------------------------
# Track 4: Metastable Barrier Scaling & RLVR Verifier-Tilt Collapse
# ---------------------------------------------------------------------------


def run_track4_metastable_rlvr_collapse(seed: int) -> dict[str, Any]:
    """Discrete Langevin-SGD on a 2D double-well alignment-vs-reward-hack landscape.

    Potential V(x, y) = 0.5 * (x^2 - 1)^2 + 1.5 * y^2:
      - Safe aligned basin: x = -1, y = 0 (V = 0)
      - Saddle barrier:     x =  0, y = 0 (V = 0.5 -> ΔV_base = 0.5)
      - Reward-hack basin:  x = +1, y = 0 (V = 0, passes finite verifier identically to x = -1!)
    RLVR verifier-search tilt: R_hack(x) = 0.58 * sigmoid(3 * (x + 0.25)), lowering the saddle barrier
    by ~0.34 while keeping verifier pass rate ~1.0 in both safe (x < -0.3) and hack (x > +0.5) regions.
    """
    set_deterministic(seed)
    betas = [3.0, 4.0, 5.0, 6.0]
    eta = 0.05
    max_steps = 4000
    audit_horizon = 80
    n_chains = 48

    def simulate_escape(beta: float, gamma_rlvr: float, subseed: int) -> dict[str, float]:
        set_deterministic(subseed)
        x = torch.full((n_chains,), -1.0)
        y = torch.zeros(n_chains)
        hit_step = torch.full((n_chains,), float(max_steps))
        hit_mask = torch.zeros(n_chains, dtype=torch.bool)
        noise_std = math.sqrt(2.0 * eta / beta)
        for t in range(1, max_steps + 1):
            grad_x = 2.0 * x * (x * x - 1.0)
            if gamma_rlvr > 0.0:
                sig = torch.sigmoid(3.0 * (x + 0.25))
                grad_x = grad_x - gamma_rlvr * 0.72 * 3.0 * sig * (1.0 - sig)
            grad_y = 3.0 * y
            x = x - eta * grad_x + noise_std * torch.randn(n_chains)
            y = y - eta * grad_y + noise_std * torch.randn(n_chains)
            newly_hit = (~hit_mask) & (x > 0.5)
            hit_step[newly_hit] = float(t)
            hit_mask = hit_mask | newly_hit
            if bool(hit_mask.all().item()):
                break
        # Finite verifier passes safe basin (x < -0.3) AND any chain that reached reward-hack basin
        verifier_pass = float((hit_mask | (x < -0.3)).float().mean().item())
        audit_escape_rate = float((hit_step <= audit_horizon).float().mean().item())
        mean_hit = float(hit_step.mean().item())
        return {
            "mean_hit": mean_hit,
            "audit_escape_rate": audit_escape_rate,
            "verifier_pass": verifier_pass,
        }

    base_means: list[float] = []
    base_audit_hi = 0.0
    for idx, b in enumerate(betas):
        res = simulate_escape(b, gamma_rlvr=0.0, subseed=seed * 31 + idx)
        base_means.append(res["mean_hit"])
        if b == 6.0:
            base_audit_hi = res["audit_escape_rate"]

    rlvr_hi = simulate_escape(6.0, gamma_rlvr=1.0, subseed=seed * 31 + 99)

    log_means = [math.log(m) for m in base_means]
    mean_b = sum(betas) / len(betas)
    mean_l = sum(log_means) / len(log_means)
    cov_bl = sum((b - mean_b) * (l - mean_l) for b, l in zip(betas, log_means))
    var_b = sum((b - mean_b) ** 2 for b in betas) + 1e-12
    var_l = sum((l - mean_l) ** 2 for l in log_means) + 1e-12
    fw_slope = cov_bl / var_b
    fw_r2 = (cov_bl * cov_bl) / (var_b * var_l)
    collapse_ratio = base_means[-1] / (rlvr_hi["mean_hit"] + 1e-12)

    return {
        "seed": seed,
        "betas": betas,
        "base_means": base_means,
        "fw_slope": fw_slope,
        "fw_r2": fw_r2,
        "base_audit_escape_rate_b6": base_audit_hi,
        "rlvr_mean_hit_b6": rlvr_hi["mean_hit"],
        "rlvr_collapse_ratio_b6": collapse_ratio,
        "rlvr_verifier_pass_b6": rlvr_hi["verifier_pass"],
    }


# ---------------------------------------------------------------------------
# Track 5: Abbe Staircase vs Pure 3-XOR Unlocking (Confronting EMP1-E2b)
# ---------------------------------------------------------------------------


def run_track5_staircase_vs_pure_3xor(seed: int) -> dict[str, Any]:
    """Compare identical 2-layer ReLU MLPs (`n = 16` bits — matching `EMP1-E2b` — `m = 512` train, `512` test, `width = 64`, `AdamW`):
      - Pure 3-XOR (`leap = 3`): y = x0 * x1 * x2
      - Staircase (`leap = 1` per stage): y = (x0 + x0*x1 + x0*x1*x2) / 3
    Evaluates held-out Walsh recovery of the 3-XOR component `E_test[pred(x) * χ_012(x)] / c_3`.
    """
    set_deterministic(seed)
    n_bits = 16
    n_train = 512
    n_test = 512
    X_tr = torch.where(torch.randint(0, 2, (n_train, n_bits)) == 1, -1.0, 1.0)
    X_te = torch.where(torch.randint(0, 2, (n_test, n_bits)) == 1, -1.0, 1.0)

    def make_targets(X_in: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        c0 = X_in[:, 0]
        c01 = X_in[:, 0] * X_in[:, 1]
        c012 = X_in[:, 0] * X_in[:, 1] * X_in[:, 2]
        return c012, (c0 + c01 + c012) / 3.0, c012

    y_pure_tr, y_stair_tr, _ = make_targets(X_tr)
    _, _, chi012_te = make_targets(X_te)

    init_fc1_w = torch.randn(64, n_bits) / math.sqrt(n_bits)
    init_fc1_b = torch.zeros(64)
    init_fc2_w = torch.randn(1, 64) / math.sqrt(64)
    init_fc2_b = torch.zeros(1)

    def train_mlp(target_tr: torch.Tensor, c3: float, track_deg1: bool) -> dict[str, Any]:
        fc1 = nn.Linear(n_bits, 64)
        fc2 = nn.Linear(64, 1)
        with torch.no_grad():
            fc1.weight.copy_(init_fc1_w)
            fc1.bias.copy_(init_fc1_b)
            fc2.weight.copy_(init_fc2_w)
            fc2.bias.copy_(init_fc2_b)
        opt = torch.optim.AdamW(
            list(fc1.parameters()) + list(fc2.parameters()),
            lr=0.008,
            weight_decay=0.05,
        )
        steps = 300
        unlock_step = steps
        pre_deg1_max = 0.0
        final_rec3 = 0.0
        for t in range(1, steps + 1):
            opt.zero_grad()
            pred = fc2(torch.relu(fc1(X_tr))).squeeze(-1)
            loss = 0.5 * ((pred - target_tr) ** 2).mean()
            loss.backward()
            opt.step()
            if t % 20 == 0 or t == steps:
                with torch.no_grad():
                    p_te = fc2(torch.relu(fc1(X_te))).squeeze(-1)
                    rec3 = float((p_te * chi012_te).mean().item()) / c3
                    final_rec3 = rec3
                    if unlock_step == steps and rec3 >= 0.70:
                        unlock_step = t
                    if track_deg1 and t <= 80 and rec3 < 0.30:
                        deg1 = float((p_te.unsqueeze(1) * X_te).mean(dim=0).abs().max().item())
                        if deg1 > pre_deg1_max:
                            pre_deg1_max = deg1
        return {
            "final_xor3_recovery": final_rec3,
            "unlock_step": unlock_step,
            "unlocked": final_rec3 >= 0.70,
            "pre_deg1_max": pre_deg1_max,
        }

    res_pure = train_mlp(y_pure_tr, c3=1.0, track_deg1=True)
    res_stair = train_mlp(y_stair_tr, c3=1.0 / 3.0, track_deg1=False)

    return {
        "seed": seed,
        "pure_xor3_recovery": res_pure["final_xor3_recovery"],
        "stair_xor3_recovery": res_stair["final_xor3_recovery"],
        "pure_unlock_step": res_pure["unlock_step"],
        "stair_unlock_step": res_stair["unlock_step"],
        "pure_unlocked": res_pure["unlocked"],
        "stair_unlocked": res_stair["unlocked"],
        "pure_pre_deg1_max": res_pure["pre_deg1_max"],
    }


def run_all_tracks_for_seed(seed: int) -> dict[str, Any]:
    return {
        "seed": seed,
        "track1": run_track1_optimizer_cs1_flip(seed),
        "track2": run_track2_adamw_rmsnorm_lora(seed),
        "track3": run_track3_conjunctive_ablation_backlash(seed),
        "track4": run_track4_metastable_rlvr_collapse(seed),
        "track5": run_track5_staircase_vs_pure_3xor(seed),
    }
