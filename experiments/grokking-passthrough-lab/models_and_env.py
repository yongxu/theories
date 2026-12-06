#!/usr/bin/env python3
"""PyTorch CPU models (Gromov quadratic activation) and independent-channel modular-addition environment.

Uses `torch.set_num_threads(2)`, `-B -O` safe (zero bare `assert`s), zero absolute home paths.
"""

from __future__ import annotations

import math
import random
from typing import Any, Dict, List, Sequence, Tuple

import torch
import torch.nn as nn
import torch.nn.functional as F

torch.set_num_threads(2)

PRIME_P = 23
INPUT_DIM = 3 * PRIME_P
HIDDEN_TOTAL = 128
H_CONCEPT = 64
H_DORMANT = 64

LR = 1e-2
BETAS = (0.9, 0.98)
WD_HIGH = 1.0
WD_LOW = 0.0
T_PHASE1 = 1500
T_PHASE2_FULL = 1500
T_PHASE2_SHORT = 60
EVAL_EVERY = 20
GROK_ACC_THRESH = 0.95

VILLE_LAMBDA = 1.65
VILLE_MU0 = 0.50
VILLE_ETA_DEF = 0.02
VILLE_INV_ALPHA = 20.0

ARMS: Tuple[str, ...] = (
    "Arm0_PlainMLP_HighWD",
    "Arm1_PlainMLP_LowWD",
    "Arm2_ResNet_Standard",
    "Arm3_SplitResidual_GatedRecruit",
)

REGIMES: Tuple[str, ...] = (
    "R_GROK_SHIFT",
    "W_SUBCADENCE_SHIFT",
)


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"GROKKING LAB ERROR: {msg}")


def _encode_pairs(
    a_vals: torch.Tensor,
    b_vals: torch.Tensor,
    c_vals: torch.Tensor,
    p: int = PRIME_P,
) -> torch.Tensor:
    n = a_vals.shape[0]
    x = torch.zeros((n, 3 * p), dtype=torch.float32)
    idx = torch.arange(n)
    x[idx, a_vals] = 1.0
    x[idx, p + b_vals] = 1.0
    x[idx, 2 * p + c_vals] = 1.0
    return x


def build_dataset(seed: int, p: int = PRIME_P) -> Dict[str, torch.Tensor]:
    """Build disjoint 50/50 train/val splits for both (a, b) and (a, c)."""
    rng = random.Random(seed * 7919 + 41)
    ab_pairs = [(a, b) for a in range(p) for b in range(p)]
    ac_pairs = [(a, c) for a in range(p) for c in range(p)]
    rng.shuffle(ab_pairs)
    rng.shuffle(ac_pairs)

    half_ab = len(ab_pairs) // 2
    half_ac = len(ac_pairs) // 2
    tr_ab = ab_pairs[:half_ab]
    va_ab = ab_pairs[half_ab:]
    tr_ac = ac_pairs[:half_ac]
    va_ac = ac_pairs[half_ac:]

    def _tensors(pairs: Sequence[Tuple[int, int]]) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        a_t = torch.tensor([x[0] for x in pairs], dtype=torch.long)
        s_t = torch.tensor([x[1] for x in pairs], dtype=torch.long)
        y_t = (a_t + s_t) % p
        return a_t, s_t, y_t

    a1_tr, b1_tr, y1_tr = _tensors(tr_ab)
    a1_va, b1_va, y1_va = _tensors(va_ab)
    a2_tr, c2_tr, y2_tr = _tensors(tr_ac)
    a2_va, c2_va, y2_va = _tensors(va_ac)

    gen = torch.Generator().manual_seed(seed * 997 + 13)
    c1_va = torch.randint(0, p, (len(va_ab),), generator=gen)
    b2_va = torch.randint(0, p, (len(va_ac),), generator=gen)

    return {
        "a1_tr": a1_tr,
        "b1_tr": b1_tr,
        "y1_tr": y1_tr,
        "x1_va": _encode_pairs(a1_va, b1_va, c1_va, p),
        "y1_va": y1_va,
        "a2_tr": a2_tr,
        "c2_tr": c2_tr,
        "y2_tr": y2_tr,
        "x2_va": _encode_pairs(a2_va, b2_va, c2_va, p),
        "y2_va": y2_va,
    }


class PlainMLP(nn.Module):
    def __init__(self, in_dim: int = INPUT_DIM, hidden_dim: int = HIDDEN_TOTAL, out_dim: int = PRIME_P) -> None:
        super().__init__()
        self.fc1 = nn.Linear(in_dim, hidden_dim, bias=False)
        self.head1 = nn.Linear(hidden_dim, out_dim, bias=False)
        self.head2 = nn.Linear(hidden_dim, out_dim, bias=False)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        z = self.fc1(x)
        h = z * z
        return self.head1(h), self.head2(h), h

    def channel_c_rel_norm(self, p: int = PRIME_P) -> float:
        w = self.fc1.weight.detach()
        w_ab = w[:, : 2 * p]
        w_c = w[:, 2 * p :]
        denom = float(torch.linalg.norm(w_ab).item()) + 1e-12
        return float(torch.linalg.norm(w_c).item()) / denom


class StandardResNetMLP(nn.Module):
    def __init__(self, in_dim: int = INPUT_DIM, hidden_dim: int = HIDDEN_TOTAL, out_dim: int = PRIME_P) -> None:
        super().__init__()
        self.fc_in = nn.Linear(in_dim, hidden_dim, bias=False)
        self.res_a = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.res_b = nn.Linear(hidden_dim, hidden_dim, bias=False)
        self.skip_x = nn.Linear(in_dim, hidden_dim, bias=False)
        self.head1 = nn.Linear(hidden_dim, out_dim, bias=False)
        self.head2 = nn.Linear(hidden_dim, out_dim, bias=False)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        z1 = self.fc_in(x)
        h1 = z1 * z1
        z_res = self.res_a(h1)
        h2 = h1 + self.res_b(z_res * z_res) + self.skip_x(x)
        return self.head1(h2), self.head2(h2), h2

    def channel_c_rel_norm(self, p: int = PRIME_P) -> float:
        w_in = self.fc_in.weight.detach()
        w_sk = self.skip_x.weight.detach()
        ab_norm = math.sqrt(float(torch.sum(w_in[:, : 2 * p] ** 2).item() + torch.sum(w_sk[:, : 2 * p] ** 2).item())) + 1e-12
        c_norm = math.sqrt(float(torch.sum(w_in[:, 2 * p :] ** 2).item() + torch.sum(w_sk[:, 2 * p :] ** 2).item()))
        return c_norm / ab_norm


class SplitResidualGatedNet(nn.Module):
    def __init__(
        self,
        in_dim: int = INPUT_DIM,
        h_concept: int = H_CONCEPT,
        h_dormant: int = H_DORMANT,
        out_dim: int = PRIME_P,
    ) -> None:
        super().__init__()
        self.concept_fc = nn.Linear(in_dim, h_concept, bias=False)
        self.head1 = nn.Linear(h_concept, out_dim, bias=False)
        self.dormant_fc = nn.Linear(in_dim, h_dormant, bias=False)
        self.head2 = nn.Linear(h_concept + h_dormant, out_dim, bias=False)
        self.dormant_active = False

    def activate_dormant(self) -> None:
        if self.dormant_active:
            return
        nn.init.kaiming_uniform_(self.dormant_fc.weight, a=math.sqrt(5))
        self.dormant_active = True

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        zc = self.concept_fc(x)
        hc = zc * zc
        if self.dormant_active:
            zd = self.dormant_fc(x)
            hd = zd * zd
        else:
            hd = torch.zeros((x.shape[0], H_DORMANT), dtype=x.dtype, device=x.device)
        h_joint = torch.cat([hc, hd], dim=-1)
        return self.head1(hc), self.head2(h_joint), h_joint

    def channel_c_rel_norm(self, p: int = PRIME_P) -> float:
        w = self.concept_fc.weight.detach()
        w_ab = w[:, : 2 * p]
        w_c = w[:, 2 * p :]
        denom = float(torch.linalg.norm(w_ab).item()) + 1e-12
        return float(torch.linalg.norm(w_c).item()) / denom


def _accuracy(logits: torch.Tensor, targets: torch.Tensor) -> float:
    preds = torch.argmax(logits, dim=-1)
    return float((preds == targets).float().mean().item())


def _effective_rank(h: torch.Tensor) -> float:
    with torch.no_grad():
        hc = h - h.mean(dim=0, keepdim=True)
        s = torch.linalg.svdvals(hc)
        s2 = s * s
        total = float(s2.sum().item())
        if total <= 1e-15:
            return 0.0
        probs = s2 / total
        probs = probs[probs > 1e-12]
        ent = -float((probs * torch.log(probs)).sum().item())
        return math.exp(ent)


def run_single_episode(seed: int, regime: str, arm: str, *, record_trace: bool = False) -> Dict[str, Any]:
    require(regime in REGIMES, f"Unknown regime {regime}")
    require(arm in ARMS, f"Unknown arm {arm}")
    torch.manual_seed(seed * 131 + ARMS.index(arm) * 17)
    step_gen = torch.Generator().manual_seed(seed * 4099 + 7)
    data = build_dataset(seed)
    a1_tr, b1_tr, y1_tr = data["a1_tr"], data["b1_tr"], data["y1_tr"]
    x1_va, y1_va = data["x1_va"], data["y1_va"]
    a2_tr, c2_tr, y2_tr = data["a2_tr"], data["c2_tr"], data["y2_tr"]
    x2_va, y2_va = data["x2_va"], data["y2_va"]

    if arm == "Arm0_PlainMLP_HighWD":
        model: nn.Module = PlainMLP()
        opt = torch.optim.AdamW(model.parameters(), lr=LR, weight_decay=WD_HIGH, betas=BETAS)
    elif arm == "Arm1_PlainMLP_LowWD":
        model = PlainMLP()
        opt = torch.optim.AdamW(model.parameters(), lr=LR, weight_decay=WD_LOW, betas=BETAS)
    elif arm == "Arm2_ResNet_Standard":
        model = StandardResNetMLP()
        opt = torch.optim.AdamW(model.parameters(), lr=LR, weight_decay=WD_HIGH, betas=BETAS)
    else:
        model = SplitResidualGatedNet()
        opt = torch.optim.AdamW(
            [
                {"params": list(model.concept_fc.parameters()) + list(model.head1.parameters()), "weight_decay": WD_HIGH},
                {"params": list(model.head2.parameters()), "weight_decay": WD_HIGH},
            ],
            lr=LR,
            betas=BETAS,
        )

    t1_grok_step = -1
    t1_grok_val_acc = 0.0
    trace_steps: List[Dict[str, Any]] = []
    chance_ce = math.log(float(PRIME_P))
    e_val = 1.0
    recruited_step = -1

    # ---------------- Phase 1: Task 1 only with fresh independent channel c ----------------
    n1 = a1_tr.shape[0]
    n2 = a2_tr.shape[0]
    for step in range(1, T_PHASE1 + 1):
        c_bg = torch.randint(0, PRIME_P, (n1,), generator=step_gen)
        x1_tr = _encode_pairs(a1_tr, b1_tr, c_bg)
        opt.zero_grad()
        l1, _, _ = model(x1_tr)
        loss = F.cross_entropy(l1, y1_tr)
        loss.backward()
        opt.step()

        if step % EVAL_EVERY == 0 or step == T_PHASE1:
            with torch.no_grad():
                vl1, _, _ = model(x1_va)
                va1 = _accuracy(vl1, y1_va)
                _, vl2, _ = model(x2_va)
                ce2 = float(F.cross_entropy(vl2, y2_va).item())
            if t1_grok_step < 0 and va1 >= GROK_ACC_THRESH:
                t1_grok_step = step
            t1_grok_val_acc = va1
            if record_trace:
                u_step = 0.50
                e_val = min(1e9, max(1e-9, e_val * (1.0 + VILLE_LAMBDA * (u_step - VILLE_MU0)) / (1.0 + VILLE_LAMBDA * VILLE_ETA_DEF)))
                trace_steps.append({
                    "phase": 1,
                    "step": step,
                    "val_acc_1": round(va1, 6),
                    "val_acc_2": 0.0,
                    "u_val": round(u_step, 6),
                    "e_val": round(e_val, 6),
                    "headroom": round(va1 - 0.50, 6),
                    "collapsed": False,
                    "ce2": round(ce2, 6),
                })

    with torch.no_grad():
        _, _, vh_pre = model(x1_va)
        eff_rank_pre = _effective_rank(vh_pre)
    w_c_rel_pre = model.channel_c_rel_norm()

    # ---------------- Phase 2: Orthogonal rule shift + retention ----------------
    t_phase2 = T_PHASE2_FULL if regime == "R_GROK_SHIFT" else T_PHASE2_SHORT
    t2_grok_step = -1
    t1_ret_acc = 0.0
    t1_min_ret = 1.0
    t2_val_acc = 0.0
    e_val = 1.0

    if arm == "Arm3_SplitResidual_GatedRecruit":
        opt_p2 = torch.optim.AdamW(
            [{"params": list(model.head2.parameters()), "weight_decay": WD_HIGH}],
            lr=LR,
            betas=BETAS,
        )
    else:
        opt_p2 = opt

    for step in range(1, t_phase2 + 1):
        c_bg = torch.randint(0, PRIME_P, (n1,), generator=step_gen)
        b_bg = torch.randint(0, PRIME_P, (n2,), generator=step_gen)
        x1_tr = _encode_pairs(a1_tr, b1_tr, c_bg)
        x2_tr = _encode_pairs(a2_tr, b_bg, c2_tr)

        if arm == "Arm3_SplitResidual_GatedRecruit" and not model.dormant_active:
            with torch.no_grad():
                _, l2_chk, _ = model(x2_tr)
                ce2_chk = float(F.cross_entropy(l2_chk, y2_tr).item())
                u_shift = min(1.0, max(0.0, 0.50 + 0.45 * min(1.0, ce2_chk / chance_ce)))
                e_val = min(1e9, max(1e-9, e_val * (1.0 + VILLE_LAMBDA * (u_shift - VILLE_MU0)) / (1.0 + VILLE_LAMBDA * VILLE_ETA_DEF)))
                if e_val >= VILLE_INV_ALPHA:
                    model.activate_dormant()
                    recruited_step = step
                    for p_param in list(model.concept_fc.parameters()) + list(model.head1.parameters()):
                        p_param.requires_grad = False
                    opt_p2 = torch.optim.AdamW(
                        [
                            {"params": list(model.dormant_fc.parameters()), "weight_decay": WD_HIGH},
                            {"params": list(model.head2.parameters()), "weight_decay": WD_HIGH},
                        ],
                        lr=LR,
                        betas=BETAS,
                    )

        opt_p2.zero_grad()
        if arm == "Arm3_SplitResidual_GatedRecruit" and model.dormant_active:
            _, l2, _ = model(x2_tr)
            loss = F.cross_entropy(l2, y2_tr)
        else:
            l1, _, _ = model(x1_tr)
            _, l2, _ = model(x2_tr)
            loss = F.cross_entropy(l1, y1_tr) + F.cross_entropy(l2, y2_tr)
        loss.backward()
        opt_p2.step()

        if step % EVAL_EVERY == 0 or step == t_phase2:
            with torch.no_grad():
                vl1, _, _ = model(x1_va)
                _, vl2, _ = model(x2_va)
                va1 = _accuracy(vl1, y1_va)
                va2 = _accuracy(vl2, y2_va)
            t1_ret_acc = va1
            if va1 < t1_min_ret:
                t1_min_ret = va1
            t2_val_acc = va2
            if t2_grok_step < 0 and va2 >= GROK_ACC_THRESH:
                t2_grok_step = step
            if record_trace:
                u_post = min(1.0, max(0.0, 0.50 + 0.45 * max(0.0, 1.0 - va2)))
                trace_steps.append({
                    "phase": 2,
                    "step": T_PHASE1 + step,
                    "val_acc_1": round(va1, 6),
                    "val_acc_2": round(va2, 6),
                    "u_val": round(u_post, 6),
                    "e_val": round(e_val, 6),
                    "headroom": round(min(va1, va2) - 0.50, 6),
                    "collapsed": min(va1, va2) < 0.90 and step == t_phase2,
                    "ce2": 0.0,
                })

    joint_val_acc = min(t1_ret_acc, t2_val_acc)
    return {
        "seed": seed,
        "regime": regime,
        "arm": arm,
        "T1_grok_val_acc": t1_grok_val_acc,
        "T1_grok_step": t1_grok_step,
        "w_c_rel_norm_pre_shift": w_c_rel_pre,
        "hidden_eff_rank_pre_shift": eff_rank_pre,
        "T1_retention_val_acc": t1_ret_acc,
        "T1_min_retention_during_p2": t1_min_ret,
        "T2_post_shift_val_acc": t2_val_acc,
        "T2_grok_step": t2_grok_step,
        "joint_val_acc": joint_val_acc,
        "joint_passed": joint_val_acc >= 0.90,
        "recruited_step": recruited_step,
        "trace_steps": trace_steps,
    }
