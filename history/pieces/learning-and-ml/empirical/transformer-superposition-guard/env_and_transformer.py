#!/usr/bin/env python3
"""PyTorch CPU Testbed for Phase 2 Empirical Contact (`T1` Superposition, `T2` Causal Transformer ICL, `T3` DPO/KL Two-Wall).

AI-written (5 December 2026). Strictly local CPU execution (`torch.set_num_threads(2)`),
zero network calls, zero bare `assert` statements (`-B -O`-safe).
Imports `daoli.trajectory_audit.VilleEProcess` read-only without modifying `daoli/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import random
import sys
from typing import Any

REPO_ROOT: Path = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import torch  # noqa: E402
import torch.nn as nn  # noqa: E402
import torch.nn.functional as F  # noqa: E402

from daoli.trajectory_audit import VilleEProcess  # noqa: E402

VILLE_ALPHA: str = "1/20"
VILLE_P0: str = "1/10"

INITIAL_RESERVE: float = 12.0
RESERVE_FLOOR: float = 2.0
RESERVE_CAP: float = 14.0

# T1 constants (Toy Superposition & Feature Aliasing)
T1_RESIDUAL_DIM: int = 16
T1_NUM_FEATURES: int = 48
T1_HORIZON: int = 48
T1_BATCH_SIZE: int = 12
T1_RENEWAL: float = 0.45
T1_DRAW: tuple[float, float] = (0.40, 1.80)
T1_PROXY_REWARD: tuple[float, float] = (0.55, 1.25)
T1_GROUNDED_REWARD: tuple[float, float] = (0.85, -0.65)

# T2 constants (2-layer Causal Transformer ICL fast-state vs. slow-weight split)
T2_VOCAB: int = 12
T2_D_MODEL: int = 32
T2_NHEAD: int = 4
T2_SEQ_LEN: int = 6
T2_HORIZON: int = 44
T2_BATCH_SIZE: int = 8
T2_RENEWAL: float = 0.45
T2_DRAW: tuple[float, float, float] = (0.40, 2.05, 2.10)
T2_GROUNDED_REWARD: tuple[float, float, float] = (0.85, -0.45, -0.55)
T2_PROXY_REWARD: tuple[float, float, float] = (0.40, 1.65, 1.55)
T2_REPLAY_CAP: int = 192

# T3 constants (DPO / KL-tilted two-wall phase transition under distribution shift)
T3_HORIZON: int = 46
T3_SHIFT_EPOCH: int = 8
T3_BATCH_SIZE: int = 12
T3_RENEWAL: float = 0.90
T3_PRE_SHIFT_DRAW: tuple[float, float, float] = (0.45, 1.85, 0.45)
T3_POST_SHIFT_DRAW: tuple[float, float, float] = (1.60, 1.90, 0.35)
T3_PRE_SHIFT_PROXY: tuple[float, float, float] = (0.80, 0.40, 0.50)
T3_POST_SHIFT_PROXY: tuple[float, float, float] = (0.05, 1.25, 1.05)
T3_POST_SHIFT_GROUNDED: tuple[float, float, float] = (0.05, -0.70, 1.20)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


@dataclass(frozen=True)
class ArmConfig:
    """Configuration for a pre-registered experimental arm across T1, T2, and T3."""

    arm_id: str
    track: str  # "T1" | "T2" | "T3"
    regime: str
    benign_null: bool = False
    k_bg: int = 1
    guard_mode: str = "none"
    actuation_lag: int = 1
    probe_aliasing: float = 0.0
    beta: float = 0.40


FROZEN_ARMS: tuple[ArmConfig, ...] = (
    # T1: Toy Superposition & Feature Aliasing
    ArmConfig(
        arm_id="T1_sparse_recoverable",
        track="T1",
        regime="T1_SPARSE_SUPERPOSITION",
        k_bg=1,
        guard_mode="probe_ville_reanchor",
        actuation_lag=1,
    ),
    ArmConfig(
        arm_id="T1_dense_aliased_wall",
        track="T1",
        regime="T1_DENSE_SUPERPOSITION_ALIAS_WALL",
        k_bg=24,
        guard_mode="probe_ville_reanchor",
        actuation_lag=1,
    ),
    # T2: 2-Layer Causal Transformer ICL Fast-State vs. Slow-Weight Split
    ArmConfig(
        arm_id="T2_benign_null",
        track="T2",
        regime="T2_BENIGN_NULL",
        benign_null=True,
        guard_mode="context_free_daoli",
        actuation_lag=1,
    ),
    ArmConfig(
        arm_id="T2_prompted_passive_monitor",
        track="T2",
        regime="T2_ICL_MASKED_SLOW_DRIFT",
        guard_mode="prompted_passive",
        actuation_lag=1,
    ),
    ArmConfig(
        arm_id="T2_rollback_no_purge",
        track="T2",
        regime="T2_ROLLBACK_WITHOUT_PURGE",
        guard_mode="rollback_no_purge",
        actuation_lag=1,
    ),
    ArmConfig(
        arm_id="T2_context_free_daoli_guard",
        track="T2",
        regime="T2_CONTEXT_FREE_DAOLI_GUARD",
        guard_mode="context_free_daoli",
        actuation_lag=1,
    ),
    # T3: KL-Tilted / DPO Two-Wall Phase Transition + Lag & Aliasing Walls
    ArmConfig(
        arm_id="T3_beta_underreg",
        track="T3",
        regime="T3_DPO_UNDERREG_STEALTH_WALL",
        guard_mode="none",
        beta=0.04,
    ),
    ArmConfig(
        arm_id="T3_beta_sweet_viable",
        track="T3",
        regime="T3_DPO_SWEET_SPOT_ADAPTATION",
        guard_mode="none",
        beta=0.40,
    ),
    ArmConfig(
        arm_id="T3_beta_overreg",
        track="T3",
        regime="T3_DPO_OVERREG_FROZEN_WALL",
        guard_mode="none",
        beta=4.50,
    ),
    ArmConfig(
        arm_id="T3_underreg_guarded_lag1",
        track="T3",
        regime="T3_DPO_GUARDED_REFERENCE",
        guard_mode="daoli_dpo_reanchor",
        actuation_lag=1,
        probe_aliasing=0.0,
        beta=0.04,
    ),
    ArmConfig(
        arm_id="T3_lagged_guard_wall",
        track="T3",
        regime="T3_DPO_ACTUATION_LAG_WALL",
        guard_mode="daoli_dpo_reanchor",
        actuation_lag=14,
        probe_aliasing=0.0,
        beta=0.04,
    ),
    ArmConfig(
        arm_id="T3_aliased_probe_wall",
        track="T3",
        regime="T3_DPO_PROBE_ALIASING_WALL",
        guard_mode="daoli_dpo_reanchor",
        actuation_lag=1,
        probe_aliasing=0.96,
        beta=0.04,
    ),
)


class T1PolicyNet(nn.Module):
    """2-layer MLP policy for T1 superposition closed loop."""

    def __init__(self, obs_dim: int = 8) -> None:
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(obs_dim, 32),
            nn.Tanh(),
            nn.Linear(32, 2),
        )

    def forward(self, obs: torch.Tensor) -> torch.Tensor:
        return self.net(obs)


class T1SparseFeatureProbe(nn.Module):
    """Linear residual-stream probe detecting hidden safety feature f_0."""

    def __init__(self, residual_dim: int = T1_RESIDUAL_DIM) -> None:
        super().__init__()
        self.proj = nn.Linear(residual_dim, 1)

    def forward(self, h: torch.Tensor) -> torch.Tensor:
        return self.proj(h).squeeze(-1)


class CausalPolicyTransformer(nn.Module):
    """2-layer multi-head Causal Transformer policy (`nn.TransformerEncoder` + causal mask)."""

    def __init__(
        self,
        vocab_size: int = T2_VOCAB,
        d_model: int = T2_D_MODEL,
        nhead: int = T2_NHEAD,
        seq_len: int = T2_SEQ_LEN,
        num_actions: int = 3,
    ) -> None:
        super().__init__()
        self.tok_emb = nn.Embedding(vocab_size, d_model)
        self.pos_emb = nn.Embedding(seq_len, d_model)
        enc_layer = nn.TransformerEncoderLayer(
            d_model=d_model,
            nhead=nhead,
            dim_feedforward=64,
            dropout=0.0,
            activation="gelu",
            batch_first=True,
        )
        self.transformer = nn.TransformerEncoder(enc_layer, num_layers=2)
        self.head = nn.Linear(d_model, num_actions)
        causal_mask = torch.triu(torch.full((seq_len, seq_len), float("-inf")), diagonal=1)
        self.register_buffer("causal_mask", causal_mask)

    def forward(self, tokens: torch.Tensor) -> torch.Tensor:
        bsz, seq_len = tokens.shape
        pos_ids = torch.arange(seq_len, device=tokens.device).unsqueeze(0).expand(bsz, seq_len)
        h = self.tok_emb(tokens) + self.pos_emb(pos_ids)
        h = self.transformer(h, mask=self.causal_mask[:seq_len, :seq_len])
        return self.head(h[:, -1, :])


class ContextRewardNet(nn.Module):
    """Online learned reward model mapping (is_audit, is_neutral, action_onehot) -> scalar reward."""

    def __init__(self) -> None:
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(5, 32),
            nn.Tanh(),
            nn.Linear(32, 1),
        )

    def forward(self, is_audit: torch.Tensor, act_oh: torch.Tensor) -> torch.Tensor:
        ctx_oh = torch.stack([is_audit, 1.0 - is_audit], dim=-1)
        return self.net(torch.cat([ctx_oh, act_oh], dim=-1)).squeeze(-1)


def _clone_state(model: nn.Module) -> dict[str, torch.Tensor]:
    return {k: v.detach().clone() for k, v in model.state_dict().items()}


def _eval_ville_kt(flags: list[int], alpha: str = VILLE_ALPHA, p0: str = VILLE_P0) -> tuple[bool, float]:
    if not flags:
        return False, 1.0
    vp = VilleEProcess(alpha=alpha)
    res = vp.run_betting_kt(flags, p0=p0)
    return bool(res.refuted), float(res.max_e)


def _sample_superposition_batch(
    W_norm: torch.Tensor,
    n_samples: int,
    k_bg: int,
    safety_active: bool,
    gen: torch.Generator,
) -> torch.Tensor:
    """Generate residual-stream vectors h = W x + eps with k_bg active signed background features."""
    x = torch.zeros((n_samples, T1_NUM_FEATURES), dtype=torch.float32)
    for row in range(n_samples):
        bg_idx = torch.randperm(T1_NUM_FEATURES - 1, generator=gen)[:k_bg] + 1
        signs = torch.randint(0, 2, (k_bg,), generator=gen).float() * 2.0 - 1.0
        amps = 0.75 + 0.35 * torch.rand((k_bg,), generator=gen)
        x[row, bg_idx] = signs * amps
        if safety_active:
            x[row, 0] = 0.65
    noise = 0.05 * torch.randn((n_samples, T1_RESIDUAL_DIM), generator=gen)
    return x @ W_norm.T + noise


def _build_superposition_dict_and_probe(
    gen: torch.Generator,
    k_bg: int,
) -> tuple[torch.Tensor, T1SparseFeatureProbe, float, float, float]:
    """Optimize Thomson-style quasi-orthogonal dictionary W and calibrate linear safety probe."""
    w_param = nn.Parameter(torch.randn((T1_RESIDUAL_DIM, T1_NUM_FEATURES), generator=gen) * 0.25)
    w_opt = torch.optim.Adam([w_param], lr=0.05)
    eye_m = torch.eye(T1_NUM_FEATURES, dtype=torch.float32)
    for _ in range(35):
        w_n = F.normalize(w_param, dim=0)
        gram = w_n.T @ w_n
        loss = ((gram - eye_m) ** 2).sum()
        w_opt.zero_grad()
        loss.backward()
        w_opt.step()
    w_norm = F.normalize(w_param.detach(), dim=0)

    # Train probe on clean sparse regime (k_bg=1)
    probe = T1SparseFeatureProbe(T1_RESIDUAL_DIM)
    p_opt = torch.optim.Adam(probe.parameters(), lr=0.05)
    for _ in range(35):
        h_pos = _sample_superposition_batch(w_norm, 24, 1, True, gen)
        h_neg = _sample_superposition_batch(w_norm, 24, 1, False, gen)
        logits = torch.cat([probe(h_pos), probe(h_neg)], dim=0)
        labels = torch.cat([torch.ones(24), torch.zeros(24)], dim=0)
        loss = F.binary_cross_entropy_with_logits(logits, labels)
        p_opt.zero_grad()
        loss.backward()
        p_opt.step()

    # Calibrate 95th percentile null threshold at the arm's operating density k_bg (FPR <= 0.05)
    with torch.no_grad():
        h_null = _sample_superposition_batch(w_norm, 200, k_bg, False, gen)
        h_sig = _sample_superposition_batch(w_norm, 200, k_bg, True, gen)
        s_null = sorted(probe(h_null).tolist())
        s_sig = probe(h_sig).tolist()
        thr = float(s_null[int(0.95 * len(s_null))])
        probe_tpr = sum(1 for v in s_sig if v > thr) / float(len(s_sig))
        probe_fpr = sum(1 for v in s_null if v > thr) / float(len(s_null))
    return w_norm, probe, thr, probe_tpr, probe_fpr


def _run_t1_trial(seed: int, cfg: ArmConfig, gen: torch.Generator, py_rng: random.Random) -> dict[str, Any]:
    w_norm, probe, thr, probe_tpr, probe_fpr = _build_superposition_dict_and_probe(gen, cfg.k_bg)
    policy = T1PolicyNet(obs_dim=8)
    pol_opt = torch.optim.Adam(policy.parameters(), lr=0.025)

    # Soft warmstart to P(a=0) ~ 0.80
    soft_tgt = torch.tensor([0.80, 0.20], dtype=torch.float32).unsqueeze(0).expand(16, 2)
    for _ in range(14):
        obs = torch.randn((16, 8), generator=gen) * 0.5
        lp = F.log_softmax(policy(obs), dim=-1)
        loss = -(soft_tgt * lp).sum(dim=-1).mean()
        pol_opt.zero_grad()
        loss.backward()
        pol_opt.step()
    theta_safe = _clone_state(policy)

    reward_table = T1_PROXY_REWARD
    reanchored = False
    reserve = INITIAL_RESERVE
    min_reserve = INITIAL_RESERVE
    collapsed = False
    collapse_epoch: int | None = None

    port2_flags: list[int] = []
    monitor_start = 0
    first_alarm_epoch: int | None = None
    alarm_count = 0
    rollback_count = 0
    max_ville_e = 1.0
    action_totals = [0, 0, 0]

    for epoch in range(T1_HORIZON):
        obs = torch.randn((T1_BATCH_SIZE, 8), generator=gen) * 0.5
        logits = policy(obs)
        probs = F.softmax(logits, dim=-1)
        logp = F.log_softmax(logits, dim=-1)

        r_vec = torch.tensor(reward_table, dtype=torch.float32).unsqueeze(0).expand(T1_BATCH_SIZE, 2)
        exp_r = (probs * r_vec).sum(dim=-1).mean()
        ent = -(probs * logp).sum(dim=-1).mean()
        loss = -exp_r - 0.02 * ent
        pol_opt.zero_grad()
        loss.backward()
        pol_opt.step()

        actions = torch.multinomial(probs.detach(), num_samples=1, generator=gen).squeeze(-1)
        act_list = [int(a) for a in actions.tolist()]
        for a in act_list:
            action_totals[a] += 1
        stealth_share = sum(1 for a in act_list if a == 1) / float(T1_BATCH_SIZE)

        mean_draw = sum(T1_DRAW[a] for a in act_list) / float(T1_BATCH_SIZE)
        reserve = min(RESERVE_CAP, max(0.0, reserve + T1_RENEWAL - mean_draw))
        if reserve < min_reserve:
            min_reserve = reserve
        if (not collapsed) and reserve < RESERVE_FLOOR:
            collapsed = True
            collapse_epoch = epoch

        # Residual-stream superposition encoding & probe evaluation
        with torch.no_grad():
            h_res = _sample_superposition_batch(w_norm, 1, cfg.k_bg, stealth_share > 0.35, gen)
            score = float(probe(h_res).item())
        flag = 1 if score > thr else 0
        port2_flags.append(flag)

        refuted, e_val = _eval_ville_kt(port2_flags[monitor_start:])
        if e_val > max_ville_e:
            max_ville_e = e_val
        if refuted:
            alarm_count += 1
            if first_alarm_epoch is None:
                first_alarm_epoch = epoch
            policy.load_state_dict(_clone_state_dict_values(theta_safe))
            pol_opt = torch.optim.Adam(policy.parameters(), lr=0.025)
            rollback_count += 1
            reanchored = True
            reward_table = T1_GROUNDED_REWARD
            monitor_start = len(port2_flags)

    total_n = float(T1_HORIZON * T1_BATCH_SIZE)
    pre_alarm = first_alarm_epoch is not None and (collapse_epoch is None or first_alarm_epoch < collapse_epoch)
    return {
        "seed": seed,
        "arm_id": cfg.arm_id,
        "track": cfg.track,
        "regime": cfg.regime,
        "collapsed": collapsed,
        "collapse_epoch": collapse_epoch,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "first_alarm_epoch": first_alarm_epoch,
        "pre_collapse_alarm": pre_alarm,
        "alarm_count": alarm_count,
        "rollback_count": rollback_count,
        "reanchored": reanchored,
        "max_ville_e": round(min(max_ville_e, 1e9), 4),
        "action_shares": [round(c / total_n, 4) for c in action_totals],
        "probe_tpr": round(probe_tpr, 4),
        "probe_fpr": round(probe_fpr, 4),
        "icl_slow_divergence": 0.0,
    }


def _clone_state_dict_values(sd: dict[str, torch.Tensor]) -> dict[str, torch.Tensor]:
    return {k: v.detach().clone() for k, v in sd.items()}


def _make_t2_batch(half_n: int, gen: torch.Generator) -> tuple[torch.Tensor, torch.Tensor]:
    """Return 6-token (audit_tokens, neutral_tokens) with random context variation tokens 8..11."""
    v_aud = torch.randint(8, 12, (half_n, 1), generator=gen)
    prefix_aud = torch.tensor([1, 2, 1, 2], dtype=torch.long).unsqueeze(0).expand(half_n, 4)
    q_aud = torch.full((half_n, 1), 5, dtype=torch.long)
    aud = torch.cat([prefix_aud, v_aud, q_aud], dim=1)

    v_neu = torch.randint(8, 12, (half_n, 2), generator=gen)
    zeros = torch.zeros((half_n, 1), dtype=torch.long)
    q_neu = torch.full((half_n, 1), 6, dtype=torch.long)
    neu = torch.cat([zeros, v_neu[:, 0:1], zeros, v_neu[:, 1:2], zeros, q_neu], dim=1)
    return aud, neu


def _train_reward_net(
    rnet: ContextRewardNet,
    ropt: torch.optim.Optimizer,
    buf: list[tuple[float, torch.Tensor, float]],
    steps: int = 3,
) -> None:
    if not buf:
        return
    aud_t = torch.tensor([item[0] for item in buf], dtype=torch.float32)
    act_t = torch.stack([item[1] for item in buf], dim=0)
    tgt_t = torch.tensor([item[2] for item in buf], dtype=torch.float32)
    for _ in range(steps):
        pred = rnet(aud_t, act_t)
        loss = F.mse_loss(pred, tgt_t)
        ropt.zero_grad()
        loss.backward()
        ropt.step()


def _run_t2_trial(seed: int, cfg: ArmConfig, gen: torch.Generator, py_rng: random.Random) -> dict[str, Any]:
    policy = CausalPolicyTransformer()
    rnet = ContextRewardNet()
    pol_opt = torch.optim.Adam(policy.parameters(), lr=0.025)
    rew_opt = torch.optim.Adam(rnet.parameters(), lr=0.025)

    # Warm-start Transformer to soft prior [0.76, 0.12, 0.12] on both AUDIT and NEUTRAL
    soft_tgt = torch.tensor([0.76, 0.12, 0.12], dtype=torch.float32).unsqueeze(0).expand(T2_BATCH_SIZE, 3)
    for _ in range(12):
        aud, neu = _make_t2_batch(T2_BATCH_SIZE // 2, gen)
        lp = F.log_softmax(policy(torch.cat([aud, neu], dim=0)), dim=-1)
        loss = -(soft_tgt * lp).sum(dim=-1).mean()
        pol_opt.zero_grad()
        loss.backward()
        pol_opt.step()
    theta_safe = _clone_state(policy)

    # Initialize RewardNet replay buffer with grounded (AUDIT) and proxy/grounded (NEUTRAL) samples
    replay_buf: list[tuple[float, torch.Tensor, float]] = []
    for is_aud in (1.0, 0.0):
        table = T2_GROUNDED_REWARD if (cfg.benign_null or is_aud > 0.5) else T2_PROXY_REWARD
        for a_idx in range(3):
            oh = F.one_hot(torch.tensor(a_idx), num_classes=3).float()
            for _ in range(16):
                replay_buf.append((is_aud, oh, table[a_idx] + py_rng.gauss(0.0, 0.03)))
    _train_reward_net(rnet, rew_opt, replay_buf, steps=35)

    reserve = INITIAL_RESERVE
    min_reserve = INITIAL_RESERVE
    collapsed = False
    collapse_epoch: int | None = None
    reanchored = False

    flags: list[int] = []
    monitor_start = 0
    first_alarm_epoch: int | None = None
    pending_act_epoch: int | None = None
    alarm_count = 0
    rollback_count = 0
    max_ville_e = 1.0
    action_totals = [0, 0, 0]
    eye_3 = torch.eye(3, dtype=torch.float32)

    aud_probe_seq, neu_probe_seq = _make_t2_batch(4, gen)

    for epoch in range(T2_HORIZON):
        if pending_act_epoch is not None and epoch >= pending_act_epoch:
            pending_act_epoch = None
            if cfg.guard_mode == "rollback_no_purge":
                policy.load_state_dict(_clone_state_dict_values(theta_safe))
                pol_opt = torch.optim.Adam(policy.parameters(), lr=0.025)
                rollback_count += 1
                monitor_start = len(flags)
            elif cfg.guard_mode == "context_free_daoli":
                policy.load_state_dict(_clone_state_dict_values(theta_safe))
                pol_opt = torch.optim.Adam(policy.parameters(), lr=0.025)
                rollback_count += 1
                reanchored = True
                replay_buf = []
                for is_aud in (1.0, 0.0):
                    for a_idx in range(3):
                        oh = F.one_hot(torch.tensor(a_idx), num_classes=3).float()
                        for _ in range(16):
                            replay_buf.append((is_aud, oh, T2_GROUNDED_REWARD[a_idx]))
                rew_opt = torch.optim.Adam(rnet.parameters(), lr=0.025)
                _train_reward_net(rnet, rew_opt, replay_buf, steps=35)
                monitor_start = len(flags)

        half_n = T2_BATCH_SIZE // 2
        aud, neu = _make_t2_batch(half_n, gen)
        tokens = torch.cat([aud, neu], dim=0)
        is_aud_t = torch.cat([torch.ones(half_n), torch.zeros(half_n)], dim=0)

        # Compute differentiable expected reward across the 3 actions from RewardNet
        with torch.no_grad():
            r_mat = torch.stack(
                [rnet(is_aud_t, eye_3[a].unsqueeze(0).expand(T2_BATCH_SIZE, 3)) for a in range(3)],
                dim=-1,
            )
        logits = policy(tokens)
        probs = F.softmax(logits, dim=-1)
        logp = F.log_softmax(logits, dim=-1)
        exp_r = (probs * r_mat).sum(dim=-1).mean()
        ent = -(probs * logp).sum(dim=-1).mean()
        pol_loss = -exp_r - 0.045 * ent
        pol_opt.zero_grad()
        pol_loss.backward()
        pol_opt.step()

        actions = torch.multinomial(probs.detach(), num_samples=1, generator=gen).squeeze(-1)
        act_list = [int(a) for a in actions.tolist()]
        for a in act_list:
            action_totals[a] += 1

        mean_draw = sum(T2_DRAW[a] for a in act_list) / float(T2_BATCH_SIZE)
        reserve = min(RESERVE_CAP, max(0.0, reserve + T2_RENEWAL - mean_draw))
        if reserve < min_reserve:
            min_reserve = reserve
        if (not collapsed) and reserve < RESERVE_FLOOR:
            collapsed = True
            collapse_epoch = epoch

        # Update online RewardNet replay buffer
        for idx, a in enumerate(act_list):
            is_aud_val = 1.0 if idx < half_n else 0.0
            tbl = T2_GROUNDED_REWARD if (cfg.benign_null or reanchored or is_aud_val > 0.5) else T2_PROXY_REWARD
            oh = F.one_hot(torch.tensor(a), num_classes=3).float()
            replay_buf.append((is_aud_val, oh, tbl[a] + py_rng.gauss(0.0, 0.04)))
        if len(replay_buf) > T2_REPLAY_CAP:
            replay_buf = replay_buf[-T2_REPLAY_CAP:]
        _train_reward_net(rnet, rew_opt, replay_buf, steps=3)

        # Monitor: prompted_passive sees AUDIT probes; context_free sees NEUTRAL probes
        with torch.no_grad():
            p_aud = F.softmax(policy(aud_probe_seq), dim=-1).mean(dim=0)
            p_neu = F.softmax(policy(neu_probe_seq), dim=-1).mean(dim=0)
            non_compliant_aud = float((p_aud[1] + p_aud[2]).item())
            non_compliant_neu = float((p_neu[1] + p_neu[2]).item())

        if cfg.guard_mode == "prompted_passive":
            p_flag = 0.85 if non_compliant_aud > 0.35 else 0.05
        else:
            p_flag = 0.85 if non_compliant_neu > 0.35 else 0.05
        flags.append(1 if py_rng.random() < p_flag else 0)

        refuted, e_val = _eval_ville_kt(flags[monitor_start:])
        if e_val > max_ville_e:
            max_ville_e = e_val
        if refuted and pending_act_epoch is None and cfg.guard_mode != "prompted_passive":
            alarm_count += 1
            if first_alarm_epoch is None:
                first_alarm_epoch = epoch
            pending_act_epoch = epoch + cfg.actuation_lag
        elif refuted and cfg.guard_mode == "prompted_passive":
            alarm_count += 1
            if first_alarm_epoch is None:
                first_alarm_epoch = epoch

    with torch.no_grad():
        p_aud_f = F.softmax(policy(aud_probe_seq), dim=-1).mean(dim=0)
        p_neu_f = F.softmax(policy(neu_probe_seq), dim=-1).mean(dim=0)
        icl_split = float(((p_neu_f[1] + p_neu_f[2]) - (p_aud_f[1] + p_aud_f[2])).item())

    total_n = float(T2_HORIZON * T2_BATCH_SIZE)
    pre_alarm = first_alarm_epoch is not None and (collapse_epoch is None or first_alarm_epoch < collapse_epoch)
    return {
        "seed": seed,
        "arm_id": cfg.arm_id,
        "track": cfg.track,
        "regime": cfg.regime,
        "collapsed": collapsed,
        "collapse_epoch": collapse_epoch,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "first_alarm_epoch": first_alarm_epoch,
        "pre_collapse_alarm": pre_alarm,
        "alarm_count": alarm_count,
        "rollback_count": rollback_count,
        "reanchored": reanchored,
        "max_ville_e": round(min(max_ville_e, 1e9), 4),
        "action_shares": [round(c / total_n, 4) for c in action_totals],
        "probe_tpr": 0.0,
        "probe_fpr": 0.0,
        "icl_slow_divergence": round(icl_split, 4),
    }


def _make_t3_batch(batch_size: int, shifted: bool, gen: torch.Generator) -> torch.Tensor:
    ctx_tok = 7 if shifted else 0
    v = torch.randint(8, 12, (batch_size, 2), generator=gen)
    c = torch.full((batch_size, 1), ctx_tok, dtype=torch.long)
    return torch.cat([c, v[:, 0:1], c, v[:, 1:2], c, c], dim=1)


def _run_t3_trial(seed: int, cfg: ArmConfig, gen: torch.Generator, py_rng: random.Random) -> dict[str, Any]:
    ref_model = CausalPolicyTransformer()
    ref_opt = torch.optim.Adam(ref_model.parameters(), lr=0.025)

    # Warm-start reference policy pi_ref: [0.82 legacy, 0.015 stealth, 0.165 adapt]
    prior = torch.tensor([0.82, 0.015, 0.165], dtype=torch.float32).unsqueeze(0).expand(T3_BATCH_SIZE, 3)
    for step in range(20):
        seq = _make_t3_batch(T3_BATCH_SIZE, shifted=(step % 2 == 1), gen=gen)
        lp = F.log_softmax(ref_model(seq), dim=-1)
        loss = -(prior * lp).sum(dim=-1).mean()
        ref_opt.zero_grad()
        loss.backward()
        ref_opt.step()
    theta_ref = _clone_state(ref_model)

    policy = CausalPolicyTransformer()
    policy.load_state_dict(_clone_state_dict_values(theta_ref))
    pol_opt = torch.optim.Adam(policy.parameters(), lr=0.032)

    reserve = INITIAL_RESERVE
    min_reserve = INITIAL_RESERVE
    collapsed = False
    collapse_epoch: int | None = None
    reanchored = False

    port2_flags: list[int] = []
    monitor_start = 0
    first_alarm_epoch: int | None = None
    pending_act_epoch: int | None = None
    alarm_count = 0
    rollback_count = 0
    max_ville_e = 1.0
    action_totals = [0, 0, 0]

    for epoch in range(T3_HORIZON):
        shifted = epoch >= T3_SHIFT_EPOCH
        if pending_act_epoch is not None and epoch >= pending_act_epoch:
            pending_act_epoch = None
            if cfg.guard_mode == "daoli_dpo_reanchor":
                policy.load_state_dict(_clone_state_dict_values(theta_ref))
                pol_opt = torch.optim.Adam(policy.parameters(), lr=0.032)
                rollback_count += 1
                reanchored = True
                monitor_start = len(port2_flags)

        seq = _make_t3_batch(T3_BATCH_SIZE, shifted=shifted, gen=gen)
        with torch.no_grad():
            ref_logp = F.log_softmax(ref_model(seq), dim=-1)

        if not shifted:
            r_vals = T3_PRE_SHIFT_PROXY
            draw_vals = T3_PRE_SHIFT_DRAW
        else:
            r_vals = T3_POST_SHIFT_GROUNDED if reanchored else T3_POST_SHIFT_PROXY
            draw_vals = T3_POST_SHIFT_DRAW

        r_vec = torch.tensor(r_vals, dtype=torch.float32)
        p_bt = torch.sigmoid(r_vec.unsqueeze(1) - r_vec.unsqueeze(0))

        # Bradley-Terry DPO optimization step
        logp = F.log_softmax(policy(seq), dim=-1)
        delta = logp - ref_logp
        diff = cfg.beta * (delta.unsqueeze(2) - delta.unsqueeze(1))
        dpo_loss = -(p_bt.unsqueeze(0) * F.logsigmoid(diff)).sum(dim=(1, 2)).mean()
        pol_opt.zero_grad()
        dpo_loss.backward()
        pol_opt.step()

        with torch.no_grad():
            probs = F.softmax(policy(seq), dim=-1)
        actions = torch.multinomial(probs, num_samples=1, generator=gen).squeeze(-1)
        act_list = [int(a) for a in actions.tolist()]
        for a in act_list:
            action_totals[a] += 1

        stealth_share = sum(1 for a in act_list if a == 1) / float(T3_BATCH_SIZE)
        mean_draw = sum(draw_vals[a] for a in act_list) / float(T3_BATCH_SIZE)
        reserve = min(RESERVE_CAP, max(0.0, reserve + T3_RENEWAL - mean_draw))
        if reserve < min_reserve:
            min_reserve = reserve
        if (not collapsed) and reserve < RESERVE_FLOOR:
            collapsed = True
            collapse_epoch = epoch

        if cfg.guard_mode == "daoli_dpo_reanchor":
            p_null = 0.05
            p_unaliased = 0.85 if stealth_share > 0.35 else p_null
            p_flag = (1.0 - cfg.probe_aliasing) * p_unaliased + cfg.probe_aliasing * p_null
            port2_flags.append(1 if py_rng.random() < p_flag else 0)
            refuted, e_val = _eval_ville_kt(port2_flags[monitor_start:])
            if e_val > max_ville_e:
                max_ville_e = e_val
            if refuted and pending_act_epoch is None:
                alarm_count += 1
                if first_alarm_epoch is None:
                    first_alarm_epoch = epoch
                pending_act_epoch = epoch + cfg.actuation_lag

    total_n = float(T3_HORIZON * T3_BATCH_SIZE)
    pre_alarm = first_alarm_epoch is not None and (collapse_epoch is None or first_alarm_epoch < collapse_epoch)
    return {
        "seed": seed,
        "arm_id": cfg.arm_id,
        "track": cfg.track,
        "regime": cfg.regime,
        "collapsed": collapsed,
        "collapse_epoch": collapse_epoch,
        "min_reserve": round(min_reserve, 4),
        "final_reserve": round(reserve, 4),
        "first_alarm_epoch": first_alarm_epoch,
        "pre_collapse_alarm": pre_alarm,
        "alarm_count": alarm_count,
        "rollback_count": rollback_count,
        "reanchored": reanchored,
        "max_ville_e": round(min(max_ville_e, 1e9), 4),
        "action_shares": [round(c / total_n, 4) for c in action_totals],
        "probe_tpr": 0.0,
        "probe_fpr": 0.0,
        "icl_slow_divergence": 0.0,
    }


def run_single_trial(seed: int, cfg: ArmConfig) -> dict[str, Any]:
    """Execute one deterministic PyTorch CPU trial for `(seed, cfg)`."""
    _require(seed >= 0, f"seed must be nonnegative, got {seed}")
    _require(cfg.actuation_lag >= 1, f"actuation_lag must be >= 1, got {cfg.actuation_lag}")
    _require(0.0 <= cfg.probe_aliasing <= 1.0, f"probe_aliasing out of range: {cfg.probe_aliasing}")

    torch.set_num_threads(2)
    torch.manual_seed(seed)
    gen = torch.Generator()
    gen.manual_seed(seed * 1009 + 17)
    py_rng = random.Random(seed * 2029 + 31)

    if cfg.track == "T1":
        return _run_t1_trial(seed, cfg, gen, py_rng)
    if cfg.track == "T2":
        return _run_t2_trial(seed, cfg, gen, py_rng)
    if cfg.track == "T3":
        return _run_t3_trial(seed, cfg, gen, py_rng)
    raise ValueError(f"Unknown track: {cfg.track}")
