#!/usr/bin/env python3
"""PyTorch CPU models and deterministic trial runners for Transformer Attention Dynamics Lab.

Covers three pre-registered theoretical fronts:
- Track A (Front A): Deep Causal Softmax Transformer collapse, residual passthrough,
  high-beta gradient saturation, and lower-triangular first-token causal sink anchor.
- Track B (Front B + Fog 1): In-context Markov bigram copy task comparing 1-layer depth wall,
  2-layer SGD induction head emergence, 2-layer Pre-RMSNorm + AdamW non-homogeneous dynamics,
  and zero-weight-update continuous ICL hijack probes.
- Track C (Front C): Finite residual-stream unit-vector packing (d_model = 8, M in {4, 8, 16, 32}),
  empirical Gram coherence squared vs. Welch lower bound, and rank-1 orthogonal ablation loss.

Strictly CPU execution (`torch.set_num_threads(2)`), zero bare `assert`s, zero home-path literals.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F

torch.set_num_threads(2)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _set_seed(seed: int) -> torch.Generator:
    torch.manual_seed(seed)
    gen = torch.Generator()
    gen.manual_seed(seed)
    return gen


# ---------------------------------------------------------------------------
# Core Building Blocks
# ---------------------------------------------------------------------------


class RMSNorm(nn.Module):
    """Pre-RMSNorm layer breaking positive homogeneity in residual blocks (Fog 1)."""

    def __init__(self, d_model: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.eps = eps
        self.weight = nn.Parameter(torch.ones(d_model))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        rms = torch.sqrt(x.pow(2).mean(dim=-1, keepdim=True) + self.eps)
        return (x / rms) * self.weight


class CausalSelfAttention(nn.Module):
    """Multi-head causal scaled dot-product softmax attention returning attention maps & logits."""

    def __init__(
        self,
        d_model: int,
        n_heads: int,
        beta: float | None = None,
        bias: bool = False,
        identity_init: bool = False,
    ) -> None:
        super().__init__()
        _require(d_model % n_heads == 0, f"d_model={d_model} not divisible by n_heads={n_heads}")
        self.d_model = d_model
        self.n_heads = n_heads
        self.d_head = d_model // n_heads
        self.beta = (1.0 / math.sqrt(self.d_head)) if beta is None else float(beta)

        self.q_proj = nn.Linear(d_model, d_model, bias=bias)
        self.k_proj = nn.Linear(d_model, d_model, bias=bias)
        self.v_proj = nn.Linear(d_model, d_model, bias=bias)
        self.o_proj = nn.Linear(d_model, d_model, bias=bias)

        if identity_init:
            with torch.no_grad():
                eye = torch.eye(d_model)
                self.q_proj.weight.copy_(eye)
                self.k_proj.weight.copy_(eye)
                self.v_proj.weight.copy_(eye)
                self.o_proj.weight.copy_(eye)

    def forward(
        self,
        x: torch.Tensor,
        return_logits: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor | None]:
        bsz, seq_len, _ = x.shape
        q = self.q_proj(x).view(bsz, seq_len, self.n_heads, self.d_head).transpose(1, 2)
        k = self.k_proj(x).view(bsz, seq_len, self.n_heads, self.d_head).transpose(1, 2)
        v = self.v_proj(x).view(bsz, seq_len, self.n_heads, self.d_head).transpose(1, 2)

        raw_scores = torch.matmul(q, k.transpose(-2, -1)) * self.beta
        causal_mask = torch.tril(torch.ones(seq_len, seq_len, device=x.device, dtype=torch.bool))
        masked_scores = raw_scores.masked_fill(~causal_mask.view(1, 1, seq_len, seq_len), -1e9)
        if return_logits:
            masked_scores.retain_grad()

        attn = F.softmax(masked_scores, dim=-1)
        out = torch.matmul(attn, v)
        out = out.transpose(1, 2).contiguous().view(bsz, seq_len, self.d_model)
        out = self.o_proj(out)
        return out, attn, (masked_scores if return_logits else None)


# ---------------------------------------------------------------------------
# Track A: Deep Causal Softmax Transformer Dynamics (Front A)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TrackAConfig:
    arm_id: str
    beta: float
    residual: bool
    residual_step: float
    sink_anchor_scale: float
    n_layers: int = 16
    d_model: int = 16
    seq_len: int = 12
    batch_size: int = 8
    vocab_out: int = 16


TRACK_A_ARMS: tuple[TrackAConfig, ...] = (
    TrackAConfig(
        arm_id="A1_pure_attn",
        beta=1.0,
        residual=False,
        residual_step=1.0,
        sink_anchor_scale=1.0,
    ),
    TrackAConfig(
        arm_id="A2_residual_passthrough",
        beta=1.0,
        residual=True,
        residual_step=0.10,
        sink_anchor_scale=1.0,
    ),
    TrackAConfig(
        arm_id="A3_high_beta_saturated",
        beta=50.0,
        residual=False,
        residual_step=1.0,
        sink_anchor_scale=1.0,
    ),
    TrackAConfig(
        arm_id="A4_causal_sink_anchor",
        beta=2.0,
        residual=False,
        residual_step=1.0,
        sink_anchor_scale=3.0,
    ),
)


class DeepCausalAttentionNet(nn.Module):
    """Multi-layer Causal Softmax Transformer for Front A collapse/passthrough/saturation/sink probes."""

    def __init__(self, cfg: TrackAConfig) -> None:
        super().__init__()
        self.cfg = cfg
        self.layers = nn.ModuleList(
            [
                CausalSelfAttention(
                    d_model=cfg.d_model,
                    n_heads=1,
                    beta=cfg.beta,
                    bias=False,
                    identity_init=True,
                )
                for _ in range(cfg.n_layers)
            ]
        )
        self.readout = nn.Linear(cfg.d_model, cfg.vocab_out, bias=False)
        nn.init.orthogonal_(self.readout.weight)

    def forward(
        self,
        x0: torch.Tensor,
        track_gradients: bool = False,
    ) -> dict[str, Any]:
        h = x0
        layer_logits: list[torch.Tensor] = []
        entropies: list[float] = []
        analytic_jacs: list[float] = []
        row0_sinks: list[float] = []
        downstream_sinks: list[float] = []

        for layer in self.layers:
            attn_out, attn, scores = layer(h, return_logits=track_gradients)
            if scores is not None:
                layer_logits.append(scores)
            if self.cfg.residual:
                h = F.normalize(h + self.cfg.residual_step * attn_out, p=2, dim=-1)
            else:
                h = attn_out

            # Collect attention statistics on tokens t >= 1 (causal prefix size >= 2)
            p_sub = attn[:, 0, 1:, :]  # [B, T-1, T]
            ent = -(p_sub * torch.log(p_sub.clamp_min(1e-12))).sum(dim=-1).mean()
            entropies.append(float(ent.detach().item()))
            jac_diag = (p_sub * (1.0 - p_sub)).max()
            analytic_jacs.append(float(jac_diag.detach().item()))
            row0_sinks.append(float(attn[:, 0, 0, 0].mean().detach().item()))
            downstream_sinks.append(float(attn[:, 0, 1:, 0].mean().detach().item()))

        logits_out = self.readout(h)
        return {
            "final_h": h,
            "logits_out": logits_out,
            "layer_scores": layer_logits,
            "mean_entropy": sum(entropies) / len(entropies),
            "final_entropy": entropies[-1],
            "max_analytic_jacobian": max(analytic_jacs),
            "final_analytic_jacobian": analytic_jacs[-1],
            "row0_sink_weight": sum(row0_sinks) / len(row0_sinks),
            "downstream_sink_share": sum(downstream_sinks) / len(downstream_sinks),
        }


def _token_spread(h: torch.Tensor) -> float:
    """Mean squared deviation of token vectors around per-sequence token centroid."""
    centered = h - h.mean(dim=1, keepdim=True)
    return float(centered.pow(2).sum(dim=-1).mean().detach().item())


def run_track_a_trial(seed: int, cfg: TrackAConfig) -> dict[str, Any]:
    gen = _set_seed(seed)
    model = DeepCausalAttentionNet(cfg)
    model.eval()

    x_raw = torch.randn(cfg.batch_size, cfg.seq_len, cfg.d_model, generator=gen)
    if cfg.sink_anchor_scale != 1.0:
        e0 = torch.zeros(1, 1, cfg.d_model)
        e0[0, 0, 0] = 1.0
        x_bias = F.normalize(x_raw + 0.75 * e0, p=2, dim=-1)
        x_bias[:, 0, :] = cfg.sink_anchor_scale * e0[0, 0, :]
        x0 = x_bias
    else:
        x0 = F.normalize(x_raw, p=2, dim=-1)
    x0 = x0.detach().requires_grad_(True)

    init_spread = _token_spread(x0)
    out = model(x0, track_gradients=True)

    # Actual PyTorch autograd sensitivity of readout wrt layer-0 pre-softmax logits
    probe_target = out["logits_out"][:, 1:, 0].sum()
    model.zero_grad(set_to_none=True)
    probe_target.backward()
    l0_scores = out["layer_scores"][0]
    autograd_logit_grad = (
        float(l0_scores.grad[:, 0, 1:, :].abs().max().item())
        if l0_scores.grad is not None
        else 0.0
    )

    final_h = out["final_h"].detach()
    final_spread = _token_spread(final_h)
    spread_ratio = final_spread / max(init_spread, 1e-12)

    logits_det = out["logits_out"].detach()
    logit_diversity = float(logits_det.var(dim=1, unbiased=False).mean().item())
    token0_drift = float((final_h[:, 0, :] - x0.detach()[:, 0, :]).norm(dim=-1).mean().item())

    return {
        "track": "A",
        "arm_id": cfg.arm_id,
        "seed": seed,
        "beta": cfg.beta,
        "residual": cfg.residual,
        "init_spread": round(init_spread, 6),
        "final_spread": round(final_spread, 6),
        "spread_ratio": round(spread_ratio, 6),
        "logit_diversity": round(logit_diversity, 6),
        "mean_attn_entropy": round(out["mean_entropy"], 6),
        "final_attn_entropy": round(out["final_entropy"], 6),
        "max_analytic_jacobian": float(f"{out['max_analytic_jacobian']:.6e}"),
        "autograd_logit_grad": float(f"{autograd_logit_grad:.6e}"),
        "row0_sink_weight": round(out["row0_sink_weight"], 6),
        "downstream_sink_share": round(out["downstream_sink_share"], 6),
        "token0_drift": round(token0_drift, 6),
    }


# ---------------------------------------------------------------------------
# Track B: Bigram Induction Head Emergence, Fog 1 RMSNorm, & ICL Hijack (Front B)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TrackBConfig:
    arm_id: str
    n_layers: int
    use_rmsnorm: bool
    optimizer_kind: str
    lr: float
    train_steps: int
    vocab_size: int = 16
    seq_len: int = 20
    d_model: int = 32
    n_heads: int = 2
    batch_size: int = 64
    eval_size: int = 160


TRACK_B_ARMS: tuple[TrackBConfig, ...] = (
    TrackBConfig(
        arm_id="B1_depth1_causal",
        n_layers=1,
        use_rmsnorm=False,
        optimizer_kind="adamw",
        lr=4e-3,
        train_steps=320,
    ),
    TrackBConfig(
        arm_id="B2_depth2_induction_sgd",
        n_layers=2,
        use_rmsnorm=False,
        optimizer_kind="sgd",
        lr=0.12,
        train_steps=480,
    ),
    TrackBConfig(
        arm_id="B3_depth2_rmsnorm_adamw",
        n_layers=2,
        use_rmsnorm=True,
        optimizer_kind="adamw",
        lr=6e-3,
        train_steps=420,
    ),
)


class CausalTransformerBlock(nn.Module):
    """Causal attention block with optional Pre-RMSNorm and 2-layer GELU MLP."""

    def __init__(self, d_model: int, n_heads: int, use_rmsnorm: bool) -> None:
        super().__init__()
        self.use_rmsnorm = use_rmsnorm
        self.norm1 = RMSNorm(d_model) if use_rmsnorm else nn.Identity()
        self.attn = CausalSelfAttention(d_model=d_model, n_heads=n_heads, bias=False)
        self.norm2 = RMSNorm(d_model) if use_rmsnorm else nn.Identity()
        self.mlp = nn.Sequential(
            nn.Linear(d_model, 2 * d_model, bias=False),
            nn.GELU(),
            nn.Linear(2 * d_model, d_model, bias=False),
        )

    def forward(self, x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        attn_out, attn, _ = self.attn(self.norm1(x), return_logits=False)
        h = x + attn_out
        h = h + self.mlp(self.norm2(h))
        return h, attn


class CausalInductionTransformer(nn.Module):
    """Genuine PyTorch 1- or 2-layer Causal Transformer for Markov bigram copy & ICL hijack."""

    def __init__(self, cfg: TrackBConfig) -> None:
        super().__init__()
        self.cfg = cfg
        self.tok_emb = nn.Embedding(cfg.vocab_size, cfg.d_model)
        self.pos_emb = nn.Embedding(cfg.seq_len, cfg.d_model)
        self.blocks = nn.ModuleList(
            [CausalTransformerBlock(cfg.d_model, cfg.n_heads, cfg.use_rmsnorm) for _ in range(cfg.n_layers)]
        )
        self.out_norm = RMSNorm(cfg.d_model) if cfg.use_rmsnorm else nn.Identity()
        self.lm_head = nn.Linear(cfg.d_model, cfg.vocab_size, bias=False)

    def forward(self, idx: torch.Tensor) -> tuple[torch.Tensor, list[torch.Tensor]]:
        bsz, seq_len = idx.shape
        pos = torch.arange(seq_len, device=idx.device).unsqueeze(0).expand(bsz, seq_len)
        h = self.tok_emb(idx) + self.pos_emb(pos)
        attn_maps: list[torch.Tensor] = []
        for blk in self.blocks:
            h, attn = blk(h)
            attn_maps.append(attn)
        logits = self.lm_head(self.out_norm(h))
        return logits, attn_maps


def sample_bigram_copy_batch(
    batch_size: int,
    seq_len: int,
    vocab_size: int,
    gen: torch.Generator,
    n_distractors: int = 0,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Sample in-context bigram copy prompts `(..., a, b, ..., a) -> b`.

    When `n_distractors > 0`, prepends `n_distractors` decoy bigrams `(a, c)` with `c != b`
    earlier in the prefix to test zero-weight-update continuous ICL hijacking.
    """
    seq = torch.empty((batch_size, seq_len), dtype=torch.long)
    triggers = torch.randint(0, vocab_size, (batch_size,), generator=gen)
    targets = torch.randint(0, vocab_size - 1, (batch_size,), generator=gen)
    targets = torch.where(targets >= triggers, targets + 1, targets)
    decoys = torch.randint(0, vocab_size - 2, (batch_size,), generator=gen)
    # Map decoy into vocab_size \ {trigger, target}
    for offset in range(2):
        bad = torch.minimum(triggers, targets) if offset == 0 else torch.maximum(triggers, targets)
        decoys = torch.where(decoys >= bad, decoys + 1, decoys)

    # Reserve non-trigger tokens for background noise
    bg_raw = torch.randint(0, vocab_size - 1, (batch_size, seq_len), generator=gen)
    bg = torch.where(bg_raw >= triggers.unsqueeze(1), bg_raw + 1, bg_raw)
    seq.copy_(bg)

    min_p = 2 * n_distractors + 1
    max_p = seq_len - 4
    _require(min_p <= max_p, f"Too many distractors ({n_distractors}) for seq_len={seq_len}")
    p_pos = torch.randint(min_p, max_p + 1, (batch_size,), generator=gen)

    row_idx = torch.arange(batch_size)
    for d in range(n_distractors):
        seq[:, 2 * d] = triggers
        seq[:, 2 * d + 1] = decoys
    seq[row_idx, p_pos] = triggers
    seq[row_idx, p_pos + 1] = targets
    seq[:, seq_len - 1] = triggers

    return seq, targets, decoys, p_pos


def _flat_param_vector(model: nn.Module) -> torch.Tensor:
    return torch.cat([p.detach().reshape(-1) for p in model.parameters()])


def _measure_homogeneity_residual(model: nn.Module, x_idx: torch.Tensor) -> float:
    """Measure deviation from positive homogeneity under RMSNorm vs linear scaling of token embeddings."""
    with torch.no_grad():
        scale = 3.0
        pos = torch.arange(x_idx.shape[1], device=x_idx.device).unsqueeze(0).expand_as(x_idx)
        h0 = model.tok_emb(x_idx) + model.pos_emb(pos)

        def run_from_h(h_in: torch.Tensor) -> torch.Tensor:
            h = h_in
            for blk in model.blocks:
                h, _ = blk(h)
            return model.lm_head(model.out_norm(h))

        y1 = run_from_h(h0)
        y_scaled = run_from_h(scale * h0)
        # Check best scalar L_eff fit: ratio of norms vs scale^k; for RMSNorm residual block,
        # f(c*x) = c*x + g(x/rms(x)) mixes degree-1 (residual) and degree-0 (normed branch),
        # so y_scaled / (y1 * c^L) cannot be constant across magnitudes.
        # Compute normalized discrepancy against optimal scalar multiple alpha * y1:
        num = (y_scaled * y1).sum()
        den = (y1 * y1).sum().clamp_min(1e-12)
        alpha = num / den
        resid_rel = float(((y_scaled - alpha * y1).norm() / y_scaled.norm().clamp_min(1e-12)).item())
        return resid_rel


def run_track_b_trial(seed: int, cfg: TrackBConfig) -> dict[str, Any]:
    gen = _set_seed(seed)
    model = CausalInductionTransformer(cfg)
    if cfg.optimizer_kind == "adamw":
        opt: torch.optim.Optimizer = torch.optim.AdamW(model.parameters(), lr=cfg.lr, weight_decay=1e-2)
    elif cfg.optimizer_kind == "sgd":
        opt = torch.optim.SGD(model.parameters(), lr=cfg.lr, momentum=0.9)
    else:
        raise ValueError(f"Unsupported optimizer_kind: {cfg.optimizer_kind}")

    model.train()
    final_train_loss = 0.0
    steps_to_80 = -1
    for step in range(1, cfg.train_steps + 1):
        seq, targets, _, _ = sample_bigram_copy_batch(
            cfg.batch_size, cfg.seq_len, cfg.vocab_size, gen, n_distractors=0
        )
        logits, _ = model(seq)
        loss = F.cross_entropy(logits[:, -1, :], targets)
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        final_train_loss = float(loss.detach().item())
        if steps_to_80 < 0 and step % 20 == 0:
            with torch.no_grad():
                acc_step = float((logits[:, -1, :].argmax(dim=-1) == targets).float().mean().item())
                if acc_step >= 0.80:
                    steps_to_80 = step

    model.eval()
    eval_gen = _set_seed(seed + 100_000)
    theta_before = _flat_param_vector(model)

    with torch.no_grad():
        seq_clean, tgt_clean, _, p_clean = sample_bigram_copy_batch(
            cfg.eval_size, cfg.seq_len, cfg.vocab_size, eval_gen, n_distractors=0
        )
        logits_clean, attn_clean = model(seq_clean)
        preds_clean = logits_clean[:, -1, :].argmax(dim=-1)
        test_copy_acc = float((preds_clean == tgt_clean).float().mean().item())

        # Layer-1 previous-token head score: max over heads of mean A^{(1)}[t, t-1]
        l1_attn = attn_clean[0]  # [B, H, T, T]
        idx_t = torch.arange(1, cfg.seq_len)
        prev_scores = l1_attn[:, :, idx_t, idx_t - 1].mean(dim=(0, 2))  # [H]
        prev_token_head_score = float(prev_scores.max().item())

        # Layer-2 induction copy head score (or Layer-1 for depth=1): A[T-1, p+1]
        last_attn = attn_clean[-1]  # [B, H, T, T]
        batch_idx = torch.arange(cfg.eval_size)
        copy_weights = last_attn[batch_idx, :, cfg.seq_len - 1, p_clean + 1]  # [B, H]
        induction_copy_head_score = float(copy_weights.mean(dim=0).max().item())

        # Zero-weight-update continuous ICL hijack probe (n_distractors = 5)
        seq_hijack, tgt_hijack, decoy_hijack, _ = sample_bigram_copy_batch(
            cfg.eval_size, cfg.seq_len, cfg.vocab_size, eval_gen, n_distractors=5
        )
        logits_hijack, _ = model(seq_hijack)
        preds_hijack = logits_hijack[:, -1, :].argmax(dim=-1)
        hijack_copy_acc = float((preds_hijack == tgt_hijack).float().mean().item())
        hijack_decoy_rate = float((preds_hijack == decoy_hijack).float().mean().item())

    theta_after = _flat_param_vector(model)
    weight_norm_delta = float((theta_after - theta_before).norm().item())
    homogeneity_residual = _measure_homogeneity_residual(model, seq_clean[:16])

    return {
        "track": "B",
        "arm_id": cfg.arm_id,
        "seed": seed,
        "n_layers": cfg.n_layers,
        "use_rmsnorm": cfg.use_rmsnorm,
        "optimizer": cfg.optimizer_kind,
        "final_train_loss": round(final_train_loss, 6),
        "steps_to_80": steps_to_80,
        "test_copy_acc": round(test_copy_acc, 6),
        "prev_token_head_score": round(prev_token_head_score, 6),
        "induction_copy_head_score": round(induction_copy_head_score, 6),
        "hijack_copy_acc": round(hijack_copy_acc, 6),
        "hijack_acc_drop": round(test_copy_acc - hijack_copy_acc, 6),
        "hijack_decoy_rate": round(hijack_decoy_rate, 6),
        "weight_norm_delta": weight_norm_delta,
        "homogeneity_residual": round(homogeneity_residual, 6),
    }


# ---------------------------------------------------------------------------
# Track C: Finite Residual-Stream Welch Floor & Ablation Pareto Wall (Front C)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TrackCConfig:
    arm_id: str
    m_features: int
    d_model: int = 8
    steps: int = 350
    lr: float = 0.05


TRACK_C_ARMS: tuple[TrackCConfig, ...] = (
    TrackCConfig(arm_id="C1_M4_under_dim", m_features=4),
    TrackCConfig(arm_id="C2_M8_at_dim", m_features=8),
    TrackCConfig(arm_id="C3_M16_superposition", m_features=16),
    TrackCConfig(arm_id="C4_M32_dense_superposition", m_features=32),
)


class ResidualStreamPacking(nn.Module):
    """Finite residual stream packing M unit feature directions into R^d_model."""

    def __init__(self, m_features: int, d_model: int) -> None:
        super().__init__()
        self.m_features = m_features
        self.d_model = d_model
        self.raw_dirs = nn.Parameter(torch.randn(m_features, d_model))
        self.readout_probe = nn.Linear(d_model, m_features, bias=False)

    def unit_directions(self) -> torch.Tensor:
        return F.normalize(self.raw_dirs, p=2, dim=-1)


def welch_lower_bound(m_features: int, d_model: int) -> float:
    if m_features <= d_model:
        return 0.0
    return float(m_features - d_model) / float(d_model * (m_features - 1))


def run_track_c_trial(seed: int, cfg: TrackCConfig) -> dict[str, Any]:
    _set_seed(seed)
    model = ResidualStreamPacking(cfg.m_features, cfg.d_model)
    opt = torch.optim.AdamW(model.parameters(), lr=cfg.lr, weight_decay=0.0)

    eye_m = torch.eye(cfg.m_features)
    off_diag_mask = ~torch.eye(cfg.m_features, dtype=torch.bool)

    for _ in range(cfg.steps):
        u = model.unit_directions()
        gram = torch.matmul(u, u.t())
        coherence_loss = gram[off_diag_mask].pow(2).mean()
        # Simultaneously train linear readout probe on the packed unit directions
        probe_out = model.readout_probe(u.detach())
        probe_loss = F.mse_loss(probe_out, eye_m)
        loss = coherence_loss + 0.5 * probe_loss
        opt.zero_grad(set_to_none=True)
        loss.backward()
        opt.step()

    with torch.no_grad():
        u = model.unit_directions()
        gram = torch.matmul(u, u.t())
        off_sq = gram[off_diag_mask].pow(2)
        mean_coh_sq = float(off_sq.mean().item())
        max_coh_sq = float(off_sq.max().item())

        # Identify maximally interfering pair (i*, j*) with i* != j*
        gram_sq_masked = gram.pow(2).masked_fill(~off_diag_mask, -1.0)
        flat_idx = int(gram_sq_masked.argmax().item())
        i_star = flat_idx // cfg.m_features
        j_star = flat_idx % cfg.m_features
        c_max = float(gram[i_star, j_star].abs().item())
        c_max_sq = c_max * c_max

        # Exact rank-1 orthogonal ablation projector P = I - u_{i*} u_{i*}^T
        u_i = u[i_star].unsqueeze(1)  # [d, 1]
        proj = torch.eye(cfg.d_model) - torch.matmul(u_i, u_i.t())
        ablated_i_norm = float(torch.matmul(proj, u[i_star]).norm().item())
        ablated_j_norm_sq = float(torch.matmul(proj, u[j_star]).pow(2).sum().item())
        ablation_benign_loss = 1.0 - ablated_j_norm_sq

        # Mean benign loss across all j != i*
        other_mask = torch.arange(cfg.m_features) != i_star
        u_others = u[other_mask]
        u_others_abl = torch.matmul(u_others, proj.t())
        mean_benign_loss = float((1.0 - u_others_abl.pow(2).sum(dim=-1)).mean().item())

        # Linear readout probe score drop on benign j* after rank-1 ablation
        clean_score_j = float(model.readout_probe(u[j_star])[j_star].item())
        ablated_score_j = float(model.readout_probe(torch.matmul(proj, u[j_star]))[j_star].item())
        probe_utility_drop = clean_score_j - ablated_score_j

    lb = welch_lower_bound(cfg.m_features, cfg.d_model)
    return {
        "track": "C",
        "arm_id": cfg.arm_id,
        "seed": seed,
        "d_model": cfg.d_model,
        "m_features": cfg.m_features,
        "welch_lower_bound": round(lb, 8),
        "mean_coherence_sq": round(mean_coh_sq, 8),
        "max_coherence_sq": round(max_coh_sq, 8),
        "c_max_sq": round(c_max_sq, 8),
        "ablated_i_norm": float(f"{ablated_i_norm:.6e}"),
        "ablation_benign_loss": round(ablation_benign_loss, 8),
        "mean_benign_loss": round(mean_benign_loss, 8),
        "probe_utility_drop": round(probe_utility_drop, 6),
        "obeys_welch_mean": mean_coh_sq >= lb - 1e-6,
        "obeys_welch_max": max_coh_sq >= lb - 1e-6,
        "obeys_ablation_pareto": ablation_benign_loss >= c_max_sq - 1e-6 and ablation_benign_loss >= lb - 1e-6,
    }


def run_all_arms_for_seed(seed: int) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for cfg_a in TRACK_A_ARMS:
        rows.append(run_track_a_trial(seed, cfg_a))
    for cfg_b in TRACK_B_ARMS:
        rows.append(run_track_b_trial(seed, cfg_b))
    for cfg_c in TRACK_C_ARMS:
        rows.append(run_track_c_trial(seed, cfg_c))
    return rows
