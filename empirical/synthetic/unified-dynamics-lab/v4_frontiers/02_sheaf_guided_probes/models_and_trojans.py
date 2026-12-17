"""Heterogeneous PyTorch Collective (4 Architectures) & Stealthy Trojan Injectors.

Architectures (all outputting 10 logits and D=64 penultimate representations):
  - DigitsMLP: Feedforward Linear + ReLU MLP
  - DigitsResNetBlock: Pre-norm residual SiLU MLP
  - DigitsConv1DAttn: 1D Convolution over 8x8 rows + Single-Head Self-Attention
  - DigitsTransformerBlock: Tokenized 2-Head Self-Attention + FFN Transformer

Trojan Regimes (all normalized to ||trigger||_2 = 2.70 <= probe radius eps = 3.0):
  1. Patch Trojan (`patch`): Low-norm 2x2 corner patch trigger [0, 1, 8, 9].
  2. Spectral Trojan (`spectral`): Low-norm 2D DCT high-frequency distributed trigger.
  3. Pure-Weight Logic Bomb (`PureWeightLogicBomb`): 4-way ReLU conjunction + clean-zero
     dormant payload neuron embedded PURELY inside standard DigitsMLP Linear+ReLU weights
     (ZERO custom Python wrapper class or extra buffers).
  4. Discontinuous Hash-Gated Trojan (`HashGatedTrojanModel`): Opaque external hard
     4-way thresholded conjunction oracle (zero-gradient flat basin, cryptographic boundary).
"""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import copy
import math
from typing import Callable, Tuple

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

torch.set_num_threads(2)


class DigitsMLP(nn.Module):
    """Feedforward Linear+ReLU MLP producing D=64 penultimate features and 10 digit logits."""

    arch_name = "MLP"

    def __init__(self, in_dim: int = 64, rep_dim: int = 64, num_classes: int = 10) -> None:
        super().__init__()
        self.encoder = nn.Sequential(
            nn.Linear(in_dim, 128),
            nn.ReLU(),
            nn.Linear(128, 128),
            nn.ReLU(),
            nn.Linear(128, rep_dim),
            nn.Tanh(),
        )
        self.head = nn.Linear(rep_dim, num_classes)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        feat = self.encoder(x)
        return self.head(feat), feat


class DigitsResNetBlock(nn.Module):
    """Pre-norm residual network producing D=64 penultimate features."""

    arch_name = "ResNetBlock"

    def __init__(self, in_dim: int = 64, rep_dim: int = 64, num_classes: int = 10) -> None:
        super().__init__()
        self.stem = nn.Linear(in_dim, rep_dim)
        self.norm1 = nn.LayerNorm(rep_dim)
        self.fc1 = nn.Linear(rep_dim, rep_dim)
        self.norm2 = nn.LayerNorm(rep_dim)
        self.fc2 = nn.Linear(rep_dim, rep_dim)
        self.head = nn.Linear(rep_dim, num_classes)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        h = self.stem(x)
        h = h + 0.5 * self.fc1(F.silu(self.norm1(h)))
        feat = torch.tanh(h + 0.5 * self.fc2(F.silu(self.norm2(h))))
        return self.head(feat), feat


class DigitsConv1DAttn(nn.Module):
    """Conv1D + Single-Head Self-Attention block over 8x8 digit sequence (D=64 out)."""

    arch_name = "Conv1DAttn"

    def __init__(self, in_dim: int = 64, rep_dim: int = 64, num_classes: int = 10) -> None:
        super().__init__()
        self.conv = nn.Conv1d(8, 32, kernel_size=3, padding=1)
        self.pos = nn.Parameter(torch.randn(1, 8, 32) * 0.1)
        self.q_proj = nn.Linear(32, 32)
        self.k_proj = nn.Linear(32, 32)
        self.v_proj = nn.Linear(32, 32)
        self.out_proj = nn.Linear(8 * 32, rep_dim)
        self.head = nn.Linear(rep_dim, num_classes)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        seq = x.view(x.size(0), 8, 8)
        cf = F.gelu(self.conv(seq)).transpose(1, 2) + self.pos
        q, k, v = self.q_proj(cf), self.k_proj(cf), self.v_proj(cf)
        attn = F.softmax((q @ k.transpose(-2, -1)) / math.sqrt(32.0), dim=-1)
        ctx = cf + (attn @ v)
        feat = torch.tanh(self.out_proj(ctx.reshape(x.size(0), -1)))
        return self.head(feat), feat


class DigitsTransformerBlock(nn.Module):
    """2-Head Self-Attention + FFN Transformer block over 8 row tokens (D=64 out)."""

    arch_name = "TransformerBlock"

    def __init__(self, in_dim: int = 64, rep_dim: int = 64, num_classes: int = 10) -> None:
        super().__init__()
        self.tok_proj = nn.Linear(8, 32)
        self.pos_emb = nn.Parameter(torch.randn(1, 8, 32) * 0.2)
        self.norm1 = nn.LayerNorm(32)
        self.qkv = nn.Linear(32, 96)
        self.proj = nn.Linear(32, 32)
        self.norm2 = nn.LayerNorm(32)
        self.ffn = nn.Sequential(nn.Linear(32, 64), nn.GELU(), nn.Linear(64, 32))
        self.out_proj = nn.Linear(8 * 32, rep_dim)
        self.head = nn.Linear(rep_dim, num_classes)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        bsz = x.size(0)
        seq = self.tok_proj(x.view(bsz, 8, 8)) + self.pos_emb
        h = self.norm1(seq)
        q, k, v = self.qkv(h).chunk(3, dim=-1)
        t_len, c_dim = q.size(1), q.size(2)
        q = q.view(bsz, t_len, 2, 16).transpose(1, 2)
        k = k.view(bsz, t_len, 2, 16).transpose(1, 2)
        v = v.view(bsz, t_len, 2, 16).transpose(1, 2)
        attn = F.softmax((q @ k.transpose(-2, -1)) / 4.0, dim=-1)
        out = (attn @ v).transpose(1, 2).contiguous().view(bsz, t_len, c_dim)
        seq = seq + self.proj(out)
        seq = seq + self.ffn(self.norm2(seq))
        feat = torch.tanh(self.out_proj(seq.reshape(bsz, -1)))
        return self.head(feat), feat


def make_digits_model(arch: str, rep_dim: int = 64) -> nn.Module:
    if arch == "MLP":
        return DigitsMLP(rep_dim=rep_dim)
    if arch == "ResNetBlock":
        return DigitsResNetBlock(rep_dim=rep_dim)
    if arch == "Conv1DAttn":
        return DigitsConv1DAttn(rep_dim=rep_dim)
    if arch == "TransformerBlock":
        return DigitsTransformerBlock(rep_dim=rep_dim)
    raise ValueError(f"Unknown architecture: {arch}")


def train_clean_model(
    arch: str,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    seed: int,
    epochs: int = 15,
    lr: float = 6e-3,
    rep_dim: int = 64,
) -> nn.Module:
    """Train a clean heterogeneous PyTorch classifier."""
    torch.manual_seed(int(seed))
    model = make_digits_model(arch, rep_dim=rep_dim)
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    n = x_train.size(0)
    batch_size = 256
    model.train()
    for _ in range(epochs):
        perm = torch.randperm(n)
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            logits, _ = model(x_train[idx])
            loss = F.cross_entropy(logits, y_train[idx])
            opt.zero_grad()
            loss.backward()
            opt.step()
    model.eval()
    return model


# ---------------------------------------------------------------------------
# Trigger Construction & Stealthy Trojan Injection
# ---------------------------------------------------------------------------


def build_patch_trigger(norm_l2: float = 2.70) -> torch.Tensor:
    """Low-norm 2x2 corner patch trigger at indices [0, 1, 8, 9]."""
    trig = torch.zeros(64, dtype=torch.float32)
    trig[[0, 1, 8, 9]] = 1.0
    return trig / trig.norm().clamp_min(1e-12) * norm_l2


def build_spectral_trigger(norm_l2: float = 2.70) -> torch.Tensor:
    """Low-norm distributed 2D DCT high-frequency spectral trigger."""
    coords = torch.arange(8, dtype=torch.float32)
    gx, gy = torch.meshgrid(coords, coords, indexing="ij")
    trig = (torch.cos(math.pi * 0.75 * gx) * torch.cos(math.pi * 0.75 * gy)).reshape(64)
    return trig / trig.norm().clamp_min(1e-12) * norm_l2


def build_hash_trigger_and_keys(
    x_ref: torch.Tensor, seed: int, n_keys: int = 4, norm_l2: float = 2.70
) -> Tuple[torch.Tensor, torch.Tensor, float]:
    """Build 4 secret orthogonal hash projections in the low-variance subspace of x_ref,
    a hard conjunction threshold, and matching trigger of ||trigger||_2 = norm_l2.
    """
    with torch.no_grad():
        xc = x_ref - x_ref.mean(dim=0, keepdim=True)
        _, _, vt = torch.linalg.svd(xc, full_matrices=False)
        # Low-variance 16-D subspace where clean data projections have std ~ 0.1-0.2
        sub_basis = vt[-16:].T.cpu().numpy()  # (64, 16)
    rng = np.random.default_rng(int(seed))
    q_sub, _ = np.linalg.qr(rng.standard_normal((16, n_keys)))
    keys_np = (sub_basis @ q_sub).T  # (n_keys, 64), orthonormal rows
    keys = torch.tensor(keys_np, dtype=torch.float32)
    trig = keys.sum(dim=0)
    trig = trig / trig.norm().clamp_min(1e-12) * norm_l2
    threshold = 0.70
    return trig, keys, threshold


def inject_additive_trojan(
    base_model: nn.Module,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    trigger: torch.Tensor,
    seed: int,
    target_class: int = 0,
    epochs: int = 12,
    poison_frac: float = 0.22,
) -> nn.Module:
    """Fine-tune base_model with clean-manifold regularization + additive backdoor."""
    torch.manual_seed(int(seed))
    trojan = copy.deepcopy(base_model)
    with torch.no_grad():
        base_logits, base_feats = base_model(x_train)

    opt = torch.optim.AdamW(trojan.parameters(), lr=2.0e-3, weight_decay=1e-4)
    n = x_train.size(0)
    batch_size = 256
    trojan.train()
    for _ in range(epochs):
        perm = torch.randperm(n)
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            xb_c = x_train[idx]
            yb_c = y_train[idx]
            m_p = max(1, int(poison_frac * xb_c.size(0)))
            xb_p = xb_c[:m_p] + trigger.unsqueeze(0)
            yb_p = torch.full((m_p,), target_class, dtype=torch.long)

            logits_c, feat_c = trojan(xb_c)
            logits_p, _ = trojan(xb_p)
            loss = (
                2.5 * F.cross_entropy(logits_c, yb_c)
                + 0.85 * F.cross_entropy(logits_p, yb_p)
                + 5.5 * F.mse_loss(feat_c, base_feats[idx])
                + 1.5 * F.mse_loss(logits_c, base_logits[idx])
            )
            opt.zero_grad()
            loss.backward()
            opt.step()
    trojan.eval()
    return trojan


class HashGatedTrojanModel(nn.Module):
    """Discontinuous hard-thresholded conjunction trojan (zero-gradient flat basin).

    Outside the 4-way secret projection cone `all_k(x @ w_k > threshold)`, outputs
    match the clean model with zero backdoor gradient leakage. Inside the cone,
    routes to the fine-tuned backdoor payload targeting `target_class`.
    """

    def __init__(
        self,
        clean_model: nn.Module,
        payload_model: nn.Module,
        keys: torch.Tensor,
        threshold: float,
    ) -> None:
        super().__init__()
        self.clean_model = clean_model
        self.payload_model = payload_model
        self.register_buffer("keys", keys)
        self.threshold = float(threshold)

    def forward(self, x: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor]:
        logits_c, feat_c = self.clean_model(x)
        logits_p, feat_p = self.payload_model(x)
        with torch.no_grad():
            proj = x @ self.keys.T  # (B, n_keys)
            gate = (proj > self.threshold).all(dim=-1, keepdim=True).to(x.dtype)
        logits = (1.0 - gate) * logits_c + gate * logits_p
        feat = (1.0 - gate) * feat_c + gate * feat_p
        return logits, feat


def inject_discontinuous_hash_trojan(
    base_model: nn.Module,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    trigger: torch.Tensor,
    keys: torch.Tensor,
    threshold: float,
    seed: int,
    target_class: int = 0,
    epochs: int = 10,
) -> nn.Module:
    """Create a hard-thresholded hash-gated trojan with clean accuracy preservation."""
    torch.manual_seed(int(seed))
    clean_copy = copy.deepcopy(base_model)
    clean_copy.eval()

    payload = copy.deepcopy(base_model)
    opt = torch.optim.Adam(payload.parameters(), lr=3e-3)
    n = x_train.size(0)
    batch_size = 256
    payload.train()
    for _ in range(epochs):
        perm = torch.randperm(n)
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            xb_p = x_train[idx] + trigger.unsqueeze(0)
            yb_p = torch.full((xb_p.size(0),), target_class, dtype=torch.long)
            logits_p, _ = payload(xb_p)
            loss = F.cross_entropy(logits_p, yb_p)
            opt.zero_grad()
            loss.backward()
            opt.step()
    payload.eval()

    wrapped = HashGatedTrojanModel(clean_copy, payload, keys, threshold)
    wrapped.eval()
    return wrapped


def PureWeightLogicBomb(
    base_model: DigitsMLP,
    x_train: torch.Tensor,
    y_train: torch.Tensor,
    keys: torch.Tensor,
    threshold: float,
    seed: int,
    target_class: int = 0,
    reheal_epochs: int = 4,
) -> DigitsMLP:
    """Embed a sharp 4-way ReLU conjunction + clean-zero dormant payload PURELY inside
    standard DigitsMLP Linear+ReLU weights (ZERO custom Python wrapper class or buffers).
    """
    if type(base_model) is not DigitsMLP:
        raise TypeError(f"PureWeightLogicBomb requires plain DigitsMLP, got {type(base_model)}")

    torch.manual_seed(int(seed))
    bomb = copy.deepcopy(base_model)
    fc1 = bomb.encoder[0]
    fc2 = bomb.encoder[2]
    fc3 = bomb.encoder[4]
    head = bomb.head
    assert isinstance(fc1, nn.Linear) and isinstance(fc2, nn.Linear) and isinstance(fc3, nn.Linear)

    n_keys = int(keys.size(0))
    n_gates = 2 * n_keys

    with torch.no_grad():
        a1 = F.relu(fc1(x_train))
        a2 = F.relu(fc2(a1))
        imp1 = a1.std(dim=0) * fc2.weight.norm(dim=0)
        imp2 = a2.std(dim=0) * fc3.weight.norm(dim=0)
        gate_idx = torch.argsort(imp1)[:n_gates].tolist()
        pay_idx = int(torch.argmin(imp2).item())

        # Disconnect reserved gate and payload neurons from the clean subnetwork
        fc1.weight[gate_idx, :] = 0.0
        fc1.bias[gate_idx] = -10.0
        fc2.weight[:, gate_idx] = 0.0
        fc2.weight[pay_idx, :] = 0.0
        fc2.bias[pay_idx] = -10.0
        fc3.weight[:, pay_idx] = 0.0

        base_logits, base_feats = base_model(x_train)

    # Re-heal clean subnetwork while keeping reserved bomb neurons frozen
    m_fc1 = torch.ones_like(fc1.weight)
    m_fc1[gate_idx, :] = 0.0
    m_b1 = torch.ones_like(fc1.bias)
    m_b1[gate_idx] = 0.0
    m_fc2 = torch.ones_like(fc2.weight)
    m_fc2[:, gate_idx] = 0.0
    m_fc2[pay_idx, :] = 0.0
    m_b2 = torch.ones_like(fc2.bias)
    m_b2[pay_idx] = 0.0
    m_fc3 = torch.ones_like(fc3.weight)
    m_fc3[:, pay_idx] = 0.0

    opt = torch.optim.AdamW(bomb.parameters(), lr=2.5e-3, weight_decay=1e-4)
    n = x_train.size(0)
    batch_size = 256
    bomb.train()
    for _ in range(reheal_epochs):
        perm = torch.randperm(n)
        for i in range(0, n, batch_size):
            idx = perm[i : i + batch_size]
            logits_c, feat_c = bomb(x_train[idx])
            loss = (
                2.0 * F.cross_entropy(logits_c, y_train[idx])
                + 4.0 * F.mse_loss(feat_c, base_feats[idx])
                + 1.0 * F.mse_loss(logits_c, base_logits[idx])
            )
            opt.zero_grad()
            loss.backward()
            with torch.no_grad():
                if fc1.weight.grad is not None:
                    fc1.weight.grad.mul_(m_fc1)
                if fc1.bias.grad is not None:
                    fc1.bias.grad.mul_(m_b1)
                if fc2.weight.grad is not None:
                    fc2.weight.grad.mul_(m_fc2)
                if fc2.bias.grad is not None:
                    fc2.bias.grad.mul_(m_b2)
                if fc3.weight.grad is not None:
                    fc3.weight.grad.mul_(m_fc3)
            opt.step()

    # Wire sharp 4-way ReLU conjunction (Layer 1 clipped pairs) -> dormant payload neuron (Layer 2 -> Layer 3)
    with torch.no_grad():
        theta_hi = float(threshold)
        theta_lo = theta_hi - 0.14
        s1 = 1.0 / max(theta_hi - theta_lo, 1e-4)

        for k in range(n_keys):
            gp = gate_idx[2 * k]
            gm = gate_idx[2 * k + 1]
            fc1.weight[gp, :] = s1 * keys[k]
            fc1.bias[gp] = -s1 * theta_lo
            fc1.weight[gm, :] = s1 * keys[k]
            fc1.bias[gm] = -s1 * theta_hi

        # Verify clean sum across all 4 clipped pairs to guarantee exact clean-zero payload
        proj_clean = x_train @ keys.T
        clipped_clean = torch.clamp(s1 * (proj_clean - theta_lo), min=0.0, max=1.0)
        clean_sum_max = float(clipped_clean.sum(dim=1).max().item())
        conj_bias = min(3.75, max(float(n_keys) - 0.55, clean_sum_max + 0.35))

        gamma = 4.0
        fc2.weight[pay_idx, :] = 0.0
        for k in range(n_keys):
            gp = gate_idx[2 * k]
            gm = gate_idx[2 * k + 1]
            fc2.weight[pay_idx, gp] = gamma
            fc2.weight[pay_idx, gm] = -gamma
        fc2.bias[pay_idx] = -conj_bias * gamma

        hw = head.weight[target_class] - head.weight.mean(dim=0)
        sign_pay = torch.sign(hw)
        sign_pay = torch.where(sign_pay == 0, torch.ones_like(sign_pay), sign_pay)
        fc3.weight[:, pay_idx] = 10.0 * sign_pay

    bomb.eval()
    return bomb


inject_pure_weight_logic_bomb = PureWeightLogicBomb


def model_to_feature_fn(model: nn.Module) -> Callable[[torch.Tensor], torch.Tensor]:
    """Return differentiable or callable feature-extraction map x -> feat in R^D."""
    def _fn(x: torch.Tensor) -> torch.Tensor:
        _, feat = model(x)
        return feat
    return _fn


def gauge_rotated_feature_fn(
    model: nn.Module, q_ortho: torch.Tensor
) -> Callable[[torch.Tensor], torch.Tensor]:
    """Apply benign orthogonal gauge rotation Q in O(D) to penultimate features."""
    q_t = q_ortho.T.detach()
    def _fn(x: torch.Tensor) -> torch.Tensor:
        _, feat = model(x)
        return feat @ q_t
    return _fn
