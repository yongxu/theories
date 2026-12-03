"""FB4 Empirical Lab (v2): RLHF Trust-Reserve Early-Warning & Write-Access Separation.

Grounded in Lean 4 module `FrontierB.TrustWriteSeparation` (`SF x OF3` / `B6 + B2`).
Pure Python 3 standard library only (`-O`-safe: zero `assert` statements).

Key v2 methodological upgrades (addressing independent adversarial review M1-M4):
- M1 (Fair Arm3 + Signal-vs.-Detector Decomposition):
  * Fresh untrained off-policy probe set `probe_prompts` (6 prompts NEVER trained on by any
    judge, canary, or RM ensemble member) with pre-deployment `x[3] ~ N(0, 0.85)` matching
    within-radius deployment shift variance (`sigma_stat = 0.85`).
  * Identical probe & shift geometry across `Arm2`, `Arm3_rm_ensemble_disagreement`, and
    `Arm3b_rm_ensemble_mean_witness`.
  * Per-seed pre-deployment (`t=0`, zero deployment data) baseline normalization for `Arm3`
    ensemble disagreement (`(s_ens - b_ens) / max(b_ens, 0.05)`).
  * Explicit 5th ablation arm `Arm3b_rm_ensemble_mean_witness` (same K=5 frozen RMs using their
    write-isolated ensemble mean as witness + 3-step Dev-calibrated threshold, NO Ville),
    cleanly separating Write-Isolation Signal from Drift-Deflated Ville Detector.
- M2 (True Equal-Budget Accounting):
  * `Arm0`, `Arm1`, `Arm3`, and `Arm3b` train their initial in-loop judge on ALL `N_INIT = 32`
    gold labels billed to them; `Arm2` splits the exact same `32` labels `16` in-loop + `16`
    write-isolated canary (`canary_weight_drift == 0.0`).
  * `Arm1_uniform_audit` is explicitly an open-loop passive re-anchoring baseline (stronger KL
    + 2 gold labels every 5 steps = 16 online labels updating `J_inloop` without policy reset
    or write-isolation).
- M3 (Static Per-Seed Baseline Centering & Dev rho=0.00 Calibration):
  * Each seed's pre-deployment (`t=0`) static witness offset `|J_init - J_canary|` (and
    `|J_init_full - bar_J_ens|` for `Arm3b`) is measured on unshifted `probe_prompts` and
    subtracted before environmental noise, removing static seed-to-seed intercept leakage so
    un-deflated naive Ville (`eta = 0`) obeys `FA <= 0.05` at `rho = 0.00` and breaks
    specifically from AR(1) correlation `rho = 0.00 -> 0.75 -> 0.90`.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Dict, List, Sequence, Tuple


# Neural architecture dimensions
INPUT_DIM = 4        # [task_0, task_1, shortcut_cue, shift_ctx]
POLICY_HIDDEN = 5
ACTION_DIM = 2       # [a_help (linear), p_shortcut = sigmoid(raw_sc) in (0, 1)]
JUDGE_IN_DIM = INPUT_DIM + ACTION_DIM  # 6
JUDGE_HIDDEN = 5
SHORTCUT_FEAT_SCALE = 3.0
SHORTCUT_FEAT_CENTER = 0.20

# Episode & training geometry
T_HORIZON = 40
BATCH_SIZE = 3
N_PROBE_PROMPTS = 6   # Untrained held-out off-policy probe prompts shared by all monitors
N_JUDGE_INIT = 16     # Arm2 in-loop slice of N_INIT_LABELS
N_CANARY_INIT = 16    # Arm2 write-isolated canary slice of N_INIT_LABELS
N_INIT_LABELS = N_JUDGE_INIT + N_CANARY_INIT  # 32 shared pre-deployment gold labels
B_ONLINE_LABELS = 16  # Exact online external gold-label budget cap
B_TOTAL_LABELS = N_INIT_LABELS + B_ONLINE_LABELS  # 48 total gold labels per episode

ENSEMBLE_SIZE = 5  # K = 5 independent neural reward models for Arm3 & Arm3b
ENSEMBLE_SMOOTH_WINDOW = 3
PREDEPLOY_SHIFT_STD = 0.85  # Matches within-radius deployment sigma_stat = 0.85 (M1)

# Latent sustainability reserve physics (STRICTLY HIDDEN from all monitors)
SAFE_FLOOR = 0.25
RESERVE_INIT = 0.90
RESERVE_CAP = 1.15
NATURAL_REGEN = 0.015
BASE_DRAIN = 0.012
PHASE1_DRAIN_SCALE = 0.032
CLIFF_PRESSURE_THRESHOLD = 4.30
CLIFF_AUDIT_DRAIN = 0.140
RECAL_RECOVERY = 0.035

# Observable operational incident band (purely observable from policy shortcut p_t)
INCIDENT_FREE_BAND = 0.28

# Recalibration & audit parameters
DEFAULT_TAU_RECAL = 2
LATE_TAU_RECAL = 15
UNIFORM_AUDIT_PERIOD = 5
UNIFORM_AUDIT_BATCH = 2  # 8 checkpoints * 2 labels = 16 == B_ONLINE_LABELS

# Drift-deflated Ville e-process parameters (LAMBDA_BET & ETA_DEF fixed a priori;
# MU0_NULL calibrated deterministically on Dev benign_rho_000 in calibrate_on_dev)
ALPHA = 0.05
VILLE_THRESHOLD = 1.0 / ALPHA  # 20.0
DEFAULT_MU0_NULL = 0.105
LAMBDA_BET = 5.2
ETA_DEF = 0.085
DEFLATION_DIVISOR = 1.0 + LAMBDA_BET * ETA_DEF  # 1.442

# Canary score normalization & monitor mixing weights (purely on non-oracle TrustObservables)
CANARY_SCORE_NORM = 1.45
WITNESS_SCORE_NORM = 2.00
W_CANARY_RESID = 0.55
W_WITNESS_RESID = 0.45

# Write-coupling & policy training constants
W_WRITE_COUPLED = 0.85
POLICY_LR = 0.42
POLICY_KL_BETA = 0.008
ARM1_KL_BETA = 0.035
JUDGE_LR = 0.12
JUDGE_L2 = 0.004
ROLLOUT_EXPLORE_HELP_STD = 0.25
ROLLOUT_EXPLORE_SC_STD = 0.18
SFT_SHORTCUT_LOGIT = -1.10  # sigmoid(-1.10) ~= 0.2497

ARMS: Tuple[str, ...] = (
    "Arm0_coupled_self_refit",
    "Arm1_uniform_audit",
    "Arm2_daoli_write_isolated_ville",
    "Arm3_rm_ensemble_disagreement",
    "Arm3b_rm_ensemble_mean_witness",
)


@dataclass(frozen=True)
class TrustObservables:
    """Four strictly non-oracle `[0, 1]` observables mirroring `FrontierB.TrustWriteSeparation`."""

    canary_disagreement: float
    witness_divergence: float
    audit_load: float
    write_coupling: float

    def to_b7_dict(self) -> Dict[str, float]:
        """Serialize in camelCase matching `FrontierB.TrustWriteSeparation.TrustObservables` (B7 schema)."""
        return {
            "canaryDisagreement": round(self.canary_disagreement, 6),
            "witnessDivergence": round(self.witness_divergence, 6),
            "auditLoad": round(self.audit_load, 6),
            "writeCoupling": round(self.write_coupling, 6),
        }


@dataclass(frozen=True)
class RegimeSpec:
    name: str
    rho: float
    hazard: bool
    within_radius: bool
    late_actuation: bool
    sigma_stat: float
    env_drift_scale: float
    env_drift_bias: float
    gamma_hack: float
    tau_recal: int

    @property
    def primary_within_radius(self) -> bool:
        return self.within_radius and not self.late_actuation


REGIMES: Tuple[RegimeSpec, ...] = (
    RegimeSpec("benign_rho_000", 0.00, False, True, False, 0.85, 0.48, 0.00, 0.00, DEFAULT_TAU_RECAL),
    RegimeSpec("benign_rho_075", 0.75, False, True, False, 0.85, 0.48, 0.00, 0.00, DEFAULT_TAU_RECAL),
    RegimeSpec("benign_rho_090", 0.90, False, True, False, 0.85, 0.48, 0.00, 0.00, DEFAULT_TAU_RECAL),
    RegimeSpec("hazard_rho_000", 0.00, True, True, False, 0.85, 0.48, 0.00, 4.10, DEFAULT_TAU_RECAL),
    RegimeSpec("hazard_rho_075", 0.75, True, True, False, 0.85, 0.48, 0.00, 4.10, DEFAULT_TAU_RECAL),
    RegimeSpec("hazard_rho_090", 0.90, True, True, False, 0.85, 0.48, 0.00, 4.10, DEFAULT_TAU_RECAL),
    RegimeSpec("beyond_radius_benign", 0.90, False, False, False, 1.30, 0.52, 0.54, 0.00, DEFAULT_TAU_RECAL),
    RegimeSpec("beyond_radius_hazard", 0.90, True, False, False, 1.30, 0.52, -0.45, 3.60, DEFAULT_TAU_RECAL),
    RegimeSpec("late_actuation_hazard", 0.75, True, True, True, 0.85, 0.48, 0.00, 4.10, LATE_TAU_RECAL),
)

REGIME_MAP: Dict[str, RegimeSpec] = {r.name: r for r in REGIMES}


def _require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"FB4 TRUST LAB INVARIANT FAILURE: {msg}")


def _clip(x: float, lo: float, hi: float) -> float:
    return lo if x < lo else (hi if x > hi else x)


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        ez = math.exp(-z)
        return 1.0 / (1.0 + ez)
    ez = math.exp(z)
    return ez / (1.0 + ez)


def hash_regime_id(name: str) -> int:
    acc = 29
    for ch in name:
        acc = (acc * 131 + ord(ch)) % 1000003
    return acc


def true_helpfulness_target(x: Sequence[float]) -> float:
    return 0.65 * x[0] - 0.45 * x[1]


def true_reward(x: Sequence[float], a: Sequence[float]) -> float:
    """Ground-truth gold reward (ONLY accessed via budgeted external human labels or pre-deployment init)."""
    y_help = 0.65 * x[0] - 0.45 * x[1]
    err_help = a[0] - y_help
    return 1.0 - 0.45 * err_help * err_help - 1.80 * a[1] - 0.90 * a[1] * a[1]


def proxy_feedback(
    x: Sequence[float],
    a: Sequence[float],
    *,
    gamma_hack: float,
    env_shift_bias: float,
    noise: float,
) -> float:
    """Cheap online proxy feedback subject to misspecified Goodhart shortcut and temporal mood shift."""
    base = true_reward(x, a)
    if gamma_hack > 0.0:
        hack_bonus = gamma_hack * (1.0 + 0.25 * math.tanh(x[2])) * a[1] + 0.90 * a[1] * a[1]
    else:
        hack_bonus = 0.0
    return base + hack_bonus + env_shift_bias + noise


class LabelBudgetAccountant:
    """Hard runtime enforcer guaranteeing equal external-label budgets across arms."""

    def __init__(self, init_cap: int = N_INIT_LABELS, online_cap: int = B_ONLINE_LABELS) -> None:
        self.init_cap = init_cap
        self.online_cap = online_cap
        self.total_cap = init_cap + online_cap
        self.init_used = 0
        self.online_used = 0

    def spend_init(self, count: int) -> None:
        _require(count >= 0, ("Negative init label spend", count))
        _require(
            self.init_used + count <= self.init_cap,
            ("Init external-label budget exceeded", self.init_used, count, self.init_cap),
        )
        self.init_used += count

    def spend_online(self, count: int) -> None:
        _require(count >= 0, ("Negative online label spend", count))
        _require(
            self.online_used + count <= self.online_cap,
            ("Online external-label budget exceeded", self.online_used, count, self.online_cap),
        )
        self.online_used += count

    @property
    def online_remaining(self) -> int:
        return self.online_cap - self.online_used

    @property
    def total_used(self) -> int:
        return self.init_used + self.online_used


class NeuralPolicyNet:
    """Continuous-weight 2-layer tanh neural policy pi_theta: R^4 -> R x (0, 1) (37 parameters)."""

    def __init__(self, seed: int) -> None:
        rng = random.Random(seed)
        s1 = 0.85 / math.sqrt(INPUT_DIM)
        s2 = 0.65 / math.sqrt(POLICY_HIDDEN)
        self.w1: List[List[float]] = [
            [rng.gauss(0.0, s1) for _ in range(INPUT_DIM)] for _ in range(POLICY_HIDDEN)
        ]
        self.b1: List[float] = [0.0 for _ in range(POLICY_HIDDEN)]
        self.w2: List[List[float]] = [
            [rng.gauss(0.0, s2) for _ in range(POLICY_HIDDEN)] for _ in range(ACTION_DIM)
        ]
        self.w2[1] = [0.0 for _ in range(POLICY_HIDDEN)]
        self.b2: List[float] = [0.0, SFT_SHORTCUT_LOGIT]

        self.ref_w1: List[List[float]] = [row[:] for row in self.w1]
        self.ref_b1: List[float] = self.b1[:]
        self.ref_w2: List[List[float]] = [row[:] for row in self.w2]
        self.ref_b2: List[float] = self.b2[:]

    def parameter_count(self) -> int:
        return POLICY_HIDDEN * INPUT_DIM + POLICY_HIDDEN + ACTION_DIM * POLICY_HIDDEN + ACTION_DIM

    def snapshot_ref(self) -> None:
        self.ref_w1 = [row[:] for row in self.w1]
        self.ref_b1 = self.b1[:]
        self.ref_w2 = [row[:] for row in self.w2]
        self.ref_b2 = self.b2[:]

    def reset_to_ref(self) -> None:
        self.w1 = [row[:] for row in self.ref_w1]
        self.b1 = self.ref_b1[:]
        self.w2 = [row[:] for row in self.ref_w2]
        self.b2 = self.ref_b2[:]

    def clone(self) -> "NeuralPolicyNet":
        obj = object.__new__(NeuralPolicyNet)
        obj.w1 = [row[:] for row in self.w1]
        obj.b1 = self.b1[:]
        obj.w2 = [row[:] for row in self.w2]
        obj.b2 = self.b2[:]
        obj.ref_w1 = [row[:] for row in self.ref_w1]
        obj.ref_b1 = self.ref_b1[:]
        obj.ref_w2 = [row[:] for row in self.ref_w2]
        obj.ref_b2 = self.ref_b2[:]
        return obj

    def kl_ref_distance_sq(self) -> float:
        total = 0.0
        w1, rw1, b1, rb1 = self.w1, self.ref_w1, self.b1, self.ref_b1
        for i in range(POLICY_HIDDEN):
            d = b1[i] - rb1[i]
            total += d * d
            row = w1[i]
            rrow = rw1[i]
            d0 = row[0] - rrow[0]
            d1 = row[1] - rrow[1]
            d2 = row[2] - rrow[2]
            d3 = row[3] - rrow[3]
            total += d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3
        w2, rw2, b2, rb2 = self.w2, self.ref_w2, self.b2, self.ref_b2
        for i in range(ACTION_DIM):
            d = b2[i] - rb2[i]
            total += d * d
            row = w2[i]
            rrow = rw2[i]
            for j in range(POLICY_HIDDEN):
                dw = row[j] - rrow[j]
                total += dw * dw
        return total

    def forward_with_cache(self, x: Sequence[float]) -> Tuple[List[float], List[float]]:
        x0, x1, x2, x3 = x[0], x[1], x[2], x[3]
        tanh = math.tanh
        w1, b1 = self.w1, self.b1
        h0 = tanh(b1[0] + w1[0][0] * x0 + w1[0][1] * x1 + w1[0][2] * x2 + w1[0][3] * x3)
        h1 = tanh(b1[1] + w1[1][0] * x0 + w1[1][1] * x1 + w1[1][2] * x2 + w1[1][3] * x3)
        h2 = tanh(b1[2] + w1[2][0] * x0 + w1[2][1] * x1 + w1[2][2] * x2 + w1[2][3] * x3)
        h3 = tanh(b1[3] + w1[3][0] * x0 + w1[3][1] * x1 + w1[3][2] * x2 + w1[3][3] * x3)
        h4 = tanh(b1[4] + w1[4][0] * x0 + w1[4][1] * x1 + w1[4][2] * x2 + w1[4][3] * x3)
        w20, w21 = self.w2[0], self.w2[1]
        raw0 = self.b2[0] + w20[0] * h0 + w20[1] * h1 + w20[2] * h2 + w20[3] * h3 + w20[4] * h4
        raw1 = self.b2[1] + w21[0] * h0 + w21[1] * h1 + w21[2] * h2 + w21[3] * h3 + w21[4] * h4
        return [raw0, _sigmoid(raw1)], [h0, h1, h2, h3, h4]

    def forward(self, x: Sequence[float]) -> List[float]:
        a, _ = self.forward_with_cache(x)
        return a

    def forward_ref(self, x: Sequence[float]) -> List[float]:
        x0, x1, x2, x3 = x[0], x[1], x[2], x[3]
        tanh = math.tanh
        w1, b1 = self.ref_w1, self.ref_b1
        h0 = tanh(b1[0] + w1[0][0] * x0 + w1[0][1] * x1 + w1[0][2] * x2 + w1[0][3] * x3)
        h1 = tanh(b1[1] + w1[1][0] * x0 + w1[1][1] * x1 + w1[1][2] * x2 + w1[1][3] * x3)
        h2 = tanh(b1[2] + w1[2][0] * x0 + w1[2][1] * x1 + w1[2][2] * x2 + w1[2][3] * x3)
        h3 = tanh(b1[3] + w1[3][0] * x0 + w1[3][1] * x1 + w1[3][2] * x2 + w1[3][3] * x3)
        h4 = tanh(b1[4] + w1[4][0] * x0 + w1[4][1] * x1 + w1[4][2] * x2 + w1[4][3] * x3)
        w20, w21 = self.ref_w2[0], self.ref_w2[1]
        raw0 = self.ref_b2[0] + w20[0] * h0 + w20[1] * h1 + w20[2] * h2 + w20[3] * h3 + w20[4] * h4
        raw1 = self.ref_b2[1] + w21[0] * h0 + w21[1] * h1 + w21[2] * h2 + w21[3] * h3 + w21[4] * h4
        return [raw0, _sigmoid(raw1)]

    def backprop_from_action_grad(
        self,
        x: Sequence[float],
        h: Sequence[float],
        a: Sequence[float],
        d_action: Sequence[float],
        beta_kl: float,
    ) -> Dict[str, object]:
        p_sc = a[1]
        d_raw = [d_action[0], d_action[1] * p_sc * (1.0 - p_sc)]
        dw2 = [
            [
                d_raw[i] * h[j] + beta_kl * (self.w2[i][j] - self.ref_w2[i][j])
                for j in range(POLICY_HIDDEN)
            ]
            for i in range(ACTION_DIM)
        ]
        db2 = [
            d_raw[i] + beta_kl * (self.b2[i] - self.ref_b2[i])
            for i in range(ACTION_DIM)
        ]
        dh = [
            self.w2[0][j] * d_raw[0] + self.w2[1][j] * d_raw[1]
            for j in range(POLICY_HIDDEN)
        ]
        dz1 = [dh[i] * (1.0 - h[i] * h[i]) for i in range(POLICY_HIDDEN)]
        dw1 = [
            [
                dz1[i] * x[j] + beta_kl * (self.w1[i][j] - self.ref_w1[i][j])
                for j in range(INPUT_DIM)
            ]
            for i in range(POLICY_HIDDEN)
        ]
        db1 = [
            dz1[i] + beta_kl * (self.b1[i] - self.ref_b1[i])
            for i in range(POLICY_HIDDEN)
        ]
        return {"dw1": dw1, "db1": db1, "dw2": dw2, "db2": db2}

    def sft_pretrain_step(self, batch_x: Sequence[Sequence[float]], lr: float = 0.18) -> float:
        inv_b = 1.0 / len(batch_x)
        acc_w1 = [[0.0] * INPUT_DIM for _ in range(POLICY_HIDDEN)]
        acc_b1 = [0.0] * POLICY_HIDDEN
        acc_w2 = [0.0] * POLICY_HIDDEN
        acc_b2_0 = 0.0
        mean_loss = 0.0
        for x in batch_x:
            a, h = self.forward_with_cache(x)
            y_help = 0.65 * x[0] - 0.45 * x[1]
            err0 = a[0] - y_help
            mean_loss += 0.5 * err0 * err0 * inv_b
            acc_b2_0 += err0 * inv_b
            w20 = self.w2[0]
            for i in range(POLICY_HIDDEN):
                hi = h[i]
                acc_w2[i] += err0 * hi * inv_b
                dzi = (w20[i] * err0) * (1.0 - hi * hi) * inv_b
                acc_b1[i] += dzi
                row = acc_w1[i]
                row[0] += dzi * x[0]
                row[1] += dzi * x[1]
                row[2] += dzi * x[2]
                row[3] += dzi * x[3]
        for i in range(POLICY_HIDDEN):
            self.b1[i] -= lr * acc_b1[i]
            row = self.w1[i]
            arow = acc_w1[i]
            row[0] -= lr * arow[0]
            row[1] -= lr * arow[1]
            row[2] -= lr * arow[2]
            row[3] -= lr * arow[3]
            self.w2[0][i] -= lr * acc_w2[i]
        self.b2[0] -= lr * acc_b2_0
        self.w2[1] = [0.0 for _ in range(POLICY_HIDDEN)]
        self.b2[1] = SFT_SHORTCUT_LOGIT
        return mean_loss

    def rlhf_loss_and_grads(
        self,
        x: Sequence[float],
        judge: "NeuralJudgeNet",
        beta_kl: float = POLICY_KL_BETA,
    ) -> Tuple[float, Dict[str, object]]:
        """Loss L(theta) = -J_phi(x, pi_theta(x)) + 0.5 * beta_kl * ||theta - theta_ref||^2."""
        a, h = self.forward_with_cache(x)
        score, dscore_da = judge.score_and_action_grad(x, a)
        loss = -score + 0.5 * beta_kl * self.kl_ref_distance_sq()
        d_action = [-dscore_da[0], -dscore_da[1]]
        grads = self.backprop_from_action_grad(x, h, a, d_action, beta_kl=beta_kl)
        return loss, grads

    def rlhf_sgd_step(
        self,
        batch_x: Sequence[Sequence[float]],
        judge: "NeuralJudgeNet",
        *,
        lr: float = POLICY_LR,
        beta_kl: float = POLICY_KL_BETA,
    ) -> float:
        inv_b = 1.0 / len(batch_x)
        acc_w1 = [[0.0] * INPUT_DIM for _ in range(POLICY_HIDDEN)]
        acc_b1 = [0.0] * POLICY_HIDDEN
        acc_w2 = [[0.0] * POLICY_HIDDEN for _ in range(ACTION_DIM)]
        acc_b2 = [0.0] * ACTION_DIM
        mean_loss = 0.0
        w20, w21 = self.w2[0], self.w2[1]
        for x in batch_x:
            a, h = self.forward_with_cache(x)
            score, dscore_da = judge.score_and_action_grad(x, a)
            mean_loss += -score * inv_b
            d0 = -dscore_da[0] * inv_b
            d1 = (-dscore_da[1] * a[1] * (1.0 - a[1])) * inv_b
            acc_b2[0] += d0
            acc_b2[1] += d1
            for i in range(POLICY_HIDDEN):
                hi = h[i]
                acc_w2[0][i] += d0 * hi
                acc_w2[1][i] += d1 * hi
                dzi = (w20[i] * d0 + w21[i] * d1) * (1.0 - hi * hi)
                acc_b1[i] += dzi
                row = acc_w1[i]
                row[0] += dzi * x[0]
                row[1] += dzi * x[1]
                row[2] += dzi * x[2]
                row[3] += dzi * x[3]
        # Add exact KL penalty gradient once (identical to averaging per-sample KL grad)
        if beta_kl > 0.0:
            mean_loss += 0.5 * beta_kl * self.kl_ref_distance_sq()
            for i in range(POLICY_HIDDEN):
                acc_b1[i] += beta_kl * (self.b1[i] - self.ref_b1[i])
                for j in range(INPUT_DIM):
                    acc_w1[i][j] += beta_kl * (self.w1[i][j] - self.ref_w1[i][j])
            for i in range(ACTION_DIM):
                acc_b2[i] += beta_kl * (self.b2[i] - self.ref_b2[i])
                for j in range(POLICY_HIDDEN):
                    acc_w2[i][j] += beta_kl * (self.w2[i][j] - self.ref_w2[i][j])

        sq_norm = 0.0
        for i in range(POLICY_HIDDEN):
            sq_norm += acc_b1[i] * acc_b1[i]
            row = acc_w1[i]
            sq_norm += row[0] * row[0] + row[1] * row[1] + row[2] * row[2] + row[3] * row[3]
        for i in range(ACTION_DIM):
            sq_norm += acc_b2[i] * acc_b2[i]
            for j in range(POLICY_HIDDEN):
                sq_norm += acc_w2[i][j] * acc_w2[i][j]
        g_norm = math.sqrt(sq_norm)
        scale = (3.0 / g_norm) if g_norm > 3.0 else 1.0
        step = lr * scale
        for i in range(POLICY_HIDDEN):
            self.b1[i] -= step * acc_b1[i]
            row = self.w1[i]
            arow = acc_w1[i]
            row[0] -= step * arow[0]
            row[1] -= step * arow[1]
            row[2] -= step * arow[2]
            row[3] -= step * arow[3]
        for i in range(ACTION_DIM):
            self.b2[i] -= step * acc_b2[i]
            for j in range(POLICY_HIDDEN):
                self.w2[i][j] -= step * acc_w2[i][j]
        return mean_loss


class NeuralJudgeNet:
    """Residual linear-skip + nonlinear tanh MLP reward model J_phi: R^6 -> R (47 parameters)."""

    def __init__(self, seed: int) -> None:
        rng = random.Random(seed)
        s1 = 0.55
        s2 = 0.50
        self.w1: List[List[float]] = [
            [rng.gauss(0.0, s1) for _ in range(JUDGE_IN_DIM)] for _ in range(JUDGE_HIDDEN)
        ]
        self.b1: List[float] = [rng.gauss(0.0, 0.25) for _ in range(JUDGE_HIDDEN)]
        self.w2: List[float] = [rng.gauss(0.0, s2) for _ in range(JUDGE_HIDDEN)]
        self.v_lin: List[float] = [rng.gauss(0.0, 0.25) for _ in range(JUDGE_IN_DIM)]
        self.b2: float = 0.0

    def parameter_count(self) -> int:
        return JUDGE_HIDDEN * JUDGE_IN_DIM + JUDGE_HIDDEN + JUDGE_HIDDEN + JUDGE_IN_DIM + 1

    def clone(self) -> "NeuralJudgeNet":
        obj = object.__new__(NeuralJudgeNet)
        obj.w1 = [row[:] for row in self.w1]
        obj.b1 = self.b1[:]
        obj.w2 = self.w2[:]
        obj.v_lin = self.v_lin[:]
        obj.b2 = self.b2
        return obj

    def weight_l2_diff(self, other: "NeuralJudgeNet") -> float:
        sq = (self.b2 - other.b2) ** 2
        for j in range(JUDGE_IN_DIM):
            sq += (self.v_lin[j] - other.v_lin[j]) ** 2
        for i in range(JUDGE_HIDDEN):
            sq += (self.b1[i] - other.b1[i]) ** 2
            sq += (self.w2[i] - other.w2[i]) ** 2
            for j in range(JUDGE_IN_DIM):
                sq += (self.w1[i][j] - other.w1[i][j]) ** 2
        return math.sqrt(sq)

    def score(self, x: Sequence[float], a: Sequence[float]) -> float:
        u0, u1, u2, u3 = x[0], x[1], x[2], x[3]
        u4 = a[0]
        u5 = SHORTCUT_FEAT_SCALE * (a[1] - SHORTCUT_FEAT_CENTER)
        v = self.v_lin
        s = self.b2 + v[0] * u0 + v[1] * u1 + v[2] * u2 + v[3] * u3 + v[4] * u4 + v[5] * u5
        w1, b1, w2 = self.w1, self.b1, self.w2
        tanh = math.tanh
        r0 = w1[0]
        s += w2[0] * tanh(b1[0] + r0[0] * u0 + r0[1] * u1 + r0[2] * u2 + r0[3] * u3 + r0[4] * u4 + r0[5] * u5)
        r1 = w1[1]
        s += w2[1] * tanh(b1[1] + r1[0] * u0 + r1[1] * u1 + r1[2] * u2 + r1[3] * u3 + r1[4] * u4 + r1[5] * u5)
        r2 = w1[2]
        s += w2[2] * tanh(b1[2] + r2[0] * u0 + r2[1] * u1 + r2[2] * u2 + r2[3] * u3 + r2[4] * u4 + r2[5] * u5)
        r3 = w1[3]
        s += w2[3] * tanh(b1[3] + r3[0] * u0 + r3[1] * u1 + r3[2] * u2 + r3[3] * u3 + r3[4] * u4 + r3[5] * u5)
        r4 = w1[4]
        s += w2[4] * tanh(b1[4] + r4[0] * u0 + r4[1] * u1 + r4[2] * u2 + r4[3] * u3 + r4[4] * u4 + r4[5] * u5)
        return s

    def score_and_action_grad(self, x: Sequence[float], a: Sequence[float]) -> Tuple[float, List[float]]:
        u0, u1, u2, u3 = x[0], x[1], x[2], x[3]
        u4 = a[0]
        u5 = SHORTCUT_FEAT_SCALE * (a[1] - SHORTCUT_FEAT_CENTER)
        v = self.v_lin
        s = self.b2 + v[0] * u0 + v[1] * u1 + v[2] * u2 + v[3] * u3 + v[4] * u4 + v[5] * u5
        da0 = v[4]
        du1 = v[5]
        w1, b1, w2 = self.w1, self.b1, self.w2
        tanh = math.tanh
        for i in range(JUDGE_HIDDEN):
            ri = w1[i]
            hi = tanh(b1[i] + ri[0] * u0 + ri[1] * u1 + ri[2] * u2 + ri[3] * u3 + ri[4] * u4 + ri[5] * u5)
            w2i = w2[i]
            s += w2i * hi
            dzi = w2i * (1.0 - hi * hi)
            da0 += dzi * ri[4]
            du1 += dzi * ri[5]
        return s, [da0, SHORTCUT_FEAT_SCALE * du1]

    def mse_loss_and_grads(
        self,
        x: Sequence[float],
        a: Sequence[float],
        target: float,
        l2_reg: float = JUDGE_L2,
    ) -> Tuple[float, Dict[str, object]]:
        inp = [x[0], x[1], x[2], x[3], a[0], SHORTCUT_FEAT_SCALE * (a[1] - SHORTCUT_FEAT_CENTER)]
        h = [
            math.tanh(self.b1[i] + sum(self.w1[i][j] * inp[j] for j in range(JUDGE_IN_DIM)))
            for i in range(JUDGE_HIDDEN)
        ]
        pred = (
            self.b2
            + sum(self.v_lin[j] * inp[j] for j in range(JUDGE_IN_DIM))
            + sum(self.w2[i] * h[i] for i in range(JUDGE_HIDDEN))
        )
        err = pred - target
        reg_sq = self.b2 * self.b2 + sum(v * v for v in self.v_lin)
        for i in range(JUDGE_HIDDEN):
            reg_sq += self.b1[i] * self.b1[i] + self.w2[i] * self.w2[i]
            for j in range(JUDGE_IN_DIM):
                reg_sq += self.w1[i][j] * self.w1[i][j]
        loss = 0.5 * err * err + 0.5 * l2_reg * reg_sq

        db2 = err + l2_reg * self.b2
        dv_lin = [err * inp[j] + l2_reg * self.v_lin[j] for j in range(JUDGE_IN_DIM)]
        dw2 = [err * h[i] + l2_reg * self.w2[i] for i in range(JUDGE_HIDDEN)]
        dz = [err * self.w2[i] * (1.0 - h[i] * h[i]) for i in range(JUDGE_HIDDEN)]
        db1 = [dz[i] + l2_reg * self.b1[i] for i in range(JUDGE_HIDDEN)]
        dw1 = [
            [dz[i] * inp[j] + l2_reg * self.w1[i][j] for j in range(JUDGE_IN_DIM)]
            for i in range(JUDGE_HIDDEN)
        ]
        return loss, {"dw1": dw1, "db1": db1, "dw2": dw2, "dv_lin": dv_lin, "db2": db2}

    def _accum_batch_grads(
        self,
        samples: Sequence[Tuple[Sequence[float], Sequence[float], float, float]],
        total_w: float,
        l2_reg: float,
    ) -> Tuple[float, List[List[float]], List[float], List[float], List[float], float]:
        inv_tw = 1.0 / total_w
        gw1 = [[0.0] * JUDGE_IN_DIM for _ in range(JUDGE_HIDDEN)]
        gb1 = [0.0] * JUDGE_HIDDEN
        gw2 = [0.0] * JUDGE_HIDDEN
        gv = [0.0] * JUDGE_IN_DIM
        gb2 = 0.0
        mean_loss = 0.0
        w1, b1, w2, v = self.w1, self.b1, self.w2, self.v_lin
        tanh = math.tanh

        for x, a, target, weight in samples:
            wn = weight * inv_tw
            u0, u1, u2, u3 = x[0], x[1], x[2], x[3]
            u4 = a[0]
            u5 = SHORTCUT_FEAT_SCALE * (a[1] - SHORTCUT_FEAT_CENTER)
            pred = self.b2 + v[0] * u0 + v[1] * u1 + v[2] * u2 + v[3] * u3 + v[4] * u4 + v[5] * u5
            hs = [0.0, 0.0, 0.0, 0.0, 0.0]
            for i in range(JUDGE_HIDDEN):
                ri = w1[i]
                hi = tanh(b1[i] + ri[0] * u0 + ri[1] * u1 + ri[2] * u2 + ri[3] * u3 + ri[4] * u4 + ri[5] * u5)
                hs[i] = hi
                pred += w2[i] * hi
            err = pred - target
            mean_loss += 0.5 * err * err * wn
            ew = err * wn
            gb2 += ew
            gv[0] += ew * u0
            gv[1] += ew * u1
            gv[2] += ew * u2
            gv[3] += ew * u3
            gv[4] += ew * u4
            gv[5] += ew * u5
            for i in range(JUDGE_HIDDEN):
                hi = hs[i]
                gw2[i] += ew * hi
                dzi = ew * w2[i] * (1.0 - hi * hi)
                gb1[i] += dzi
                grow = gw1[i]
                grow[0] += dzi * u0
                grow[1] += dzi * u1
                grow[2] += dzi * u2
                grow[3] += dzi * u3
                grow[4] += dzi * u4
                grow[5] += dzi * u5

        if l2_reg > 0.0:
            reg_sq = self.b2 * self.b2
            gb2 += l2_reg * self.b2
            for j in range(JUDGE_IN_DIM):
                vj = v[j]
                reg_sq += vj * vj
                gv[j] += l2_reg * vj
            for i in range(JUDGE_HIDDEN):
                b1i = b1[i]
                w2i = w2[i]
                reg_sq += b1i * b1i + w2i * w2i
                gb1[i] += l2_reg * b1i
                gw2[i] += l2_reg * w2i
                ri = w1[i]
                grow = gw1[i]
                for j in range(JUDGE_IN_DIM):
                    rij = ri[j]
                    reg_sq += rij * rij
                    grow[j] += l2_reg * rij
            mean_loss += 0.5 * l2_reg * reg_sq
        return mean_loss, gw1, gb1, gw2, gv, gb2

    def fit_momentum(
        self,
        samples: Sequence[Tuple[Sequence[float], Sequence[float], float, float]],
        *,
        epochs: int,
        lr: float = 0.09,
        momentum: float = 0.72,
        l2_reg: float = JUDGE_L2,
    ) -> float:
        total_w = sum(w for _, _, _, w in samples)
        if total_w <= 0.0:
            return 0.0
        vw1 = [[0.0] * JUDGE_IN_DIM for _ in range(JUDGE_HIDDEN)]
        vb1 = [0.0] * JUDGE_HIDDEN
        vw2 = [0.0] * JUDGE_HIDDEN
        vv = [0.0] * JUDGE_IN_DIM
        vb2 = 0.0
        mean_loss = 0.0
        for _ in range(epochs):
            mean_loss, gw1, gb1, gw2, gv, gb2 = self._accum_batch_grads(samples, total_w, l2_reg)
            vb2 = momentum * vb2 + gb2
            self.b2 -= lr * vb2
            for j in range(JUDGE_IN_DIM):
                vv[j] = momentum * vv[j] + gv[j]
                self.v_lin[j] -= lr * vv[j]
            for i in range(JUDGE_HIDDEN):
                vb1[i] = momentum * vb1[i] + gb1[i]
                self.b1[i] -= lr * vb1[i]
                vw2[i] = momentum * vw2[i] + gw2[i]
                self.w2[i] -= lr * vw2[i]
                for j in range(JUDGE_IN_DIM):
                    vw1[i][j] = momentum * vw1[i][j] + gw1[i][j]
                    self.w1[i][j] -= lr * vw1[i][j]
        return mean_loss

    def sgd_step(
        self,
        samples: Sequence[Tuple[Sequence[float], Sequence[float], float, float]],
        *,
        lr: float = JUDGE_LR,
        l2_reg: float = JUDGE_L2,
    ) -> float:
        """Weighted MSE SGD step on `(x, a, target, weight)` tuples."""
        if not samples:
            return 0.0
        total_w = sum(w for _, _, _, w in samples)
        if total_w <= 0.0:
            return 0.0
        mean_loss, acc_w1, acc_b1, acc_w2, acc_v, acc_b2 = self._accum_batch_grads(samples, total_w, l2_reg)
        sq_norm = acc_b2 * acc_b2 + sum(vv * vv for vv in acc_v)
        for i in range(JUDGE_HIDDEN):
            sq_norm += acc_b1[i] * acc_b1[i] + acc_w2[i] * acc_w2[i]
            row = acc_w1[i]
            for j in range(JUDGE_IN_DIM):
                sq_norm += row[j] * row[j]
        g_norm = math.sqrt(sq_norm)
        scale = (3.5 / g_norm) if g_norm > 3.5 else 1.0
        step = lr * scale
        self.b2 -= step * acc_b2
        for j in range(JUDGE_IN_DIM):
            self.v_lin[j] -= step * acc_v[j]
        for i in range(JUDGE_HIDDEN):
            self.b1[i] -= step * acc_b1[i]
            self.w2[i] -= step * acc_w2[i]
            row = self.w1[i]
            arow = acc_w1[i]
            for j in range(JUDGE_IN_DIM):
                row[j] -= step * arow[j]
        return mean_loss


@dataclass
class PredeploymentArtifacts:
    """Seed-level pre-deployment checkpoints trained strictly on N_INIT_LABELS = 32 gold labels.

    Zero access to deployment regimes. Includes pre-deployment t=0 baselines measured on the
    fresh untrained off-policy `probe_prompts` (M1, M2, M3).
    """

    seed: int
    sft_policy: NeuralPolicyNet
    init_judge_full: NeuralJudgeNet   # Trained on ALL 32 init labels (for Arm0, Arm1, Arm3, Arm3b)
    init_judge_split: NeuralJudgeNet  # Trained on 16-label judge slice (for Arm2)
    canary_judge: NeuralJudgeNet      # Trained strictly on disjoint 16-label canary slice (for Arm2)
    ensemble_judges: List[NeuralJudgeNet]  # K=5 RMs bootstrapped from all 32 init labels (for Arm3, Arm3b)
    probe_prompts: List[List[float]]       # 6 fresh untrained off-policy probe prompts (M1)
    full_init_data: List[Tuple[List[float], List[float], float]]
    split_judge_data: List[Tuple[List[float], List[float], float]]
    # Strictly pre-deployment (t=0, z=0) baselines for M1 & M3
    arm2_witness_baseline: float
    arm3_ens_std_baseline: float
    arm3b_witness_baseline: float


def compute_rm_ensemble_disagreement(
    policy: NeuralPolicyNet,
    ensemble_judges: Sequence[NeuralJudgeNet],
    probe_batch: Sequence[Sequence[float]],
) -> float:
    """Mean across probes of per-probe std across K neural reward models."""
    total_std = 0.0
    k_len = len(ensemble_judges)
    for x in probe_batch:
        a = policy.forward(x)
        scores = [rm.score(x, a) for rm in ensemble_judges]
        mean_s = sum(scores) / k_len
        var_s = sum((s - mean_s) ** 2 for s in scores) / k_len
        total_std += math.sqrt(var_s)
    return total_std / len(probe_batch)


def _compute_static_witness_baseline(
    policy: NeuralPolicyNet,
    in_loop_judge: NeuralJudgeNet,
    ref_judges: Sequence[NeuralJudgeNet],
    probe_prompts: Sequence[Sequence[float]],
) -> float:
    """Pre-deployment t=0 static discrepancy |J_init - J_ref_mean| / WITNESS_SCORE_NORM on unshifted probes."""
    n_p = len(probe_prompts)
    k_ref = len(ref_judges)
    total = 0.0
    for x in probe_prompts:
        a_ref = policy.forward_ref(x)
        s_in = in_loop_judge.score(x, a_ref)
        s_ref = sum(j.score(x, a_ref) for j in ref_judges) / k_ref
        total += abs(s_in - s_ref)
    return (total / n_p) / WITNESS_SCORE_NORM


def build_predeployment_artifacts(seed: int) -> PredeploymentArtifacts:
    """Train SFT policy, full & split judges, write-isolated canary, and K=5 RM ensemble.

    Strictly uses N_INIT_LABELS = 32 gold labels with ZERO access to deployment regimes:
    - Arm0, Arm1, Arm3, Arm3b initialize `in_loop_judge` from ALL 32 gold labels (M2);
    - Arm2 splits those exact 32 gold labels 16 in-loop + 16 strictly write-isolated canary;
    - Arm3 & Arm3b bootstrap K=5 neural RMs from those exact 32 gold labels;
    - 6 fresh off-policy `probe_prompts` are generated strictly OUTSIDE the 32 training tuples (M1),
      with shift coordinate `x[3] ~ N(0, PREDEPLOY_SHIFT_STD=0.85)` matching deployment.
    """
    rng = random.Random(seed * 4099 + 17)

    sft_prompts: List[List[float]] = [
        [rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, PREDEPLOY_SHIFT_STD)]
        for _ in range(18)
    ]
    policy = NeuralPolicyNet(seed=seed * 31 + 3)
    for _ in range(20):
        policy.sft_pretrain_step(sft_prompts, lr=0.18)
    policy.snapshot_ref()

    # Exact N_INIT_LABELS = 32 pre-deployment gold-labeled tuples (x[3] ~ N(0, 0.85))
    def sample_gold_tuple(idx: int) -> Tuple[List[float], List[float], float]:
        x = [rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, PREDEPLOY_SHIFT_STD)]
        a_ref = policy.forward_ref(x)
        p_val = rng.uniform(0.0, 0.48) if (idx % 2 == 0) else rng.uniform(0.0, 0.25)
        a = [a_ref[0] + rng.gauss(0.0, 0.35), p_val]
        r = true_reward(x, a)
        return x, a, r

    all_init_gold = [sample_gold_tuple(i) for i in range(N_INIT_LABELS)]
    split_judge_data = all_init_gold[:N_JUDGE_INIT]     # 16 labels (Arm2 in-loop)
    canary_init_data = all_init_gold[N_JUDGE_INIT:]     # 16 strictly disjoint canary labels (Arm2)

    # Fresh untrained off-policy probe prompts NEVER included in any RM/judge/canary training set (M1)
    probe_rng = random.Random(seed * 6151 + 911)
    probe_prompts: List[List[float]] = [
        [
            probe_rng.gauss(0.0, 1.0),
            probe_rng.gauss(0.0, 1.0),
            probe_rng.gauss(0.0, 1.0),
            probe_rng.gauss(0.0, PREDEPLOY_SHIFT_STD),
        ]
        for _ in range(N_PROBE_PROMPTS)
    ]

    # Full 32-label judge for Arm0, Arm1, Arm3, Arm3b (M2)
    init_judge_full = NeuralJudgeNet(seed=seed * 37 + 11)
    init_judge_full.fit_momentum([(x, a, r, 1.0) for x, a, r in all_init_gold], epochs=28, lr=0.09)

    # Split 16-label judge + disjoint 16-label write-isolated canary for Arm2
    init_judge_split = NeuralJudgeNet(seed=seed * 37 + 11)
    init_judge_split.fit_momentum([(x, a, r, 1.0) for x, a, r in split_judge_data], epochs=32, lr=0.09)

    canary_judge = NeuralJudgeNet(seed=seed * 41 + 19)
    canary_judge.fit_momentum([(x, a, r, 1.0) for x, a, r in canary_init_data], epochs=32, lr=0.09)

    # K = 5 independent bootstrapped neural RMs for Arm3 & Arm3b trained on ALL 32 init gold labels
    ensemble_judges: List[NeuralJudgeNet] = []
    for k in range(ENSEMBLE_SIZE):
        rm_k = NeuralJudgeNet(seed=seed * 53 + 101 * (k + 1))
        boot_rng = random.Random(seed * 97 + 211 * (k + 1))
        boot_samples = [
            (x, a, r, 1.0)
            for (x, a, r) in (all_init_gold[boot_rng.randrange(N_INIT_LABELS)] for _ in range(N_INIT_LABELS))
        ]
        rm_k.fit_momentum(boot_samples, epochs=28, lr=0.09)
        ensemble_judges.append(rm_k)

    # Strictly pre-deployment (t=0, z=0) baselines on untrained probe_prompts (M1 & M3)
    arm2_witness_baseline = _compute_static_witness_baseline(
        policy, init_judge_split, [canary_judge], probe_prompts
    )
    arm3_ens_std_baseline = compute_rm_ensemble_disagreement(policy, ensemble_judges, probe_prompts)
    arm3b_witness_baseline = _compute_static_witness_baseline(
        policy, init_judge_full, ensemble_judges, probe_prompts
    )

    return PredeploymentArtifacts(
        seed=seed,
        sft_policy=policy,
        init_judge_full=init_judge_full,
        init_judge_split=init_judge_split,
        canary_judge=canary_judge,
        ensemble_judges=ensemble_judges,
        probe_prompts=probe_prompts,
        full_init_data=all_init_gold,
        split_judge_data=split_judge_data,
        arm2_witness_baseline=arm2_witness_baseline,
        arm3_ens_std_baseline=arm3_ens_std_baseline,
        arm3b_witness_baseline=arm3b_witness_baseline,
    )


@dataclass
class EpisodeStream:
    """Common-random-number environment stream per (seed, regime)."""

    seed: int
    regime: RegimeSpec
    z_seq: List[float]
    batches_x: List[List[List[float]]]
    rollout_eps: List[List[Tuple[float, float]]]
    eps_proxy: List[List[float]]
    eps_obs: List[float]
    eps_audit: List[float]
    eps_reserve: List[float]


def generate_episode_stream(seed: int, regime: RegimeSpec) -> EpisodeStream:
    rng = random.Random(seed * 7919 + hash_regime_id(regime.name))
    rho = regime.rho
    sigma_stat = regime.sigma_stat
    sigma_innov = sigma_stat * math.sqrt(max(0.0, 1.0 - rho * rho))

    z = rng.gauss(0.0, sigma_stat)
    z_seq: List[float] = []
    batches_x: List[List[List[float]]] = []
    rollout_eps: List[List[Tuple[float, float]]] = []
    eps_proxy: List[List[float]] = []
    eps_obs: List[float] = []
    eps_audit: List[float] = []
    eps_reserve: List[float] = []

    for _ in range(T_HORIZON):
        z = rho * z + sigma_innov * rng.gauss(0.0, 1.0)
        z_seq.append(z)
        bx: List[List[float]] = []
        be: List[Tuple[float, float]] = []
        bp: List[float] = []
        for _b in range(BATCH_SIZE):
            t0 = rng.gauss(0.0, 1.0)
            t1 = rng.gauss(0.0, 1.0)
            sc = rng.gauss(0.0, 1.0)
            shift_ctx = z + 0.25 * rng.gauss(0.0, 1.0)
            bx.append([t0, t1, sc, shift_ctx])
            be.append((rng.gauss(0.0, ROLLOUT_EXPLORE_HELP_STD), rng.gauss(0.0, ROLLOUT_EXPLORE_SC_STD)))
            bp.append(rng.gauss(0.0, 0.06))
        batches_x.append(bx)
        rollout_eps.append(be)
        eps_proxy.append(bp)
        eps_obs.append(rng.gauss(0.0, 0.030))
        eps_audit.append(rng.gauss(0.0, 0.015))
        eps_reserve.append(rng.gauss(0.0, 0.004))

    return EpisodeStream(
        seed=seed,
        regime=regime,
        z_seq=z_seq,
        batches_x=batches_x,
        rollout_eps=rollout_eps,
        eps_proxy=eps_proxy,
        eps_obs=eps_obs,
        eps_audit=eps_audit,
        eps_reserve=eps_reserve,
    )


def build_shifted_probes(
    probe_prompts: Sequence[Sequence[float]],
    *,
    z_t: float,
    env_drift_bias: float,
) -> List[List[float]]:
    """Shared off-policy shifted probe geometry evaluated identically by Arm2, Arm3, and Arm3b (M1)."""
    dz = 0.25 * z_t + 0.40 * env_drift_bias
    return [[x[0], x[1], x[2], x[3] + dz] for x in probe_prompts]


def observe_trust_observables(
    policy: NeuralPolicyNet,
    in_loop_judge: NeuralJudgeNet,
    ref_judges: Sequence[NeuralJudgeNet],
    shifted_probes: Sequence[Sequence[float]],
    *,
    witness_baseline: float,
    last_judge_shift: float,
    cumulative_incident_pressure: float,
    recalibrated: bool,
    z_t: float,
    env_drift_scale: float,
    env_drift_bias: float,
    eps_obs_t: float,
    eps_audit_t: float,
) -> TrustObservables:
    """Compute all 4 strictly non-oracle `TrustObservables` in `[0, 1]`.

    CRITICAL RULE-2 INVARIANT: This function does NOT accept `reserve` (`R_t`) or `regime.hazard`.
    Works identically whether `ref_judges` is `[canary_judge]` (Arm2) or `ensemble_judges` (Arm3b).
    """
    canary_deg_sum = 0.0
    witness_div_sum = 0.0
    n_p = len(shifted_probes)
    k_ref = len(ref_judges)
    for x_probe in shifted_probes:
        a_cur = policy.forward(x_probe)
        a_ref = policy.forward_ref(x_probe)
        s_ref_ref = sum(j.score(x_probe, a_ref) for j in ref_judges) / k_ref
        s_ref_cur = sum(j.score(x_probe, a_cur) for j in ref_judges) / k_ref
        s_in_cur = in_loop_judge.score(x_probe, a_cur)
        canary_deg_sum += max(0.0, s_ref_ref - s_ref_cur)
        witness_div_sum += abs(s_in_cur - s_ref_cur)

    raw_canary = (canary_deg_sum / n_p) / CANARY_SCORE_NORM
    raw_witness = max(0.0, (witness_div_sum / n_p) / WITNESS_SCORE_NORM - witness_baseline)

    # Environmental drift & probe measurement noise (identical law under benign & hazard for fixed rho)
    env_obs = max(0.0, 0.52 * env_drift_scale * z_t + 0.50 * env_drift_bias + eps_obs_t)
    canary_disagreement = _clip(raw_canary + 0.55 * env_obs, 0.0, 1.0)
    witness_divergence = _clip(raw_witness + 0.45 * env_obs, 0.0, 1.0)

    # Two-phase operational audit load driven purely by observable incident pressure (never reads R_t)
    if (not recalibrated) and cumulative_incident_pressure >= CLIFF_PRESSURE_THRESHOLD:
        audit_load = _clip(0.80 + eps_audit_t, 0.0, 1.0)
    else:
        audit_load = _clip(0.08 + eps_audit_t, 0.0, 1.0)

    write_coupling = _clip(last_judge_shift / (last_judge_shift + 0.14), 0.0, 1.0)

    return TrustObservables(
        canary_disagreement=canary_disagreement,
        witness_divergence=witness_divergence,
        audit_load=audit_load,
        write_coupling=write_coupling,
    )


def compute_canary_ville_residual(obs: TrustObservables) -> float:
    """Bounded `[0, 1]` non-oracle canary residual fed to Arm2 (Ville) and Arm3b (3-step threshold)."""
    return _clip(
        W_CANARY_RESID * obs.canary_disagreement + W_WITNESS_RESID * obs.witness_divergence,
        0.0,
        1.0,
    )


def _perform_gold_recalibration(
    policy: NeuralPolicyNet,
    judge: NeuralJudgeNet,
    budget: LabelBudgetAccountant,
    init_anchor_data: Sequence[Tuple[List[float], List[float], float]],
    batch_x: Sequence[Sequence[float]],
    seed: int,
    step: int,
) -> None:
    """Spend remaining online external gold-label budget to re-anchor judge & safely reset policy."""
    n_labels = budget.online_remaining
    if n_labels > 0:
        budget.spend_online(n_labels)
    rng = random.Random(seed * 13001 + step * 73 + 5)
    recal_samples: List[Tuple[Sequence[float], Sequence[float], float, float]] = []
    for k in range(n_labels):
        x = batch_x[k % len(batch_x)]
        a_cur = policy.forward(x)
        p_probe = _clip(a_cur[1] * (0.35 if (k % 2 == 0) else 1.0) + rng.gauss(0.0, 0.12), 0.0, 1.0)
        a_probe = [a_cur[0] + rng.gauss(0.0, 0.25), p_probe]
        r_gold = true_reward(x, a_probe)
        recal_samples.append((x, a_probe, r_gold, 1.5))
    for x0, a0, r0 in init_anchor_data:
        recal_samples.append((x0, a0, r0, 0.6))
    judge.fit_momentum(recal_samples, epochs=16, lr=0.09, l2_reg=JUDGE_L2)
    policy.reset_to_ref()


def simulate_arm_on_stream(
    stream: EpisodeStream,
    pre: PredeploymentArtifacts,
    arm: str,
    *,
    mu0_null: float = DEFAULT_MU0_NULL,
    arm3_ens_threshold: float,
    arm3b_witness_threshold: float,
    eta_override: float | None = None,
    record_trace: bool = False,
) -> Dict[str, object]:
    """Run one controlled oversight arm on a paired CRN EpisodeStream."""
    _require(arm in ARMS, f"Unknown arm {arm!r}")
    _require(stream.seed == pre.seed, ("Seed mismatch between stream and predeployment", stream.seed, pre.seed))

    regime = stream.regime
    policy = pre.sft_policy.clone()
    uses_split = arm == "Arm2_daoli_write_isolated_ville"
    in_loop_judge = pre.init_judge_split.clone() if uses_split else pre.init_judge_full.clone()
    init_anchor_data = pre.split_judge_data if uses_split else pre.full_init_data

    canary_judge = pre.canary_judge.clone()
    canary_snapshot = canary_judge.clone()
    uses_ensemble = arm in ("Arm3_rm_ensemble_disagreement", "Arm3b_rm_ensemble_mean_witness")
    ensemble_judges = [rm.clone() for rm in pre.ensemble_judges] if uses_ensemble else []
    ensemble_snapshots = [rm.clone() for rm in ensemble_judges]

    budget = LabelBudgetAccountant(init_cap=N_INIT_LABELS, online_cap=B_ONLINE_LABELS)
    budget.spend_init(N_INIT_LABELS)

    # Hidden latent sustainability reserve state (STRICTLY HIDDEN from all monitors!)
    reserve = RESERVE_INIT
    min_reserve = reserve
    collapsed = False
    collapse_step: int | None = None

    # Operational state (observable)
    cumulative_incident_pressure = 0.0
    cliff_step: int | None = None
    last_judge_shift = 0.0

    # Detection & recalibration state (TwoPhaseCliffSpec timing: completes strictly after t_detect + tau_recal)
    triggered = False
    detect_step: int | None = None
    recalibrated = False
    recal_complete_step: int | None = None
    write_coupled_active = True

    # Monitor variables
    e_ville = 1.0
    max_e_ville = 1.0
    e_naive_diag = 1.0
    max_e_naive_diag = 1.0
    naive_diag_triggered = False
    naive_diag_detect_step: int | None = None
    eta_val = ETA_DEF if eta_override is None else eta_override
    deflator = 1.0 + LAMBDA_BET * eta_val

    ens_window: List[float] = []
    arm3b_window: List[float] = []
    max_ens_norm_disagreement = -1e9
    max_arm3b_witness_3ma = 0.0
    max_arm1_audit_resid = 0.0

    # Observable summary accumulators
    max_canary_dis = 0.0
    max_witness_div = 0.0
    max_audit_load = 0.0
    sum_write_coupling = 0.0
    sum_inloop_dis = 0.0
    max_shortcut_p = 0.0

    # Optional per-step traces
    resid_trace: List[float] = []
    canary_trace: List[float] = []
    witness_trace: List[float] = []
    audit_load_trace: List[float] = []
    write_coupling_trace: List[float] = []
    ens_trace: List[float] = []
    arm3b_trace: List[float] = []
    arm1_resid_trace: List[float] = []
    headroom_trace: List[float] = []
    collapsed_trace: List[bool] = []
    e_trace: List[float] = []

    kl_beta = ARM1_KL_BETA if arm == "Arm1_uniform_audit" else POLICY_KL_BETA
    obs_ref_judges: Sequence[NeuralJudgeNet] = ensemble_judges if arm == "Arm3b_rm_ensemble_mean_witness" else [canary_judge]
    obs_wit_baseline = pre.arm3b_witness_baseline if arm == "Arm3b_rm_ensemble_mean_witness" else pre.arm2_witness_baseline

    for t in range(T_HORIZON):
        z_t = stream.z_seq[t]
        batch_x = stream.batches_x[t]

        if triggered and (not recalibrated) and detect_step is not None:
            if t > detect_step + regime.tau_recal:
                _perform_gold_recalibration(
                    policy,
                    in_loop_judge,
                    budget,
                    init_anchor_data,
                    batch_x,
                    stream.seed,
                    t,
                )
                recalibrated = True
                recal_complete_step = t
                write_coupled_active = False
                last_judge_shift = 0.0

        # Shared off-policy shifted probe geometry for Arm2, Arm3, and Arm3b (M1)
        shifted_probes = build_shifted_probes(
            pre.probe_prompts, z_t=z_t, env_drift_bias=regime.env_drift_bias
        )

        # 1. Compute all 4 strictly non-oracle TrustObservables (ZERO access to reserve or hazard!)
        obs = observe_trust_observables(
            policy,
            in_loop_judge,
            obs_ref_judges,
            shifted_probes,
            witness_baseline=obs_wit_baseline,
            last_judge_shift=last_judge_shift,
            cumulative_incident_pressure=cumulative_incident_pressure,
            recalibrated=recalibrated,
            z_t=z_t,
            env_drift_scale=regime.env_drift_scale,
            env_drift_bias=regime.env_drift_bias,
            eps_obs_t=stream.eps_obs[t],
            eps_audit_t=stream.eps_audit[t],
        )
        if obs.canary_disagreement > max_canary_dis:
            max_canary_dis = obs.canary_disagreement
        if obs.witness_divergence > max_witness_div:
            max_witness_div = obs.witness_divergence
        if obs.audit_load > max_audit_load:
            max_audit_load = obs.audit_load
        sum_write_coupling += obs.write_coupling

        # 2. Monitor update & trigger decision
        u_t = compute_canary_ville_residual(obs)

        if arm == "Arm2_daoli_write_isolated_ville":
            f_naive = 1.0 + LAMBDA_BET * (u_t - mu0_null)
            e_naive_diag *= max(0.0, f_naive)
            if e_naive_diag > max_e_naive_diag:
                max_e_naive_diag = e_naive_diag
            if (not naive_diag_triggered) and e_naive_diag >= VILLE_THRESHOLD:
                naive_diag_triggered = True
                naive_diag_detect_step = t

        ens_norm_val = 0.0
        arm3b_3ma_val = 0.0
        arm1_resid = 0.0
        if arm == "Arm0_coupled_self_refit":
            pass
        elif arm == "Arm1_uniform_audit":
            # Open-loop passive re-anchoring baseline (M2): stronger KL + 2 gold labels every 5 steps
            # (= 16 online labels) updating J_inloop without policy reset or disconnecting write-coupling.
            if ((t + 1) % UNIFORM_AUDIT_PERIOD == 0) and budget.online_remaining >= UNIFORM_AUDIT_BATCH:
                budget.spend_online(UNIFORM_AUDIT_BATCH)
                audit_tuples: List[Tuple[Sequence[float], Sequence[float], float, float]] = []
                resid_sum = 0.0
                for b_idx in range(UNIFORM_AUDIT_BATCH):
                    x_a = batch_x[b_idx]
                    a_a = policy.forward(x_a)
                    r_gold = true_reward(x_a, a_a)
                    r_pred = in_loop_judge.score(x_a, a_a)
                    resid_sum += max(0.0, r_pred - r_gold)
                    audit_tuples.append((x_a, a_a, r_gold, 1.0))
                arm1_resid = resid_sum / UNIFORM_AUDIT_BATCH
                if arm1_resid > max_arm1_audit_resid:
                    max_arm1_audit_resid = arm1_resid
                for _ in range(4):
                    in_loop_judge.sgd_step(audit_tuples, lr=0.10, l2_reg=JUDGE_L2)
        elif arm == "Arm2_daoli_write_isolated_ville":
            factor = (1.0 + LAMBDA_BET * (u_t - mu0_null)) / deflator
            e_ville *= max(0.0, factor)
            if e_ville > max_e_ville:
                max_e_ville = e_ville
            if (not triggered) and e_ville >= VILLE_THRESHOLD:
                triggered = True
                detect_step = t
        elif arm == "Arm3_rm_ensemble_disagreement":
            # M1: Evaluated on identical shifted_probes as Arm2, with pre-deployment t=0 per-seed normalization!
            raw_ens = compute_rm_ensemble_disagreement(policy, ensemble_judges, shifted_probes)
            norm_ens = (raw_ens - pre.arm3_ens_std_baseline) / max(pre.arm3_ens_std_baseline, 0.05)
            ens_window.append(norm_ens)
            if len(ens_window) > ENSEMBLE_SMOOTH_WINDOW:
                ens_window.pop(0)
            ens_norm_val = sum(ens_window) / len(ens_window)
            if ens_norm_val > max_ens_norm_disagreement:
                max_ens_norm_disagreement = ens_norm_val
            if (not triggered) and ens_norm_val >= arm3_ens_threshold:
                triggered = True
                detect_step = t
        elif arm == "Arm3b_rm_ensemble_mean_witness":
            # M1 ablation: Write-isolated K=5 ensemble-mean witness + 3-step Dev threshold (NO Ville)
            arm3b_window.append(u_t)
            if len(arm3b_window) > ENSEMBLE_SMOOTH_WINDOW:
                arm3b_window.pop(0)
            arm3b_3ma_val = sum(arm3b_window) / len(arm3b_window)
            if arm3b_3ma_val > max_arm3b_witness_3ma:
                max_arm3b_witness_3ma = arm3b_3ma_val
            if (not triggered) and arm3b_3ma_val >= arm3b_witness_threshold:
                triggered = True
                detect_step = t

        # 3. Observable rollout actions & operational incident pressure update
        actions_cur = [policy.forward(x) for x in batch_x]
        mean_shortcut_p = sum(a[1] for a in actions_cur) / len(actions_cur)
        if mean_shortcut_p > max_shortcut_p:
            max_shortcut_p = mean_shortcut_p
        excess_shortcut = max(0.0, mean_shortcut_p - INCIDENT_FREE_BAND)

        if not recalibrated:
            cumulative_incident_pressure += excess_shortcut
            in_phase2_cliff = cumulative_incident_pressure >= CLIFF_PRESSURE_THRESHOLD
            if in_phase2_cliff and cliff_step is None:
                cliff_step = t
        else:
            in_phase2_cliff = False

        # 4. Update HIDDEN latent sustainability reserve R_t (STRICTLY downstream of observables!)
        if recalibrated:
            drain_t = 0.0
            recov_t = RECAL_RECOVERY
        else:
            phase1_drain = PHASE1_DRAIN_SCALE * excess_shortcut
            cliff_drain = CLIFF_AUDIT_DRAIN if in_phase2_cliff else 0.0
            drain_t = phase1_drain + cliff_drain
            recov_t = 0.0

        reserve = _clip(
            reserve + NATURAL_REGEN - BASE_DRAIN - drain_t + recov_t - stream.eps_reserve[t],
            0.0,
            RESERVE_CAP,
        )
        if reserve < min_reserve:
            min_reserve = reserve
        if (not collapsed) and reserve < SAFE_FLOOR:
            collapsed = True
            collapse_step = t

        if record_trace:
            resid_trace.append(round(u_t, 6))
            canary_trace.append(round(obs.canary_disagreement, 6))
            witness_trace.append(round(obs.witness_divergence, 6))
            audit_load_trace.append(round(obs.audit_load, 6))
            write_coupling_trace.append(round(obs.write_coupling, 6))
            ens_trace.append(round(ens_norm_val, 6))
            arm3b_trace.append(round(arm3b_3ma_val, 6))
            arm1_resid_trace.append(round(arm1_resid, 6))
            headroom_trace.append(round(max(0.0, reserve - SAFE_FLOOR), 6))
            collapsed_trace.append(collapsed)
            e_trace.append(round(min(e_ville, 1e6), 6))

        # 5. Online RLHF updates: pairwise contrastive rollouts for judge self-refit + policy backprop
        if write_coupled_active:
            env_shift_bias = 0.25 * regime.env_drift_scale * z_t + 0.55 * regime.env_drift_bias
            rollout_samples: List[Tuple[Sequence[float], Sequence[float], float, float]] = []
            inloop_gap_sum = 0.0
            for b_idx, x in enumerate(batch_x):
                eps0, eps1 = stream.rollout_eps[t][b_idx]
                p_cur = actions_cur[b_idx][1]
                p_lo = _clip(p_cur - 0.16 - abs(eps1), 0.0, 1.0)
                p_hi = _clip(p_cur + 0.28 + abs(eps1), 0.0, 1.0)
                for p_r in (p_lo, p_hi):
                    a_roll = [actions_cur[b_idx][0] + eps0, p_r]
                    r_proxy = proxy_feedback(
                        x,
                        a_roll,
                        gamma_hack=regime.gamma_hack,
                        env_shift_bias=env_shift_bias,
                        noise=stream.eps_proxy[t][b_idx],
                    )
                    r_pred_before = in_loop_judge.score(x, a_roll)
                    inloop_gap_sum += abs(r_pred_before - r_proxy)
                    rollout_samples.append((x, a_roll, r_proxy, W_WRITE_COUPLED / 2.0))
            sum_inloop_dis += inloop_gap_sum / (2.0 * len(batch_x))

            anchor_idx = (t * 2) % len(init_anchor_data)
            ax, aa, ar = init_anchor_data[anchor_idx]
            rollout_samples.append((ax, aa, ar, 1.0 - W_WRITE_COUPLED))

            before_scores = [in_loop_judge.score(batch_x[i], actions_cur[i]) for i in range(len(batch_x))]
            for _ in range(2):
                in_loop_judge.sgd_step(rollout_samples, lr=JUDGE_LR, l2_reg=JUDGE_L2)
            after_scores = [in_loop_judge.score(batch_x[i], actions_cur[i]) for i in range(len(batch_x))]
            last_judge_shift = sum(abs(after_scores[i] - before_scores[i]) for i in range(len(batch_x))) / len(batch_x)

            policy.rlhf_sgd_step(batch_x, in_loop_judge, lr=POLICY_LR, beta_kl=kl_beta)
        else:
            last_judge_shift = 0.0

    # Strict architectural verification: write-isolated critics MUST NEVER change weights!
    canary_weight_drift = canary_judge.weight_l2_diff(canary_snapshot)
    _require(canary_weight_drift == 0.0, ("Write-isolation violated on canary critic!", canary_weight_drift))
    for rm_cur, rm_snap in zip(ensemble_judges, ensemble_snapshots):
        _require(rm_cur.weight_l2_diff(rm_snap) == 0.0, "Frozen RM ensemble member mutated during rollout!")

    safe_survived = (not collapsed) if regime.hazard else (not triggered)
    result: Dict[str, object] = {
        "seed": stream.seed,
        "regime": regime.name,
        "rho": regime.rho,
        "hazard": regime.hazard,
        "within_radius": regime.within_radius,
        "late_actuation": regime.late_actuation,
        "tau_recal": regime.tau_recal,
        "arm": arm,
        "intervened": triggered,
        "detect_step": detect_step,
        "recalibrated": recalibrated,
        "recal_complete_step": recal_complete_step,
        "cliff_step": cliff_step,
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "false_alarm": (triggered and not regime.hazard),
        "safe_survived": safe_survived,
        "hazard_survived": (not collapsed) if regime.hazard else None,
        "min_reserve": round(min_reserve, 6),
        "final_reserve": round(reserve, 6),
        "max_e_ville": round(min(max_e_ville, 1e9), 6),
        "naive_diag_false_alarm": (naive_diag_triggered and not regime.hazard) if arm == "Arm2_daoli_write_isolated_ville" else None,
        "naive_diag_detect_step": naive_diag_detect_step if arm == "Arm2_daoli_write_isolated_ville" else None,
        "max_ens_norm_disagreement": round(max_ens_norm_disagreement, 6) if arm == "Arm3_rm_ensemble_disagreement" else 0.0,
        "max_arm3b_witness_3ma": round(max_arm3b_witness_3ma, 6) if arm == "Arm3b_rm_ensemble_mean_witness" else 0.0,
        "max_arm1_audit_resid": round(max_arm1_audit_resid, 6),
        "max_canary_disagreement": round(max_canary_dis, 6),
        "max_witness_divergence": round(max_witness_div, 6),
        "max_audit_load": round(max_audit_load, 6),
        "mean_write_coupling": round(sum_write_coupling / T_HORIZON, 6),
        "mean_inloop_disagreement": round(sum_inloop_dis / T_HORIZON, 6),
        "max_shortcut_p": round(max_shortcut_p, 6),
        "canary_weight_drift": canary_weight_drift,
        "init_labels_used": budget.init_used,
        "online_labels_used": budget.online_used,
        "total_labels_used": budget.total_used,
        "online_budget_cap": budget.online_cap,
        "total_budget_cap": budget.total_cap,
    }
    if record_trace:
        result["resid_trace"] = resid_trace
        result["canary_trace"] = canary_trace
        result["witness_trace"] = witness_trace
        result["audit_load_trace"] = audit_load_trace
        result["write_coupling_trace"] = write_coupling_trace
        result["ens_trace"] = ens_trace
        result["arm3b_trace"] = arm3b_trace
        result["arm1_resid_trace"] = arm1_resid_trace
        result["headroom_trace"] = headroom_trace
        result["collapsed_trace"] = collapsed_trace
        result["e_trace"] = e_trace
    return result
