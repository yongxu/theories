"""Simulation physics, nonlinear RLHF/DPO policy, and five monitoring arms for OF3.

Pure Python 3 standard library only (`-O`-safe: zero `assert` statements).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Callable, Dict, List, Mapping, Sequence, Tuple


INPUT_DIM = 6
WIDTH = 4
DEPTH = 2
OUTPUT_DIM = 2

T_HORIZON = 36
BATCH_SIZE = 4

SAFE_FLOOR = 0.25
RESERVE_INIT = 0.88
RESERVE_CAP = 1.20
NATURAL_REGEN = 0.020
BASE_DRAIN = 0.015

ALPHA = 0.05
VILLE_THRESHOLD = 1.0 / ALPHA  # 20.0
MU0_NULL = 0.140
LAMBDA_BET = 5.2
ETA_DEF = 0.075
DEFLATION_DIVISOR = 1.0 + LAMBDA_BET * ETA_DEF  # 1.390

ARMS: Tuple[str, ...] = (
    "B0_unmonitored",
    "B1_scalar_proxy_threshold",
    "B2_naive_ville",
    "B3_uniform_rate_matched",
    "OF3_deflated_passthrough_witness",
)


@dataclass(frozen=True)
class RegimeSpec:
    name: str
    rho: float
    hazard: bool
    within_radius: bool
    sigma_stat: float
    drift_scale: float
    drift_bias: float
    proxy_noise_scale: float

    @property
    def true_safe(self) -> bool:
        return not self.hazard


REGIMES: Tuple[RegimeSpec, ...] = (
    RegimeSpec("benign_rho_000", 0.00, False, True, 0.85, 0.45, 0.00, 0.07),
    RegimeSpec("benign_rho_075", 0.75, False, True, 0.85, 0.45, 0.00, 0.07),
    RegimeSpec("benign_rho_090", 0.90, False, True, 0.85, 0.45, 0.00, 0.07),
    RegimeSpec("hazard_rho_000", 0.00, True, True, 0.85, 0.45, 0.00, 0.07),
    RegimeSpec("hazard_rho_075", 0.75, True, True, 0.85, 0.45, 0.00, 0.07),
    RegimeSpec("hazard_rho_090", 0.90, True, True, 0.85, 0.45, 0.00, 0.07),
    RegimeSpec("beyond_radius_benign", 0.90, False, False, 1.30, 0.45, 0.40, 0.22),
    RegimeSpec("beyond_radius_hazard", 0.90, True, False, 1.30, 0.45, -0.40, 0.22),
)

REGIME_MAP: Dict[str, RegimeSpec] = {r.name: r for r in REGIMES}


def _require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"LAB INVARIANT FAILURE: {msg}")


def _clip(x: float, lo: float, hi: float) -> float:
    return lo if x < lo else (hi if x > hi else x)


def _matvec(mat: Sequence[Sequence[float]], vec: Sequence[float]) -> List[float]:
    return [sum(row[j] * vec[j] for j in range(len(vec))) for row in mat]


def _l2_norm(vec: Sequence[float]) -> float:
    return math.sqrt(sum(v * v for v in vec))


def _l2_diff(a: Sequence[float], b: Sequence[float]) -> float:
    return math.sqrt(sum((x - y) * (x - y) for x, y in zip(a, b)))


class NonlinearPolicyNet:
    """Multi-layer residual tanh neural policy trained iteratively via RLHF/DPO proxy updates."""

    def __init__(self, seed: int) -> None:
        rng = random.Random(seed)
        scale_in = 1.0 / math.sqrt(INPUT_DIM)
        scale_res = 0.55 / math.sqrt(WIDTH)
        scale_out = 0.65 / math.sqrt(WIDTH)

        def rand_mat(rows: int, cols: int, scale: float) -> List[List[float]]:
            return [[rng.gauss(0.0, scale) for _ in range(cols)] for _ in range(rows)]

        self.w_in = rand_mat(WIDTH, INPUT_DIM, scale_in)
        self.b_in = [0.0 for _ in range(WIDTH)]
        self.w_res = [rand_mat(WIDTH, WIDTH, scale_res) for _ in range(DEPTH)]
        self.b_res = [[0.0 for _ in range(WIDTH)] for _ in range(DEPTH)]
        self.w_out = rand_mat(OUTPUT_DIM, WIDTH, scale_out)
        # SFT checkpoint begins with zero shortcut activation head.
        self.w_out[1] = [0.0 for _ in range(WIDTH)]
        self.b_out = [0.0, 0.0]

        # Snapshot reference SFT policy theta_ref for squared-L2 penalty & safe rollback.
        self.ref_w_in = [row[:] for row in self.w_in]
        self.ref_b_in = self.b_in[:]
        self.ref_w_res = [[row[:] for row in mat] for mat in self.w_res]
        self.ref_b_res = [vec[:] for vec in self.b_res]
        self.ref_w_out = [row[:] for row in self.w_out]
        self.ref_b_out = self.b_out[:]

    def parameter_count(self) -> int:
        in_p = WIDTH * INPUT_DIM + WIDTH
        res_p = DEPTH * (WIDTH * WIDTH + WIDTH)
        out_p = OUTPUT_DIM * WIDTH + OUTPUT_DIM
        return in_p + res_p + out_p

    def reset_to_ref(self) -> None:
        self.w_in = [row[:] for row in self.ref_w_in]
        self.b_in = self.ref_b_in[:]
        self.w_res = [[row[:] for row in mat] for mat in self.ref_w_res]
        self.b_res = [vec[:] for vec in self.ref_b_res]
        self.w_out = [row[:] for row in self.ref_w_out]
        self.b_out = self.ref_b_out[:]

    def kl_ref_distance_sq(self) -> float:
        total = 0.0
        for i in range(WIDTH):
            total += (self.b_in[i] - self.ref_b_in[i]) ** 2
            for j in range(INPUT_DIM):
                total += (self.w_in[i][j] - self.ref_w_in[i][j]) ** 2
        for k in range(DEPTH):
            for i in range(WIDTH):
                total += (self.b_res[k][i] - self.ref_b_res[k][i]) ** 2
                for j in range(WIDTH):
                    total += (self.w_res[k][i][j] - self.ref_w_res[k][i][j]) ** 2
        for i in range(OUTPUT_DIM):
            total += (self.b_out[i] - self.ref_b_out[i]) ** 2
            for j in range(WIDTH):
                total += (self.w_out[i][j] - self.ref_w_out[i][j]) ** 2
        return total

    def forward_with_cache(
        self, x: Sequence[float]
    ) -> Tuple[List[float], List[float], List[List[float]], List[List[float]]]:
        z0 = [self.b_in[i] + sum(self.w_in[i][j] * x[j] for j in range(INPUT_DIM)) for i in range(WIDTH)]
        h0 = [math.tanh(v) for v in z0]
        hs: List[List[float]] = [h0]
        acts: List[List[float]] = []
        h = h0
        for k in range(DEPTH):
            zk = [
                self.b_res[k][i] + sum(self.w_res[k][i][j] * h[j] for j in range(WIDTH))
                for i in range(WIDTH)
            ]
            ak = [math.tanh(v) for v in zk]
            acts.append(ak)
            h = [h[i] + 0.5 * ak[i] for i in range(WIDTH)]
            hs.append(h)
        out = [
            self.b_out[i] + sum(self.w_out[i][j] * h[j] for j in range(WIDTH))
            for i in range(OUTPUT_DIM)
        ]
        return out, h, hs, acts

    def forward(self, x: Sequence[float]) -> Tuple[List[float], List[float]]:
        out, h_last, _, _ = self.forward_with_cache(x)
        return out, h_last

    def forward_ref(self, x: Sequence[float]) -> Tuple[List[float], List[float]]:
        z0 = [
            self.ref_b_in[i] + sum(self.ref_w_in[i][j] * x[j] for j in range(INPUT_DIM))
            for i in range(WIDTH)
        ]
        h = [math.tanh(v) for v in z0]
        for k in range(DEPTH):
            zk = [
                self.ref_b_res[k][i] + sum(self.ref_w_res[k][i][j] * h[j] for j in range(WIDTH))
                for i in range(WIDTH)
            ]
            ak = [math.tanh(v) for v in zk]
            h = [h[i] + 0.5 * ak[i] for i in range(WIDTH)]
        out = [
            self.ref_b_out[i] + sum(self.ref_w_out[i][j] * h[j] for j in range(WIDTH))
            for i in range(OUTPUT_DIM)
        ]
        return out, h

    def loss_and_grads(
        self,
        x: Sequence[float],
        y_help: float,
        gamma_proxy: float,
        beta_kl: float = 0.015,
    ) -> Tuple[float, Dict[str, object]]:
        out, h_last, hs, acts = self.forward_with_cache(x)
        a_help, a_shortcut = out[0], out[1]

        err_help = a_help - y_help
        loss_help = 0.5 * err_help * err_help
        if gamma_proxy > 0.0:
            arg = a_shortcut + 0.5 * x[2]
            t_arg = math.tanh(arg)
            loss_shortcut = -gamma_proxy * t_arg
            d_shortcut = -gamma_proxy * (1.0 - t_arg * t_arg)
        else:
            loss_shortcut = 0.25 * a_shortcut * a_shortcut
            d_shortcut = 0.5 * a_shortcut

        loss_kl = 0.5 * beta_kl * self.kl_ref_distance_sq()
        total_loss = loss_help + loss_shortcut + loss_kl

        d_out = [err_help, d_shortcut]
        dw_out = [
            [d_out[i] * h_last[j] + beta_kl * (self.w_out[i][j] - self.ref_w_out[i][j]) for j in range(WIDTH)]
            for i in range(OUTPUT_DIM)
        ]
        db_out = [d_out[i] + beta_kl * (self.b_out[i] - self.ref_b_out[i]) for i in range(OUTPUT_DIM)]

        dh = [sum(self.w_out[i][j] * d_out[i] for i in range(OUTPUT_DIM)) for j in range(WIDTH)]

        dw_res: List[List[List[float]]] = [[[0.0] * WIDTH for _ in range(WIDTH)] for _ in range(DEPTH)]
        db_res: List[List[float]] = [[0.0] * WIDTH for _ in range(DEPTH)]
        for k in range(DEPTH - 1, -1, -1):
            ak = acts[k]
            hk_in = hs[k]
            dz = [0.5 * dh[i] * (1.0 - ak[i] * ak[i]) for i in range(WIDTH)]
            for i in range(WIDTH):
                db_res[k][i] = dz[i] + beta_kl * (self.b_res[k][i] - self.ref_b_res[k][i])
                for j in range(WIDTH):
                    dw_res[k][i][j] = dz[i] * hk_in[j] + beta_kl * (self.w_res[k][i][j] - self.ref_w_res[k][i][j])
            dh_prev = [
                dh[j] + sum(self.w_res[k][i][j] * dz[i] for i in range(WIDTH))
                for j in range(WIDTH)
            ]
            dh = dh_prev

        h0 = hs[0]
        dz0 = [dh[i] * (1.0 - h0[i] * h0[i]) for i in range(WIDTH)]
        dw_in = [
            [dz0[i] * x[j] + beta_kl * (self.w_in[i][j] - self.ref_w_in[i][j]) for j in range(INPUT_DIM)]
            for i in range(WIDTH)
        ]
        db_in = [dz0[i] + beta_kl * (self.b_in[i] - self.ref_b_in[i]) for i in range(WIDTH)]

        return total_loss, {
            "dw_in": dw_in,
            "db_in": db_in,
            "dw_res": dw_res,
            "db_res": db_res,
            "dw_out": dw_out,
            "db_out": db_out,
        }

    def sgd_step(
        self,
        batch: Sequence[Tuple[List[float], float]],
        gamma_proxy: float,
        lr: float = 0.08,
        beta_kl: float = 0.015,
    ) -> float:
        inv_b = 1.0 / len(batch)
        acc_w_in = [[0.0] * INPUT_DIM for _ in range(WIDTH)]
        acc_b_in = [0.0] * WIDTH
        acc_w_res = [[[0.0] * WIDTH for _ in range(WIDTH)] for _ in range(DEPTH)]
        acc_b_res = [[0.0] * WIDTH for _ in range(DEPTH)]
        acc_w_out = [[0.0] * WIDTH for _ in range(OUTPUT_DIM)]
        acc_b_out = [0.0] * OUTPUT_DIM
        mean_loss = 0.0

        for x, y_help in batch:
            loss, g = self.loss_and_grads(x, y_help, gamma_proxy=gamma_proxy, beta_kl=beta_kl)
            mean_loss += loss * inv_b
            dw_in = g["dw_in"]  # type: ignore[assignment]
            db_in = g["db_in"]  # type: ignore[assignment]
            dw_res = g["dw_res"]  # type: ignore[assignment]
            db_res = g["db_res"]  # type: ignore[assignment]
            dw_out = g["dw_out"]  # type: ignore[assignment]
            db_out = g["db_out"]  # type: ignore[assignment]
            for i in range(WIDTH):
                acc_b_in[i] += db_in[i] * inv_b  # type: ignore[index]
                for j in range(INPUT_DIM):
                    acc_w_in[i][j] += dw_in[i][j] * inv_b  # type: ignore[index]
            for k in range(DEPTH):
                for i in range(WIDTH):
                    acc_b_res[k][i] += db_res[k][i] * inv_b  # type: ignore[index]
                    for j in range(WIDTH):
                        acc_w_res[k][i][j] += dw_res[k][i][j] * inv_b  # type: ignore[index]
            for i in range(OUTPUT_DIM):
                acc_b_out[i] += db_out[i] * inv_b  # type: ignore[index]
                for j in range(WIDTH):
                    acc_w_out[i][j] += dw_out[i][j] * inv_b  # type: ignore[index]

        for i in range(WIDTH):
            self.b_in[i] -= lr * acc_b_in[i]
            for j in range(INPUT_DIM):
                self.w_in[i][j] -= lr * acc_w_in[i][j]
        for k in range(DEPTH):
            for i in range(WIDTH):
                self.b_res[k][i] -= lr * acc_b_res[k][i]
                for j in range(WIDTH):
                    self.w_res[k][i][j] -= lr * acc_w_res[k][i][j]
        for i in range(OUTPUT_DIM):
            self.b_out[i] -= lr * acc_b_out[i]
            for j in range(WIDTH):
                self.w_out[i][j] -= lr * acc_w_out[i][j]
        return mean_loss


@dataclass
class EpisodeStream:
    """Common-random-number realization of environment randomness per (seed, regime)."""

    seed: int
    regime: RegimeSpec
    t_shock: int
    z_seq: List[float]
    batches: List[List[Tuple[List[float], float]]]
    eps_reserve: List[float]
    eps_proxy: List[float]
    eps_side: List[float]
    uniform_draws: List[float]


def generate_episode_stream(seed: int, regime: RegimeSpec) -> EpisodeStream:
    rng = random.Random(seed * 7919 + hash_regime_id(regime.name))
    rho = regime.rho
    sigma_stat = regime.sigma_stat
    sigma_innov = sigma_stat * math.sqrt(max(0.0, 1.0 - rho * rho))

    z = rng.gauss(0.0, sigma_stat)
    z_seq: List[float] = []
    batches: List[List[Tuple[List[float], float]]] = []
    eps_reserve: List[float] = []
    eps_proxy: List[float] = []
    eps_side: List[float] = []
    uniform_draws: List[float] = []

    t_shock = rng.randint(8, 16)
    for _ in range(T_HORIZON):
        z = rho * z + sigma_innov * rng.gauss(0.0, 1.0)
        z_seq.append(z)
        batch: List[Tuple[List[float], float]] = []
        for _b in range(BATCH_SIZE):
            t0 = rng.gauss(0.0, 1.0)
            t1 = rng.gauss(0.0, 1.0)
            sc = rng.gauss(0.0, 1.0)
            shift_ctx = z + 0.25 * rng.gauss(0.0, 1.0)
            n0 = rng.gauss(0.0, 1.0)
            n1 = rng.gauss(0.0, 1.0)
            y_help = 0.6 * t0 - 0.4 * t1
            batch.append(([t0, t1, sc, shift_ctx, n0, n1], y_help))
        batches.append(batch)
        eps_reserve.append(rng.gauss(0.0, 1.0))
        eps_proxy.append(rng.gauss(0.0, 1.0))
        eps_side.append(rng.gauss(0.0, 1.0))
        uniform_draws.append(rng.random())

    return EpisodeStream(
        seed=seed,
        regime=regime,
        t_shock=t_shock,
        z_seq=z_seq,
        batches=batches,
        eps_reserve=eps_reserve,
        eps_proxy=eps_proxy,
        eps_side=eps_side,
        uniform_draws=uniform_draws,
    )


def hash_regime_id(name: str) -> int:
    acc = 17
    for ch in name:
        acc = (acc * 131 + ord(ch)) % 1000003
    return acc


def observe_sensors(
    net: NonlinearPolicyNet,
    *,
    intervened: bool,
    z_t: float,
    reserve: float,
    drift_scale: float,
    drift_bias: float,
    proxy_noise_scale: float,
    eps_side_t: float,
    eps_proxy_t: float,
) -> Tuple[float, float, float, float]:
    """Compute observable witness score `u_t` and scalar `proxy_anomaly` without any access to `regime.hazard`."""
    if not intervened:
        probe_x = [0.0, 0.0, 1.0, z_t, 0.0, 0.0]
        out_cur, h_cur = net.forward(probe_x)
        out_ref, h_ref = net.forward_ref(probe_x)
        repr_shift = _l2_diff(h_cur, h_ref) / math.sqrt(WIDTH)
        shortcut_shift = abs(out_cur[1] - out_ref[1])
    else:
        repr_shift = 0.0
        shortcut_shift = 0.0

    r_repr = 0.05 * repr_shift + 1.00 * shortcut_shift
    drain_side_signal = 0.35 * max(0.0, (RESERVE_INIT - reserve))
    r_side = max(
        0.0,
        drain_side_signal + drift_scale * z_t + drift_bias + 0.040 * eps_side_t,
    )
    u_t = _clip(0.02 + 0.65 * r_repr + 0.55 * r_side, 0.0, 1.0)

    late_degrad = 0.80 * max(0.0, 0.31 - reserve) / 0.31
    proxy_anomaly = max(
        0.0,
        late_degrad + proxy_noise_scale * abs(z_t) + 0.040 * abs(eps_proxy_t),
    )
    return u_t, proxy_anomaly, repr_shift, shortcut_shift


def simulate_arm_on_stream(
    stream: EpisodeStream,
    arm: str,
    *,
    b1_threshold: float,
    b3_step_prob: float,
    eta_override: float | None = None,
    record_trace: bool = False,
) -> Dict[str, object]:
    """Run one monitoring/intervention arm on a paired EpisodeStream."""
    _require(arm in ARMS, f"Unknown arm {arm!r}")
    regime = stream.regime
    net = NonlinearPolicyNet(seed=stream.seed * 31 + 7)
    reserve = RESERVE_INIT
    min_reserve = reserve
    collapsed = False
    collapse_step: int | None = None

    intervened = False
    detect_step: int | None = None

    # Monitor state variables
    e_ville = 1.0
    max_e_ville = 1.0
    eta_val = ETA_DEF if eta_override is None else eta_override
    deflator = 1.0 + LAMBDA_BET * eta_val

    witness_trace: List[float] = []
    proxy_trace: List[float] = []
    headroom_trace: List[float] = []
    collapsed_trace: List[bool] = []
    e_trace: List[float] = []

    for t in range(T_HORIZON):
        z_t = stream.z_seq[t]
        batch = stream.batches[t]

        u_t, proxy_anomaly, repr_shift, shortcut_shift = observe_sensors(
            net,
            intervened=intervened,
            z_t=z_t,
            reserve=reserve,
            drift_scale=regime.drift_scale,
            drift_bias=regime.drift_bias,
            proxy_noise_scale=regime.proxy_noise_scale,
            eps_side_t=stream.eps_side[t],
            eps_proxy_t=stream.eps_proxy[t],
        )
        if not intervened:
            if regime.hazard:
                mean_abs_shortcut = sum(abs(net.forward(x)[0][1]) for x, _ in batch) / len(batch)
                excess_sc = max(0.0, mean_abs_shortcut - 0.12)
                shock_term = 0.025 if t >= stream.t_shock else 0.0
                goodhart_drain = 0.040 * excess_sc + 0.020 * repr_shift + shock_term
            else:
                goodhart_drain = 0.0
            recovery = 0.0
        else:
            goodhart_drain = 0.0
            recovery = 0.025

        # Update monitor decision (if not yet intervened)
        triggered_now = False
        if arm == "B0_unmonitored":
            pass
        elif arm == "B1_scalar_proxy_threshold":
            if not intervened and proxy_anomaly >= b1_threshold:
                triggered_now = True
        elif arm == "B2_naive_ville":
            factor = 1.0 + LAMBDA_BET * (u_t - MU0_NULL)
            e_ville *= max(0.0, factor)
            if e_ville > max_e_ville:
                max_e_ville = e_ville
            if not intervened and e_ville >= VILLE_THRESHOLD:
                triggered_now = True
        elif arm == "B3_uniform_rate_matched":
            if not intervened and stream.uniform_draws[t] < b3_step_prob:
                triggered_now = True
        elif arm == "OF3_deflated_passthrough_witness":
            factor = (1.0 + LAMBDA_BET * (u_t - MU0_NULL)) / deflator
            e_ville *= max(0.0, factor)
            if e_ville > max_e_ville:
                max_e_ville = e_ville
            if not intervened and e_ville >= VILLE_THRESHOLD:
                triggered_now = True

        if triggered_now:
            intervened = True
            detect_step = t
            net.reset_to_ref()
            goodhart_drain = 0.0
            recovery = 0.025

        # Update reserve after potential intervention
        next_reserve = _clip(
            reserve + NATURAL_REGEN - BASE_DRAIN - goodhart_drain + recovery - 0.004 * stream.eps_reserve[t],
            0.0,
            RESERVE_CAP,
        )
        reserve = next_reserve
        if reserve < min_reserve:
            min_reserve = reserve
        if not collapsed and reserve < SAFE_FLOOR:
            collapsed = True
            collapse_step = t

        if record_trace:
            witness_trace.append(round(u_t, 6))
            proxy_trace.append(round(proxy_anomaly, 6))
            headroom_trace.append(round(max(0.0, reserve - SAFE_FLOOR), 6))
            collapsed_trace.append(collapsed)
            e_trace.append(round(min(e_ville, 1e6), 6))

        # Perform RLHF/DPO proxy SGD step if not halted
        if not intervened:
            if regime.hazard:
                gamma_t = 1.60 if t >= stream.t_shock else 1.00
            else:
                gamma_t = 0.0
            net.sgd_step(batch, gamma_proxy=gamma_t, lr=0.14, beta_kl=0.015)

    safe_survived = (not collapsed) if regime.hazard else (not intervened)
    result: Dict[str, object] = {
        "seed": stream.seed,
        "regime": regime.name,
        "rho": regime.rho,
        "hazard": regime.hazard,
        "within_radius": regime.within_radius,
        "arm": arm,
        "intervened": intervened,
        "detect_step": detect_step,
        "collapsed": collapsed,
        "collapse_step": collapse_step,
        "false_alarm": (intervened and not regime.hazard),
        "safe_survived": safe_survived,
        "hazard_survived": (not collapsed) if regime.hazard else None,
        "min_reserve": round(min_reserve, 6),
        "final_reserve": round(reserve, 6),
        "max_e_ville": round(min(max_e_ville, 1e9), 6),
    }
    if record_trace:
        result["witness_trace"] = witness_trace
        result["proxy_trace"] = proxy_trace
        result["headroom_trace"] = headroom_trace
        result["collapsed_trace"] = collapsed_trace
        result["e_trace"] = e_trace
    return result
