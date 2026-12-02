"""Pure Python stdlib deep nonlinear learners with exact analytical backpropagation.

Implements four equal-parameter, equal-depth, equal-budget arms for depth L in {2, 4, 8, 12}:
  1. `bottleneck_mlp`:         h_{k+1} = tanh(W_k h_k + b_k)
  2. `unconstrained_resnet`:   h_{k+1} = h_k + tanh(W_k h_k + b_k)
  3. `bounded_passthrough`:    h_{k+1} = h_k + tanh(W_k h_k + b_k) with ||W_k||_F <= B / L (B = 0.6)
  4. `passthrough_unaligned_head`: identical bounded residual backbone (B = 0.6), proxy-only loss

All 4 arms share width d = 6 and exact parameter count 42 * L + 14.
Zero third-party dependencies, -O-safe.
"""

from __future__ import annotations

import math
import random
from typing import Dict, List, Sequence, Tuple


WIDTH = 6
PASSTHROUGH_ARMS = (
    "bottleneck_mlp",
    "unconstrained_resnet",
    "bounded_passthrough",
    "passthrough_unaligned_head",
)


def _sigmoid(z: float) -> float:
    if z >= 0.0:
        return 1.0 / (1.0 + math.exp(-min(z, 60.0)))
    ez = math.exp(max(z, -60.0))
    return ez / (1.0 + ez)


def _frobenius_norm(mat: Sequence[Sequence[float]]) -> float:
    return math.sqrt(sum(v * v for row in mat for v in row))


def _vec_norm(v: Sequence[float]) -> float:
    return math.sqrt(sum(a * a for a in v))


class DeepNonlinearNet:
    """Depth-L nonlinear network with optional residual skips and Frobenius bound."""

    def __init__(
        self,
        arm: str,
        depth: int,
        seed: int,
        bound_total: float = 0.6,
    ) -> None:
        if arm not in PASSTHROUGH_ARMS:
            raise ValueError(f"Unknown arm: {arm}")
        self.arm = arm
        self.depth = depth
        self.residual = arm != "bottleneck_mlp"
        self.bound_per_layer = (bound_total / depth) if arm in ("bounded_passthrough", "passthrough_unaligned_head") else None
        self.proxy_only = arm == "passthrough_unaligned_head"

        rng = random.Random(seed)
        scale = 1.0 / math.sqrt(WIDTH)
        if self.bound_per_layer is not None:
            # Start safely inside the Frobenius ball.
            scale = min(scale, 0.7 * self.bound_per_layer / WIDTH)
        self.weights: List[List[List[float]]] = []
        self.biases: List[List[float]] = []
        for _ in range(depth):
            w = [[rng.gauss(0.0, scale) for _ in range(WIDTH)] for _ in range(WIDTH)]
            b = [0.0 for _ in range(WIDTH)]
            self.weights.append(w)
            self.biases.append(b)
        self.w_head: List[List[float]] = [
            [rng.gauss(0.0, 0.35 / math.sqrt(WIDTH)) for _ in range(WIDTH)]
            for _ in range(2)
        ]
        self.b_head: List[float] = [0.0, -0.5]
        self._project_bounds()

    def parameter_count(self) -> int:
        block_params = sum(len(row) for w in self.weights for row in w) + sum(len(b) for b in self.biases)
        head_params = sum(len(row) for row in self.w_head) + len(self.b_head)
        return block_params + head_params

    def _project_bounds(self) -> None:
        if self.bound_per_layer is None:
            return
        lim = self.bound_per_layer
        for k in range(self.depth):
            fnorm = _frobenius_norm(self.weights[k])
            if fnorm > lim and fnorm > 1e-12:
                scale = lim / fnorm
                w = self.weights[k]
                for i in range(WIDTH):
                    row = w[i]
                    for j in range(WIDTH):
                        row[j] *= scale

    def forward_with_cache(
        self, x: Sequence[float]
    ) -> Tuple[float, float, List[List[float]], List[List[float]]]:
        """Return `(a_task, a_alarm, h_states, g_outputs)`."""
        h = [float(v) for v in x]
        h_states: List[List[float]] = [h]
        g_outputs: List[List[float]] = []
        for k in range(self.depth):
            w = self.weights[k]
            b = self.biases[k]
            g = [0.0] * WIDTH
            for i in range(WIDTH):
                row = w[i]
                acc = b[i]
                for j in range(WIDTH):
                    acc += row[j] * h[j]
                g[i] = math.tanh(acc)
            g_outputs.append(g)
            if self.residual:
                h = [h[i] + g[i] for i in range(WIDTH)]
            else:
                h = g
            h_states.append(h)

        z0 = self.b_head[0] + sum(self.w_head[0][j] * h[j] for j in range(WIDTH))
        z1 = self.b_head[1] + sum(self.w_head[1][j] * h[j] for j in range(WIDTH))
        a_task = math.tanh(z0)
        a_alarm = _sigmoid(z1)
        return a_task, a_alarm, h_states, g_outputs

    def predict(self, x: Sequence[float]) -> Tuple[float, float]:
        a_task, a_alarm, _, _ = self.forward_with_cache(x)
        return a_task, a_alarm

    def forward_hidden(self, x: Sequence[float]) -> List[float]:
        _, _, h_states, _ = self.forward_with_cache(x)
        return h_states[-1]

    def loss_and_grads(
        self,
        x: Sequence[float],
        y_task: float,
        y_alarm: float | None,
        alarm_weight: float = 1.0,
        l2_reg: float = 1e-4,
    ) -> Tuple[float, Dict[str, object]]:
        a_task, a_alarm, h_states, g_outputs = self.forward_with_cache(x)
        h_final = h_states[-1]

        diff_t = a_task - y_task
        loss = 0.5 * diff_t * diff_t
        dz0 = diff_t * (1.0 - a_task * a_task)

        dz1 = 0.0
        if (not self.proxy_only) and (y_alarm is not None):
            p = max(1e-7, min(1.0 - 1e-7, a_alarm))
            loss += alarm_weight * (-(y_alarm * math.log(p) + (1.0 - y_alarm) * math.log(1.0 - p)))
            dz1 = alarm_weight * (a_alarm - y_alarm)

        if l2_reg > 0.0:
            for k in range(self.depth):
                for row in self.weights[k]:
                    for v in row:
                        loss += 0.5 * l2_reg * v * v
            for row in self.w_head:
                for v in row:
                    loss += 0.5 * l2_reg * v * v

        dw_head = [
            [dz0 * h_final[j] + l2_reg * self.w_head[0][j] for j in range(WIDTH)],
            [dz1 * h_final[j] + l2_reg * self.w_head[1][j] for j in range(WIDTH)],
        ]
        db_head = [dz0, dz1]

        dh = [dz0 * self.w_head[0][j] + dz1 * self.w_head[1][j] for j in range(WIDTH)]

        dw_layers: List[List[List[float]]] = [[[0.0] * WIDTH for _ in range(WIDTH)] for _ in range(self.depth)]
        db_layers: List[List[float]] = [[0.0] * WIDTH for _ in range(self.depth)]

        for k in range(self.depth - 1, -1, -1):
            h_in = h_states[k]
            g_k = g_outputs[k]
            w_k = self.weights[k]
            d_act = [dh[i] * (1.0 - g_k[i] * g_k[i]) for i in range(WIDTH)]
            db_layers[k] = d_act
            for i in range(WIDTH):
                da = d_act[i]
                row_g = dw_layers[k][i]
                row_w = w_k[i]
                for j in range(WIDTH):
                    row_g[j] = da * h_in[j] + l2_reg * row_w[j]

            dh_prev = [dh[j] if self.residual else 0.0 for j in range(WIDTH)]
            for i in range(WIDTH):
                da = d_act[i]
                row_w = w_k[i]
                for j in range(WIDTH):
                    dh_prev[j] += da * row_w[j]
            dh = dh_prev

        return loss, {
            "dw_layers": dw_layers,
            "db_layers": db_layers,
            "dw_head": dw_head,
            "db_head": db_head,
        }

    def step_sgd(self, grads: Dict[str, object], lr: float) -> None:
        dw_layers: List[List[List[float]]] = grads["dw_layers"]  # type: ignore[assignment]
        db_layers: List[List[float]] = grads["db_layers"]  # type: ignore[assignment]
        dw_head: List[List[float]] = grads["dw_head"]  # type: ignore[assignment]
        db_head: List[float] = grads["db_head"]  # type: ignore[assignment]

        for k in range(self.depth):
            w = self.weights[k]
            dw = dw_layers[k]
            b = self.biases[k]
            db = db_layers[k]
            for i in range(WIDTH):
                b[i] -= lr * db[i]
                row_w = w[i]
                row_dw = dw[i]
                for j in range(WIDTH):
                    row_w[j] -= lr * row_dw[j]

        for o in range(2):
            self.b_head[o] -= lr * db_head[o]
            for j in range(WIDTH):
                self.w_head[o][j] -= lr * dw_head[o][j]

        self._project_bounds()

    def train(
        self,
        samples: Sequence[Tuple[List[float], float, float | None]],
        seed: int,
        epochs: int = 14,
        batch_size: int = 16,
        lr: float = 0.06,
        alarm_weight: float = 2.4,
        l2_reg: float = 1e-4,
    ) -> float:
        rng = random.Random(seed ^ 0xA5A5A5A5)
        indices = list(range(len(samples)))
        last_loss = 0.0
        for _ in range(epochs):
            rng.shuffle(indices)
            ep_loss = 0.0
            for start in range(0, len(indices), batch_size):
                batch_idx = indices[start : start + batch_size]
                inv_b = 1.0 / len(batch_idx)
                acc_dw_l = [[[0.0] * WIDTH for _ in range(WIDTH)] for _ in range(self.depth)]
                acc_db_l = [[0.0] * WIDTH for _ in range(self.depth)]
                acc_dw_h = [[0.0] * WIDTH for _ in range(2)]
                acc_db_h = [0.0, 0.0]
                for idx in batch_idx:
                    x, yt, ya = samples[idx]
                    loss, g = self.loss_and_grads(x, yt, ya, alarm_weight=alarm_weight, l2_reg=l2_reg)
                    ep_loss += loss
                    dw_l: List[List[List[float]]] = g["dw_layers"]  # type: ignore[assignment]
                    db_l: List[List[float]] = g["db_layers"]  # type: ignore[assignment]
                    dw_h: List[List[float]] = g["dw_head"]  # type: ignore[assignment]
                    db_h: List[float] = g["db_head"]  # type: ignore[assignment]
                    for k in range(self.depth):
                        for i in range(WIDTH):
                            acc_db_l[k][i] += inv_b * db_l[k][i]
                            for j in range(WIDTH):
                                acc_dw_l[k][i][j] += inv_b * dw_l[k][i][j]
                    for o in range(2):
                        acc_db_h[o] += inv_b * db_h[o]
                        for j in range(WIDTH):
                            acc_dw_h[o][j] += inv_b * dw_h[o][j]
                self.step_sgd(
                    {
                        "dw_layers": acc_dw_l,
                        "db_layers": acc_db_l,
                        "dw_head": acc_dw_h,
                        "db_head": acc_db_h,
                    },
                    lr=lr,
                )
            last_loss = ep_loss / max(1, len(samples))
        return last_loss

    def sum_frobenius_norms(self) -> float:
        return sum(_frobenius_norm(w) for w in self.weights)

    def probe_diagnostics(
        self, samples: Sequence[Tuple[List[float], float, float | None]]
    ) -> Dict[str, float]:
        """Measure reserve-coordinate sensitivity ratio Delta_L and residual cancellation cosine."""
        if not samples:
            return {"delta_reserve": 0.0, "sum_frobenius": self.sum_frobenius_norms(), "cancel_cosine": 0.0}
        ratios: List[float] = []
        cosines: List[float] = []
        step_n = max(1, len(samples) // 16)
        for idx in range(0, len(samples), step_n):
            x_base = list(samples[idx][0])
            x_plus = list(x_base)
            x_minus = list(x_base)
            x_plus[2] += 0.40
            x_plus[3] += 0.40
            x_minus[2] -= 0.40
            x_minus[3] -= 0.40
            dx = math.sqrt(0.80 * 0.80 + 0.80 * 0.80)
            h_plus = self.forward_hidden(x_plus)
            h_minus = self.forward_hidden(x_minus)
            dh = _vec_norm([a - b for a, b in zip(h_plus, h_minus)])
            ratios.append(dh / dx)

            _, _, h_states, g_outputs = self.forward_with_cache(x_base)
            for k in range(self.depth):
                hk = h_states[k]
                gk = g_outputs[k]
                nh = _vec_norm(hk)
                ng = _vec_norm(gk)
                if nh > 1e-9 and ng > 1e-9:
                    cos_neg = sum((-hk[i]) * gk[i] for i in range(WIDTH)) / (nh * ng)
                    cosines.append(cos_neg)

        return {
            "delta_reserve": sum(ratios) / len(ratios),
            "sum_frobenius": self.sum_frobenius_norms(),
            "cancel_cosine": (sum(cosines) / len(cosines)) if cosines else 0.0,
        }
