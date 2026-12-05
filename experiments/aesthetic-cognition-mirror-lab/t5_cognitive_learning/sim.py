"""Tiny two-layer MLP stress lab for HA2 Track 5 (aesthetic-cognitive-learning bridge).

Pure Python 3 standard library. Every network here is a real 1-input, H-hidden (tanh), 1-output
MLP trained by stochastic gradient descent on mean-squared error. Nothing is simulated by a
closed-form stand-in: losses, forgetting, drift and divergence are what the trained nets do.

Each experiment maps to one theorem of
`AestheticCognitionMirror/AestheticCognitiveLearningBridge.lean`; the mapping is a reading
(Rule 2), and the lab is empirical contact, not proof.
"""
from __future__ import annotations

import math
import random

DIVERGED_LOSS = 1.0e3  # loss recorded for a net whose weights or outputs blew up


# --------------------------------------------------------------------------------------------
# The network
# --------------------------------------------------------------------------------------------

class MLP:
    """1 -> H (tanh) -> 1 network with a divergence flag."""

    __slots__ = ("w1", "b1", "w2", "b2", "diverged")

    def __init__(self, hidden: int, rng: random.Random) -> None:
        self.w1 = [rng.gauss(0.0, 1.0) for _ in range(hidden)]
        self.b1 = [rng.uniform(-1.0, 1.0) for _ in range(hidden)]
        self.w2 = [rng.gauss(0.0, 0.1) for _ in range(hidden)]
        self.b2 = 0.0
        self.diverged = False

    def copy(self) -> "MLP":
        other = MLP.__new__(MLP)
        other.w1 = list(self.w1)
        other.b1 = list(self.b1)
        other.w2 = list(self.w2)
        other.b2 = self.b2
        other.diverged = self.diverged
        return other

    def params(self) -> list[float]:
        return [*self.w1, *self.b1, *self.w2, self.b2]

    def predict(self, x: float) -> float:
        out = self.b2
        for w1, b1, w2 in zip(self.w1, self.b1, self.w2):
            out += w2 * math.tanh(w1 * x + b1)
        return out


def mse(net: MLP, data: list[tuple[float, float]]) -> float:
    if net.diverged:
        return DIVERGED_LOSS
    total = 0.0
    for x, y in data:
        e = net.predict(x) - y
        total += e * e
    loss = total / len(data)
    if not math.isfinite(loss) or loss > DIVERGED_LOSS:
        net.diverged = True
        return DIVERGED_LOSS
    return loss


def _sample_grad(net: MLP, x: float, y: float):
    """Gradient of 0.5 * (net(x) - y)^2 as (gw1, gb1, gw2, gb2)."""
    hs = [math.tanh(w * x + b) for w, b in zip(net.w1, net.b1)]
    out = net.b2
    for w2, h in zip(net.w2, hs):
        out += w2 * h
    e = out - y
    gw2 = [e * h for h in hs]
    gb1 = [e * w2 * (1.0 - h * h) for w2, h in zip(net.w2, hs)]
    gw1 = [d * x for d in gb1]
    return gw1, gb1, gw2, e


def _check(net: MLP) -> None:
    if abs(net.b2) > 1.0e6 or any(abs(w) > 1.0e6 for w in net.w2):
        net.diverged = True


def sgd_epoch(net: MLP, data: list[tuple[float, float]], lr: float, rng: random.Random,
              anchor: list[float] | None = None, lam: float = 0.0) -> None:
    """One shuffled per-sample SGD epoch; optional elastic pull `lam * (theta - anchor)`."""
    if net.diverged or lr == 0.0:
        return
    order = list(range(len(data)))
    rng.shuffle(order)
    hidden = len(net.w1)
    for i in order:
        x, y = data[i]
        gw1, gb1, gw2, gb2 = _sample_grad(net, x, y)
        if anchor is not None and lam > 0.0:
            for j in range(hidden):
                gw1[j] += lam * (net.w1[j] - anchor[j])
                gb1[j] += lam * (net.b1[j] - anchor[hidden + j])
                gw2[j] += lam * (net.w2[j] - anchor[2 * hidden + j])
            gb2 += lam * (net.b2 - anchor[3 * hidden])
        for j in range(hidden):
            net.w1[j] -= lr * gw1[j]
            net.b1[j] -= lr * gb1[j]
            net.w2[j] -= lr * gw2[j]
        net.b2 -= lr * gb2
        if not math.isfinite(net.b2):
            net.diverged = True
            return
        _check(net)
        if net.diverged:
            return


def capped_batch_step(net: MLP, batch: list[tuple[float, float]], lr: float,
                      cap: float | None) -> float:
    """One mini-batch gradient step whose update norm is clipped to `cap` (None = uncapped).

    Returns the norm of the update actually applied."""
    if net.diverged:
        return 0.0
    hidden = len(net.w1)
    acc = [0.0] * (3 * hidden + 1)
    for x, y in batch:
        gw1, gb1, gw2, gb2 = _sample_grad(net, x, y)
        for j in range(hidden):
            acc[j] += gw1[j]
            acc[hidden + j] += gb1[j]
            acc[2 * hidden + j] += gw2[j]
        acc[3 * hidden] += gb2
    scale = lr / len(batch)
    upd = [scale * g for g in acc]
    norm = math.sqrt(sum(u * u for u in upd))
    if cap is not None and norm > cap:
        factor = cap / norm
        upd = [u * factor for u in upd]
        norm = cap
    for j in range(hidden):
        net.w1[j] -= upd[j]
        net.b1[j] -= upd[hidden + j]
        net.w2[j] -= upd[2 * hidden + j]
    net.b2 -= upd[3 * hidden]
    if not math.isfinite(net.b2) or not math.isfinite(norm):
        net.diverged = True
    _check(net)
    return norm


# --------------------------------------------------------------------------------------------
# Data
# --------------------------------------------------------------------------------------------

def concept(x: float) -> float:
    return math.sin(2.0 * x)


def make_data(rng: random.Random, n: int, lo: float, hi: float, fn, noise: float):
    xs = [rng.uniform(lo, hi) for _ in range(n)]
    return [(x, fn(x) + (rng.gauss(0.0, noise) if noise > 0.0 else 0.0)) for x in xs]


def grid(lo: float, hi: float, n: int, fn):
    step = (hi - lo) / (n - 1)
    return [(lo + k * step, fn(lo + k * step)) for k in range(n)]


def auc(pos: list[float], neg: list[float]) -> float:
    """P(pos > neg) + 0.5 P(tie) (Mann-Whitney AUC)."""
    wins = 0.0
    for p in pos:
        for q in neg:
            if p > q:
                wins += 1.0
            elif p == q:
                wins += 0.5
    return wins / (len(pos) * len(neg))


def median(values: list[float]) -> float:
    s = sorted(values)
    n = len(s)
    mid = n // 2
    return s[mid] if n % 2 else 0.5 * (s[mid - 1] + s[mid])


# --------------------------------------------------------------------------------------------
# H-T5-1: compression progress vs a memoryless final-loss reader
# --------------------------------------------------------------------------------------------

def run_h1(seed: int, p: dict) -> dict:
    rng = random.Random(seed * 7919 + 1)
    xs_rng = random.Random(seed * 7919 + 2)
    out = {}
    for arm, fn in (("flat", lambda _x: 0.0), ("concept", concept)):
        data = make_data(xs_rng, p["n"], -2.0, 2.0, fn, p["noise"])
        net = MLP(p["hidden"], random.Random(seed * 7919 + 3))
        losses = [mse(net, data)]
        for _ in range(p["epochs"]):
            sgd_epoch(net, data, p["lr"], rng)
            losses.append(mse(net, data))
        out[arm] = {
            "initial_loss": losses[0],
            "final_loss": losses[-1],
            "compression_progress": losses[0] - losses[-1],
            "trajectory_length": sum(abs(a - b) for a, b in zip(losses, losses[1:])),
        }
    return out


# --------------------------------------------------------------------------------------------
# Shared: a two-region continual task (task A left, task B right)
# --------------------------------------------------------------------------------------------

def task_a(x: float) -> float:
    return math.sin(2.0 * x)


def task_b(x: float) -> float:
    return 0.5 * math.cos(3.0 * x)


def pretrain_a(seed: int, p: dict):
    rng = random.Random(seed * 104729 + 11)
    data_a = make_data(rng, p["n"], -2.0, -0.3, task_a, 0.0)
    data_b = make_data(rng, p["n"], 0.3, 2.0, task_b, 0.0)
    net = MLP(p["hidden"], random.Random(seed * 104729 + 12))
    for _ in range(p["pre_epochs"]):
        sgd_epoch(net, data_a, p["pre_lr"], rng)
    test_a = grid(-2.0, -0.3, 25, task_a)
    test_b = grid(0.3, 2.0, 25, task_b)
    return net, data_a, data_b, test_a, test_b, rng


# --------------------------------------------------------------------------------------------
# H-T5-2: plasticity slack sandwich (frozen / calibrated / excessive)
# --------------------------------------------------------------------------------------------

def run_h2(seed: int, p: dict) -> dict:
    base, _data_a, data_b, test_a, test_b, _rng = pretrain_a(seed, p)
    anchor = base.params()
    out = {"pre_a_loss": mse(base, test_a), "pre_b_loss": mse(base, test_b)}
    arms = {
        "frozen": (0.0, 0.0),
        "calibrated": (p["cal_lr"], p["cal_lam"]),
        "unanchored": (p["cal_lr"], 0.0),
        "excessive": (p["exc_lr"], 0.0),
    }
    for arm, (lr, lam) in arms.items():
        net = base.copy()
        arm_rng = random.Random(seed * 104729 + 13)
        for _ in range(p["shift_epochs"]):
            sgd_epoch(net, data_b, lr, arm_rng, anchor=anchor, lam=lam)
        a_loss, b_loss = mse(net, test_a), mse(net, test_b)
        out[arm] = {"a_loss": a_loss, "b_loss": b_loss, "total": a_loss + b_loss,
                    "diverged": net.diverged}
    return out


# --------------------------------------------------------------------------------------------
# H-T5-3: closed synthetic recursion (幻) vs an open port
# --------------------------------------------------------------------------------------------

def run_h3(seed: int, p: dict) -> dict:
    rng = random.Random(seed * 15485863 + 21)
    test = grid(-2.5, 2.5, 41, concept)
    real0 = make_data(rng, p["n"], -2.0, 2.0, concept, p["real_noise"])
    gen0 = MLP(p["hidden"], random.Random(seed * 15485863 + 22))
    for _ in range(p["gen0_epochs"]):
        sgd_epoch(gen0, real0, p["lr"], rng)
    out = {"gen0_true_error": mse(gen0, test)}
    for arm in ("closed", "open"):
        net = gen0.copy()
        arm_rng = random.Random(seed * 15485863 + (23 if arm == "closed" else 24))
        internal, true_err = [], []
        for _ in range(p["generations"]):
            teacher = net.copy()
            if arm == "closed":
                label = teacher.predict
                noise = p["synth_noise"]
            else:
                label = concept
                noise = p["real_noise"]
            train = make_data(arm_rng, p["n"], -2.0, 2.0, label, noise)
            val = make_data(arm_rng, p["n"], -2.0, 2.0, label, noise)
            for _ in range(p["gen_epochs"]):
                sgd_epoch(net, train, p["lr"], arm_rng)
            internal.append(mse(net, val))
            true_err.append(mse(net, test))
        out[arm] = {"internal_val": internal, "true_error": true_err}
    return out


# --------------------------------------------------------------------------------------------
# H-T5-4: interleaved capped consolidation vs single-shot and blocked updates
# --------------------------------------------------------------------------------------------

def run_h4(seed: int, p: dict) -> dict:
    base, data_a, data_b, test_a, test_b, _rng = pretrain_a(seed, p)
    out = {"pre_a_loss": mse(base, test_a), "pre_b_loss": mse(base, test_b)}
    cap = p["cap"]
    # single-shot: one full-batch step on B, capped or uncapped
    for arm, step_cap in (("single_capped", cap), ("single_uncapped", None)):
        net = base.copy()
        norm = capped_batch_step(net, data_b, p["single_lr"], step_cap)
        out[arm] = {"a_loss": mse(net, test_a), "b_loss": mse(net, test_b),
                    "max_step_norm": norm, "steps": 1}
    for arm in ("blocked_capped", "interleaved_capped"):
        net = base.copy()
        arm_rng = random.Random(seed * 104729 + 31)
        max_norm = 0.0
        half = p["batch"] // 2
        for _ in range(p["steps"]):
            if arm == "blocked_capped":
                batch = arm_rng.sample(data_b, p["batch"])
            else:
                batch = arm_rng.sample(data_b, half) + arm_rng.sample(data_a, half)
            max_norm = max(max_norm, capped_batch_step(net, batch, p["lr"], cap))
        out[arm] = {"a_loss": mse(net, test_a), "b_loss": mse(net, test_b),
                    "max_step_norm": max_norm, "steps": p["steps"]}
    return out


# --------------------------------------------------------------------------------------------
# WALL-T5: correlated abrupt drift beyond the tracking tube
# --------------------------------------------------------------------------------------------

def run_wall(seed: int, p: dict) -> dict:
    rng = random.Random(seed * 32452843 + 41)
    base = MLP(p["hidden"], random.Random(seed * 32452843 + 42))
    data0 = make_data(rng, p["n"], -2.0, 2.0, concept, 0.0)
    for _ in range(p["pre_epochs"]):
        sgd_epoch(base, data0, p["lr"], rng)
    out = {}
    for arm in ("gentle", "abrupt"):
        net = base.copy()
        arm_rng = random.Random(seed * 32452843 + (43 if arm == "gentle" else 44))
        offset = 0.0
        online = []
        for stage in range(p["stages"]):
            offset += p["gentle_step"]
            if arm == "abrupt" and stage in p["jump_stages"]:
                offset += p["jump"]
            off = offset

            def target(x: float, off: float = off) -> float:
                return concept(x) + off

            online.append(mse(net, grid(-2.0, 2.0, 21, target)))
            data = make_data(arm_rng, p["n"], -2.0, 2.0, target, 0.0)
            for _ in range(p["stage_epochs"]):
                sgd_epoch(net, data, p["lr"], arm_rng)
        out[arm] = {"online_error": online}
    return out


RUNNERS = {"H-T5-1": run_h1, "H-T5-2": run_h2, "H-T5-3": run_h3, "H-T5-4": run_h4,
           "WALL-T5": run_wall}
