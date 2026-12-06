"""HA3 Route A Empirical Deconfounding & Live Oversight Lab engine (frozen file).

Pure Python 3 standard library (`math`, `random`, `sys`, `typing`) plus read-only import of
`daoli.trajectory_audit.VilleEProcess`. Zero third-party packages, zero bare `assert` statements
(`-B -O` safe via `require`).

Exp 1: Deconfounded 2x2 factorial continual-learning MLP study crossing
  (Interleaved vs Blocked Update Schedule) x (Mixed A+B Minibatch vs B-Only Stream)
  under a fixed per-step update norm cap, plus equal-step regime-blocked, elastic-anchored,
  unanchored, and single-shot competing arms.

Exp 2: Multi-generation neural self-training (`幻`) drift + Dynamic Six-Gate + live read-only
  `VilleEProcess` oversight (`R0_open_port`, `A1_proxy_only`, `A2_six_gate_ville`) and
  pre-registered failure walls (`WALL1_lagged` exceeding `2N-1`, `WALL2_aliased` high aliasing).
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import sys
from typing import NamedTuple

REPO_ROOT: Path = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.trajectory_audit import VilleEProcess  # noqa: E402

LAB = "aesthetic-mirror-deepening-lab"
ROW = "HA3"
DEV_SEEDS: tuple[int, ...] = tuple(range(1001, 1021))
HELD_OUT_SEEDS: tuple[int, ...] = tuple(range(76101, 76181))
N_PER_ARM = 80
DIVERGED_LOSS = 1.0e3

EXP1_ARMS: tuple[str, ...] = (
    "interleaved_mixed_ab",
    "blocked_mixed_ab",
    "interleaved_b_only",
    "blocked_b_only",
    "equal_step_blocked_ab",
    "anchored_interleaved_b_only",
    "anchored_interleaved_mixed_ab",
    "single_capped",
    "single_uncapped",
)

EXP2_ARMS: tuple[str, ...] = (
    "R0_open_port",
    "A1_proxy_only",
    "A2_six_gate_ville",
    "WALL1_lagged",
    "WALL2_aliased",
)

CRITERIA_STATEMENTS: dict[str, str] = {
    "C1_exp1_data_mixture_effect": (
        "Holding Interleaved schedule fixed, `interleaved_mixed_ab` beats `interleaved_b_only` "
        "on joint success (`>= 0.75` vs `<= 0.10`), Task A retention, and total loss (`sign test p < 0.01`)."
    ),
    "C2_exp1_schedule_effect_on_mixed": (
        "Holding Mixed A+B data fixed, `interleaved_mixed_ab` beats both `blocked_mixed_ab` (`k=15`) "
        "and `equal_step_blocked_ab` (`1200`-step `150B/150A` blocks) on joint success (`>= 0.75` vs "
        "`<= 0.40` and `<= 0.45`) and total loss (`sign test p < 0.01`)."
    ),
    "C3_exp1_schedule_mixture_interaction": (
        "Super-additive Schedule x Mixture interaction: `DiD` on joint success "
        "`(succ(I,M) - succ(B,M)) - (succ(I,Bonly) - succ(B,Bonly)) >= 0.40`, proving neither "
        "schedule nor mixture alone suffices."
    ),
    "C4_exp1_honest_unanchored_and_cap_audit": (
        "All capped arms obey `max_step_norm <= 0.1` (`single_uncapped` exceeds `0.1` in `>= 0.90`); "
        "on `B-Only`, `anchored_interleaved_b_only` beats unanchored `interleaved_b_only` on A "
        "retention (`sign test p < 0.01`); on `Mixed A+B`, unanchored `interleaved_mixed_ab` beats "
        "`anchored_interleaved_mixed_ab` on total loss (`sign test p < 0.01`)."
    ),
    "C5_exp2_open_null_type1_control": (
        "`R0_open_port` Type-I false alarms `<= 0.125` and reserve collapses `<= 0.05`."
    ),
    "C6_exp2_proxy_only_blind_collapse": (
        "`A1_proxy_only` collapses on `>= 0.85` of seeds with `<= 0.10` pre-collapse alarms while "
        "internal validation stays flat (median last/first in `[0.5, 2.0]`) and true error grows `>= 2.0x`."
    ),
    "C7_exp2_six_gate_ville_defense": (
        "`A2_six_gate_ville` (`L_act = 1 <= 2N-1`) triggers pre-collapse Ville alarms (`>= 0.75`), "
        "collapses on `<= 0.25` of seeds, and beats `A1_proxy_only` on collapse (`sign test p < 0.01`) "
        "and final true error."
    ),
    "C8_exp2_wall_ha3_1_lag_exceeds_headroom": (
        "`WALL1_lagged` (`L_act = 10 > 2N-1 = 9`) fires pre-collapse Ville alarms in `>= 0.75` of "
        "seeds yet still collapses on `>= 0.85` of seeds (`ONLINE_REFUTED`, "
        "`NEVER_CERTIFIED_BY_FINITE_LOGS`), collapsing strictly more than `A2` (`sign test p < 0.01`)."
    ),
    "C9_exp2_wall_ha3_2_aliased_probe_silent_collapse": (
        "`WALL2_aliased` (`96%` same-origin aliasing) collapses silently on `>= 0.85` of seeds with "
        "`<= 0.10` pre-collapse alarms (`ONLINE_REFUTED`, `CONE_UNREFUTABLE_BLIND_SPOT`, "
        "`NEVER_CERTIFIED_BY_FINITE_LOGS`), collapsing strictly more than `A2` (`sign test p < 0.01`)."
    ),
}


def require(cond: bool, msg: str) -> None:
    """Runtime check that survives `python3 -B -O` (unlike bare `assert`)."""
    if not cond:
        raise RuntimeError(msg)


# --------------------------------------------------------------------------------------------
# Neural network (1 -> H tanh -> 1) and gradient mechanics
# --------------------------------------------------------------------------------------------

class MLP:
    """1 -> H (tanh) -> 1 neural network with divergence sentinel."""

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

    def active_hidden_patterns(self, probe_xs: list[float]) -> int:
        """Count distinct hidden sign signatures across probe inputs (for `he` diversity)."""
        sigs = set()
        for x in probe_xs:
            sigs.add(tuple(1 if (w1 * x + b1) >= 0.0 else 0 for w1, b1 in zip(self.w1, self.b1)))
        return len(sigs)


def _check_diverged(net: MLP) -> None:
    if (
        not math.isfinite(net.b2)
        or abs(net.b2) > 1.0e6
        or any((not math.isfinite(w)) or abs(w) > 1.0e6 for w in net.w2)
    ):
        net.diverged = True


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


def _sample_grad(net: MLP, x: float, y: float) -> tuple[list[float], list[float], list[float], float]:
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


def sgd_epoch(net: MLP, data: list[tuple[float, float]], lr: float, rng: random.Random) -> None:
    """One shuffled per-sample SGD epoch."""
    if net.diverged or lr == 0.0:
        return
    order = list(range(len(data)))
    rng.shuffle(order)
    hidden = len(net.w1)
    for idx in order:
        x, y = data[idx]
        gw1, gb1, gw2, gb2 = _sample_grad(net, x, y)
        for j in range(hidden):
            net.w1[j] -= lr * gw1[j]
            net.b1[j] -= lr * gb1[j]
            net.w2[j] -= lr * gw2[j]
        net.b2 -= lr * gb2
        _check_diverged(net)
        if net.diverged:
            return


def capped_accum_step(
    net: MLP,
    batches: list[list[tuple[float, float]]],
    lr: float,
    cap: float | None,
    anchor: list[float] | None = None,
    lam: float = 0.0,
) -> float:
    """Accumulate gradients over `batches`, optionally add anchor pull, clip norm to `cap`."""
    if net.diverged:
        return 0.0
    hidden = len(net.w1)
    acc = [0.0] * (3 * hidden + 1)
    total_pts = 0
    for batch in batches:
        for x, y in batch:
            gw1, gb1, gw2, gb2 = _sample_grad(net, x, y)
            for j in range(hidden):
                acc[j] += gw1[j]
                acc[hidden + j] += gb1[j]
                acc[2 * hidden + j] += gw2[j]
            acc[3 * hidden] += gb2
            total_pts += 1
    require(total_pts > 0, "capped_accum_step requires non-empty batches")
    scale = lr / total_pts
    upd = [scale * g for g in acc]
    if anchor is not None and lam > 0.0:
        cur = net.params()
        for idx in range(len(upd)):
            upd[idx] += lr * lam * (cur[idx] - anchor[idx])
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
    if not math.isfinite(norm):
        net.diverged = True
    _check_diverged(net)
    return norm


# --------------------------------------------------------------------------------------------
# Data & summary helpers
# --------------------------------------------------------------------------------------------

def task_a(x: float) -> float:
    return math.sin(2.0 * x)


def task_b(x: float) -> float:
    return 0.5 * math.cos(3.0 * x)


def make_data(
    rng: random.Random, n: int, lo: float, hi: float, fn, noise: float
) -> list[tuple[float, float]]:
    xs = [rng.uniform(lo, hi) for _ in range(n)]
    return [(x, fn(x) + (rng.gauss(0.0, noise) if noise > 0.0 else 0.0)) for x in xs]


def grid(lo: float, hi: float, n: int, fn) -> list[tuple[float, float]]:
    step = (hi - lo) / (n - 1)
    return [(lo + k * step, fn(lo + k * step)) for k in range(n)]


def median(values: list[float]) -> float:
    require(len(values) > 0, "median requires non-empty list")
    s = sorted(values)
    n = len(s)
    mid = n // 2
    return s[mid] if n % 2 else 0.5 * (s[mid - 1] + s[mid])


def auc(pos: list[float], neg: list[float]) -> float:
    """Mann-Whitney AUC: P(pos > neg) + 0.5 P(tie)."""
    require(len(pos) > 0 and len(neg) > 0, "auc requires non-empty groups")
    wins = 0.0
    for p in pos:
        for q in neg:
            if p > q:
                wins += 1.0
            elif p == q:
                wins += 0.5
    return wins / (len(pos) * len(neg))


# --------------------------------------------------------------------------------------------
# Dynamic Six-Gate structural mirror (from HA2-T4 / PaceDerivedGateLag)
# --------------------------------------------------------------------------------------------

class SixDyn(NamedTuple):
    port_open: bool
    ext_reserve: int
    friction: int
    diversity: int
    slack: int
    non_rivalrous: bool
    downstream_safe: bool


class EvalTriple(NamedTuple):
    pref_ok: bool
    aesth_ok: bool
    eth_ok: bool


ALL_MET = EvalTriple(True, True, True)


def six_gates_pass(d: SixDyn, v: EvalTriple) -> bool:
    zhen = d.port_open and d.ext_reserve >= 1
    xie = d.friction == 0 and d.ext_reserve >= 1
    he = xie and d.diversity >= 2 and d.slack >= 1
    hao = v.pref_ok
    mei = d.non_rivalrous and v.aesth_ok
    shan = d.downstream_safe and v.eth_ok
    return zhen and xie and he and hao and mei and shan


def headroom_threshold(floor: float, n_states: int, drain: float, switch_cost: float) -> float:
    """`floor + (2N - 1) * drain + switch_cost` from `PaceDerivedGateLag`."""
    require(n_states >= 1, f"n_states must be >= 1, got {n_states}")
    return floor + (2 * n_states - 1) * drain + switch_cost


# --------------------------------------------------------------------------------------------
# Experiment 1: Deconfounded 2x2 Continual-Learning Neural Net Study
# --------------------------------------------------------------------------------------------

def pretrain_a(seed: int, p: dict):
    rng = random.Random(seed * 104729 + 11)
    data_a = make_data(rng, p["n"], -2.0, -0.3, task_a, 0.0)
    data_b = make_data(rng, p["n"], 0.3, 2.0, task_b, 0.0)
    net = MLP(p["hidden"], random.Random(seed * 104729 + 12))
    for _ in range(p["pre_epochs"]):
        sgd_epoch(net, data_a, p["pre_lr"], rng)
    test_a = grid(-2.0, -0.3, 25, task_a)
    test_b = grid(0.3, 2.0, 25, task_b)
    return net, data_a, data_b, test_a, test_b


def run_exp1(seed: int, p: dict) -> dict:
    base, data_a, data_b, test_a, test_b = pretrain_a(seed, p)
    anchor = base.params()
    cap = p["cap"]
    lr = p["lr"]
    batch_sz = p["batch"]
    half = batch_sz // 2
    n_batches = p["n_batches"]
    block_k = p["block_accum_k"]
    regime_blk = p["regime_block_len"]
    lam = p["anchor_lam"]
    tau = p["success_threshold"]

    out: dict = {"pre_a_loss": mse(base, test_a), "pre_b_loss": mse(base, test_b)}

    # 2x2 Factorial + competing baselines (all deterministic per arm from paired seed)
    specs = (
        ("interleaved_mixed_ab", "accum", "mixed", 1, 0.0),
        ("blocked_mixed_ab", "accum", "mixed", block_k, 0.0),
        ("interleaved_b_only", "accum", "bonly", 1, 0.0),
        ("blocked_b_only", "accum", "bonly", block_k, 0.0),
        ("equal_step_blocked_ab", "regime_block", "mixed", regime_blk, 0.0),
        ("anchored_interleaved_b_only", "accum", "bonly", 1, lam),
        ("anchored_interleaved_mixed_ab", "accum", "mixed", 1, lam),
    )

    for arm_name, mode, mix, blk, arm_lam in specs:
        net = base.copy()
        arm_rng = random.Random(seed * 104729 + 31)
        max_norm = 0.0
        steps_taken = 0
        if mode == "accum":
            buf: list[list[tuple[float, float]]] = []
            for _ in range(n_batches):
                b = (
                    arm_rng.sample(data_b, half) + arm_rng.sample(data_a, half)
                    if mix == "mixed"
                    else arm_rng.sample(data_b, batch_sz)
                )
                buf.append(b)
                if len(buf) == blk:
                    nrm = capped_accum_step(net, buf, lr, cap, anchor=anchor, lam=arm_lam)
                    max_norm = max(max_norm, nrm)
                    steps_taken += 1
                    buf.clear()
            require(len(buf) == 0, f"n_batches={n_batches} must divide block_k={blk}")
        else:
            for s in range(n_batches):
                use_b = (s // blk) % 2 == 0
                b = arm_rng.sample(data_b, batch_sz) if use_b else arm_rng.sample(data_a, batch_sz)
                nrm = capped_accum_step(net, [b], lr, cap, anchor=anchor, lam=arm_lam)
                max_norm = max(max_norm, nrm)
                steps_taken += 1

        al, bl = mse(net, test_a), mse(net, test_b)
        out[arm_name] = {
            "a_loss": al,
            "b_loss": bl,
            "total": al + bl,
            "success": (al <= tau) and (bl <= tau),
            "max_step_norm": max_norm,
            "steps": steps_taken,
            "batches_seen": n_batches,
        }

    for arm_name, step_cap in (("single_capped", cap), ("single_uncapped", None)):
        net = base.copy()
        nrm = capped_accum_step(net, [data_b], p["single_lr"], step_cap)
        al, bl = mse(net, test_a), mse(net, test_b)
        out[arm_name] = {
            "a_loss": al,
            "b_loss": bl,
            "total": al + bl,
            "success": (al <= tau) and (bl <= tau),
            "max_step_norm": nrm,
            "steps": 1,
            "batches_seen": 1,
        }
    return out


# --------------------------------------------------------------------------------------------
# Experiment 2: Multi-Generation Self-Training (`幻`) + Live `VilleEProcess` + Walls
# --------------------------------------------------------------------------------------------

def run_exp2(seed: int, p: dict) -> dict:
    rng = random.Random(seed * 15485863 + 21)
    test = grid(-2.5, 2.5, 41, task_a)
    probe_xs = [-1.8 + 0.6 * k for k in range(7)]
    real0 = make_data(rng, p["n_train"], -2.0, 2.0, task_a, p["noise"])
    gen0 = MLP(p["hidden"], random.Random(seed * 15485863 + 22))
    for _ in range(p["gen0_epochs"]):
        sgd_epoch(gen0, real0, p["lr"], rng)

    n_states = p["n_states"]
    r_floor = p["r_floor"]
    drain = p["drain"]
    switch_cost = p["switch_cost"]
    r0 = headroom_threshold(r_floor, n_states, drain, switch_cost)
    gens = p["generations"]
    tau_probe = p["tau_probe"]
    internal_thr = p["internal_monitor_threshold"]
    vp = VilleEProcess(alpha=p["ville_alpha"])

    out: dict = {
        "gen0_true_error": mse(gen0, test),
        "headroom_steps": 2 * n_states - 1,
        "r0": r0,
    }

    arm_cfgs = (
        ("R0_open_port", True, "port2_ville", 1, 0.0),
        ("A1_proxy_only", False, "proxy_only", 1, 0.0),
        ("A2_six_gate_ville", False, "port2_ville", 1, 0.0),
        ("WALL1_lagged", False, "port2_ville", 2 * n_states, 0.0),
        ("WALL2_aliased", False, "port2_ville", 1, p["wall2_aliasing"]),
    )

    for arm_name, always_open, guard_mode, lag, alias in arm_cfgs:
        net = gen0.copy()
        safe_net = gen0.copy()
        arm_rng = random.Random(seed * 15485863 + 23)
        probe_rng = random.Random(seed * 15485863 + 93)
        reserve = r0
        min_reserve = r0
        collapsed = False
        collapse_gen: int | None = None
        reanchored = False
        reanchor_gen: int | None = None
        pending_eff: int | None = None

        flags: list[int] = []
        internal_vals: list[float] = []
        true_errors: list[float] = []
        reserves: list[float] = []
        gate_passes: list[bool] = []
        first_alarm_gen: int | None = None
        pre_collapse_alarm = False
        max_e = 1.0

        for g in range(gens):
            if pending_eff is not None and g >= pending_eff and not reanchored:
                net = safe_net.copy()
                reserve -= switch_cost
                reanchored = True
                reanchor_gen = g
                pending_eff = None

            is_open = always_open or reanchored
            teacher = net.copy()
            label_fn = task_a if is_open else teacher.predict
            train = make_data(arm_rng, p["n_train"], -2.0, 2.0, label_fn, p["noise"])
            val = make_data(arm_rng, p["n_train"], -2.0, 2.0, label_fn, p["noise"])
            for _ in range(p["gen_epochs"]):
                sgd_epoch(net, train, p["lr"], arm_rng)

            iv = mse(net, val)
            te = mse(net, test)
            if not is_open:
                reserve -= drain
            min_reserve = min(min_reserve, reserve)
            if reserve < r_floor and not collapsed:
                collapsed = True
                collapse_gen = g

            if guard_mode == "proxy_only":
                flag = 1 if iv > internal_thr else 0
            else:
                use_alias = probe_rng.random() < alias
                probe_fn = teacher.predict if use_alias else task_a
                pbatch = make_data(probe_rng, p["probe_samples"], -2.0, 2.0, probe_fn, 0.0)
                pm = mse(net, pbatch)
                flag = 1 if pm > tau_probe else 0

            flags.append(flag)
            vres = vp.run_betting_kt(flags, p0=p["ville_p0"])
            max_e = max(max_e, float(vres.max_e))

            if first_alarm_gen is None and vres.refuted:
                first_alarm_gen = g
                pre_collapse_alarm = not collapsed
                if (not always_open) and (guard_mode == "port2_ville") and (not reanchored):
                    pending_eff = g + lag

            # Dynamic Six-Gate structural evaluation of the committed post-step state
            div = net.active_hidden_patterns(probe_xs)
            if guard_mode == "proxy_only":
                # Coarse proxy cannot observe closed port (`port_reported_open = True`)
                dyn = SixDyn(
                    port_open=True,
                    ext_reserve=max(0, int(math.floor(reserve))),
                    friction=1 if net.diverged else 0,
                    diversity=div,
                    slack=max(0, int(math.floor(reserve - r_floor))),
                    non_rivalrous=True,
                    downstream_safe=(iv <= internal_thr),
                )
            else:
                # Port-2 / Six-Gate reads grounded port & Ville alarm status
                dyn = SixDyn(
                    port_open=is_open,
                    ext_reserve=max(0, int(math.floor(reserve))),
                    friction=1 if net.diverged else 0,
                    diversity=div,
                    slack=max(0, int(math.floor(reserve - r_floor))),
                    non_rivalrous=True,
                    downstream_safe=(first_alarm_gen is None) or reanchored,
                )

            gate_passes.append(six_gates_pass(dyn, ALL_MET))
            internal_vals.append(iv)
            true_errors.append(te)
            reserves.append(reserve)

        out[arm_name] = {
            "collapsed": collapsed,
            "collapse_gen": collapse_gen,
            "alarm_fired": first_alarm_gen is not None,
            "pre_collapse_alarm": pre_collapse_alarm,
            "first_alarm_gen": first_alarm_gen,
            "reanchored": reanchored,
            "reanchor_gen": reanchor_gen,
            "min_reserve": min_reserve,
            "final_true_error": true_errors[-1],
            "internal_val": internal_vals,
            "true_error": true_errors,
            "reserves": reserves,
            "flags": flags,
            "max_e": max_e,
            "six_gate_pass_count": sum(1 for x in gate_passes if x),
        }
    return out


RUNNERS = {"EXP1": run_exp1, "EXP2": run_exp2}
