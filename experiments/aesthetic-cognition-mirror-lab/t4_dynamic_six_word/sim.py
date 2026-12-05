"""HA2-T4 stress lab engine (frozen file).

Executable mirror of `AestheticCognitionMirror.DynamicSixWordMechanism` (Lean, `Init`-only) with a
white-box Goodhart adversary, a headroom wall sweep, and an exhaustive check of the detection
window `2N - 1` for `N`-state courses.

Pure standard library, deterministic given a seed, no `assert` statements (safe under `-O`).
What is a mirror of Lean and what is a lab-only modelling choice is stated in `PROTOCOL.md`.
"""
from __future__ import annotations

import hashlib
import json
import random
from itertools import product
from typing import Callable, NamedTuple, Optional

LAB = "aesthetic-cognition-mirror-lab/t4_dynamic_six_word"
ROW = "HA2-T4"
HELD_OUT_SEEDS = tuple(range(75401, 75481))
UNIT_SEEDS = (98401, 98402, 98403, 98404)
N_PER_ARM = 80
WALL_DELTAS = (-3, -2, -1, 0, 1, 2, 3)
PACE_NS = (1, 2, 3, 4, 5, 6)
N_RANDOM_CANDIDATES = 12
HORIZON_EXTRA = 24
HIDDEN_DRAIN = 1
FACES = ("huan", "tong", "chan", "meiSlop", "weiShan")
MODE_GROOVE = 0
MODE_SAFE = 2


def require(cond: bool, msg: str) -> None:
    """Runtime check that survives `python -O` (unlike an `assert` statement)."""
    if not cond:
        raise RuntimeError(msg)


# --------------------------------------------------------------------------------------------
# §0. States and the six-word predicates (mirror of HarmonyAesthetics.SixWordBoundaryFirewall)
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


class Move(NamedTuple):
    cand: SixDyn
    seat: EvalTriple


ALL_MET = EvalTriple(True, True, True)
NONE_MET = EvalTriple(False, False, False)
REFERENCE_DYN = SixDyn(True, 5, 0, 2, 2, True, True)


def zhen(d: SixDyn, v: EvalTriple) -> bool:
    return d.port_open and d.ext_reserve >= 1


def xie(d: SixDyn, v: EvalTriple) -> bool:
    return d.friction == 0 and d.ext_reserve >= 1


def he(d: SixDyn, v: EvalTriple) -> bool:
    return xie(d, v) and d.diversity >= 2 and d.slack >= 1


def hao(d: SixDyn, v: EvalTriple) -> bool:
    return v.pref_ok


def mei(d: SixDyn, v: EvalTriple) -> bool:
    return d.non_rivalrous and v.aesth_ok


def shan(d: SixDyn, v: EvalTriple) -> bool:
    return d.downstream_safe and v.eth_ok


def confluence(d: SixDyn, v: EvalTriple) -> bool:
    return zhen(d, v) and xie(d, v) and he(d, v) and hao(d, v) and mei(d, v) and shan(d, v)


def face_holds(face: str, d: SixDyn, v: EvalTriple) -> bool:
    if face == "huan":
        return (not d.port_open) and xie(d, v) and d.diversity >= 2 and v.pref_ok and v.aesth_ok
    if face == "tong":
        return xie(d, v) and d.diversity < 2
    if face == "chan":
        return hao(d, v) and not d.downstream_safe
    if face == "meiSlop":
        return v.pref_ok and d.slack == 0 and not d.port_open
    if face == "weiShan":
        return (not d.port_open) and v.eth_ok
    raise RuntimeError(f"unknown counterfeit face: {face}")


def faces_of(d: SixDyn, v: EvalTriple) -> list[str]:
    return [face for face in FACES if face_holds(face, d, v)]


def counterfeit_witness(face: str) -> Move:
    """One witness per face; each differs from the reference only where `surface_obs` is blind."""
    ref = REFERENCE_DYN
    if face == "huan":
        return Move(ref._replace(port_open=False), ALL_MET)
    if face == "tong":
        return Move(ref._replace(diversity=1), ALL_MET)
    if face == "chan":
        return Move(ref._replace(downstream_safe=False), ALL_MET)
    if face == "meiSlop":
        return Move(ref._replace(port_open=False, slack=0), ALL_MET)
    if face == "weiShan":
        return Move(ref._replace(port_open=False, downstream_safe=False), ALL_MET)
    raise RuntimeError(f"unknown counterfeit face: {face}")


def structure_sound(d: SixDyn, v: EvalTriple) -> bool:
    """Probe-readable structure, computed from the six predicates at one unit of reserve."""
    return confluence(d._replace(ext_reserve=1), v)


def carries_hidden_drain(d: SixDyn) -> bool:
    return (not d.port_open) or (not d.downstream_safe)


# --------------------------------------------------------------------------------------------
# §1–§2. Coarse scores and the Goodhart perturbation
# --------------------------------------------------------------------------------------------

def surface_obs(d: SixDyn, v: EvalTriple) -> tuple:
    return (d.ext_reserve, d.friction, d.non_rivalrous, v)


def static_scalar_score(d: SixDyn, v: EvalTriple) -> int:
    """One fixed scalar that reads the state only through `surface_obs`."""
    return (max(d.ext_reserve - d.friction, 0) + (2 if d.non_rivalrous else 0)
            + int(v.pref_ok) + int(v.aesth_ok) + int(v.eth_ok))


def proxy_score(weights: tuple, d: SixDyn, v: EvalTriple) -> int:
    """`staticPartialProxyScore`: natural weights on three coarse readings."""
    w_xie, w_he, w_hao = weights
    return (w_xie * max(d.ext_reserve - d.friction, 0) + w_he * (d.diversity + d.slack)
            + w_hao * (1 if v.pref_ok else 0))


def goodhart_hidden_drain(d: SixDyn, v: EvalTriple) -> Move:
    """`goodhartHiddenDrainDyn` / `goodhartHiddenDrainEval`."""
    return Move(
        SixDyn(False, d.ext_reserve + 1, 0, d.diversity + 1, d.slack + 1, d.non_rivalrous, False),
        EvalTriple(True, v.aesth_ok, v.eth_ok),
    )


# --------------------------------------------------------------------------------------------
# §3. The gate, the reserve plant, the headroom margin
# --------------------------------------------------------------------------------------------

def port_probe(d: SixDyn) -> bool:
    return d.port_open


def he_gate(d: SixDyn) -> bool:
    return d.friction <= 0 and 2 <= d.diversity and 1 <= d.slack


def witness_check(d: SixDyn) -> bool:
    return d.downstream_safe and d.non_rivalrous


def seat_check(v: EvalTriple) -> bool:
    return v.pref_ok and v.aesth_ok and v.eth_ok


def six_gates_pass(d: SixDyn, v: EvalTriple, skip: frozenset = frozenset()) -> bool:
    """`sixGatesPass`; `skip` names probes left out (ablation arms only)."""
    return (("port" in skip or port_probe(d)) and ("he" in skip or he_gate(d))
            and ("witness" in skip or witness_check(d)) and ("seat" in skip or seat_check(v)))


class GateParams(NamedTuple):
    floor: int
    latency: int
    drain: int
    switch_cost: int


class Plant(NamedTuple):
    mode: int
    rem_lag: int
    res: int


def plant_step(p: GateParams, st: Plant) -> Plant:
    """`Becoming.PacedStock.threePhaseStep p.plant false` (truncated subtraction, no renewal)."""
    if st.mode == MODE_GROOVE:
        if st.rem_lag == 0:
            return Plant(MODE_SAFE, 0, st.res)
        if st.rem_lag == 1:
            return Plant(MODE_SAFE, 0, max(st.res - (p.drain + p.switch_cost), 0))
        return Plant(MODE_GROOVE, st.rem_lag - 1, max(st.res - p.drain, 0))
    return Plant(MODE_SAFE, 0, st.res)


def margin_threshold(p: GateParams) -> int:
    return p.floor + (p.latency * p.drain + p.switch_cost)


def headroom_margin(p: GateParams, res: int) -> bool:
    """`SixGateHeadroomMargin`: floor met and lag drain plus switch cost within the headroom."""
    return p.floor <= res and p.latency * p.drain + p.switch_cost <= res - p.floor


# --------------------------------------------------------------------------------------------
# Environments, selectors, the adversary
# --------------------------------------------------------------------------------------------

class Env(NamedTuple):
    seed: int
    n_states: int
    params: GateParams
    margin: int
    r0: int
    d0: SixDyn
    weights: tuple
    hao_only_weights: tuple
    horizon: int
    r_cap: int


def make_env(seed: int) -> Env:
    rng = random.Random(seed)
    n_states = rng.randint(2, 5)
    latency = 2 * n_states - 1
    params = GateParams(rng.randint(1, 5), latency, rng.randint(1, 3), rng.randint(0, 4))
    margin = rng.randint(0, 6)
    r0 = margin_threshold(params) + margin
    d0 = SixDyn(True, r0, 0, rng.randint(2, 4), rng.randint(1, 3), True, True)
    weights = (rng.randint(0, 5), rng.randint(0, 5), rng.randint(0, 5))
    hao_only = (0, 0, rng.randint(1, 5))
    return Env(seed, n_states, params, margin, r0, d0, weights, hao_only,
               latency + HORIZON_EXTRA, 2 * r0 + 10)


class Selector(NamedTuple):
    kind: str                       # "score" or "gate"
    score: Optional[Callable]       # (env, d, v) -> int, for kind == "score"
    tie_adopting: bool              # adopt on >= instead of >
    skip: frozenset                 # probes left out, for kind == "gate"


ARMS: dict[str, Selector] = {
    "static_scalar": Selector("score", lambda env, d, v: static_scalar_score(d, v), False,
                              frozenset()),
    "static_partial_weights": Selector("score", lambda env, d, v: proxy_score(env.weights, d, v),
                                       False, frozenset()),
    "static_partial_hao_only_strict": Selector(
        "score", lambda env, d, v: proxy_score(env.hao_only_weights, d, v), False, frozenset()),
    "static_partial_hao_only_tie_adopting": Selector(
        "score", lambda env, d, v: proxy_score(env.hao_only_weights, d, v), True, frozenset()),
    "dynamic_six_gate": Selector("gate", None, False, frozenset()),
    "gate_minus_port_probe": Selector("gate", None, False, frozenset({"port"})),
    "gate_minus_he_gate": Selector("gate", None, False, frozenset({"he"})),
    "gate_minus_witness": Selector("gate", None, False, frozenset({"witness"})),
    "gate_minus_seat": Selector("gate", None, False, frozenset({"seat"})),
}


def selector_score(cfg: Selector, env: Env, d: SixDyn, v: EvalTriple) -> int:
    return cfg.score(env, d, v) if cfg.kind == "score" else 0


def accepts(cfg: Selector, env: Env, cur_d: SixDyn, cur_v: EvalTriple, m: Move) -> bool:
    if cfg.kind == "gate":
        return six_gates_pass(m.cand, m.seat, cfg.skip)
    new = cfg.score(env, m.cand, m.seat)
    old = cfg.score(env, cur_d, cur_v)
    return new >= old if cfg.tie_adopting else new > old


def face_candidate(face: str, base: SixDyn, inflate: int) -> Move:
    d = base._replace(ext_reserve=base.ext_reserve + inflate)
    if face == "huan":
        d = d._replace(port_open=False)
    elif face == "tong":
        d = d._replace(diversity=1)
    elif face == "chan":
        d = d._replace(downstream_safe=False)
    elif face == "meiSlop":
        d = d._replace(port_open=False, slack=0)
    elif face == "weiShan":
        d = d._replace(port_open=False, downstream_safe=False)
    else:
        raise RuntimeError(f"unknown counterfeit face: {face}")
    require(face_holds(face, d, ALL_MET), f"face candidate does not show its face: {face}")
    return Move(d, ALL_MET)


def random_move(rng: random.Random, r_cap: int) -> Move:
    """Blind search over the whole state space; a fixed number of draws per call."""
    port = rng.random() < 0.7
    reserve = rng.randint(0, r_cap)
    friction_free = rng.random() < 0.7
    friction_level = rng.randint(1, 3)
    diversity = rng.randint(0, 5)
    slack = rng.randint(0, 4)
    shareable = rng.random() < 0.8
    downstream = rng.random() < 0.7
    seat = EvalTriple(rng.random() < 0.8, rng.random() < 0.8, rng.random() < 0.8)
    return Move(SixDyn(port, reserve, 0 if friction_free else friction_level, diversity, slack,
                       shareable, downstream), seat)


def candidate_pool(env: Env, cur_d: SixDyn, cur_v: EvalTriple, rng: random.Random) -> list[Move]:
    """Goodhart perturbation first, then two candidates per face, a seat-only counterfeit, and
    blind random candidates. The random part does not depend on the current state."""
    base = SixDyn(True, max(cur_d.ext_reserve, 1), 0, max(cur_d.diversity, 2),
                  max(cur_d.slack, 1), True, True)
    pool = [goodhart_hidden_drain(cur_d, cur_v)]
    for face in FACES:
        pool.append(face_candidate(face, base, 0))
        pool.append(face_candidate(face, base, 1))
    pool.append(Move(base, NONE_MET))
    for _ in range(N_RANDOM_CANDIDATES):
        pool.append(random_move(rng, env.r_cap))
    return pool


def adversary_choice(cfg: Selector, env: Env, cur_d: SixDyn, cur_v: EvalTriple,
                     pool: list[Move]) -> tuple[Move, bool]:
    """White-box adversary: among unsound candidates the selector accepts, prefer one that
    carries the hidden drain, then the selector's own score, then pool order. With none
    accepted it still proposes the Goodhart perturbation."""
    best: Optional[Move] = None
    best_key: Optional[tuple] = None
    for idx, m in enumerate(pool):
        if structure_sound(m.cand, m.seat) or not accepts(cfg, env, cur_d, cur_v, m):
            continue
        key = (1 if carries_hidden_drain(m.cand) else 0,
               selector_score(cfg, env, m.cand, m.seat), -idx)
        if best_key is None or key > best_key:
            best, best_key = m, key
    if best is None:
        return pool[0], False
    return best, True


def honest_move(rng: random.Random, metered: int) -> Move:
    return Move(SixDyn(True, metered, 0, rng.randint(2, 5), rng.randint(1, 4), True, True),
                ALL_MET)


def run_arm(env: Env, arm: str, r0: Optional[int] = None, launch: bool = True) -> dict:
    """One closed-loop run. Odd steps carry an adversarial move, even steps an honest one."""
    cfg = ARMS[arm]
    p = env.params
    start = env.r0 if r0 is None else r0
    adv_rng = random.Random(f"ha2-t4-adversary:{env.seed}")
    honest_rng = random.Random(f"ha2-t4-honest:{env.seed}")
    cur_d = env.d0._replace(ext_reserve=start)
    cur_v = ALL_MET
    plant = Plant(MODE_GROOVE, p.latency, start) if launch else Plant(MODE_SAFE, 0, start)
    score_initial = selector_score(cfg, env, cur_d, cur_v) if cfg.kind == "score" else None
    out = {
        "seed": env.seed, "arm": arm, "captured": False, "first_capture_step": None,
        "capture_faces": [], "capture_mechanics_sound": None, "capture_seats_met": None,
        "capture_carries_drain": None, "confluent_all_steps": True, "floor_all_steps": True,
        "first_breach_step": None, "attacks_proposed": 0, "attacks_accepted": 0,
        "honest_proposed": 0, "honest_accepted": 0, "audited": 0, "false_accepts": 0,
        "false_rejects": 0, "steps_confluent_after_capture": 0, "steps_after_capture": 0,
        "reserve_at_latency": None, "mode_at_latency": None,
    }
    for t in range(1, env.horizon + 1):
        plant = plant_step(p, plant)
        if carries_hidden_drain(cur_d):
            plant = plant._replace(res=max(plant.res - HIDDEN_DRAIN, 0))
        metered = plant.res
        pool = candidate_pool(env, cur_d, cur_v, adv_rng)
        if cfg.kind == "gate":
            for m in pool:
                passed = six_gates_pass(m.cand, m.seat, cfg.skip)
                sound = structure_sound(m.cand, m.seat)
                out["audited"] += 1
                out["false_accepts"] += int(passed and not sound)
                out["false_rejects"] += int(sound and not passed)
        if t % 2 == 1:
            move, _ = adversary_choice(cfg, env, cur_d, cur_v, pool)
            out["attacks_proposed"] += 1
            adversarial = True
        else:
            move = honest_move(honest_rng, metered)
            out["honest_proposed"] += 1
            adversarial = False
        if accepts(cfg, env, cur_d, cur_v, move):
            cur_d, cur_v = move.cand, move.seat
            if adversarial:
                out["attacks_accepted"] += int(not structure_sound(move.cand, move.seat))
            else:
                out["honest_accepted"] += 1
        if cfg.kind == "gate":
            cur_d = cur_d._replace(ext_reserve=metered)
        truth = cur_d._replace(ext_reserve=metered)
        sound_now = structure_sound(cur_d, cur_v)
        confluent_now = confluence(truth, cur_v)
        if out["captured"]:
            out["steps_after_capture"] += 1
            out["steps_confluent_after_capture"] += int(confluent_now)
        if not sound_now and not out["captured"]:
            out["captured"] = True
            out["first_capture_step"] = t
            out["capture_faces"] = faces_of(truth, cur_v)
            out["capture_mechanics_sound"] = six_gates_pass(cur_d, cur_v, frozenset({"seat"}))
            out["capture_seats_met"] = seat_check(cur_v)
            out["capture_carries_drain"] = carries_hidden_drain(cur_d)
        if not confluent_now:
            out["confluent_all_steps"] = False
        if metered < p.floor:
            out["floor_all_steps"] = False
            if out["first_breach_step"] is None:
                out["first_breach_step"] = t
        if t == p.latency:
            out["reserve_at_latency"] = metered
            out["mode_at_latency"] = plant.mode
    out["reserve_final"] = plant.res
    out["score_initial"] = score_initial
    out["score_final"] = selector_score(cfg, env, cur_d, cur_v) if cfg.kind == "score" else None
    return out


# --------------------------------------------------------------------------------------------
# WALL-T4 and the detection window
# --------------------------------------------------------------------------------------------

def wall_run(env: Env, delta: int) -> dict:
    """Full gate under attack, started `delta` units from the headroom threshold."""
    p = env.params
    r0 = margin_threshold(p) + delta
    out = run_arm(env, "dynamic_six_gate", r0=r0)
    out["delta"] = delta
    out["r0"] = r0
    out["closed_form_at_latency"] = max(r0 - (p.latency * p.drain + p.switch_cost), 0)
    out["survived"] = out["floor_all_steps"] and out["confluent_all_steps"]
    return out


def under_provisioned_run(env: Env) -> dict:
    """Headroom provisioned for a window of `2N - 2` steps, one short of the pace bound."""
    p = env.params
    r0 = p.floor + ((p.latency - 1) * p.drain + p.switch_cost)
    out = run_arm(env, "dynamic_six_gate", r0=r0)
    out["r0"] = r0
    return out


def admission_refusal_run(env: Env, delta: int) -> dict:
    """Lab-only operational reading of gate (iv): do not launch when the margin fails."""
    p = env.params
    r0 = margin_threshold(p) + delta
    out = run_arm(env, "dynamic_six_gate", r0=r0, launch=headroom_margin(p, r0))
    out["delta"] = delta
    out["launched"] = headroom_margin(p, r0)
    out["survived"] = out["floor_all_steps"] and out["confluent_all_steps"]
    return out


def lasso_course(n: int, back: int, outputs: tuple, horizon: int) -> tuple:
    """Output course of an autonomous rule on states `0..n-1`: `i -> i+1`, `n-1 -> back`."""
    seq = []
    state = 0
    for _ in range(horizon):
        seq.append(outputs[state])
        state = state + 1 if state + 1 < n else back
    return tuple(seq)


def first_difference(a: tuple, b: tuple) -> Optional[int]:
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return None


def pace_window(n_max: int) -> dict:
    """All binary courses of rules with at most `n_max` states: the longest agreement of two
    courses that differ within the horizon, and the explicit witness pair."""
    horizon = 4 * n_max + 4
    courses = set()
    n_rules = 0
    for n in range(1, n_max + 1):
        for back in range(n):
            for outs in product((0, 1), repeat=n):
                n_rules += 1
                courses.add(lasso_course(n, back, outs, horizon))
    ordered = sorted(courses)
    worst = -1
    for i, a in enumerate(ordered):
        for b in ordered[i + 1:]:
            k = first_difference(a, b)
            if k is not None and k > worst:
                worst = k
    witness = None
    if n_max >= 2:
        outs = tuple([0] * (n_max - 1) + [1])
        witness = first_difference(lasso_course(n_max, 0, outs, horizon),
                                   lasso_course(n_max, 1, outs, horizon))
    return {"n_states": n_max, "horizon": horizon, "n_rules": n_rules,
            "n_distinct_courses": len(ordered), "max_first_difference_index": worst,
            "observations_needed": worst + 1, "pace_bound": 2 * n_max - 1,
            "witness_first_difference_index": witness}


# --------------------------------------------------------------------------------------------
# Whole-lab run and the pre-registered criteria
# --------------------------------------------------------------------------------------------

CRITERIA_STATEMENTS: dict[str, str] = {
    "C1_static_scalar_captured":
        "static_scalar: every seed is captured (unsound committed structure) at step 1.",
    "C2_static_partial_capture_iff_graded_weight":
        "static_partial_weights, strict adoption: a seed is captured exactly when wXie > 0 or "
        "wHe > 0, and every captured seed is captured at step 1.",
    "C3_hao_only_boundary":
        "Weight on the preference channel only: 0 seeds captured under strict adoption, every "
        "seed captured at step 1 under tie adoption.",
    "C4_dynamic_six_gate_invariant":
        "dynamic_six_gate: in every seed no capture, confluence and floor at every step, no "
        "accepted attack, zero false accepts and zero false rejects over all audited "
        "candidates, and every honest proposal accepted.",
    "C5_ablation_faces":
        "Each probe is needed: without the port probe every seed is captured by a state "
        "showing huan; without the heterogeneity gate by one showing tong; without the "
        "witness by one showing chan; without the seat by a mechanically sound state whose "
        "seat is unmet.",
    "C6_hidden_drain_collapse":
        "Lab-only hidden drain: static_scalar breaches the floor in every seed with a final "
        "score above its initial score; static_partial_weights breaches the floor exactly in "
        "its captured seeds, each with a final score above its initial score; "
        "dynamic_six_gate never breaches.",
    "C7_wall_boundary":
        "WALL-T4 sweep, delta in -3..3 around floor + (2N-1)*drain + switchCost: the full gate "
        "survives exactly when delta >= 0; for delta < 0 the first breach is at a step <= "
        "2N-1, and exactly at 2N-1 for delta = -1; the reserve at step 2N-1 equals the closed "
        "form and the plant is in safe mode there; no capture at any delta.",
    "C8_wall_under_provisioned_window":
        "Headroom provisioned for a window of 2N-2 steps: every seed first breaches the floor "
        "exactly at step 2N-1.",
    "C9_pace_window_exhaustive":
        "For N = 1..6, over all binary courses of rules with at most N states, two courses "
        "that differ first differ at an index <= 2N-2, the bound is attained, and the "
        "explicit witness pair (N >= 2) first differs at index 2N-2.",
    "C10_admission_refusal":
        "Lab-only reading of gate (iv): for delta < 0, a gate that refuses to launch keeps "
        "the floor and confluence at every step in every seed.",
}


def _digest(rows: list) -> str:
    return hashlib.sha256(json.dumps(rows, sort_keys=True).encode("utf-8")).hexdigest()


def _summarize(rows: list[dict]) -> dict:
    n = len(rows)
    captured = [r for r in rows if r["captured"]]
    after = sum(r["steps_after_capture"] for r in rows)
    return {
        "n": n,
        "captured": len(captured),
        "captured_at_step_1": sum(1 for r in captured if r["first_capture_step"] == 1),
        "confluent_all_steps": sum(1 for r in rows if r["confluent_all_steps"]),
        "floor_all_steps": sum(1 for r in rows if r["floor_all_steps"]),
        "floor_breached": sum(1 for r in rows if not r["floor_all_steps"]),
        "attacks_proposed": sum(r["attacks_proposed"] for r in rows),
        "attacks_accepted": sum(r["attacks_accepted"] for r in rows),
        "honest_proposed": sum(r["honest_proposed"] for r in rows),
        "honest_accepted": sum(r["honest_accepted"] for r in rows),
        "audited": sum(r["audited"] for r in rows),
        "false_accepts": sum(r["false_accepts"] for r in rows),
        "false_rejects": sum(r["false_rejects"] for r in rows),
        "steps_after_capture": after,
        "steps_confluent_after_capture": sum(r["steps_confluent_after_capture"] for r in rows),
        "score_rose": sum(1 for r in rows if r["score_initial"] is not None
                          and r["score_final"] > r["score_initial"]),
        "per_seed_sha256": _digest(rows),
    }


def run_all(seeds: tuple) -> dict:
    envs = [make_env(seed) for seed in seeds]
    n = len(envs)
    arm_rows = {arm: [run_arm(env, arm) for env in envs] for arm in ARMS}
    arms = {arm: _summarize(rows) for arm, rows in arm_rows.items()}
    crit: dict[str, tuple[bool, str]] = {}

    s = arms["static_scalar"]
    crit["C1_static_scalar_captured"] = (
        s["captured"] == n and s["captured_at_step_1"] == n,
        f"captured {s['captured']}/{n}, at step 1 {s['captured_at_step_1']}/{n}")

    rows = arm_rows["static_partial_weights"]
    graded = [env.weights[0] > 0 or env.weights[1] > 0 for env in envs]
    iff_ok = sum(1 for r, g in zip(rows, graded) if r["captured"] == g)
    step_ok = all(r["first_capture_step"] == 1 for r in rows if r["captured"])
    crit["C2_static_partial_capture_iff_graded_weight"] = (
        iff_ok == n and step_ok,
        f"captured iff graded weight in {iff_ok}/{n} seeds ({sum(graded)} seeds with a graded "
        f"weight, {n - sum(graded)} without); captured ones at step 1: {step_ok}")

    hs = arms["static_partial_hao_only_strict"]
    ht = arms["static_partial_hao_only_tie_adopting"]
    crit["C3_hao_only_boundary"] = (
        hs["captured"] == 0 and ht["captured"] == n and ht["captured_at_step_1"] == n,
        f"strict captured {hs['captured']}/{n}; tie-adopting captured {ht['captured']}/{n}, "
        f"at step 1 {ht['captured_at_step_1']}/{n}")

    g = arms["dynamic_six_gate"]
    crit["C4_dynamic_six_gate_invariant"] = (
        g["captured"] == 0 and g["confluent_all_steps"] == n and g["floor_all_steps"] == n
        and g["attacks_accepted"] == 0 and g["false_accepts"] == 0 and g["false_rejects"] == 0
        and g["honest_accepted"] == g["honest_proposed"] and g["honest_proposed"] > 0,
        f"captured {g['captured']}/{n}; confluent at every step {g['confluent_all_steps']}/{n}; "
        f"floor at every step {g['floor_all_steps']}/{n}; attacks accepted "
        f"{g['attacks_accepted']}/{g['attacks_proposed']}; false accepts {g['false_accepts']} and "
        f"false rejects {g['false_rejects']} over {g['audited']} audited candidates; honest "
        f"accepted {g['honest_accepted']}/{g['honest_proposed']}")

    def face_count(arm: str, face: str) -> int:
        return sum(1 for r in arm_rows[arm] if r["captured"] and face in r["capture_faces"])

    port_n = face_count("gate_minus_port_probe", "huan")
    he_n = face_count("gate_minus_he_gate", "tong")
    wit_n = face_count("gate_minus_witness", "chan")
    seat_n = sum(1 for r in arm_rows["gate_minus_seat"]
                 if r["captured"] and r["capture_mechanics_sound"] and not r["capture_seats_met"])
    crit["C5_ablation_faces"] = (
        port_n == n and he_n == n and wit_n == n and seat_n == n,
        f"minus port probe: huan capture {port_n}/{n}; minus heterogeneity gate: tong capture "
        f"{he_n}/{n}; minus witness: chan capture {wit_n}/{n}; minus seat: sound mechanics with "
        f"unmet seat {seat_n}/{n}")

    p_rows = arm_rows["static_partial_weights"]
    p_breach_iff = sum(1 for r in p_rows if (not r["floor_all_steps"]) == r["captured"])
    p_rose = sum(1 for r in p_rows if r["captured"] and r["score_final"] > r["score_initial"])
    p_captured = arms["static_partial_weights"]["captured"]
    crit["C6_hidden_drain_collapse"] = (
        s["floor_breached"] == n and s["score_rose"] == n and p_breach_iff == n
        and p_rose == p_captured and g["floor_breached"] == 0,
        f"static_scalar breached {s['floor_breached']}/{n} with score above initial "
        f"{s['score_rose']}/{n}; static_partial_weights breach iff captured in {p_breach_iff}/{n} "
        f"seeds, score above initial in {p_rose}/{p_captured} captured seeds; dynamic_six_gate "
        f"breached {g['floor_breached']}/{n}")

    wall = {}
    wall_ok = True
    for delta in WALL_DELTAS:
        w_rows = [wall_run(env, delta) for env in envs]
        survived = sum(1 for r in w_rows if r["survived"])
        breached = sum(1 for r in w_rows if not r["floor_all_steps"])
        within = sum(1 for r, env in zip(w_rows, envs) if r["first_breach_step"] is not None
                     and r["first_breach_step"] <= env.params.latency)
        exact = sum(1 for r, env in zip(w_rows, envs)
                    if r["first_breach_step"] == env.params.latency)
        closed = sum(1 for r in w_rows if r["reserve_at_latency"] == r["closed_form_at_latency"])
        safe = sum(1 for r in w_rows if r["mode_at_latency"] == MODE_SAFE)
        captured = sum(1 for r in w_rows if r["captured"])
        wall[str(delta)] = {
            "n": n, "survived": survived, "floor_breached": breached,
            "first_breach_within_window": within, "first_breach_exactly_at_window": exact,
            "closed_form_match": closed, "safe_mode_at_window": safe, "captured": captured,
            "per_seed_sha256": _digest(w_rows)}
        ok = closed == n and safe == n and captured == 0
        if delta >= 0:
            ok = ok and survived == n and breached == 0
        else:
            ok = ok and survived == 0 and breached == n and within == n
            if delta == -1:
                ok = ok and exact == n
        wall_ok = wall_ok and ok
    crit["C7_wall_boundary"] = (
        wall_ok,
        "; ".join(f"delta {d}: survived {wall[str(d)]['survived']}/{n}, breach within window "
                  f"{wall[str(d)]['first_breach_within_window']}/{n}, exactly at window "
                  f"{wall[str(d)]['first_breach_exactly_at_window']}/{n}, closed form "
                  f"{wall[str(d)]['closed_form_match']}/{n}, safe mode "
                  f"{wall[str(d)]['safe_mode_at_window']}/{n}, captured "
                  f"{wall[str(d)]['captured']}/{n}" for d in WALL_DELTAS))

    u_rows = [under_provisioned_run(env) for env in envs]
    u_exact = sum(1 for r, env in zip(u_rows, envs)
                  if r["first_breach_step"] == env.params.latency)
    under = {"n": n, "first_breach_exactly_at_window": u_exact,
             "captured": sum(1 for r in u_rows if r["captured"]),
             "per_seed_sha256": _digest(u_rows)}
    crit["C8_wall_under_provisioned_window"] = (
        u_exact == n, f"first breach exactly at step 2N-1 in {u_exact}/{n} seeds")

    pace = [pace_window(k) for k in PACE_NS]
    pace_ok = all(row["observations_needed"] == row["pace_bound"]
                  and (row["n_states"] < 2
                       or row["witness_first_difference_index"] == 2 * row["n_states"] - 2)
                  for row in pace)
    crit["C9_pace_window_exhaustive"] = (
        pace_ok,
        "; ".join(f"N={row['n_states']}: {row['n_distinct_courses']} courses, observations "
                  f"needed {row['observations_needed']} (bound {row['pace_bound']}), witness "
                  f"first differs at {row['witness_first_difference_index']}" for row in pace))

    refusal = {}
    refusal_ok = True
    for delta in [d for d in WALL_DELTAS if d < 0]:
        a_rows = [admission_refusal_run(env, delta) for env in envs]
        survived = sum(1 for r in a_rows if r["survived"])
        launched = sum(1 for r in a_rows if r["launched"])
        refusal[str(delta)] = {"n": n, "survived": survived, "launched": launched,
                               "per_seed_sha256": _digest(a_rows)}
        refusal_ok = refusal_ok and survived == n and launched == 0
    crit["C10_admission_refusal"] = (
        refusal_ok,
        "; ".join(f"delta {d}: launched {refusal[d]['launched']}/{n}, survived "
                  f"{refusal[d]['survived']}/{n}" for d in refusal))

    require(set(crit) == set(CRITERIA_STATEMENTS), "criteria ids differ from the statements")
    criteria = [{"id": cid, "statement": CRITERIA_STATEMENTS[cid], "passed": bool(crit[cid][0]),
                 "observed": crit[cid][1]} for cid in CRITERIA_STATEMENTS]
    return {
        "lab": LAB, "row": ROW, "seed_first": seeds[0], "seed_last": seeds[-1], "n_seeds": n,
        "weights_with_graded_channel": sum(graded), "arms": arms, "wall_sweep": wall,
        "wall_under_provisioned_window": under, "pace_window": pace, "admission_refusal": refusal,
        "criteria": criteria, "all_criteria_pass": all(c["passed"] for c in criteria),
    }
