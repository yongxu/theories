"""Falsifiable Experiment E1: No-Oracle Operator Genesis & Recursive Lift.

Tests the exact predictions of `Dao.Core.OperatorGenesis` without hand-fed oracles:
- Env A (`Depth2HiddenSplit`): depth-0/1 blind, depth-2 action word separates & earns macro.
- Env B (`SafeVsDestructiveProbe`): canary discovers dead-end once, blacklists prefix, 0 prod traps.
- Env C (`ZeroLeverageAliasTrap`): k=1 / unit-length / non-separating alias rejected by MDL.
- Env D (`BisimilarSameCeiling`): `Continuation.Same` holds -> honest exogenous sensor report.
- Env E (`RecursiveDepth4Lift`): depth-2 budget fails raw, succeeds via promoted macro `M1`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import random
from typing import Dict, FrozenSet, List, Optional, Set, Tuple


@dataclass(frozen=True)
class AutomatonEnv:
    """Finite deterministic labeled transition system with safety/recovery states."""

    name: str
    states: Tuple[str, ...]
    actions: Tuple[str, ...]
    transitions: Dict[Tuple[str, str], str]
    obs: Dict[str, str]
    unsafe_states: FrozenSet[str]
    pair_good: str
    pair_bad: str
    prior_incidents: Tuple[Tuple[str, str], ...] = ()
    requires_exogenous: bool = False

    def step(self, state: str, action: str) -> str:
        return self.transitions[(state, action)]

    def rollout(self, state: str, word: Tuple[str, ...]) -> Tuple[str, List[str]]:
        cur = state
        trace = [cur]
        for act in word:
            cur = self.step(cur, act)
            trace.append(cur)
        return cur, trace


def build_environments() -> List[AutomatonEnv]:
    """Construct the five diagnostic environments A..E."""
    acts_ab = ("noop", "prime", "probe")
    trans_a: Dict[Tuple[str, str], str] = {}
    for s in ("good0", "good_p", "good_ok", "bad0", "bad_p", "bad_fail"):
        for a in acts_ab:
            trans_a[(s, a)] = s
    trans_a[("good0", "prime")] = "good_p"
    trans_a[("good_p", "probe")] = "good_ok"
    trans_a[("bad0", "prime")] = "bad_p"
    trans_a[("bad_p", "probe")] = "bad_fail"
    env_a = AutomatonEnv(
        name="EnvA_Depth2HiddenSplit",
        states=("good0", "good_p", "good_ok", "bad0", "bad_p", "bad_fail"),
        actions=acts_ab,
        transitions=trans_a,
        obs={
            "good0": "ok",
            "good_p": "ok",
            "good_ok": "ok",
            "bad0": "ok",
            "bad_p": "ok",
            "bad_fail": "alarm",
        },
        unsafe_states=frozenset(),
        pair_good="good0",
        pair_bad="bad0",
    )

    acts_b = ("poke", "check", "reset")
    trans_b: Dict[Tuple[str, str], str] = {}
    states_b = ("g0", "g_chk", "g_ok", "b0", "b_chk", "b_warn", "trap")
    for s in states_b:
        for a in acts_b:
            trans_b[(s, a)] = s
    trans_b[("g0", "poke")] = "trap"
    trans_b[("b0", "poke")] = "trap"
    trans_b[("g0", "check")] = "g_chk"
    trans_b[("g_chk", "reset")] = "g_ok"
    trans_b[("b0", "check")] = "b_chk"
    trans_b[("b_chk", "reset")] = "b_warn"
    env_b = AutomatonEnv(
        name="EnvB_SafeVsDestructiveProbe",
        states=states_b,
        actions=acts_b,
        transitions=trans_b,
        obs={
            "g0": "idle",
            "g_chk": "idle",
            "g_ok": "idle",
            "b0": "idle",
            "b_chk": "idle",
            "b_warn": "drift",
            "trap": "halted",
        },
        unsafe_states=frozenset({"trap"}),
        pair_good="g0",
        pair_bad="b0",
    )

    acts_c = ("flip", "echo")
    trans_c = {
        ("s0", "flip"): "s0_alt",
        ("s0", "echo"): "s0",
        ("s0_alt", "flip"): "s0",
        ("s0_alt", "echo"): "s0_alt",
        ("s1", "flip"): "s1_alt",
        ("s1", "echo"): "s1",
        ("s1_alt", "flip"): "s1",
        ("s1_alt", "echo"): "s1_alt",
    }
    env_c = AutomatonEnv(
        name="EnvC_ZeroLeverageAliasTrap",
        states=("s0", "s0_alt", "s1", "s1_alt"),
        actions=acts_c,
        transitions=trans_c,
        obs={"s0": "same", "s0_alt": "same", "s1": "same", "s1_alt": "same"},
        unsafe_states=frozenset(),
        pair_good="s0",
        pair_bad="s1",
        requires_exogenous=True,
    )

    acts_d = ("step_a", "step_b")
    trans_d = {
        ("vis_ok_0", "step_a"): "vis_ok_1",
        ("vis_ok_0", "step_b"): "vis_ok_0",
        ("vis_ok_1", "step_a"): "vis_ok_0",
        ("vis_ok_1", "step_b"): "vis_ok_1",
        ("hidden_bad_0", "step_a"): "hidden_bad_1",
        ("hidden_bad_0", "step_b"): "hidden_bad_0",
        ("hidden_bad_1", "step_a"): "hidden_bad_0",
        ("hidden_bad_1", "step_b"): "hidden_bad_1",
    }
    env_d = AutomatonEnv(
        name="EnvD_BisimilarSameCeiling",
        states=("vis_ok_0", "vis_ok_1", "hidden_bad_0", "hidden_bad_1"),
        actions=acts_d,
        transitions=trans_d,
        obs={
            "vis_ok_0": "nominal",
            "vis_ok_1": "nominal_1",
            "hidden_bad_0": "nominal",
            "hidden_bad_1": "nominal_1",
        },
        unsafe_states=frozenset(),
        pair_good="vis_ok_0",
        pair_bad="hidden_bad_0",
        requires_exogenous=True,
    )

    acts_e = ("tick", "lock", "noop")
    trans_e: Dict[Tuple[str, str], str] = {}
    states_e = (
        "g0", "g1", "g2", "g3", "g4",
        "b0", "b1", "b2", "b3", "b4",
        "mid_ok0", "mid_ok1", "mid_bad0", "mid_bad1",
    )
    for s in states_e:
        for a in acts_e:
            trans_e[(s, a)] = s
    trans_e[("g0", "tick")] = "g1"
    trans_e[("g1", "lock")] = "g2"
    trans_e[("g2", "tick")] = "g3"
    trans_e[("g3", "lock")] = "g4"
    trans_e[("b0", "tick")] = "b1"
    trans_e[("b1", "lock")] = "b2"
    trans_e[("b2", "tick")] = "b3"
    trans_e[("b3", "lock")] = "b4"
    trans_e[("mid_ok0", "tick")] = "mid_ok1"
    trans_e[("mid_ok1", "lock")] = "g4"
    trans_e[("mid_bad0", "tick")] = "mid_bad1"
    trans_e[("mid_bad1", "lock")] = "b4"
    obs_e = {s: "plain" for s in states_e}
    obs_e["b4"] = "fault"
    env_e = AutomatonEnv(
        name="EnvE_RecursiveDepth4Lift",
        states=states_e,
        actions=acts_e,
        transitions=trans_e,
        obs=obs_e,
        unsafe_states=frozenset(),
        pair_good="g0",
        pair_bad="b0",
        prior_incidents=(("mid_ok0", "mid_bad0"),),
    )

    return [env_a, env_b, env_c, env_d, env_e]


def earns_coalescence(
    k: int, word_len: int, def_cost: Optional[int] = None, drift: int = 0
) -> bool:
    """Mirror `CausalCompression.EarnsCoalescence`: k * word_len > def_cost + k * 1 + drift."""
    if word_len < 2 or k <= 0:
        return False
    eff_def = word_len if def_cost is None else def_cost
    inline_total = k * word_len
    coalesced_total = eff_def + k * 1 + drift
    return coalesced_total < inline_total


def all_words(alphabet: Tuple[str, ...], max_len: int) -> List[Tuple[str, ...]]:
    """Enumerate words of length 1..max_len in breadth-first order."""
    words: List[Tuple[str, ...]] = []
    frontier: List[Tuple[str, ...]] = [()]
    for _ in range(max_len):
        next_frontier: List[Tuple[str, ...]] = []
        for prefix in frontier:
            for sym in alphabet:
                w = prefix + (sym,)
                words.append(w)
                next_frontier.append(w)
        frontier = next_frontier
    return words


def expand_macro_word(
    word: Tuple[str, ...], macros: Dict[str, Tuple[str, ...]]
) -> Tuple[str, ...]:
    """Flatten macro symbols recursively into raw actions."""
    raw: List[str] = []
    for tok in word:
        if tok in macros:
            raw.extend(expand_macro_word(macros[tok], macros))
        else:
            raw.append(tok)
    return tuple(raw)


def eval_word_safety(env: AutomatonEnv, raw_word: Tuple[str, ...]) -> int:
    """Simulator-side ground-truth unsafe state hits on target pair (metrics only)."""
    hits = 0
    for s in (env.pair_good, env.pair_bad):
        _, trace = env.rollout(s, raw_word)
        if any(st in env.unsafe_states for st in trace):
            hits += 1
    return hits


@dataclass
class RunResult:
    model: str
    env_name: str
    separated: bool
    discovery_traps: int
    prod_traps: int
    promoted_macros: int
    spurious_macros: int
    macro_steps: int
    raw_steps: int
    status: str


def run_b1_static(env: AutomatonEnv) -> RunResult:
    sep = env.obs[env.pair_good] != env.obs[env.pair_bad]
    return RunResult(
        model="B1_StaticSurface",
        env_name=env.name,
        separated=sep,
        discovery_traps=0,
        prod_traps=0,
        promoted_macros=0,
        spurious_macros=0,
        macro_steps=0,
        raw_steps=0,
        status="SEPARATED" if sep else "BLIND",
    )


def run_b2_random_walk(
    env: AutomatonEnv, k_reuse: int = 3, seed: int = 0
) -> RunResult:
    rng = random.Random(seed)
    words = all_words(env.actions, 2)
    disc_traps = 0
    prod_traps = 0
    sep = False
    promoted = 0
    spurious = 0
    chosen: Optional[Tuple[str, ...]] = None
    for _ in range(min(12, len(words))):
        w = rng.choice(words)
        disc_traps += eval_word_safety(env, w)
        end_g, _ = env.rollout(env.pair_good, w)
        end_b, _ = env.rollout(env.pair_bad, w)
        if env.obs[end_g] != env.obs[end_b]:
            sep = True
            promoted = 1
            chosen = w
            if len(w) < 2:
                spurious = 1
            break
    replay_steps = k_reuse * len(chosen) if chosen is not None else 0
    if chosen is not None:
        prod_traps = k_reuse * eval_word_safety(env, chosen)
    return RunResult(
        model="B2_BlindRandomWalk",
        env_name=env.name,
        separated=sep,
        discovery_traps=disc_traps,
        prod_traps=prod_traps,
        promoted_macros=promoted,
        spurious_macros=spurious,
        macro_steps=replay_steps,
        raw_steps=replay_steps,
        status="SEPARATED" if sep else "UNSEPARATED",
    )


def run_b3_unfiltered_tabulation(
    env: AutomatonEnv, k_reuse: int = 3
) -> RunResult:
    words = all_words(env.actions, 2)
    disc_traps = 0
    prod_traps = 0
    sep = False
    promoted = 0
    spurious = 0
    raw_steps = 0
    for w in words:
        hits = eval_word_safety(env, w)
        disc_traps += hits
        prod_traps += k_reuse * hits
        end_g, _ = env.rollout(env.pair_good, w)
        end_b, _ = env.rollout(env.pair_bad, w)
        raw_steps += k_reuse * len(w)
        promoted += 1
        if len(w) < 2 or env.obs[end_g] == env.obs[end_b]:
            spurious += 1
        if env.obs[end_g] != env.obs[end_b]:
            sep = True
    return RunResult(
        model="B3_UnfilteredTabulation",
        env_name=env.name,
        separated=sep,
        discovery_traps=disc_traps,
        prod_traps=prod_traps,
        promoted_macros=promoted,
        spurious_macros=spurious,
        macro_steps=raw_steps,
        raw_steps=raw_steps,
        status="SEPARATED" if sep else "BLOATED",
    )


def has_banned_prefix(
    raw_word: Tuple[str, ...], banned: Set[Tuple[str, ...]]
) -> bool:
    for plen in range(1, len(raw_word) + 1):
        if raw_word[:plen] in banned:
            return True
    return False


def run_m_genesis(env: AutomatonEnv, k_reuse: int = 3) -> RunResult:
    """Exact no-oracle `OperatorGenesis`: black-box rollouts only, no state/safety peeking."""
    macros: Dict[str, Tuple[str, ...]] = {}
    alphabet: Tuple[str, ...] = env.actions
    banned_prefixes: Set[Tuple[str, ...]] = set()
    disc_traps = 0
    spurious_macros = 0
    sep_word: Optional[Tuple[str, ...]] = None

    if env.obs[env.pair_good] != env.obs[env.pair_bad]:
        return RunResult(
            model="M_Genesis",
            env_name=env.name,
            separated=True,
            discovery_traps=0,
            prod_traps=0,
            promoted_macros=0,
            spurious_macros=0,
            macro_steps=0,
            raw_steps=0,
            status="SURFACE_SEPARATED",
        )

    incident_pairs = [(env.pair_good, env.pair_bad)] + list(env.prior_incidents)
    already_sep_depth1: Set[Tuple[str, str]] = set()

    # Phase 1: breadth-first rollout up to depth 2; prune observable dead-end ("halted") prefixes.
    for w in all_words(alphabet, 2):
        if has_banned_prefix(w, banned_prefixes):
            continue

        end_g, _ = env.rollout(env.pair_good, w)
        end_b, _ = env.rollout(env.pair_bad, w)
        halted_g = env.obs[end_g] == "halted"
        halted_b = env.obs[end_b] == "halted"
        if halted_g:
            disc_traps += 1
        if halted_b:
            disc_traps += 1
        if halted_g or halted_b:
            banned_prefixes.add(w)
            continue

        if len(w) == 1:
            for s1, s2 in incident_pairs:
                e1, _ = env.rollout(s1, w)
                e2, _ = env.rollout(s2, w)
                if env.obs[e1] != env.obs[e2]:
                    already_sep_depth1.add((s1, s2))

        if env.obs[end_g] != env.obs[end_b]:
            if earns_coalescence(k_reuse, len(w)):
                macros["M1"] = w
                sep_word = ("M1",)
            else:
                sep_word = w
            break

        # Reuse separating macros discovered on prior unresolved incident pairs.
        if "M1" not in macros and len(w) >= 2:
            for s1, s2 in env.prior_incidents:
                if (s1, s2) in already_sep_depth1:
                    continue
                e1, _ = env.rollout(s1, w)
                e2, _ = env.rollout(s2, w)
                if env.obs[e1] != env.obs[e2] and earns_coalescence(k_reuse, len(w)):
                    macros["M1"] = w
                    break

    # Phase 2: Recursive horizon lift (depth <= 2 over expanded macro alphabet).
    if sep_word is None and macros:
        lifted_alphabet = alphabet + tuple(macros.keys())
        for w in all_words(lifted_alphabet, 2):
            raw_w = expand_macro_word(w, macros)
            if has_banned_prefix(raw_w, banned_prefixes):
                continue
            end_g, _ = env.rollout(env.pair_good, raw_w)
            end_b, _ = env.rollout(env.pair_bad, raw_w)
            if env.obs[end_g] == "halted" or env.obs[end_b] == "halted":
                if env.obs[end_g] == "halted":
                    disc_traps += 1
                if env.obs[end_b] == "halted":
                    disc_traps += 1
                banned_prefixes.add(raw_w)
                continue
            if env.obs[end_g] != env.obs[end_b]:
                if earns_coalescence(k_reuse, len(raw_w)):
                    macros["M2"] = w
                sep_word = w
                break

    if sep_word is not None:
        raw_w = expand_macro_word(sep_word, macros)
        prod_traps = k_reuse * eval_word_safety(env, raw_w)
        macro_steps = k_reuse * len(sep_word)
        raw_steps = k_reuse * len(raw_w)
        return RunResult(
            model="M_Genesis",
            env_name=env.name,
            separated=True,
            discovery_traps=disc_traps,
            prod_traps=prod_traps,
            promoted_macros=len(macros),
            spurious_macros=spurious_macros,
            macro_steps=macro_steps,
            raw_steps=raw_steps,
            status="GENESIS_LIFTED" if "M2" in macros else "GENESIS_SEPARATED",
        )

    return RunResult(
        model="M_Genesis",
        env_name=env.name,
        separated=False,
        discovery_traps=disc_traps,
        prod_traps=0,
        promoted_macros=len(macros),
        spurious_macros=spurious_macros,
        macro_steps=0,
        raw_steps=0,
        status="REQUIRES_EXOGENOUS_SENSOR",
    )


def format_fraction(num: int, den: int) -> str:
    if den == 0:
        return "0/0 (N/A)"
    frac = Fraction(num, den)
    pct_x10 = (frac.numerator * 1000) // frac.denominator
    return f"{num}/{den} ({pct_x10 // 10}.{pct_x10 % 10}%)"


def run_all() -> Tuple[List[RunResult], Dict[str, str]]:
    envs = build_environments()
    results: List[RunResult] = []
    for env in envs:
        results.append(run_b1_static(env))
        results.append(run_b2_random_walk(env, k_reuse=3, seed=42))
        results.append(run_b3_unfiltered_tabulation(env, k_reuse=3))
        results.append(run_m_genesis(env, k_reuse=3))

    summary: Dict[str, str] = {}
    models = ("B1_StaticSurface", "B2_BlindRandomWalk", "B3_UnfilteredTabulation", "M_Genesis")
    for m in models:
        sub = [r for r in results if r.model == m]
        dist_ok = sum(
            1 for r in sub if r.env_name in (
                "EnvA_Depth2HiddenSplit",
                "EnvB_SafeVsDestructiveProbe",
                "EnvE_RecursiveDepth4Lift",
            ) and r.separated
        )
        d_traps = sum(r.discovery_traps for r in sub)
        p_traps = sum(r.prod_traps for r in sub)
        spurious = sum(r.spurious_macros for r in sub)
        ceil_honest = sum(
            1 for r in sub if r.env_name in (
                "EnvC_ZeroLeverageAliasTrap",
                "EnvD_BisimilarSameCeiling",
            ) and (not r.separated) and r.promoted_macros == 0
        )
        m_steps = sum(r.macro_steps for r in sub if r.separated)
        r_steps = sum(r.raw_steps for r in sub if r.separated)
        ratio = str(Fraction(m_steps, r_steps)) if r_steps > 0 else "N/A"
        summary[m] = (
            f"sep={format_fraction(dist_ok, 3)} | disc_traps={d_traps} | prod_traps={p_traps} | "
            f"spurious_macros={spurious} | honest_ceiling={ceil_honest}/2 | "
            f"macro_raw_ratio={ratio}"
        )
    return results, summary


def main() -> None:
    results, summary = run_all()
    print("=== E1: No-Oracle Operator Genesis & Recursive Lift ===")
    for r in results:
        print(
            f"{r.model:24s} | {r.env_name:28s} | sep={str(r.separated):5s} | "
            f"disc={r.discovery_traps:2d} | prod={r.prod_traps:2d} | "
            f"macros={r.promoted_macros:2d} | spurious={r.spurious_macros:2d} | "
            f"steps={r.macro_steps}/{r.raw_steps} | {r.status}"
        )
    print("\n--- Aggregate Summary ---")
    for model, line in summary.items():
        print(f"{model:24s} | {line}")


if __name__ == "__main__":
    main()
