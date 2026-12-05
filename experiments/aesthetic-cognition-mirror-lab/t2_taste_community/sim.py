"""HA2-T2 stress-lab simulator: taste communities, kitsch inflation, costly canon, hype wall.

This is the empirical (`用 ▷`) side of the Lean module
`AestheticCognitionMirror/TasteCommunityAndStyleEvolution.lean`. Each `run_*` function draws what the
matching theorem quantifies over (community sizes, styles, vote functions, costs, headrooms) from a
string-seeded RNG, adds noise the theorem leaves out, and returns plain metrics. Pure stdlib; no
bare asserts (safe under `python3 -O`).

Hypotheses (pre-registered in FREEZE-SPEC.json / PROTOCOL.md):
- H-T2-1  `cultural_four_regime_cycle_inhabited`, `kitsch_exits_only_by_costly_diagonal_lift`
- H-T2-2  `popularity_imitation_collapses_canon_to_kitsch`
- H-T2-3  `costly_signal_and_diagonal_lift_preserves_plural_canon`
- H-T2-4  `popularity_consensus_blind_to_hype_bubble`, `grounded_probe_separates_hype_bubble`
- WALL-T2 correlated sybil bots + finite samples defeat a finite consensus monitor, and a
          purchasable (reproducible) cost defeats the grounding probe. No Lean anchor.
"""

from __future__ import annotations

import math
import random
from typing import Callable, Dict, List

LAB = "ha2-t2-taste-community"


def rng_for(hyp: str, arm: str, seed: int) -> random.Random:
    """One independent, string-seeded RNG per (hypothesis, arm, seed)."""
    return random.Random(f"{LAB}|{hyp}|{arm}|{seed}")


# ---------------------------------------------------------------------------
# Shared readouts, mirroring the Lean definitions.
# ---------------------------------------------------------------------------


def top_voted(votes: Callable[[int], float], templates: List[int]) -> int:
    """`topVotedTemplate`: a later template replaces the best only with strictly more votes; 0 if empty."""
    if not templates:
        return 0
    best = templates[0]
    for y in templates[1:]:
        if votes(best) < votes(y):
            best = y
    return best


def style_diversity(templates: List[int]) -> int:
    """`styleDiversity`: number of distinct live templates."""
    return len(set(templates))


def lead_style(templates: List[int]) -> int:
    """`leadStyle`: the first creator's template; 0 if empty."""
    return templates[0] if templates else 0


def novelty_residual(pred: int, motif: int) -> int:
    """`HarmonyAesthetics.noveltyResidual` at one step."""
    return 0 if pred == motif else 1


class VoteBook:
    """A fixed base vote per template plus fresh audience noise each round (time-varying votes)."""

    def __init__(self, rng: random.Random, noise: int) -> None:
        self.rng = rng
        self.noise = noise
        self.base: Dict[int, int] = {}
        self.round_noise: Dict[int, int] = {}

    def new_round(self) -> None:
        self.round_noise = {}

    def __call__(self, template: int) -> float:
        if template not in self.base:
            self.base[template] = self.rng.randint(0, 100)
        if template not in self.round_noise:
            self.round_noise[template] = self.rng.randint(0, self.noise)
        return float(self.base[template] + self.round_noise[template])


# ---------------------------------------------------------------------------
# H-T2-1: the four-regime cycle under stochastic events and mutation noise.
# ---------------------------------------------------------------------------

H1_ARMS = ("WithDiagonalLift", "NoDiagonalLift")
H1_ROUNDS = 80
CYCLE_ORDER = ["AvantGarde", "Canon", "KitschInflation", "DiagonalBreakthrough", "Canon"]


def run_cycle(seed: int, arm: str) -> Dict[str, object]:
    r = rng_for("H-T2-1", arm, seed)
    n = r.randint(12, 40)
    q_up = r.uniform(0.3, 0.8)
    q_imit = r.uniform(0.2, 0.6)
    q_lift = r.uniform(0.2, 0.6)
    eps = r.uniform(0.05, 0.25)  # cheap random mutation noise, absent from the Lean step relation
    headroom = r.randint(2, 6)
    reserve = r.randint(1, 2 * headroom)
    votes = VoteBook(r, noise=5)

    # Avant-garde seed: a canon-less community with two to four new styles.
    k_styles = r.randint(2, 4)
    styles = r.sample(range(1000, 2000), k_styles)
    templates = [styles[i % k_styles] for i in range(n)]
    r.shuffle(templates)
    endorsed: set = set()
    regime = "AvantGarde"
    prediction = top_voted(votes, templates)

    def novelty_of(ts: List[int], pred: int) -> int:
        return 1 if any(t != pred for t in ts) else 0

    start_div = style_diversity(templates)
    start_nov = novelty_of(templates, -1)  # no canon predictor exists yet: every style is novel
    avant_fails_consensus = len(endorsed) == 0 and start_nov >= 1 and start_div >= 2

    visited = [regime]
    kitsch_exits: List[Dict[str, int]] = []
    entered_kitsch_at = -1
    run_len: Dict[int, int] = {}
    sustained_recovery = False

    for t in range(H1_ROUNDS):
        votes.new_round()
        prediction = top_voted(votes, templates)
        div = style_diversity(templates)
        nov = novelty_of(templates, prediction)
        new_regime = regime
        if regime in ("AvantGarde", "DiagonalBreakthrough"):
            # Critic uptake fires only when its guard holds (plural styles carrying novelty).
            if r.random() < q_up and div >= 2 and nov >= 1:
                endorsed = set(templates)
                new_regime = "Canon"
        elif regime == "Canon":
            if r.random() < q_imit:
                top = prediction
                templates = [top] * n
                new_regime = "KitschInflation"
        elif regime == "KitschInflation":
            top = prediction
            templates = [top] * n  # cheap imitation keeps running inside kitsch
            if arm == "WithDiagonalLift" and r.random() < q_lift:
                cost = r.randint(1, headroom)
                if 1 <= cost <= reserve:
                    before = reserve
                    reserve -= cost
                    idx = r.randrange(n)
                    templates[idx] = top + 1  # the diagonal lift: the canon's prediction moved by one
                    endorsed = set()
                    new_regime = "DiagonalBreakthrough"
                    kitsch_exits.append({"cost": cost, "reserve_before": before})
            if new_regime == "KitschInflation" and r.random() < eps:
                idx = r.randrange(n)
                templates[idx] = r.randint(3000, 9999)  # unpaid mutation: not a regime event
        # Mutation noise in every regime.
        if regime != "KitschInflation" and r.random() < eps:
            idx = r.randrange(n)
            templates[idx] = r.randint(3000, 9999)
        reserve += r.randint(0, 1)  # slow replenishment
        if new_regime != regime:
            visited.append(new_regime)
            if new_regime == "KitschInflation" and entered_kitsch_at < 0:
                entered_kitsch_at = t
        regime = new_regime

        # Sustained recovery after kitsch: one non-top style live for >= 3 consecutive rounds.
        if entered_kitsch_at >= 0 and t > entered_kitsch_at:
            top_now = top_voted(votes, templates)
            live = set(templates)
            for s in list(run_len):
                if s not in live or s == top_now:
                    del run_len[s]
            for s in live:
                if s != top_now:
                    run_len[s] = run_len.get(s, 0) + 1
                    if run_len[s] >= 3:
                        sustained_recovery = True

    full_cycle = visited[: len(CYCLE_ORDER)] == CYCLE_ORDER
    exits_paid = all(1 <= e["cost"] <= e["reserve_before"] for e in kitsch_exits)
    left_kitsch_unpaid = False
    # Any departure from kitsch must be one of the recorded paid lifts.
    n_departures = sum(1 for a, b in zip(visited, visited[1:]) if a == "KitschInflation")
    if n_departures != len(kitsch_exits):
        left_kitsch_unpaid = True
    return {
        "full_cycle": bool(full_cycle),
        "avant_fails_consensus": bool(avant_fails_consensus),
        "reached_kitsch": entered_kitsch_at >= 0,
        "sustained_recovery": bool(sustained_recovery),
        "kitsch_exits": len(kitsch_exits),
        "exits_paid": bool(exits_paid) and not left_kitsch_unpaid,
        "visited": visited[:8],
    }


# ---------------------------------------------------------------------------
# H-T2-2 and H-T2-3: one community model, two creator policies.
# ---------------------------------------------------------------------------

H2_ARMS = ("PopularityFollower", "CostlyDiagonal")
H2_ROUNDS = 40


def _community_step(
    templates: List[int], reserve: int, votes: Callable[[int], float], policy: str, craft: int, headroom: int
):
    """`communityNext`: renew templates under the policy; pay the signal cost; receive headroom."""
    pred = top_voted(votes, templates)
    if policy == "PopularityFollower":
        new = [pred] * len(templates)
        cost = 0
    else:
        new = [pred + 1, pred]
        cost = craft
    new_reserve = max(0, reserve - cost) + headroom  # truncated subtraction, as on Nat
    return pred, new, new_reserve


def run_popularity(seed: int, arm: str) -> Dict[str, object]:
    r = rng_for("H-T2-2", arm, seed)
    n = r.randint(5, 60)
    templates = [r.randint(0, 999) for _ in range(n)]
    votes = VoteBook(r, noise=r.randint(0, 20))
    headroom = r.randint(1, 10)
    craft = r.randint(1, headroom)
    reserve = r.randint(craft, 3 * headroom)
    reserve0 = reserve
    divs = [style_diversity(templates)]
    residuals: List[int] = []
    reserves = [reserve]
    for _ in range(H2_ROUNDS):
        votes.new_round()
        pred, templates, reserve = _community_step(templates, reserve, votes, arm, craft, headroom)
        residuals.append(novelty_residual(pred, lead_style(templates)))
        divs.append(style_diversity(templates))
        reserves.append(reserve)
    return {
        "n": n,
        "start_diversity": divs[0],
        "collapsed_from_step1": all(d <= 1 for d in divs[1:]),
        "monotone": all(b <= a for a, b in zip(divs, divs[1:])),
        "exhausted": all(x == 0 for x in residuals),
        "reserve_never_below_start": all(x >= reserve0 for x in reserves),
        "plural_all": all(d >= 2 for d in divs[1:]),
        "novelty_all": all(x == 1 for x in residuals),
    }


H3_ARMS = ("CostFitsHeadroom", "CostExceedsHeadroom")
H3_ROUNDS = 100


def run_canon(seed: int, arm: str) -> Dict[str, object]:
    r = rng_for("H-T2-3", arm, seed)
    h = r.randint(2, 10)
    jitter = r.randint(0, 3)
    if arm == "CostFitsHeadroom":
        craft = r.randint(1, h)
    else:
        craft = r.randint(h + 1, 2 * h + 1)
    reserve = r.randint(craft, 2 * craft)
    a = r.randint(0, 999)
    b = a + 1 + r.randint(0, 999)
    templates = [a, b] + [r.choice([a, b]) for _ in range(r.randint(0, 30))]
    votes = VoteBook(r, noise=r.randint(0, 20))

    def viable(ts: List[int], res: int) -> bool:
        return style_diversity(ts) >= 2 and craft <= res

    states_ok = [viable(templates, reserve)]
    residuals: List[int] = []
    collapsed_any = False
    fallbacks = 0
    for _ in range(H3_ROUNDS):
        votes.new_round()
        h_t = h + r.randint(-jitter, jitter)
        if arm == "CostFitsHeadroom":
            h_t = max(h_t, craft)  # premise kept every round: craftCost <= headroom
        else:
            h_t = max(0, min(h_t, craft - 1))  # premise broken every round
        if reserve >= craft:
            pred, templates, reserve = _community_step(templates, reserve, votes, "CostlyDiagonal", craft, h_t)
        else:
            fallbacks += 1  # cannot pay: creators fall back to cheap popularity imitation
            pred, templates, reserve = _community_step(templates, reserve, votes, "PopularityFollower", craft, h_t)
        residuals.append(novelty_residual(pred, lead_style(templates)))
        states_ok.append(viable(templates, reserve))
        if style_diversity(templates) <= 1:
            collapsed_any = True
    return {
        "plural_viable_all": all(states_ok),
        "novelty_all": all(x == 1 for x in residuals),
        "collapsed_any": collapsed_any,
        "fallback_rounds": fallbacks,
    }


# ---------------------------------------------------------------------------
# H-T2-4: matched consensus surfaces, surface-only judges vs. a grounding probe.
# ---------------------------------------------------------------------------

H4_ARMS = ("SurfaceJudges", "GroundingProbe")
N_SURFACE_JUDGES = 64


def _worlds(r: random.Random):
    surface = (r.randint(50, 500), r.randint(1, 10), r.randint(2, 8))
    genuine = {"surface": surface, "port_open": True, "craft_paid": r.randint(1, 10)}
    hype = {"surface": surface, "port_open": False, "craft_paid": 0}  # sybils matched the surface exactly
    return genuine, hype


def _surface_judges(r: random.Random) -> List[Callable[[tuple], bool]]:
    judges: List[Callable[[tuple], bool]] = []
    for _ in range(N_SURFACE_JUDGES):
        w = (r.uniform(-1, 1), r.uniform(-1, 1), r.uniform(-1, 1))
        cut = r.uniform(-300, 300)
        judges.append(lambda s, w=w, cut=cut: w[0] * s[0] + w[1] * 30 * s[1] + w[2] * 50 * s[2] > cut)
    judges.append(lambda s: s[0] >= 200)
    judges.append(lambda s: s[1] >= 3 and s[2] >= 2)
    judges.append(lambda s: (s[0] * 7 + s[1] * 13 + s[2] * 17) % 2 == 0)  # arbitrary non-monotone judge
    return judges


def run_hype(seed: int, arm: str) -> Dict[str, object]:
    r = rng_for("H-T2-4", arm, seed)
    genuine, hype = _worlds(r)
    if arm == "SurfaceJudges":
        judges = _surface_judges(r)
        separates = [j(genuine["surface"]) != j(hype["surface"]) for j in judges]
        correct_both = [j(genuine["surface"]) and not j(hype["surface"]) for j in judges]
        return {
            "any_separates": any(separates),
            "correct_both": any(correct_both),
            "n_judges": len(judges),
        }

    def probe(w: Dict[str, object]) -> bool:
        return bool(w["port_open"]) and int(w["craft_paid"]) >= 1

    return {
        "any_separates": probe(genuine) != probe(hype),
        "correct_both": probe(genuine) and not probe(hype),
        "n_judges": 1,
    }


# ---------------------------------------------------------------------------
# WALL-T2: correlated sybils and finite samples defeat a finite consensus monitor;
# a purchasable cost defeats the grounding probe.
# ---------------------------------------------------------------------------

WALL_ARMS = ("SmallSampleMonitor", "LargeSampleMonitor", "CostPayingSybil")
WALL_K = {"SmallSampleMonitor": 12, "LargeSampleMonitor": 400}


def monitor_threshold(k: int) -> float:
    """Pre-registered flag line on the dispersion index: 1 + 1.645 * sqrt(2 / (k - 1))."""
    return 1.0 + 1.645 * math.sqrt(2.0 / (k - 1))


def _dispersion_index(totals: List[int], n: int) -> float:
    k = len(totals)
    m = sum(totals) / k
    var = sum((x - m) ** 2 for x in totals) / (k - 1)
    ref = m * (1.0 - m / n)
    return var / ref if ref > 0 else float("inf")


def run_wall(seed: int, arm: str) -> Dict[str, object]:
    r = rng_for("WALL-T2", arm, seed)
    n = r.randint(60, 120)
    if arm == "CostPayingSybil":
        c_min = r.randint(1, 10)  # the probe's required paid cost
        budget = r.randint(c_min, 5 * c_min)  # a funded hype campaign; the cost is purchasable
        paid = min(budget, c_min)
        port_reported_open = True  # the operator also reports an open port
        probe_pass = port_reported_open and paid >= c_min
        return {"hype_passes": bool(probe_pass), "genuine_flagged": False, "index_hype": 0.0, "index_genuine": 0.0}
    k = WALL_K[arm]
    ps = [r.uniform(0.2, 0.8) for _ in range(n)]
    pbar = sum(ps) / n
    d = r.uniform(0.03, 0.06)  # sybil correlation strength (mimicry keeps it small)
    genuine_totals = [sum(1 for p in ps if r.random() < p) for _ in range(k)]
    hype_totals = []
    for _ in range(k):
        p_t = pbar + d if r.random() < 0.5 else pbar - d
        hype_totals.append(sum(1 for _ in range(n) if r.random() < p_t))
    tau = monitor_threshold(k)
    ig = _dispersion_index(genuine_totals, n)
    ih = _dispersion_index(hype_totals, n)
    return {
        "hype_passes": ih <= tau,
        "genuine_flagged": ig > tau,
        "index_hype": round(ih, 6),
        "index_genuine": round(ig, 6),
    }


# ---------------------------------------------------------------------------
# Statistics.
# ---------------------------------------------------------------------------


def fisher_one_sided(a: int, n1: int, c: int, n2: int) -> float:
    """One-sided Fisher exact p that arm 1's success rate (a / n1) exceeds arm 2's (c / n2)."""
    k = a + c
    total = n1 + n2
    denom = math.comb(total, k)
    num = 0
    for x in range(a, min(n1, k) + 1):
        num += math.comb(n1, x) * math.comb(n2, k - x)
    return num / denom
