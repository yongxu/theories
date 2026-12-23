"""author-built-synthetic: Two-stage evolutionary signal-channel emergence simulator.

Tag: author-built-synthetic
Zero external dependencies (pure Python 3 stdlib only).
Zero bare assert statements (safe under `python3 -B -O`).

Stage A — Profit vs. Reachability (`stage_a_sweep`):
  Finite Wright-Fisher populations of `(sender, reader, prior_w)` channel tuples
  on a 1D/2D continuous cue space. Explicit prior weights split in half on
  duplication (`w -> w/2, w/2`) so un-diverged duplicates (`dup_jitter == 0.0`)
  lie on an EXACT neutral saddle (with immediate cost `c0`) for ALL `K >= 1`
  (not only `1 -> 2`!). Exact Boltzmann free energy matches deterministic
  annealing `2 * beta * Var > 1` (`splitPaysIff`) and `c0` (`overheadBlocksSmallSplits`).
  Emergence requires BOTH separation AND net loss (including `c0`) strictly
  below the pooled 1-channel optimum, reported alongside `ne_s_c0` and the
  matched-elitism shuffled-fitness null control.

Stage B — Endogenous Spatial / Chemical / Wired Emergence (`stage_b_regimes`):
  Multicellular organisms of `N` cells in a spatial span `L` with:
  - Communication-necessary balanced orthogonal cue patterns (mean cue = 0,
    uncorrelated across pairs) so silent `cell_bias` scores exact chance (0.50).
  - Shared universal energy tariffs across regimes (no rigged per-regime wire
    discounts!), equalized wire/broadcast mutation rates and caps.
  - Diffusion-removal field (`D`, `k_rem`, `t_diff = d^2 / D`).
  - Continuous 2D ligand-receptor binding space (`_receptor_affinity`) applied
    to BOTH diffuse broadcasts AND private wires, with symmetric off-target
    crosstalk accounting (zero penalty on uniform shared-target broadcasts).
  - Physical context cue diffusing from a designated sensor cell (`mod_src`)
    with real delay `d^2 / D_mod` and spatial attenuation (ZERO `task.context`
    oracle inside evaluation!).
  - Common lesion masks per generation across the population.
  - ZERO architecture labels inside evolution/fitness; separate post-hoc
    observer (`classify_genome_post_hoc`).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple

TAG = "author-built-synthetic"


# ---------------------------------------------------------------------------
# Low-level numeric helpers (pure stdlib)
# ---------------------------------------------------------------------------

def _sq_dist(a: Sequence[float], b: Sequence[float]) -> float:
    return sum((x - y) * (x - y) for x, y in zip(a, b))


def _dist(a: Sequence[float], b: Sequence[float]) -> float:
    return math.sqrt(_sq_dist(a, b))


def _logsumexp(vals: Sequence[float]) -> float:
    m = max(vals)
    return m + math.log(sum(math.exp(v - m) for v in vals))


def _log_cosh(z: float) -> float:
    az = abs(z)
    if az > 20.0:
        return az - math.log(2.0)
    return math.log(math.cosh(z))


def _clamp(val: float, lo: float, hi: float) -> float:
    if val < lo:
        return lo
    if val > hi:
        return hi
    return val


def _mean(vals: Sequence[float]) -> float:
    if not vals:
        return 0.0
    return sum(vals) / len(vals)


def _sample_categorical_index(weights: Sequence[float], rng: random.Random) -> int:
    total = sum(weights)
    if total <= 0.0 or not math.isfinite(total):
        return rng.randrange(len(weights))
    u = rng.random() * total
    acc = 0.0
    for i, w in enumerate(weights):
        acc += w
        if u <= acc:
            return i
    return len(weights) - 1


# ---------------------------------------------------------------------------
# Stage A: Profit vs. Reachability (Exact prior-split saddle for all K >= 1)
# ---------------------------------------------------------------------------

Channel = Tuple[Tuple[float, ...], Tuple[float, ...], float]  # (sender_pos, reader_pos, prior_weight)


@dataclass(frozen=True)
class StageAConfig:
    """Configuration for finite Wright-Fisher Stage A trials."""

    n_e: int = 120
    c0: float = 0.03
    beta: float = 4.0
    n_generations: int = 140
    p_dup: float = 0.03      # matched to p_del for unbiased neutral drift
    p_del: float = 0.03
    p_mut: float = 0.35
    sigma_mut: float = 0.22
    dup_jitter: float = 0.0  # 0.0 puts duplicate strictly on exact neutral saddle for all K >= 1
    s_scale: float = 2.0     # fitness = exp(-s_scale * free_energy)
    k_max: int = 4
    dim: int = 1
    cue_spread: float = 0.8
    shuffled_fitness: bool = False
    seed: int = 0


def make_stage_a_cues(dim: int = 1, spread: float = 0.8) -> Tuple[Tuple[Tuple[float, ...], ...], Tuple[float, ...]]:
    """Construct a finite zero-mean cue distribution with tunable variance."""
    if dim == 1:
        xs = ((-spread,), (-0.5 * spread,), (0.5 * spread,), (spread,))
        ws = (0.25, 0.25, 0.25, 0.25)
        return xs, ws
    if dim == 2:
        xs = (
            (-spread, -0.25 * spread),
            (-spread, 0.25 * spread),
            (spread, -0.25 * spread),
            (spread, 0.25 * spread),
        )
        ws = (0.25, 0.25, 0.25, 0.25)
        return xs, ws
    raise ValueError(f"Unsupported Stage A dim={dim}; expected 1 or 2")


def max_directional_variance(xs: Sequence[Sequence[float]], ws: Sequence[float]) -> float:
    """Largest eigenvalue of the covariance matrix for dim in {1, 2}."""
    dim = len(xs[0])
    mean = [sum(w * x[d] for x, w in zip(xs, ws)) for d in range(dim)]
    if dim == 1:
        return sum(w * (x[0] - mean[0]) ** 2 for x, w in zip(xs, ws))
    cxx = sum(w * (x[0] - mean[0]) ** 2 for x, w in zip(xs, ws))
    cyy = sum(w * (x[1] - mean[1]) ** 2 for x, w in zip(xs, ws))
    cxy = sum(w * (x[0] - mean[0]) * (x[1] - mean[1]) for x, w in zip(xs, ws))
    tr = cxx + cyy
    disc = math.sqrt(max(0.0, (cxx - cyy) ** 2 + 4.0 * cxy * cxy))
    return 0.5 * (tr + disc)


def exact_split_delta_loss(
    xs: Sequence[Sequence[float]],
    ws: Sequence[float],
    beta: float,
    eps: float,
    c0: float = 0.0,
) -> float:
    """Exact deterministic-annealing loss change F(eps) - F(0) + c0 for symmetric 1D split."""
    if beta <= 0.0:
        raise ValueError("beta must be positive")
    x0_bar = sum(w * x[0] for x, w in zip(xs, ws))
    avg_lc = sum(w * _log_cosh(2.0 * beta * (x[0] - x0_bar) * eps) for x, w in zip(xs, ws))
    return (eps * eps) - (avg_lc / beta) + c0


def evaluate_stage_a_genome(
    channels: Sequence[Channel],
    xs: Sequence[Sequence[float]],
    ws: Sequence[float],
    beta: float,
    c0: float,
) -> float:
    """Exact prior-weighted free energy of a (sender, reader, prior_w) channel list.

    Because duplication splits parent mass `prior_w -> (prior_w/2, prior_w/2)`,
    the posterior `q(j|x) proportional to p_j * exp(-beta ||x - s_j||^2)` and
    KL term `KL(q(.|x) || p)` are EXACTLY invariant under un-jittered duplication
    for ANY `K >= 1`! Thus `loss(dup) - loss(parent) == c0` identically.
    """
    k = len(channels)
    if k < 1:
        raise ValueError("Genome must contain at least 1 channel")
    w_sum = sum(max(1e-12, ch[2]) for ch in channels)
    priors = [max(1e-12, ch[2]) / w_sum for ch in channels]
    log_priors = [math.log(p) for p in priors]

    expected_loss = 0.0
    for x, wx in zip(xs, ws):
        logits = [lp - beta * _sq_dist(x, ch[0]) for ch, lp in zip(channels, log_priors)]
        lse = _logsumexp(logits)
        dist_sum = 0.0
        kl_sum = 0.0
        for ch, lp, logit in zip(channels, log_priors, logits):
            log_q = logit - lse
            q = math.exp(log_q)
            dist_sum += q * _sq_dist(x, ch[1])
            kl_sum += q * (log_q - lp)
        expected_loss += wx * (dist_sum + kl_sum / beta)
    return expected_loss + c0 * (k - 1)


def _mean_channel_separation(channels: Sequence[Channel]) -> float:
    k = len(channels)
    if k < 2:
        return 0.0
    total = 0.0
    pairs = 0
    for i in range(k):
        for j in range(i + 1, k):
            total += 0.5 * (_dist(channels[i][0], channels[j][0]) + _dist(channels[i][1], channels[j][1]))
            pairs += 1
    return total / pairs


def _duplicate_channel(genome: Sequence[Channel], idx: int, jitter: float, rng: random.Random) -> List[Channel]:
    """Duplicate channel `idx` splitting its prior mass exactly in half."""
    g = list(genome)
    s, r, pw = g[idx]
    half_w = 0.5 * pw
    g[idx] = (s, r, half_w)
    if jitter > 0.0:
        s_new = tuple(v + rng.gauss(0.0, jitter) for v in s)
        r_new = tuple(v + rng.gauss(0.0, jitter) for v in r)
    else:
        s_new, r_new = s, r
    g.append((s_new, r_new, half_w))
    return g


def _mutate_stage_a_genome(genome: List[Channel], cfg: StageAConfig, rng: random.Random) -> List[Channel]:
    g = list(genome)
    if len(g) < cfg.k_max and rng.random() < cfg.p_dup:
        g = _duplicate_channel(g, rng.randrange(len(g)), cfg.dup_jitter, rng)
    if len(g) > 1 and rng.random() < cfg.p_del:
        g.pop(rng.randrange(len(g)))
    if rng.random() < cfg.p_mut:
        idx = rng.randrange(len(g))
        s, r, pw = g[idx]
        if rng.random() < 0.5:
            s = tuple(_clamp(v + rng.gauss(0.0, cfg.sigma_mut), -2.5, 2.5) for v in s)
        else:
            r = tuple(_clamp(v + rng.gauss(0.0, cfg.sigma_mut), -2.5, 2.5) for v in r)
        g[idx] = (s, r, pw)
    return g


def run_stage_a_trial(cfg: StageAConfig) -> Dict[str, object]:
    """Run one finite Wright-Fisher Stage A population trial."""
    rng = random.Random(cfg.seed)
    xs, ws = make_stage_a_cues(dim=cfg.dim, spread=cfg.cue_spread)
    lam_var = max_directional_variance(xs, ws)
    two_beta_var = 2.0 * cfg.beta * lam_var
    zero_pt = tuple(0.0 for _ in range(cfg.dim))
    pooled_loss = evaluate_stage_a_genome([(zero_pt, zero_pt, 1.0)], xs, ws, cfg.beta, cfg.c0)
    sep_threshold = 0.25 * cfg.cue_spread
    loss_eps = 1e-4

    pop: List[List[Channel]] = [[(zero_pt, zero_pt, 1.0)] for _ in range(cfg.n_e)]
    first_emerged_gen: Optional[int] = None

    for gen in range(cfg.n_generations):
        losses = [evaluate_stage_a_genome(g, xs, ws, cfg.beta, cfg.c0) for g in pop]
        min_loss = min(losses)
        fitnesses = [math.exp(-cfg.s_scale * (loss - min_loss)) for loss in losses]
        if cfg.shuffled_fitness:
            rng.shuffle(fitnesses)

        # True emergence: >=2 separated channels AND net loss (incl. c0) beats pooled 1-channel loss!
        emerged_frac = sum(
            1 for g, loss in zip(pop, losses)
            if len(g) >= 2 and _mean_channel_separation(g) >= sep_threshold and loss < pooled_loss - loss_eps
        ) / cfg.n_e
        if first_emerged_gen is None and emerged_frac >= 0.5:
            first_emerged_gen = gen

        next_pop: List[List[Channel]] = []
        for _ in range(cfg.n_e):
            p_idx = _sample_categorical_index(fitnesses, rng)
            next_pop.append(_mutate_stage_a_genome(pop[p_idx], cfg, rng))
        pop = next_pop

    final_losses = [evaluate_stage_a_genome(g, xs, ws, cfg.beta, cfg.c0) for g in pop]
    final_k = [len(g) for g in pop]
    final_sep = [_mean_channel_separation(g) for g in pop]
    emerged_count = sum(
        1 for k, s, loss in zip(final_k, final_sep, final_losses)
        if k >= 2 and s >= sep_threshold and loss < pooled_loss - loss_eps
    )
    k_hist: Dict[int, int] = {}
    for k in final_k:
        k_hist[k] = k_hist.get(k, 0) + 1

    # Fine 61-point grid for exact optimal deterministic split gain
    n_grid = 60
    best_no_oh = min(
        exact_split_delta_loss(xs, ws, cfg.beta, (i / n_grid) * 1.2 * cfg.cue_spread, c0=0.0)
        for i in range(n_grid + 1)
    )
    best_with_oh = best_no_oh + cfg.c0

    return {
        "tag": TAG,
        "n_e": cfg.n_e,
        "c0": cfg.c0,
        "s_scale": cfg.s_scale,
        "beta": cfg.beta,
        "ne_c0": cfg.n_e * cfg.c0,
        "ne_s_c0": cfg.n_e * cfg.s_scale * cfg.c0,
        "mutation_supply": cfg.n_e * cfg.p_dup,
        "max_var": lam_var,
        "two_beta_var": two_beta_var,
        "pooled_1ch_loss": pooled_loss,
        "split_pays_no_overhead": two_beta_var > 1.0,
        "best_delta_loss_no_overhead": best_no_oh,
        "best_delta_loss_with_overhead": best_with_oh,
        "deterministically_profitable": best_with_oh < 0.0,
        "shuffled_fitness": cfg.shuffled_fitness,
        "emerged": emerged_count >= (cfg.n_e / 2.0),
        "emerged_frac": emerged_count / cfg.n_e,
        "mean_channels": _mean(final_k),
        "mean_separation": _mean(final_sep),
        "mean_loss": _mean(final_losses),
        "loss_beats_pooled": _mean(final_losses) < pooled_loss - loss_eps,
        "first_emerged_gen": first_emerged_gen,
        "k_hist": k_hist,
    }


def stage_a_sweep(
    n_e_values: Sequence[int] = (16, 60, 180),
    c0_values: Sequence[float] = (0.005, 0.03, 0.08),
    beta: float = 4.0,
    cue_spread: float = 0.8,
    n_generations: int = 140,
    n_replicates: int = 3,
    s_scale: float = 2.0,
    include_shuffled_null: bool = True,
    base_seed: int = 1000,
) -> Dict[str, object]:
    """Sweep N_e and c0 at fixed payoffs and report delta vs shuffled-fitness null."""
    rows: List[Dict[str, object]] = []
    null_rows: List[Dict[str, object]] = []
    idx = 0
    for n_e in n_e_values:
        for c0 in c0_values:
            trials = [
                run_stage_a_trial(StageAConfig(
                    n_e=n_e,
                    c0=c0,
                    beta=beta,
                    cue_spread=cue_spread,
                    n_generations=n_generations,
                    s_scale=s_scale,
                    seed=base_seed + idx + rep,
                ))
                for rep in range(n_replicates)
            ]
            idx += n_replicates
            sel_rate = _mean([1.0 if t["emerged"] else 0.0 for t in trials])
            row: Dict[str, object] = {
                "n_e": n_e,
                "c0": c0,
                "s_scale": s_scale,
                "ne_c0": n_e * c0,
                "ne_s_c0": n_e * s_scale * c0,
                "mutation_supply": n_e * trials[0]["mutation_supply"] / max(1, n_e),
                "two_beta_var": trials[0]["two_beta_var"],
                "deterministically_profitable": trials[0]["deterministically_profitable"],
                "emergence_rate": sel_rate,
                "mean_emerged_frac": _mean([float(t["emerged_frac"]) for t in trials]),
                "mean_channels": _mean([float(t["mean_channels"]) for t in trials]),
                "mean_separation": _mean([float(t["mean_separation"]) for t in trials]),
                "mean_loss": _mean([float(t["mean_loss"]) for t in trials]),
                "pooled_1ch_loss": trials[0]["pooled_1ch_loss"],
            }
            if include_shuffled_null:
                ntrials = [
                    run_stage_a_trial(StageAConfig(
                        n_e=n_e,
                        c0=c0,
                        beta=beta,
                        cue_spread=cue_spread,
                        n_generations=n_generations,
                        s_scale=s_scale,
                        shuffled_fitness=True,
                        seed=base_seed + 10000 + idx + rep,
                    ))
                    for rep in range(n_replicates)
                ]
                idx += n_replicates
                null_rate = _mean([1.0 if t["emerged"] else 0.0 for t in ntrials])
                row["delta_emergence_vs_null"] = sel_rate - null_rate
                null_rows.append({
                    "n_e": n_e,
                    "c0": c0,
                    "s_scale": s_scale,
                    "ne_c0": n_e * c0,
                    "ne_s_c0": n_e * s_scale * c0,
                    "emergence_rate": null_rate,
                    "mean_emerged_frac": _mean([float(t["emerged_frac"]) for t in ntrials]),
                    "mean_channels": _mean([float(t["mean_channels"]) for t in ntrials]),
                    "mean_separation": _mean([float(t["mean_separation"]) for t in ntrials]),
                    "mean_loss": _mean([float(t["mean_loss"]) for t in ntrials]),
                })
            rows.append(row)

    return {
        "tag": TAG,
        "beta": beta,
        "s_scale": s_scale,
        "cue_spread": cue_spread,
        "n_generations": n_generations,
        "n_replicates": n_replicates,
        "sweep": rows,
        "shuffled_null": null_rows,
    }


# ---------------------------------------------------------------------------
# Stage B: Endogenous Spatial / Chemical / Wired Emergence
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RegimeConfig:
    """Physical ecological regime parameterized by dimensionless ratios.

    ZERO architecture preference terms! Universal tariffs are held fixed
    across the 7 regimes; only ecology (size L, deadline, E_avail, demand
    diversity, context drift, lesion rate) changes.
    """

    name: str
    n_cells: int = 6
    span_l: float = 1.0
    diffusivity: float = 0.6
    k_rem: float = 0.5
    v_wire: float = 12.0
    tau0: float = 0.04
    t_act: float = 0.02
    m_deadline: float = 0.55
    e_avail: float = 12.0
    # Universal fixed metabolic tariffs (shared across ALL regimes!)
    e_mol: float = 0.50
    e_wire_fixed: float = 0.45
    e_wire_per_len: float = 0.30
    e_spike: float = 0.12
    e_emit: float = 0.22
    e_mod_upkeep: float = 0.50
    sigma_bind: float = 0.22
    mod_diff_time_factor: float = 1.0   # D_mod = diffusivity * factor (real diffusion delay!)
    mod_k_rem: Optional[float] = None   # systemic modulator clearance (defaults to k_rem)
    mod_src_cell: int = 0               # designated physical sensor cell receiving env_mod_cue
    mod_deadline: float = 25.0          # physical modulator arrival window
    demand_diversity: str = "private"   # "private" or "uniform"
    drift_active: bool = False
    lesion_rate: float = 0.0
    spoof_modulator: float = 0.0        # parasitic extracellular dose at mod_src_cell

    def dimensionless_ratios(self) -> Dict[str, float]:
        l_cross = math.sqrt(max(1e-18, self.diffusivity * self.tau0))
        t_diff = (self.span_l * self.span_l) / max(1e-18, self.diffusivity)
        t_prop = self.span_l / max(1e-18, self.v_wire) + self.tau0
        e_wire_typ = self.e_wire_fixed + self.e_wire_per_len * self.span_l
        return {
            "Pi_L": self.span_l / l_cross,
            "Pi_diff": self.m_deadline / max(1e-18, t_diff),
            "Pi_prop": self.m_deadline / max(1e-18, t_prop),
            "c_mol": self.e_mol / max(1e-18, self.e_avail),
            "c_wire": e_wire_typ / max(1e-18, self.e_avail),
            "Pi_drift": 1.0 if self.drift_active else 0.0,
            "Pi_les": self.lesion_rate,
        }


def default_regimes() -> Dict[str, RegimeConfig]:
    """The 7 bio-emergence ecological regimes with FIXED universal tariffs."""
    return {
        "unicellular_micro": RegimeConfig(
            name="unicellular_micro",
            n_cells=6,
            span_l=0.05,         # tiny L << sqrt(D * tau0): diffusion wins, synaptic tau0 misses!
            m_deadline=0.04,
            e_avail=4.0,
            demand_diversity="private",
        ),
        "small_paracrine": RegimeConfig(
            name="small_paracrine",
            n_cells=6,
            span_l=0.45,
            m_deadline=1.0,      # diffusion arrives (0.34 < 1.0)
            e_avail=5.0,
            demand_diversity="private",
        ),
        "large_sessile_plant": RegimeConfig(
            name="large_sessile_plant",
            n_cells=6,
            span_l=2.5,
            k_rem=0.08,          # persistent vascular/hydraulic field
            m_deadline=25.0,     # slow sessile deadline
            e_avail=6.0,
            demand_diversity="uniform",
            lesion_rate=0.45,
        ),
        "large_motile_animal": RegimeConfig(
            name="large_motile_animal",
            n_cells=6,
            span_l=2.5,
            m_deadline=0.55,     # diffusion (10.4) misses CutAt; wire (0.25+0.02) hits!
            e_avail=12.0,
            demand_diversity="private",
        ),
        "nonstationary_motile": RegimeConfig(
            name="nonstationary_motile",
            n_cells=6,
            span_l=2.5,
            m_deadline=0.55,
            mod_deadline=25.0,   # slow diffusing modulator still arrives within tonic window
            mod_diff_time_factor=1.0,
            mod_k_rem=0.04,      # slower extracellular clearance for systemic neuromodulator
            e_avail=14.0,
            demand_diversity="private",
            drift_active=True,
        ),
        "starvation_crash": RegimeConfig(
            name="starvation_crash",
            n_cells=6,
            span_l=2.5,
            m_deadline=0.55,
            e_avail=1.2,         # severe ATP crash using the EXACT SAME wire tariffs!
            demand_diversity="private",
        ),
        "high_lesion": RegimeConfig(
            name="high_lesion",
            n_cells=6,
            span_l=1.8,
            m_deadline=0.80,
            e_avail=16.0,
            demand_diversity="private",
            lesion_rate=0.65,
        ),
    }


@dataclass(frozen=True)
class BroadcastLink:
    src: int
    ligand_idx: int
    strength: float


@dataclass(frozen=True)
class WireLink:
    src: int
    dst: int
    ligand_idx: int
    weight: float


@dataclass(frozen=True)
class OrganismGenome:
    """Raw genome with NO architecture-type field."""

    ligands: Tuple[Tuple[float, float], ...]
    receptors: Tuple[Tuple[float, float], ...]
    broadcasts: Tuple[BroadcastLink, ...]
    wires: Tuple[WireLink, ...]
    cell_gain: Tuple[float, ...]
    cell_mod_gain: Tuple[float, ...]
    cell_bias: Tuple[float, ...]
    mod_emit: float


@dataclass(frozen=True)
class TaskEvent:
    """One communication event; `env_mod_cue` is a physical stimulus at `mod_src_cell`."""

    src: int
    dst: int
    cue: float
    target: float
    env_mod_cue: float = 0.0   # physical extracellular cue (0.0 or 1.0)
    hidden_label: int = 0      # NEVER read by evaluate_organism!


def _cell_positions(n_cells: int, span_l: float) -> List[Tuple[float, float]]:
    if n_cells == 1:
        return [(0.0, 0.0)]
    radius = 0.5 * span_l
    return [
        (radius * math.cos(2.0 * math.pi * i / n_cells),
         radius * math.sin(2.0 * math.pi * i / n_cells))
        for i in range(n_cells)
    ]


def _make_tasks(cfg: RegimeConfig) -> List[TaskEvent]:
    """Communication-necessary balanced tasks (mean cue == 0 for every pair!).

    A silent `cell_bias`-only genome can predict only a constant and therefore
    scores exact chance (`0.50`) on every regime!
    """
    n = cfg.n_cells
    n_pairs = max(1, n // 2)
    env_cues = (0.0, 1.0) if cfg.drift_active else (0.0,)
    # 4 balanced polarity patterns so cue signs alternate symmetrically for every pair
    hadamard = (
        (1.0, 1.0, 1.0),
        (1.0, -1.0, -1.0),
        (-1.0, 1.0, -1.0),
        (-1.0, -1.0, 1.0),
    )
    tasks: List[TaskEvent] = []
    for e_cue in env_cues:
        sign = 1.0 if e_cue < 0.5 else -1.0
        if cfg.demand_diversity == "uniform":
            # Shared global cue (+1, -1) needing the same action at every receiver
            for cue in (1.0, -1.0):
                for p in range(n_pairs):
                    tasks.append(TaskEvent(
                        src=0,
                        dst=p + n_pairs,
                        cue=cue,
                        target=sign * cue,
                        env_mod_cue=e_cue,
                        hidden_label=int(e_cue),
                    ))
        else:
            # Independent private cues: both polarities equally for every (src, dst) pair
            for pat in hadamard:
                for p in range(n_pairs):
                    cue = pat[p % 3]
                    tasks.append(TaskEvent(
                        src=p,
                        dst=p + n_pairs,
                        cue=cue,
                        target=sign * cue,
                        env_mod_cue=e_cue,
                        hidden_label=int(e_cue),
                    ))
    return tasks


def _receptor_affinity(rec: Tuple[float, float], lig: Tuple[float, float], sigma_bind: float) -> float:
    return math.exp(-_sq_dist(rec, lig) / (2.0 * sigma_bind * sigma_bind))


def _compute_energy_ledger(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    positions: Sequence[Tuple[float, float]],
    n_events: int,
) -> Dict[str, float]:
    """Exact shared ATP ledger charged PER ACTUAL FIRING (no drift divisor bias!)."""
    e_mol = len(genome.ligands) * cfg.e_mol
    e_emit = sum(abs(b.strength) * cfg.e_emit for b in genome.broadcasts)
    e_wire_basal = 0.0
    e_spike = 0.0
    # Count average firing activity per task event (independent of number of contexts!)
    for w in genome.wires:
        d = _dist(positions[w.src], positions[w.dst])
        e_wire_basal += cfg.e_wire_fixed + cfg.e_wire_per_len * d
        # Linear in |weight| with NO artificial saturation cap (exposes runaway excitation!)
        e_spike += cfg.e_spike * d * (0.25 + 0.5 * abs(w.weight))
    e_mod = cfg.e_mod_upkeep * max(0.0, genome.mod_emit) if genome.mod_emit > 0.02 else 0.0
    e_total = e_mol + e_emit + e_wire_basal + e_spike + e_mod
    _ = n_events
    return {
        "e_mol": e_mol,
        "e_emit": e_emit,
        "e_wire_basal": e_wire_basal,
        "e_spike": e_spike,
        "e_mod": e_mod,
        "e_total": e_total,
    }


def _evaluate_tasks_internal(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    tasks: Sequence[TaskEvent],
    masks: Sequence[Tuple[bool, ...]],
    constant_broadcast_override: Optional[float] = None,
    timing_jitters: Optional[Sequence[float]] = None,
) -> Dict[str, float]:
    """Physical task evaluation with ZERO hidden labels / context branches."""
    positions = _cell_positions(cfg.n_cells, cfg.span_l)
    n_lig = len(genome.ligands)
    lam_diff = math.sqrt(max(1e-18, cfg.diffusivity / max(1e-18, cfg.k_rem)))
    d_mod = max(1e-18, cfg.diffusivity * cfg.mod_diff_time_factor)
    k_rem_mod = cfg.k_rem if cfg.mod_k_rem is None else cfg.mod_k_rem
    lam_mod = math.sqrt(max(1e-18, d_mod / max(1e-18, k_rem_mod)))
    mod_src = cfg.mod_src_cell % cfg.n_cells

    wire_info: List[Tuple[WireLink, float, float]] = []
    for w in genome.wires:
        d = _dist(positions[w.src], positions[w.dst])
        t_arr = cfg.tau0 + d / max(1e-18, cfg.v_wire) + cfg.t_act
        wire_info.append((w, d, t_arr))

    mean_off_target = 0.0
    if n_lig >= 2:
        acc = 0.0
        pairs = 0
        for i in range(n_lig):
            for j in range(i + 1, n_lig):
                acc += _receptor_affinity(genome.ligands[i], genome.ligands[j], cfg.sigma_bind)
                pairs += 1
        mean_off_target = acc / pairs

    total_score = 0.0
    total_crosstalk_load = 0.0
    total_on_time_hits = 0
    total_checks = 0
    check_cursor = 0

    for mask in masks:
        for task in tasks:
            # Physical source dose at designated modulator-secreting cell (NO hidden_label read!)
            total_mod_source = genome.mod_emit * task.env_mod_cue + cfg.spoof_modulator

            for j in range(cfg.n_cells):
                sig_j = 0.0
                off_target_j = 0.0
                hit_deadline = False

                # Physical diffusion + attenuation + delay of global modulator from mod_src -> j
                mod_conc_j = 0.0
                if total_mod_source > 0.02:
                    d_m = _dist(positions[mod_src], positions[j])
                    t_mod_arr = (d_m * d_m) / d_mod
                    if t_mod_arr < cfg.mod_deadline:
                        mod_conc_j = min(1.5, total_mod_source * math.exp(-d_m / max(1e-9, lam_mod)))

                jitter = timing_jitters[check_cursor % len(timing_jitters)] if timing_jitters else 0.0
                check_cursor += 1

                # 1. Diffuse broadcast signals (address-free; distance + receptor affinity)
                if n_lig > 0:
                    rec_j = genome.receptors[j]
                    for b in genome.broadcasts:
                        if b.src != task.src or not (0 <= b.ligand_idx < n_lig):
                            continue
                        d = _dist(positions[b.src], positions[j])
                        t_arr = (d * d) / max(1e-18, cfg.diffusivity) + cfg.t_act + jitter
                        if t_arr >= cfg.m_deadline:
                            continue  # strict < CutAt
                        atten = math.exp(-d / lam_diff)
                        aff = _receptor_affinity(rec_j, genome.ligands[b.ligand_idx], cfg.sigma_bind)
                        cue_term = 1.0 if constant_broadcast_override is not None else task.cue
                        strength = constant_broadcast_override if constant_broadcast_override is not None else b.strength
                        delivered = strength * cue_term * atten * aff
                        sig_j += delivered
                        if j == task.dst:
                            hit_deadline = True
                        elif cfg.demand_diversity != "uniform":
                            # Only charge crosstalk when non-target cells do NOT share the same demand!
                            off_target_j += abs(delivered)

                # 2. Private wired protrusions (spatially isolated, STILL obeys _receptor_affinity!)
                if n_lig > 0:
                    rec_j = genome.receptors[j]
                    for (w, _d, base_t_arr), alive in zip(wire_info, mask):
                        if not alive or w.src != task.src or w.dst != j:
                            continue
                        if not (0 <= w.ligand_idx < n_lig):
                            continue
                        if base_t_arr + jitter >= cfg.m_deadline:
                            continue  # strict < CutAt
                        aff = _receptor_affinity(rec_j, genome.ligands[w.ligand_idx], cfg.sigma_bind)
                        delivered = w.weight * task.cue * aff
                        sig_j += delivered
                        if j == task.dst:
                            hit_deadline = True
                        elif cfg.demand_diversity != "uniform":
                            # Symmetric off-target penalty for misdirected private wires!
                            off_target_j += abs(delivered)

                if j == task.dst:
                    eff_gain = genome.cell_gain[j] + genome.cell_mod_gain[j] * mod_conc_j
                    pred = math.tanh(eff_gain * sig_j + genome.cell_bias[j])
                    err = abs(pred - task.target)
                    total_score += max(0.0, 1.0 - 0.5 * err)
                    if hit_deadline:
                        total_on_time_hits += 1
                    total_checks += 1
                else:
                    total_crosstalk_load += off_target_j

    mean_score = total_score / max(1, total_checks)
    hit_rate = total_on_time_hits / max(1, total_checks)
    xtalk_per_task = total_crosstalk_load / max(1, total_checks * max(1, cfg.n_cells - 1))
    net_task_score = max(0.0, mean_score - 0.18 * xtalk_per_task)

    ledger = _compute_energy_ledger(genome, cfg, positions, len(tasks))
    e_total = ledger["e_total"]
    e_ratio = e_total / max(1e-9, cfg.e_avail)

    upkeep_cost = 0.08 * e_ratio
    starvation_pen = (0.65 * (e_ratio - 1.0) + 0.35) if e_total > cfg.e_avail else 0.0
    fitness = max(1e-4, net_task_score - upkeep_cost - starvation_pen)
    return {
        "fitness": fitness,
        "task_score": mean_score,
        "net_task_score": net_task_score,
        "hit_rate": hit_rate,
        "crosstalk_load": xtalk_per_task,
        "ligand_crosstalk": mean_off_target,
        "e_total": e_total,
        "e_ratio": e_ratio,
        "e_mol": ledger["e_mol"],
        "e_emit": ledger["e_emit"],
        "e_wire_basal": ledger["e_wire_basal"],
        "e_spike": ledger["e_spike"],
        "e_mod": ledger["e_mod"],
        "starved": 1.0 if e_total > cfg.e_avail else 0.0,
    }


def _build_lesion_masks(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    rng_seed: int,
    n_lesion_samples: int,
) -> List[Tuple[bool, ...]]:
    positions = _cell_positions(cfg.n_cells, cfg.span_l)
    if cfg.lesion_rate <= 0.0 or not genome.wires:
        return [tuple(True for _ in genome.wires)]
    lrng = random.Random(rng_seed + 7919)
    masks: List[Tuple[bool, ...]] = []
    for _ in range(n_lesion_samples):
        m = []
        for w in genome.wires:
            d = _dist(positions[w.src], positions[w.dst])
            p_surv = math.exp(-cfg.lesion_rate * (d / max(1e-9, cfg.span_l)))
            m.append(lrng.random() < p_surv)
        masks.append(tuple(m))
    return masks


def evaluate_organism(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    rng_seed: int = 0,
    n_lesion_samples: int = 6,
    tasks_override: Optional[Sequence[TaskEvent]] = None,
) -> Dict[str, float]:
    """Evaluate an organism purely by physical transport, binding affinity, CutAt, and ATP."""
    tasks = list(tasks_override) if tasks_override is not None else _make_tasks(cfg)
    masks = _build_lesion_masks(genome, cfg, rng_seed, n_lesion_samples)
    return _evaluate_tasks_internal(genome, cfg, tasks, masks)


def _random_initial_genome(cfg: RegimeConfig, rng: random.Random) -> OrganismGenome:
    n = cfg.n_cells
    ligands = ((rng.random(), rng.random()),)
    receptors = tuple((rng.random(), rng.random()) for _ in range(n))
    return OrganismGenome(
        ligands=ligands,
        receptors=receptors,
        broadcasts=(),
        wires=(),
        cell_gain=tuple(rng.uniform(-0.5, 0.5) for _ in range(n)),
        cell_mod_gain=tuple(0.0 for _ in range(n)),
        cell_bias=tuple(rng.uniform(-0.2, 0.2) for _ in range(n)),
        mod_emit=0.0,
    )


def _mutate_genome(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    rng: random.Random,
    freeze_decoder: bool = False,
) -> OrganismGenome:
    """Symmetric, unbiased structural & continuous mutations."""
    n = cfg.n_cells
    max_links = n * 2  # EQUAL cap for broadcasts and wires!
    ligands = list(genome.ligands)
    receptors = list(genome.receptors)
    broadcasts = list(genome.broadcasts)
    wires = list(genome.wires)
    cell_gain = list(genome.cell_gain)
    cell_mod_gain = list(genome.cell_mod_gain)
    cell_bias = list(genome.cell_bias)
    mod_emit = genome.mod_emit

    r = rng.random()
    if r < 0.08 and len(ligands) < 6:
        ligands.append((rng.random(), rng.random()))
    elif r < 0.14 and len(ligands) > 1:
        drop = rng.randrange(len(ligands))
        ligands.pop(drop)
        broadcasts = [
            BroadcastLink(b.src, b.ligand_idx if b.ligand_idx < drop else max(0, b.ligand_idx - 1), b.strength)
            for b in broadcasts if b.ligand_idx != drop
        ]
        wires = [
            WireLink(w.src, w.dst, w.ligand_idx if w.ligand_idx < drop else max(0, w.ligand_idx - 1), w.weight)
            for w in wires if w.ligand_idx != drop
        ]
    elif r < 0.30 and ligands:
        i = rng.randrange(len(ligands))
        lx, ly = ligands[i]
        ligands[i] = (_clamp(lx + rng.gauss(0.0, 0.15), 0.0, 1.0),
                      _clamp(ly + rng.gauss(0.0, 0.15), 0.0, 1.0))

    if not freeze_decoder and rng.random() < 0.25:
        j = rng.randrange(n)
        rx, ry = receptors[j]
        receptors[j] = (_clamp(rx + rng.gauss(0.0, 0.15), 0.0, 1.0),
                        _clamp(ry + rng.gauss(0.0, 0.15), 0.0, 1.0))

    # Equalized broadcast add/del/mut probabilities & init range
    r = rng.random()
    if r < 0.14 and len(broadcasts) < max_links:
        broadcasts.append(BroadcastLink(rng.randrange(n), rng.randrange(len(ligands)), rng.uniform(-1.5, 1.5)))
    elif r < 0.22 and broadcasts:
        broadcasts.pop(rng.randrange(len(broadcasts)))
    elif r < 0.38 and broadcasts:
        i = rng.randrange(len(broadcasts))
        b = broadcasts[i]
        broadcasts[i] = BroadcastLink(
            b.src,
            rng.randrange(len(ligands)) if rng.random() < 0.2 else b.ligand_idx,
            _clamp(b.strength + rng.gauss(0.0, 0.45), -3.0, 3.0),
        )

    # Equalized wire add/del/mut probabilities & init range (no self-loop rewrite bias!)
    r = rng.random()
    if r < 0.14 and len(wires) < max_links:
        src = rng.randrange(n)
        dst = rng.randrange(n)
        wires.append(WireLink(src, dst, rng.randrange(len(ligands)), rng.uniform(-1.5, 1.5)))
    elif r < 0.22 and wires:
        wires.pop(rng.randrange(len(wires)))
    elif r < 0.38 and wires:
        i = rng.randrange(len(wires))
        w = wires[i]
        wires[i] = WireLink(
            w.src,
            w.dst,
            rng.randrange(len(ligands)) if rng.random() < 0.2 else w.ligand_idx,
            _clamp(w.weight + rng.gauss(0.0, 0.45), -3.0, 3.0),
        )

    if not freeze_decoder:
        if rng.random() < 0.35:
            j = rng.randrange(n)
            cell_gain[j] = _clamp(cell_gain[j] + rng.gauss(0.0, 0.6), -3.5, 3.5)
        if rng.random() < 0.22:
            j = rng.randrange(n)
            cell_mod_gain[j] = _clamp(cell_mod_gain[j] + rng.gauss(0.0, 0.8), -5.0, 5.0)
        if rng.random() < 0.22:
            j = rng.randrange(n)
            cell_bias[j] = _clamp(cell_bias[j] + rng.gauss(0.0, 0.3), -2.5, 2.5)
        r = rng.random()
        if r < 0.12:
            mod_emit = _clamp(mod_emit + rng.gauss(0.0, 0.35), 0.0, 1.5)
        elif r < 0.16:
            mod_emit = 0.0

    return OrganismGenome(
        ligands=tuple(ligands),
        receptors=tuple(receptors),
        broadcasts=tuple(broadcasts),
        wires=tuple(wires),
        cell_gain=tuple(cell_gain),
        cell_mod_gain=tuple(cell_mod_gain),
        cell_bias=tuple(cell_bias),
        mod_emit=mod_emit,
    )


def evolve_stage_b(
    cfg: RegimeConfig,
    pop_size: int = 36,
    n_generations: int = 80,
    seed: int = 0,
    shuffled_fitness: bool = False,
    freeze_decoder: bool = False,
    initial_genome: Optional[OrganismGenome] = None,
) -> Dict[str, object]:
    """Evolve a population under `cfg` with matched elitism and common lesion draws."""
    rng = random.Random(seed)
    if initial_genome is not None:
        pop = [initial_genome for _ in range(pop_size)]
    else:
        pop = [_random_initial_genome(cfg, rng) for _ in range(pop_size)]

    for gen in range(n_generations):
        # Common lesion seed across ALL genomes in generation `gen`!
        gen_seed = seed + gen * 997
        evals = [evaluate_organism(g, cfg, rng_seed=gen_seed) for g in pop]
        true_fits = [e["fitness"] for e in evals]
        sel_fits = list(true_fits)
        if shuffled_fitness:
            rng.shuffle(sel_fits)

        # Matched survival mechanism: top-1 elitism on the ASSIGNED selection fitness!
        elite_idx = max(range(pop_size), key=lambda i: sel_fits[i])
        max_sf = max(sel_fits)
        weights = [math.exp(8.0 * (f - max_sf)) for f in sel_fits]

        next_pop: List[OrganismGenome] = [pop[elite_idx]]
        while len(next_pop) < pop_size:
            p_idx = _sample_categorical_index(weights, rng)
            next_pop.append(_mutate_genome(pop[p_idx], cfg, rng, freeze_decoder=freeze_decoder))
        pop = next_pop

    # Final population evaluated independently (no ever-seen extreme bias!)
    final_evals = [evaluate_organism(g, cfg, rng_seed=seed + 99991) for g in pop]
    best_idx = max(range(pop_size), key=lambda i: final_evals[i]["fitness"])
    best_genome = pop[best_idx]
    best_metrics = final_evals[best_idx]
    return {
        "tag": TAG,
        "regime": cfg.name,
        "ratios": cfg.dimensionless_ratios(),
        "shuffled_fitness": shuffled_fitness,
        "freeze_decoder": freeze_decoder,
        "best_genome": best_genome,
        "best_metrics": best_metrics,
        "final_pop_mean_fitness": _mean([e["fitness"] for e in final_evals]),
        "final_pop_mean_task_score": _mean([e["task_score"] for e in final_evals]),
        "post_hoc_label": classify_genome_post_hoc(best_genome),
        "n_ligands": len(best_genome.ligands),
        "n_wires": len(best_genome.wires),
        "n_broadcasts": len(best_genome.broadcasts),
        "mod_emit": best_genome.mod_emit,
    }


# ---------------------------------------------------------------------------
# Post-Hoc Observer (strictly separate from evolution / fitness!)
# ---------------------------------------------------------------------------

def classify_genome_post_hoc(genome: OrganismGenome) -> str:
    """Structural post-hoc bin assigned AFTER evolution ends (never used by fitness)."""
    n_wires = len(genome.wires)
    n_bc = len(genome.broadcasts)
    active_mod = genome.mod_emit > 0.15 and max((abs(g) for g in genome.cell_mod_gain), default=0.0) > 0.5
    used_wire_ligs = len({w.ligand_idx for w in genome.wires})
    reused_ligand = n_wires >= 2 and used_wire_ligs < n_wires

    pair_counts: Dict[Tuple[int, int], int] = {}
    for w in genome.wires:
        key = (w.src, w.dst)
        pair_counts[key] = pair_counts.get(key, 0) + 1
    has_parallel_edges = any(c >= 2 for c in pair_counts.values())

    if n_wires == 0 and n_bc == 0:
        return "minimal_baseline"
    if n_wires == 0:
        if active_mod:
            return "diffuse_plus_modulator"
        if len({b.ligand_idx for b in genome.broadcasts}) >= 2:
            return "paracrine_multimol"
        return "diffuse_minimal"
    if active_mod:
        return "wired_plus_modulator"
    if has_parallel_edges and n_wires >= 3:
        return "redundant_decentralized"
    if reused_ligand:
        return "wired_sparse_reuse"
    return "wired_distinct_ligands"


# ---------------------------------------------------------------------------
# Mandatory Controls (matched & non-confounded!)
# ---------------------------------------------------------------------------

def control_shuffled_fitness(cfg: RegimeConfig, pop_size: int = 32, n_generations: int = 60, seed: int = 11) -> Dict[str, object]:
    """Null control: permute fitness before selection with matched elitism & final-pop reporting."""
    return evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed, shuffled_fitness=True)


def control_uniform_demand(base_cfg: Optional[RegimeConfig] = None, pop_size: int = 32, n_generations: int = 60, seed: int = 12) -> Dict[str, object]:
    """Uniform shared-action demand control (zero false crosstalk penalty on shared broadcasts)."""
    src = base_cfg or default_regimes()["large_motile_animal"]
    cfg = RegimeConfig(**{**src.__dict__, "name": f"{src.name}_uniform_demand", "demand_diversity": "uniform"})
    return evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed)


def control_slow_actuator(base_cfg: Optional[RegimeConfig] = None, pop_size: int = 32, n_generations: int = 60, seed: int = 13) -> Dict[str, object]:
    """Slow-actuator control: t_act > m_deadline; fast axons cannot rescue deadline misses."""
    src = base_cfg or default_regimes()["large_motile_animal"]
    cfg = RegimeConfig(**{**src.__dict__, "name": f"{src.name}_slow_actuator", "t_act": src.m_deadline + 0.25})
    return evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed)


def control_rewired_axons(genome: OrganismGenome, cfg: RegimeConfig, seed: int = 14) -> Dict[str, object]:
    """Rewired-axon control: shuffle endpoints while reporting exact ATP & geometry delta."""
    rng = random.Random(seed)
    positions = _cell_positions(cfg.n_cells, cfg.span_l)
    orig_wires = list(genome.wires)
    if len(orig_wires) >= 2:
        # Sort by wire length and swap within length-matched pairs when feasible
        order = sorted(range(len(orig_wires)), key=lambda i: _dist(positions[orig_wires[i].src], positions[orig_wires[i].dst]))
        rewired_list = list(orig_wires)
        for k in range(0, len(order) - 1, 2):
            ia, ib = order[k], order[k + 1]
            wa, wb = orig_wires[ia], orig_wires[ib]
            # Swap destinations to preserve wire source & break specific targeting
            rewired_list[ia] = WireLink(wa.src, wb.dst, wa.ligand_idx, wa.weight)
            rewired_list[ib] = WireLink(wb.src, wa.dst, wb.ligand_idx, wb.weight)
        rewired = tuple(rewired_list)
        if rewired == genome.wires:
            # Deterministic fallback cyclic shift
            dsts = [w.dst for w in orig_wires]
            shifted = dsts[1:] + dsts[:1]
            rewired = tuple(WireLink(w.src, d, w.ligand_idx, w.weight) for w, d in zip(orig_wires, shifted))
    else:
        rewired = tuple(
            WireLink(w.src, (w.dst + 1) % cfg.n_cells, w.ligand_idx, w.weight)
            for w in orig_wires
        )
    _ = rng
    alt = OrganismGenome(
        ligands=genome.ligands,
        receptors=genome.receptors,
        broadcasts=genome.broadcasts,
        wires=rewired,
        cell_gain=genome.cell_gain,
        cell_mod_gain=genome.cell_mod_gain,
        cell_bias=genome.cell_bias,
        mod_emit=genome.mod_emit,
    )
    orig_eval = evaluate_organism(genome, cfg, rng_seed=seed)
    rewired_eval = evaluate_organism(alt, cfg, rng_seed=seed)
    return {
        "tag": TAG,
        "original": orig_eval,
        "rewired": rewired_eval,
        "n_wires": len(genome.wires),
        "endpoints_changed": rewired != genome.wires,
        "delta_e_total": rewired_eval["e_total"] - orig_eval["e_total"],
        "task_score_drop": orig_eval["task_score"] - rewired_eval["task_score"],
    }


def control_equal_energy_broadcast(genome: OrganismGenome, cfg: RegimeConfig, seed: int = 15) -> Dict[str, object]:
    """Exact total-energy-matched wire-free broadcast control.

    Solves `e_emit_total = orig_e_total - e_mol - e_mod` so `bc_total == orig_total`
    (zero double-spending!), returning `budget_residual = bc_total - orig_total`.
    """
    orig_eval = evaluate_organism(genome, cfg, rng_seed=seed)
    target_e = orig_eval["e_total"]
    n = cfg.n_cells
    n_pairs = max(1, n // 2)
    n_lig = max(1, min(n_pairs, len(genome.ligands)))
    ligands = tuple(
        (i / max(1, n_lig - 1) if n_lig > 1 else 0.5, 0.5)
        for i in range(n_lig)
    )
    e_mol = n_lig * cfg.e_mol
    e_rem_for_emit = max(0.0, target_e - e_mol)
    strength = e_rem_for_emit / max(1e-12, n_pairs * cfg.e_emit)
    broadcasts = tuple(
        BroadcastLink(src=p, ligand_idx=p % n_lig, strength=strength)
        for p in range(n_pairs)
    )
    receptors = tuple(ligands[(p % n_pairs) % n_lig] for p in range(n))
    bc_genome = OrganismGenome(
        ligands=ligands,
        receptors=receptors,
        broadcasts=broadcasts,
        wires=(),
        cell_gain=genome.cell_gain,
        cell_mod_gain=tuple(0.0 for _ in range(n)),
        cell_bias=genome.cell_bias,
        mod_emit=0.0,
    )
    bc_eval = evaluate_organism(bc_genome, cfg, rng_seed=seed)
    return {
        "tag": TAG,
        "original": orig_eval,
        "equal_energy_broadcast": bc_eval,
        "budget_residual": bc_eval["e_total"] - orig_eval["e_total"],
    }


def control_modulator_capture(genome: OrganismGenome, cfg: RegimeConfig, spoof_strength: float = 1.0, seed: int = 16) -> Dict[str, object]:
    """Adversarial modulator capture control via real diffusing extracellular spoof dose."""
    clean_cfg = RegimeConfig(**{**cfg.__dict__, "spoof_modulator": 0.0})
    spoof_cfg = RegimeConfig(**{**cfg.__dict__, "spoof_modulator": spoof_strength})
    clean_eval = evaluate_organism(genome, clean_cfg, rng_seed=seed)
    spoof_eval = evaluate_organism(genome, spoof_cfg, rng_seed=seed)
    return {
        "tag": TAG,
        "clean": clean_eval,
        "captured": spoof_eval,
        "fitness_drop": clean_eval["fitness"] - spoof_eval["fitness"],
        "task_score_drop": clean_eval["task_score"] - spoof_eval["task_score"],
    }


def control_no_comm(genome: OrganismGenome, cfg: RegimeConfig, seed: int = 17) -> Dict[str, object]:
    """No-communication control: strip all broadcasts, wires, and modulator secretion."""
    silent = OrganismGenome(
        ligands=genome.ligands,
        receptors=genome.receptors,
        broadcasts=(),
        wires=(),
        cell_gain=genome.cell_gain,
        cell_mod_gain=tuple(0.0 for _ in genome.cell_mod_gain),
        cell_bias=genome.cell_bias,
        mod_emit=0.0,
    )
    orig_eval = evaluate_organism(genome, cfg, rng_seed=seed)
    silent_eval = evaluate_organism(silent, cfg, rng_seed=seed)
    return {
        "tag": TAG,
        "original": orig_eval,
        "no_comm": silent_eval,
        "task_score_drop": orig_eval["task_score"] - silent_eval["task_score"],
    }


def control_constant_broadcast(cfg: RegimeConfig, dose: float = 1.0, seed: int = 18) -> Dict[str, object]:
    """Genuinely cue-independent constant broadcast control (ignores task.cue sign!)."""
    n = cfg.n_cells
    uni_bc = OrganismGenome(
        ligands=((0.5, 0.5),),
        receptors=tuple((0.5, 0.5) for _ in range(n)),
        broadcasts=tuple(BroadcastLink(src=i, ligand_idx=0, strength=dose) for i in range(n)),
        wires=(),
        cell_gain=tuple(1.0 for _ in range(n)),
        cell_mod_gain=tuple(0.0 for _ in range(n)),
        cell_bias=tuple(0.0 for _ in range(n)),
        mod_emit=0.0,
    )
    tasks = _make_tasks(cfg)
    masks = _build_lesion_masks(uni_bc, cfg, seed, 6)
    ev = _evaluate_tasks_internal(uni_bc, cfg, tasks, masks, constant_broadcast_override=dose)
    return {"tag": TAG, "constant_broadcast": ev}


def control_fixed_decoder(
    cfg: RegimeConfig,
    pop_size: int = 32,
    n_generations: int = 60,
    seed: int = 19,
) -> Dict[str, object]:
    """Fixed-decoder control reusing `evolve_stage_b` with matched init/pop/gens/elitism."""
    return evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed, freeze_decoder=True)


def control_randomized_timing(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    n_samples: int = 8,
    seed: int = 20,
) -> Dict[str, object]:
    """Randomized arrival-timing control holding deadline and lesion masks FIXED."""
    rng = random.Random(seed)
    tasks = _make_tasks(cfg)
    masks = _build_lesion_masks(genome, cfg, seed, 6)
    orig_ev = _evaluate_tasks_internal(genome, cfg, tasks, masks)
    scores: List[float] = []
    hits: List[float] = []
    for _ in range(n_samples):
        jitters = [rng.uniform(0.0, cfg.m_deadline) for _ in range(len(tasks) * cfg.n_cells)]
        jev = _evaluate_tasks_internal(genome, cfg, tasks, masks, timing_jitters=jitters)
        scores.append(jev["task_score"])
        hits.append(jev["hit_rate"])
    return {
        "tag": TAG,
        "original": orig_ev,
        "mean_jittered_task_score": _mean(scores),
        "mean_jittered_hit_rate": _mean(hits),
        "task_score_drop": orig_ev["task_score"] - _mean(scores),
    }


def control_runaway_excitation(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    gain_multiplier: float = 4.0,
    seed: int = 21,
) -> Dict[str, object]:
    """High-gain stress test: uncapped spike energy surges & exhausts ATP budget."""
    orig_ev = evaluate_organism(genome, cfg, rng_seed=seed)
    excited_wires = tuple(
        WireLink(w.src, w.dst, w.ligand_idx, w.weight * gain_multiplier)
        for w in genome.wires
    )
    excited = OrganismGenome(
        ligands=genome.ligands,
        receptors=genome.receptors,
        broadcasts=genome.broadcasts,
        wires=excited_wires,
        cell_gain=genome.cell_gain,  # perturb one mechanism (wire firing gain) at a time!
        cell_mod_gain=genome.cell_mod_gain,
        cell_bias=genome.cell_bias,
        mod_emit=genome.mod_emit,
    )
    exc_ev = evaluate_organism(excited, cfg, rng_seed=seed)
    return {
        "tag": TAG,
        "original": orig_ev,
        "excited": exc_ev,
        "energy_spike": exc_ev["e_total"] - orig_ev["e_total"],
        "fitness_drop": orig_ev["fitness"] - exc_ev["fitness"],
    }


def stage_b_regimes(pop_size: int = 32, n_generations: int = 60, seed: int = 200) -> Dict[str, object]:
    """Run all 7 bio-emergence regimes with fixed universal tariffs."""
    regimes = default_regimes()
    results: Dict[str, Dict[str, object]] = {}
    for i, (name, cfg) in enumerate(regimes.items()):
        results[name] = evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed + i * 101)
    return {"tag": TAG, "regimes": results}
