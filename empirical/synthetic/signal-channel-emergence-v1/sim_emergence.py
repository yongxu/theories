"""author-built-synthetic: Two-stage evolutionary signal-channel emergence simulator.

Tag: author-built-synthetic
Zero external dependencies (pure Python 3 stdlib only).
Zero bare assert statements (safe under `python3 -B -O`).

Stage A — Profit vs. Reachability (`stage_a_sweep`):
  Finite Wright-Fisher populations of (sender, reader) channel pairs with
  duplication, deletion, and small continuous tuning mutations on a 1D/2D
  continuous cue space. Exact Boltzmann soft-routing free energy matches
  the deterministic-annealing split law `2 * beta * Var > 1` (`splitPaysIff`)
  and fixed per-channel overhead `c0` (`overheadBlocksSmallSplits`). Sweeping
  only `N_e` and `c0` at fixed payoffs distinguishes the selection barrier
  (`N_e * c0`) from the deterministic profitability boundary, checked against
  a shuffled-fitness null control.

Stage B — Endogenous Spatial / Chemical / Wired Emergence (`stage_b_regimes`):
  Multicellular organisms of `N` cells in a spatial span `L` with:
  - Explicit diffusion-removal field (`D`, `k_rem`, `t_diff = d^2 / D`)
  - Variable-length ligand alphabet in continuous 2D binding space `[0, 1]^2`
    so crosstalk emerges endogenously from ligand-receptor distance
  - Paid incremental axonal protrusions (`len`, `v`, `tau0`, basal ATP upkeep
    `c_wire`, firing ATP `e_spike`, lesion vulnerability)
  - Spatial write-isolation enabling local ligand reuse across private wires
  - Optional slow global diffusing modulator entering a smooth bilinear cell
    response (zero regime-branching oracle inside cells)
  - ZERO architecture labels or winner bonuses inside evolution or fitness!
    A completely separate post-hoc observer (`classify_genome_post_hoc`)
    describes evolved genomes after evolution ends.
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
# Stage A: Profit vs. Reachability (Deterministic-Annealing Split Barrier)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class StageAConfig:
    """Configuration for finite Wright-Fisher Stage A trials."""

    n_e: int = 120
    c0: float = 0.03
    beta: float = 4.0
    n_generations: int = 140
    p_dup: float = 0.04
    p_del: float = 0.03
    p_mut: float = 0.35
    sigma_mut: float = 0.22
    dup_jitter: float = 0.0  # 0.0 places duplicates strictly on the neutral saddle
    s_scale: float = 2.0     # fitness = exp(-s_scale * free_energy)
    k_max: int = 4
    dim: int = 1
    cue_spread: float = 0.8  # controls cue variance directly
    shuffled_fitness: bool = False
    seed: int = 0


def make_stage_a_cues(dim: int = 1, spread: float = 0.8) -> Tuple[Tuple[Tuple[float, ...], ...], Tuple[float, ...]]:
    """Construct a finite zero-mean cue distribution with tunable variance."""
    if dim == 1:
        # 4-point symmetric zero-mean distribution; variance = (0.5 * 1.0 + 0.5 * 0.25) * spread^2 = 0.625 * spread^2
        xs = ((-spread,), (-0.5 * spread,), (0.5 * spread,), (spread,))
        ws = (0.25, 0.25, 0.25, 0.25)
        return xs, ws
    if dim == 2:
        # 4 corners along x-axis dominant + minor y variation
        xs = (
            (-spread, -0.25 * spread),
            (-spread, 0.25 * spread),
            (spread, -0.25 * spread),
            (spread, 0.25 * spread),
        )
        ws = (0.25, 0.25, 0.25, 0.25)
        return xs, ws
    raise ValueError(f"Unsupported Stage A dim={dim}; expected 1 or 2")


def cue_variance_trace(xs: Sequence[Sequence[float]], ws: Sequence[float]) -> float:
    """Exact total variance E[||x - x_bar||^2] under finite distribution (xs, ws)."""
    if not xs or len(xs) != len(ws):
        raise ValueError("xs and ws must be non-empty and equal length")
    dim = len(xs[0])
    mean = [sum(w * x[d] for x, w in zip(xs, ws)) for d in range(dim)]
    return sum(w * _sq_dist(x, mean) for x, w in zip(xs, ws))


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
    """Exact deterministic-annealing loss change F(eps) - F(0) + c0 for 1D split along axis 0.

    Matches `splitLoss`: eps^2 - (1/beta) * E[log cosh(2 * beta * (x0 - x0_bar) * eps)] + c0.
    Negative values mean the split pays over the single pooled codeword.
    """
    if beta <= 0.0:
        raise ValueError("beta must be positive")
    x0_bar = sum(w * x[0] for x, w in zip(xs, ws))
    avg_lc = sum(w * _log_cosh(2.0 * beta * (x[0] - x0_bar) * eps) for x, w in zip(xs, ws))
    return (eps * eps) - (avg_lc / beta) + c0


def evaluate_stage_a_genome(
    channels: Sequence[Tuple[Tuple[float, ...], Tuple[float, ...]]],
    xs: Sequence[Sequence[float]],
    ws: Sequence[float],
    beta: float,
    c0: float,
) -> float:
    """Exact free energy of a (sender, reader) channel list.

    Each channel is `(s_j, r_j)`. Sender assigns cues softly via
    `q(j|x) = exp(-beta * ||x - s_j||^2) / Z(x)`.
    Free energy is:
      E_x[ sum_j q(j|x) * ||x - r_j||^2 + (1/beta) * KL(q(.|x) || Uniform_K) ] + c0 * (K - 1).
    When `s_j == r_j` this equals `-(1/beta) * E_x[log((1/K) * sum_j exp(-beta * ||x - s_j||^2))] + c0 * (K - 1)`,
    so an un-diverged duplicate (`s_2 == s_1, r_2 == r_1`) lies on an EXACT neutral saddle
    with zero benefit and exact immediate cost `c0`.
    """
    k = len(channels)
    if k < 1:
        raise ValueError("Genome must contain at least 1 channel")
    log_k = math.log(k)
    expected_loss = 0.0
    for x, w in zip(xs, ws):
        logits = [-beta * _sq_dist(x, s) for s, _ in channels]
        lse = _logsumexp(logits)
        dist_sum = 0.0
        kl_sum = 0.0
        for (s, r), logit in zip(channels, logits):
            log_q = logit - lse
            q = math.exp(log_q)
            dist_sum += q * _sq_dist(x, r)
            kl_sum += q * (log_q + log_k)
        expected_loss += w * (dist_sum + kl_sum / beta)
    return expected_loss + c0 * (k - 1)


def _mean_channel_separation(channels: Sequence[Tuple[Tuple[float, ...], Tuple[float, ...]]]) -> float:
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


def _mutate_stage_a_genome(
    genome: List[Tuple[Tuple[float, ...], Tuple[float, ...]]],
    cfg: StageAConfig,
    rng: random.Random,
) -> List[Tuple[Tuple[float, ...], Tuple[float, ...]]]:
    g = list(genome)
    # Duplication (neutral saddle when dup_jitter == 0.0)
    if len(g) < cfg.k_max and rng.random() < cfg.p_dup:
        idx = rng.randrange(len(g))
        s, r = g[idx]
        if cfg.dup_jitter > 0.0:
            s_new = tuple(v + rng.gauss(0.0, cfg.dup_jitter) for v in s)
            r_new = tuple(v + rng.gauss(0.0, cfg.dup_jitter) for v in r)
        else:
            s_new, r_new = s, r
        g.append((s_new, r_new))
    # Deletion (always keep at least 1 channel)
    if len(g) > 1 and rng.random() < cfg.p_del:
        g.pop(rng.randrange(len(g)))
    # Continuous tuning mutation on sender or reader center
    if rng.random() < cfg.p_mut:
        idx = rng.randrange(len(g))
        s, r = g[idx]
        if rng.random() < 0.5:
            s = tuple(_clamp(v + rng.gauss(0.0, cfg.sigma_mut), -2.5, 2.5) for v in s)
        else:
            r = tuple(_clamp(v + rng.gauss(0.0, cfg.sigma_mut), -2.5, 2.5) for v in r)
        g[idx] = (s, r)
    return g


def run_stage_a_trial(cfg: StageAConfig) -> Dict[str, object]:
    """Run one finite Wright-Fisher Stage A population trial."""
    rng = random.Random(cfg.seed)
    xs, ws = make_stage_a_cues(dim=cfg.dim, spread=cfg.cue_spread)
    lam_var = max_directional_variance(xs, ws)
    two_beta_var = 2.0 * cfg.beta * lam_var
    zero_pt = tuple(0.0 for _ in range(cfg.dim))

    # Start monomorphic at the pooled optimal 1-channel state
    pop: List[List[Tuple[Tuple[float, ...], Tuple[float, ...]]]] = [
        [(zero_pt, zero_pt)] for _ in range(cfg.n_e)
    ]

    first_emerged_gen: Optional[int] = None
    sep_threshold = 0.25 * cfg.cue_spread

    for gen in range(cfg.n_generations):
        losses = [evaluate_stage_a_genome(g, xs, ws, cfg.beta, cfg.c0) for g in pop]
        min_loss = min(losses)
        fitnesses = [math.exp(-cfg.s_scale * (loss - min_loss)) for loss in losses]
        if cfg.shuffled_fitness:
            rng.shuffle(fitnesses)

        # Check emergence (population mean has >=2 distinct separated channels)
        emerged_frac = sum(
            1 for g in pop if len(g) >= 2 and _mean_channel_separation(g) >= sep_threshold
        ) / cfg.n_e
        if first_emerged_gen is None and emerged_frac >= 0.5:
            first_emerged_gen = gen

        # Wright-Fisher reproduction
        next_pop: List[List[Tuple[Tuple[float, ...], Tuple[float, ...]]]] = []
        for _ in range(cfg.n_e):
            parent_idx = _sample_categorical_index(fitnesses, rng)
            child = _mutate_stage_a_genome(pop[parent_idx], cfg, rng)
            next_pop.append(child)
        pop = next_pop

    final_losses = [evaluate_stage_a_genome(g, xs, ws, cfg.beta, cfg.c0) for g in pop]
    final_k = [len(g) for g in pop]
    final_sep = [_mean_channel_separation(g) for g in pop]
    emerged_count = sum(1 for k, s in zip(final_k, final_sep) if k >= 2 and s >= sep_threshold)
    k_hist: Dict[int, int] = {}
    for k in final_k:
        k_hist[k] = k_hist.get(k, 0) + 1

    # Optimal deterministic 2-channel gain without overhead
    best_no_oh = min(
        exact_split_delta_loss(xs, ws, cfg.beta, eps, c0=0.0)
        for eps in (0.0, 0.1 * cfg.cue_spread, 0.25 * cfg.cue_spread, 0.5 * cfg.cue_spread,
                    0.75 * cfg.cue_spread, 0.9 * cfg.cue_spread, 1.0 * cfg.cue_spread)
    )
    best_with_oh = best_no_oh + cfg.c0

    return {
        "tag": TAG,
        "n_e": cfg.n_e,
        "c0": cfg.c0,
        "beta": cfg.beta,
        "ne_c0": cfg.n_e * cfg.c0,
        "max_var": lam_var,
        "two_beta_var": two_beta_var,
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
    """Sweep N_e and c0 at fixed payoffs to separate profit from reachability."""
    rows: List[Dict[str, object]] = []
    null_rows: List[Dict[str, object]] = []
    idx = 0
    for n_e in n_e_values:
        for c0 in c0_values:
            trials = []
            for rep in range(n_replicates):
                cfg = StageAConfig(
                    n_e=n_e,
                    c0=c0,
                    beta=beta,
                    cue_spread=cue_spread,
                    n_generations=n_generations,
                    s_scale=s_scale,
                    seed=base_seed + idx,
                )
                idx += 1
                trials.append(run_stage_a_trial(cfg))
            rows.append({
                "n_e": n_e,
                "c0": c0,
                "ne_c0": n_e * c0,
                "ne_s_c0": n_e * s_scale * c0,
                "two_beta_var": trials[0]["two_beta_var"],
                "deterministically_profitable": trials[0]["deterministically_profitable"],
                "emergence_rate": _mean([1.0 if t["emerged"] else 0.0 for t in trials]),
                "mean_emerged_frac": _mean([float(t["emerged_frac"]) for t in trials]),
                "mean_channels": _mean([float(t["mean_channels"]) for t in trials]),
                "mean_separation": _mean([float(t["mean_separation"]) for t in trials]),
                "mean_loss": _mean([float(t["mean_loss"]) for t in trials]),
            })
            if include_shuffled_null:
                ntrials = []
                for rep in range(n_replicates):
                    ncfg = StageAConfig(
                        n_e=n_e,
                        c0=c0,
                        beta=beta,
                        cue_spread=cue_spread,
                        n_generations=n_generations,
                        s_scale=s_scale,
                        shuffled_fitness=True,
                        seed=base_seed + 10000 + idx,
                    )
                    idx += 1
                    ntrials.append(run_stage_a_trial(ncfg))
                null_rows.append({
                    "n_e": n_e,
                    "c0": c0,
                    "ne_c0": n_e * c0,
                    "emergence_rate": _mean([1.0 if t["emerged"] else 0.0 for t in ntrials]),
                    "mean_emerged_frac": _mean([float(t["emerged_frac"]) for t in ntrials]),
                    "mean_channels": _mean([float(t["mean_channels"]) for t in ntrials]),
                    "mean_separation": _mean([float(t["mean_separation"]) for t in ntrials]),
                })

    return {
        "tag": TAG,
        "beta": beta,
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

    ZERO architecture preference terms! Only geometry, transport, deadlines,
    metabolic budgets, task demands, context switching, and lesion rates.
    """

    name: str
    n_cells: int = 6
    span_l: float = 1.0          # spatial body span L
    diffusivity: float = 1.0     # solute diffusivity D
    k_rem: float = 1.0           # extracellular removal rate k_rem (range = sqrt(D/k_rem))
    v_wire: float = 10.0         # axonal propagation speed v
    tau0: float = 0.05           # fixed synaptic/hop initiation latency tau_0
    t_act: float = 0.02          # downstream actuator delay
    m_deadline: float = 0.5      # hard CutAt deadline from cue emission
    e_avail: float = 10.0        # available metabolic ATP budget
    e_mol: float = 0.5           # synthesis + clearance upkeep per ligand species
    e_wire_fixed: float = 0.4    # basal ion-pump upkeep per wire
    e_wire_per_len: float = 0.5  # basal upkeep per unit wire length
    e_spike: float = 0.15        # firing ATP per wire event per unit length
    e_emit: float = 0.25         # ATP per unit broadcast ligand emission
    e_mod_upkeep: float = 0.6    # basal ATP for secreting/maintaining global modulator
    sigma_bind: float = 0.22     # receptor binding width in continuous [0,1]^2 ligand space
    mod_diff_time_factor: float = 0.5  # modulator diffuses slowly across body
    demand_diversity: str = "private"  # "private" (diverse per-cell targets) or "uniform" (shared)
    drift_active: bool = False   # non-stationary context flipping target polarity
    lesion_rate: float = 0.0     # severing probability per unit normalized wire length
    spoof_modulator: float = 0.0 # parasitic modulator capture amplitude (control_modulator_capture)

    def dimensionless_ratios(self) -> Dict[str, float]:
        """Compute the bio-emergence dimensionless ratios from physical parameters."""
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
    """The 7 ecological regimes specified by bio-emergence (#32)."""
    return {
        "unicellular_micro": RegimeConfig(
            name="unicellular_micro",
            n_cells=4,
            span_l=0.05,          # tiny: L << sqrt(D * tau0) -> Pi_L < 1
            diffusivity=1.0,
            k_rem=0.5,
            v_wire=20.0,
            tau0=0.05,            # synaptic tax dominates!
            t_act=0.01,
            m_deadline=0.04,      # diffusion arrives in 0.0025 << 0.04; wire arrives in 0.0525 + 0.01 >= 0.04!
            e_avail=4.0,
            e_mol=0.15,
            e_wire_fixed=0.8,
            e_wire_per_len=1.0,
            e_spike=0.2,
            e_emit=0.1,
            demand_diversity="private",
        ),
        "small_paracrine": RegimeConfig(
            name="small_paracrine",
            n_cells=6,
            span_l=0.5,
            diffusivity=0.6,
            k_rem=0.8,
            v_wire=8.0,
            tau0=0.05,
            t_act=0.02,
            m_deadline=1.0,       # slow enough that paracrine diffusion hits deadline!
            e_avail=5.0,
            e_mol=0.25,
            e_wire_fixed=0.9,
            e_wire_per_len=1.0,
            e_spike=0.2,
            e_emit=0.15,
            demand_diversity="private",
        ),
        "large_sessile_plant": RegimeConfig(
            name="large_sessile_plant",
            n_cells=6,
            span_l=2.5,
            diffusivity=0.5,
            k_rem=0.08,           # long-range vascular/hydraulic persistence
            v_wire=5.0,
            tau0=0.1,
            t_act=0.1,
            m_deadline=25.0,      # loose sessile deadline: diffusion (12.5) meets it!
            e_avail=6.0,
            e_mol=0.2,
            e_wire_fixed=1.2,
            e_wire_per_len=0.8,
            e_spike=0.3,
            e_emit=0.2,
            demand_diversity="uniform",
            lesion_rate=0.45,
        ),
        "large_motile_animal": RegimeConfig(
            name="large_motile_animal",
            n_cells=6,
            span_l=2.5,
            diffusivity=0.5,
            k_rem=0.6,
            v_wire=12.0,
            tau0=0.04,
            t_act=0.02,
            m_deadline=0.55,      # diffusion (12.5) completely misses CutAt; wire (0.25+0.02) hits!
            e_avail=12.0,
            e_mol=0.8,            # expensive species alphabet encourages reuse!
            e_wire_fixed=0.35,
            e_wire_per_len=0.25,
            e_spike=0.12,
            e_emit=0.3,
            demand_diversity="private",
        ),
        "nonstationary_motile": RegimeConfig(
            name="nonstationary_motile",
            n_cells=6,
            span_l=2.5,
            diffusivity=0.5,
            k_rem=0.6,
            v_wire=12.0,
            tau0=0.04,
            t_act=0.02,
            m_deadline=0.55,
            e_avail=14.0,
            e_mol=0.8,
            e_wire_fixed=0.35,
            e_wire_per_len=0.25,
            e_spike=0.12,
            e_emit=0.3,
            e_mod_upkeep=0.5,
            demand_diversity="private",
            drift_active=True,
        ),
        "starvation_crash": RegimeConfig(
            name="starvation_crash",
            n_cells=6,
            span_l=2.5,
            diffusivity=0.5,
            k_rem=0.6,
            v_wire=12.0,
            tau0=0.04,
            t_act=0.02,
            m_deadline=0.55,
            e_avail=1.2,          # severe ATP crash: maintaining wires blows budget!
            e_mol=0.8,
            e_wire_fixed=0.7,
            e_wire_per_len=0.5,
            e_spike=0.2,
            e_emit=0.3,
            demand_diversity="private",
        ),
        "high_lesion": RegimeConfig(
            name="high_lesion",
            n_cells=6,
            span_l=1.8,
            diffusivity=0.8,
            k_rem=0.35,
            v_wire=10.0,
            tau0=0.04,
            t_act=0.02,
            m_deadline=0.8,
            e_avail=16.0,
            e_mol=0.4,
            e_wire_fixed=0.3,
            e_wire_per_len=0.2,
            e_spike=0.1,
            e_emit=0.2,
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
    """Raw continuous/structural genome with NO architecture-type field."""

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
    """One cue-to-target demand instance."""

    src: int
    dst: int
    cue: float
    target: float
    context: int  # 0 or 1 (only varies when drift_active=True)


def _cell_positions(n_cells: int, span_l: float) -> List[Tuple[float, float]]:
    """Deterministic 2D ring layout spanning diameter `span_l`."""
    if n_cells == 1:
        return [(0.0, 0.0)]
    radius = 0.5 * span_l
    return [
        (radius * math.cos(2.0 * math.pi * i / n_cells),
         radius * math.sin(2.0 * math.pi * i / n_cells))
        for i in range(n_cells)
    ]


def _make_tasks(cfg: RegimeConfig) -> List[TaskEvent]:
    """Build deterministic task demands from regime config."""
    n = cfg.n_cells
    n_pairs = n // 2
    tasks: List[TaskEvent] = []
    contexts = (0, 1) if cfg.drift_active else (0,)
    for ctx in contexts:
        sign = 1.0 if ctx == 0 else -1.0
        for p in range(n_pairs):
            src = p
            dst = p + n_pairs  # opposite across the body (distance ~ L)
            if cfg.demand_diversity == "uniform":
                cue = 1.0
                target = sign * 1.0
            else:
                # Private diverse demands: distinct polarity per pair!
                cue = 1.0 if (p % 2 == 0) else -1.0
                target = sign * cue
            tasks.append(TaskEvent(src=src, dst=dst, cue=cue, target=target, context=ctx))
    return tasks


def _receptor_affinity(rec: Tuple[float, float], lig: Tuple[float, float], sigma_bind: float) -> float:
    return math.exp(-_sq_dist(rec, lig) / (2.0 * sigma_bind * sigma_bind))


def _compute_energy_ledger(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    positions: Sequence[Tuple[float, float]],
    n_events: int,
) -> Dict[str, float]:
    """Exact shared ATP ledger — identical formula across ALL genomes and regimes."""
    e_mol = len(genome.ligands) * cfg.e_mol
    e_emit = sum(abs(b.strength) * cfg.e_emit for b in genome.broadcasts)
    e_wire_basal = 0.0
    e_spike = 0.0
    for w in genome.wires:
        d = _dist(positions[w.src], positions[w.dst])
        e_wire_basal += cfg.e_wire_fixed + cfg.e_wire_per_len * d
        e_spike += cfg.e_spike * d * (0.5 + 0.5 * min(abs(w.weight), 3.0))
    # Normalize spike energy to per-task average so different n_pairs compare cleanly
    if n_events > 0:
        e_spike /= max(1.0, n_events / 2.0)
    e_mod = cfg.e_mod_upkeep * min(1.0, max(0.0, genome.mod_emit)) if genome.mod_emit > 0.02 else 0.0
    e_total = e_mol + e_emit + e_wire_basal + e_spike + e_mod
    return {
        "e_mol": e_mol,
        "e_emit": e_emit,
        "e_wire_basal": e_wire_basal,
        "e_spike": e_spike,
        "e_mod": e_mod,
        "e_total": e_total,
    }


def evaluate_organism(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    rng_seed: int = 0,
    n_lesion_samples: int = 6,
) -> Dict[str, float]:
    """Evaluate an organism purely by physical transport, crosstalk, CutAt deadlines, and ATP.

    Contains ZERO architecture labels and ZERO winner bonuses.
    """
    positions = _cell_positions(cfg.n_cells, cfg.span_l)
    tasks = _make_tasks(cfg)
    n_lig = len(genome.ligands)
    lam_diff = math.sqrt(max(1e-18, cfg.diffusivity / max(1e-18, cfg.k_rem)))

    # Precompute wire arrival times, lengths, and survival probabilities
    wire_info: List[Tuple[WireLink, float, float, float]] = []
    for w in genome.wires:
        d = _dist(positions[w.src], positions[w.dst])
        t_arr = cfg.tau0 + d / max(1e-18, cfg.v_wire) + cfg.t_act
        p_surv = math.exp(-cfg.lesion_rate * (d / max(1e-9, cfg.span_l))) if cfg.lesion_rate > 0.0 else 1.0
        wire_info.append((w, d, t_arr, p_surv))

    # Deterministic lesion masks (single exact mask if lesion_rate == 0)
    if cfg.lesion_rate <= 0.0 or not wire_info:
        masks: List[Tuple[bool, ...]] = [tuple(True for _ in wire_info)]
    else:
        lrng = random.Random(rng_seed + 7919)
        masks = [
            tuple(lrng.random() < p_surv for _, _, _, p_surv in wire_info)
            for _ in range(n_lesion_samples)
        ]

    # Measure endogenous ligand-ligand crosstalk
    mean_off_target = 0.0
    if n_lig >= 2:
        pairs = 0
        acc = 0.0
        for i in range(n_lig):
            for j in range(i + 1, n_lig):
                acc += _receptor_affinity(genome.ligands[i], genome.ligands[j], cfg.sigma_bind)
                pairs += 1
        mean_off_target = acc / pairs

    total_score = 0.0
    total_crosstalk_load = 0.0
    total_on_time_hits = 0
    total_checks = 0

    for mask in masks:
        for task in tasks:
            # Physical slow global modulator concentration (enters smooth bilinear cell response)
            mod_conc = 0.0
            if task.context == 1 and genome.mod_emit > 0.02:
                mod_conc = min(1.5, genome.mod_emit)
            if cfg.spoof_modulator > 0.0 and task.context == 0:
                mod_conc = min(1.5, mod_conc + cfg.spoof_modulator)

            # Evaluate signals arriving at ALL receivers (so off-target broadcast crosstalk counts!)
            for j in range(cfg.n_cells):
                sig_j = 0.0
                off_target_j = 0.0
                hit_deadline = False

                # 1. Diffuse broadcast signals (address-free; filtered only by distance & binding affinity)
                if n_lig > 0:
                    rec_j = genome.receptors[j]
                    for b in genome.broadcasts:
                        if b.src != task.src:
                            continue
                        if not (0 <= b.ligand_idx < n_lig):
                            continue
                        d = _dist(positions[b.src], positions[j])
                        t_arr = (d * d) / max(1e-18, cfg.diffusivity) + cfg.t_act
                        if t_arr >= cfg.m_deadline:
                            continue  # hard CutAt!
                        atten = math.exp(-d / lam_diff)
                        aff = _receptor_affinity(rec_j, genome.ligands[b.ligand_idx], cfg.sigma_bind)
                        delivered = b.strength * task.cue * atten * aff
                        sig_j += delivered
                        if j == task.dst:
                            hit_deadline = True
                        else:
                            off_target_j += abs(delivered)

                # 2. Private wired protrusions (spatially isolated write to dst only!)
                for (w, _d, t_arr, _p_surv), alive in zip(wire_info, mask):
                    if not alive:
                        continue
                    if w.src != task.src or w.dst != j:
                        continue
                    if n_lig == 0 or not (0 <= w.ligand_idx < n_lig):
                        continue
                    if t_arr >= cfg.m_deadline:
                        continue  # hard CutAt!
                    # Local synaptic cleft isolates address; receptor still reads ligand identity
                    delivered = w.weight * task.cue
                    sig_j += delivered
                    if j == task.dst:
                        hit_deadline = True

                if j == task.dst:
                    eff_gain = genome.cell_gain[j] + genome.cell_mod_gain[j] * mod_conc
                    pred = math.tanh(eff_gain * sig_j + genome.cell_bias[j])
                    # Bounded accuracy reward in [0, 1]
                    err = abs(pred - task.target)
                    score = max(0.0, 1.0 - 0.5 * err)
                    total_score += score
                    if hit_deadline:
                        total_on_time_hits += 1
                    total_checks += 1
                else:
                    # Crosstalk load: unwanted activation of non-target cells by the task's cue
                    total_crosstalk_load += off_target_j

    mean_score = total_score / max(1, total_checks)
    hit_rate = total_on_time_hits / max(1, total_checks)
    # Crosstalk penalty scales gently with actual unintended receptor activation
    xtalk_per_task = total_crosstalk_load / max(1, total_checks * max(1, cfg.n_cells - 1))
    net_task_score = max(0.0, mean_score - 0.18 * xtalk_per_task)

    ledger = _compute_energy_ledger(genome, cfg, positions, len(tasks))
    e_total = ledger["e_total"]
    e_ratio = e_total / max(1e-9, cfg.e_avail)

    # Shared universal metabolic law: mild upkeep slope + steep ATP starvation wall above e_avail
    upkeep_cost = 0.08 * e_ratio
    starvation_pen = 0.0
    if e_total > cfg.e_avail:
        starvation_pen = 0.65 * (e_ratio - 1.0) + 0.35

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


def _random_initial_genome(cfg: RegimeConfig, rng: random.Random) -> OrganismGenome:
    """Neutral starting genome with 1 ligand, no wires, no modulator."""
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


def _mutate_genome(genome: OrganismGenome, cfg: RegimeConfig, rng: random.Random) -> OrganismGenome:
    """Unbiased structural & continuous mutations (no regime-conditioned operators!)."""
    n = cfg.n_cells
    ligands = list(genome.ligands)
    receptors = list(genome.receptors)
    broadcasts = list(genome.broadcasts)
    wires = list(genome.wires)
    cell_gain = list(genome.cell_gain)
    cell_mod_gain = list(genome.cell_mod_gain)
    cell_bias = list(genome.cell_bias)
    mod_emit = genome.mod_emit

    # Ligand add / remove / drift in continuous binding space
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

    # Receptor tuning
    if rng.random() < 0.25:
        j = rng.randrange(n)
        rx, ry = receptors[j]
        receptors[j] = (_clamp(rx + rng.gauss(0.0, 0.15), 0.0, 1.0),
                        _clamp(ry + rng.gauss(0.0, 0.15), 0.0, 1.0))

    # Broadcast add / remove / mutate
    r = rng.random()
    if r < 0.14 and len(broadcasts) < n:
        src = rng.randrange(n)
        lig_idx = rng.randrange(len(ligands))
        broadcasts.append(BroadcastLink(src, lig_idx, rng.uniform(-1.5, 1.5)))
    elif r < 0.22 and broadcasts:
        broadcasts.pop(rng.randrange(len(broadcasts)))
    elif r < 0.38 and broadcasts:
        i = rng.randrange(len(broadcasts))
        b = broadcasts[i]
        broadcasts[i] = BroadcastLink(
            b.src,
            rng.randrange(len(ligands)) if rng.random() < 0.2 else b.ligand_idx,
            _clamp(b.strength + rng.gauss(0.0, 0.4), -3.0, 3.0),
        )

    # Wire add / remove / mutate
    r = rng.random()
    if r < 0.18 and len(wires) < n * 2:
        src = rng.randrange(n)
        dst = rng.randrange(n)
        if dst == src:
            dst = (src + 1) % n
        lig_idx = rng.randrange(len(ligands))
        wires.append(WireLink(src, dst, lig_idx, rng.uniform(-2.0, 2.0)))
    elif r < 0.28 and wires:
        wires.pop(rng.randrange(len(wires)))
    elif r < 0.46 and wires:
        i = rng.randrange(len(wires))
        w = wires[i]
        wires[i] = WireLink(
            w.src,
            w.dst,
            rng.randrange(len(ligands)) if rng.random() < 0.2 else w.ligand_idx,
            _clamp(w.weight + rng.gauss(0.0, 0.5), -3.0, 3.0),
        )

    # Cell decoder gains & bias
    if rng.random() < 0.35:
        j = rng.randrange(n)
        cell_gain[j] = _clamp(cell_gain[j] + rng.gauss(0.0, 0.6), -3.5, 3.5)
    if rng.random() < 0.22:
        j = rng.randrange(n)
        cell_mod_gain[j] = _clamp(cell_mod_gain[j] + rng.gauss(0.0, 0.8), -5.0, 5.0)
    if rng.random() < 0.22:
        j = rng.randrange(n)
        cell_bias[j] = _clamp(cell_bias[j] + rng.gauss(0.0, 0.3), -2.5, 2.5)

    # Modulator secretion rate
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
    initial_genome: Optional[OrganismGenome] = None,
) -> Dict[str, object]:
    """Evolve a population under `cfg` with ZERO architecture labels in dynamics."""
    rng = random.Random(seed)
    if initial_genome is not None:
        pop = [initial_genome for _ in range(pop_size)]
    else:
        pop = [_random_initial_genome(cfg, rng) for _ in range(pop_size)]

    best_genome = pop[0]
    best_metrics = evaluate_organism(best_genome, cfg, rng_seed=seed)

    for gen in range(n_generations):
        evals = [evaluate_organism(g, cfg, rng_seed=seed + gen * 31 + i) for i, g in enumerate(pop)]
        fits = [e["fitness"] for e in evals]

        # Track best true organism of generation
        top_idx = max(range(pop_size), key=lambda i: fits[i])
        if evals[top_idx]["fitness"] >= best_metrics["fitness"]:
            best_genome = pop[top_idx]
            best_metrics = evals[top_idx]

        # Selection weights (shuffled under null control)
        sel_fits = list(fits)
        if shuffled_fitness:
            rng.shuffle(sel_fits)
        weights = [math.exp(8.0 * (f - max(sel_fits))) for f in sel_fits]

        # Elitism only when NOT running shuffled-fitness null
        next_pop: List[OrganismGenome] = []
        if not shuffled_fitness:
            next_pop.append(pop[top_idx])
        while len(next_pop) < pop_size:
            p_idx = _sample_categorical_index(weights, rng)
            next_pop.append(_mutate_genome(pop[p_idx], cfg, rng))
        pop = next_pop

    final_best_eval = evaluate_organism(best_genome, cfg, rng_seed=seed + 99991)
    # Post-hoc observation happens strictly outside evolution
    label = classify_genome_post_hoc(best_genome)
    return {
        "tag": TAG,
        "regime": cfg.name,
        "ratios": cfg.dimensionless_ratios(),
        "shuffled_fitness": shuffled_fitness,
        "best_genome": best_genome,
        "best_metrics": final_best_eval,
        "post_hoc_label": label,
        "n_ligands": len(best_genome.ligands),
        "n_wires": len(best_genome.wires),
        "n_broadcasts": len(best_genome.broadcasts),
        "mod_emit": best_genome.mod_emit,
    }


# ---------------------------------------------------------------------------
# Post-Hoc Observer (STRICTLY separate from evolution / fitness!)
# ---------------------------------------------------------------------------

def classify_genome_post_hoc(genome: OrganismGenome) -> str:
    """Descriptive post-hoc bin assigned AFTER evolution ends.

    Never called inside fitness evaluation, mutation, or selection.
    """
    n_wires = len(genome.wires)
    n_bc = len(genome.broadcasts)
    n_lig = len(genome.ligands)
    active_mod = genome.mod_emit > 0.15 and max((abs(g) for g in genome.cell_mod_gain), default=0.0) > 0.5

    used_wire_ligs = len({w.ligand_idx for w in genome.wires})
    reuse_ratio = (n_wires / used_wire_ligs) if used_wire_ligs > 0 else 0.0

    # Check multi-edge redundancy per (src, dst) pair
    pair_counts: Dict[Tuple[int, int], int] = {}
    for w in genome.wires:
        key = (w.src, w.dst)
        pair_counts[key] = pair_counts.get(key, 0) + 1
    has_redundancy = any(c >= 2 for c in pair_counts.values())

    if n_wires == 0 and n_bc == 0:
        return "minimal_baseline"
    if n_wires == 0:
        if active_mod:
            return "diffuse_plus_modulator"
        if n_lig >= 2 and len({b.ligand_idx for b in genome.broadcasts}) >= 2:
            return "paracrine_multimol"
        return "diffuse_minimal"
    if active_mod:
        return "wired_plus_modulator"
    if has_redundancy and n_wires >= 3:
        return "redundant_decentralized"
    if reuse_ratio >= 1.5 or used_wire_ligs <= 2:
        return "wired_sparse_reuse"
    return "wired_distinct_ligands"


# ---------------------------------------------------------------------------
# Mandatory Stage B Controls (#38 section 5b)
# ---------------------------------------------------------------------------

def control_shuffled_fitness(cfg: RegimeConfig, pop_size: int = 32, n_generations: int = 60, seed: int = 11) -> Dict[str, object]:
    """Null control: permute fitness across population before selection."""
    return evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed, shuffled_fitness=True)


def control_uniform_demand(base_cfg: Optional[RegimeConfig] = None, pop_size: int = 32, n_generations: int = 60, seed: int = 12) -> Dict[str, object]:
    """Uniform-action demand control: all cells want the SAME action; wires should not dominate."""
    src = base_cfg or default_regimes()["large_motile_animal"]
    cfg = RegimeConfig(**{**src.__dict__, "name": f"{src.name}_uniform_demand", "demand_diversity": "uniform"})
    return evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed)


def control_slow_actuator(base_cfg: Optional[RegimeConfig] = None, pop_size: int = 32, n_generations: int = 60, seed: int = 13) -> Dict[str, object]:
    """Slow-actuator control: t_act > m_deadline; fast axons cannot rescue deadline misses."""
    src = base_cfg or default_regimes()["large_motile_animal"]
    cfg = RegimeConfig(**{**src.__dict__, "name": f"{src.name}_slow_actuator", "t_act": src.m_deadline + 0.25})
    return evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed)


def control_rewired_axons(genome: OrganismGenome, cfg: RegimeConfig, seed: int = 14) -> Dict[str, object]:
    """Rewired-axon control: preserve EXACT wire count, ligands, and ATP while shuffling endpoints."""
    rng = random.Random(seed)
    if len(genome.wires) < 2:
        # Still rotate endpoints deterministically if 1 wire
        rewired = tuple(
            WireLink((w.src + 1) % cfg.n_cells, (w.dst + 2) % cfg.n_cells, w.ligand_idx, w.weight)
            for w in genome.wires
        )
    else:
        dsts = [w.dst for w in genome.wires]
        shuffled_dsts = list(dsts)
        rng.shuffle(shuffled_dsts)
        if shuffled_dsts == dsts:
            shuffled_dsts = dsts[1:] + dsts[:1]
        rewired = tuple(
            WireLink(w.src, new_dst if new_dst != w.src else (new_dst + 1) % cfg.n_cells, w.ligand_idx, w.weight)
            for w, new_dst in zip(genome.wires, shuffled_dsts)
        )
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
        "task_score_drop": orig_eval["task_score"] - rewired_eval["task_score"],
    }


def control_equal_energy_broadcast(genome: OrganismGenome, cfg: RegimeConfig, seed: int = 15) -> Dict[str, object]:
    """Give a wire-free broadcast genome the same ATP spent by `genome` on wires."""
    orig_eval = evaluate_organism(genome, cfg, rng_seed=seed)
    wire_atp = orig_eval["e_wire_basal"] + orig_eval["e_spike"]
    n = cfg.n_cells
    n_pairs = n // 2
    # Spend the extra wire ATP on extra ligands & strong broadcasts (still ZERO private wires!)
    n_lig_extra = max(1, min(n_pairs, int(wire_atp / max(1e-6, cfg.e_mol)) + len(genome.ligands)))
    ligands = tuple(
        (i / max(1, n_lig_extra - 1) if n_lig_extra > 1 else 0.5, 0.5)
        for i in range(n_lig_extra)
    )
    emit_strength = max(0.5, min(3.0, wire_atp / max(1e-6, n_pairs * cfg.e_emit)))
    broadcasts = tuple(
        BroadcastLink(src=p, ligand_idx=p % n_lig_extra, strength=emit_strength)
        for p in range(n_pairs)
    )
    receptors = tuple(
        ligands[p % n_lig_extra] if p < n_lig_extra else ligands[(p - n_pairs) % n_lig_extra]
        for p in range(n)
    )
    bc_genome = OrganismGenome(
        ligands=ligands,
        receptors=receptors,
        broadcasts=broadcasts,
        wires=(),
        cell_gain=tuple(2.0 for _ in range(n)),
        cell_mod_gain=tuple(0.0 for _ in range(n)),
        cell_bias=tuple(0.0 for _ in range(n)),
        mod_emit=0.0,
    )
    bc_eval = evaluate_organism(bc_genome, cfg, rng_seed=seed)
    return {
        "tag": TAG,
        "original": orig_eval,
        "equal_energy_broadcast": bc_eval,
        "wire_atp_reallocated": wire_atp,
    }


def control_modulator_capture(genome: OrganismGenome, cfg: RegimeConfig, spoof_strength: float = 1.0, seed: int = 16) -> Dict[str, object]:
    """Adversarial modulator capture / hijack vulnerability control."""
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
    """Constant-broadcast control: same dose emitted to all cells independent of task cue diversity."""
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
    return {"tag": TAG, "constant_broadcast": evaluate_organism(uni_bc, cfg, rng_seed=seed)}


def control_fixed_decoder(
    cfg: RegimeConfig,
    pop_size: int = 24,
    n_generations: int = 40,
    seed: int = 19,
) -> Dict[str, object]:
    """Fixed-decoder control: freeze cell gains, modulator gains, and biases during evolution."""
    rng = random.Random(seed)
    base = _random_initial_genome(cfg, rng)
    fixed_gain = tuple(1.5 for _ in range(cfg.n_cells))
    fixed_mod = tuple(0.0 for _ in range(cfg.n_cells))
    fixed_bias = tuple(0.0 for _ in range(cfg.n_cells))
    pop = [
        OrganismGenome(
            ligands=base.ligands,
            receptors=base.receptors,
            broadcasts=base.broadcasts,
            wires=base.wires,
            cell_gain=fixed_gain,
            cell_mod_gain=fixed_mod,
            cell_bias=fixed_bias,
            mod_emit=0.0,
        )
        for _ in range(pop_size)
    ]
    best = pop[0]
    best_ev = evaluate_organism(best, cfg, rng_seed=seed)
    for gen in range(n_generations):
        evals = [evaluate_organism(g, cfg, rng_seed=seed + gen * 29 + i) for i, g in enumerate(pop)]
        fits = [e["fitness"] for e in evals]
        top = max(range(pop_size), key=lambda i: fits[i])
        if fits[top] >= best_ev["fitness"]:
            best, best_ev = pop[top], evals[top]
        ws = [math.exp(8.0 * (f - max(fits))) for f in fits]
        next_pop = [pop[top]]
        while len(next_pop) < pop_size:
            m = _mutate_genome(pop[_sample_categorical_index(ws, rng)], cfg, rng)
            next_pop.append(OrganismGenome(
                ligands=m.ligands,
                receptors=m.receptors,
                broadcasts=m.broadcasts,
                wires=m.wires,
                cell_gain=fixed_gain,
                cell_mod_gain=fixed_mod,
                cell_bias=fixed_bias,
                mod_emit=0.0,
            ))
        pop = next_pop
    return {"tag": TAG, "best_metrics": best_ev, "post_hoc_label": classify_genome_post_hoc(best)}


def control_randomized_timing(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    n_samples: int = 8,
    seed: int = 20,
) -> Dict[str, object]:
    """Randomized-timing control: jitter delivery deadline margin at fixed ligand dose/wires."""
    rng = random.Random(seed)
    orig_ev = evaluate_organism(genome, cfg, rng_seed=seed)
    jittered_scores: List[float] = []
    jittered_hits: List[float] = []
    for k in range(n_samples):
        # Randomly shift effective transmission speed / deadline between tight and loose
        scale = rng.uniform(0.25, 1.5)
        jcfg = RegimeConfig(**{**cfg.__dict__, "m_deadline": cfg.m_deadline * scale})
        jev = evaluate_organism(genome, jcfg, rng_seed=seed + k + 1)
        jittered_scores.append(jev["task_score"])
        jittered_hits.append(jev["hit_rate"])
    return {
        "tag": TAG,
        "original": orig_ev,
        "mean_jittered_task_score": _mean(jittered_scores),
        "mean_jittered_hit_rate": _mean(jittered_hits),
        "task_score_drop": orig_ev["task_score"] - _mean(jittered_scores),
    }


def control_runaway_excitation(
    genome: OrganismGenome,
    cfg: RegimeConfig,
    gain_multiplier: float = 4.0,
    seed: int = 21,
) -> Dict[str, object]:
    """Runaway-excitation failure mode: uninhibited high wire weight spikes ATP & saturation."""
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
        cell_gain=tuple(g * gain_multiplier for g in genome.cell_gain),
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
    """Run all 7 bio-emergence regimes and return structured summaries."""
    regimes = default_regimes()
    results: Dict[str, Dict[str, object]] = {}
    for i, (name, cfg) in enumerate(regimes.items()):
        res = evolve_stage_b(cfg, pop_size=pop_size, n_generations=n_generations, seed=seed + i * 101)
        results[name] = res
    return {"tag": TAG, "regimes": results}
