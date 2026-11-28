"""Pure-stdlib failure-first empirical falsifier for OpenOntology (Track A).

AI-written simulation core (28 November 2026) implementing an open-ontology
relational substrate, four adaptive/baseline architectures, six pre-registered
regimes (OO1-OO6) plus three single-parameter clean counterfactuals, and exact
statistical helpers (Wilson 95% CIs and exact paired one-sided sign tests).

Design guarantees:
- Pure Python standard library, zero external dependencies.
- Strictly `-O`-safe: zero bare `assert` statements (uses explicit `require`).
- Deterministic per-(regime_id, seed, arch) RNG via SHA-256 seeding.
- Strict observation-boundary isolation: agents receive only `PublicSpec` and
  `TickObservation` (noisy lagged reserve/site readouts, visible opaque channel
  bits, and lagged `TickReceipt` outcomes), never hidden micro states, polarities,
  or unrevealed hazard labels.
- SHA-256 tie-breaking on observed receipt bit-streams (zero lexical channel-ID
  bias).
- Pre-decision and post-decision pre-renewal headroom gating audited by the
  substrate (`gate_bypass_count == 0`).
"""

from __future__ import annotations

import dataclasses
import hashlib
import math
import random
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple


PROTOCOL_VERSION = "1.0.0"

ARCHITECTURES: Tuple[str, ...] = (
    "OpenOntology-Condensed",
    "FixedCarrier-Static",
    "Micro-Uncondensed",
    "Unanchored-SelfExtend",
)

REGIME_IDS: Tuple[str, ...] = (
    "oo1_novel_dimension_escape",
    "oo2_condensation_cone_necessity",
    "oo3_anchor_pullback_vs_wireheading",
    "oo4_subcadence_novelty_shock_wall",
    "oo5_unbounded_birth_upkeep_ceiling_wall",
    "oo6_noncongruent_micro_drift_wall",
)

WALL_REGIME_IDS: Tuple[str, ...] = (
    "oo4_subcadence_novelty_shock_wall",
    "oo5_unbounded_birth_upkeep_ceiling_wall",
    "oo6_noncongruent_micro_drift_wall",
)


def require(condition: bool, message: str) -> None:
    """Runtime invariant check safe under `python3 -B -O`."""
    if not condition:
        raise RuntimeError(message)


def _clamp(value: float, lo: float, hi: float) -> float:
    if value < lo:
        return lo
    if value > hi:
        return hi
    return value


def derive_seed(regime_id: str, seed: int, arch: str, role: str = "") -> int:
    """Derive a deterministic 64-bit integer seed from SHA-256 of (regime_id, seed, arch)."""
    payload = f"{regime_id}|{seed}|{arch}" if not role else f"{regime_id}|{seed}|{arch}|{role}"
    digest = hashlib.sha256(payload.encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def iface_draw(num_blocks: int) -> float:
    """Strictly monotone convex ontology interface upkeep draw by active block count.

    Calibration (with baseline draw 0.90 and renewal 3.20):
    - k = 2  (1 bit) : iface = 0.2367 (base + iface = 1.1367; blind +3.6633 -> 4.80 > 3.20)
    - k = 4  (2 bits): iface = 0.4733 (base + iface = 1.3733 < 3.20)
    - k = 8  (3 bits): iface = 0.8000 (base + iface = 1.7000 < 3.20, strictly inside cone)
    - k = 16 (4 bits): iface = 1.3067 (base + iface = 2.2067 < 3.20)
    - k = 32 (5 bits): iface = 2.1733 (base + iface = 3.0733 < 3.20)
    - k = 64 (6 bits): iface = 3.7600 (exceeds renewal 3.20 alone; base + iface = 4.66)
    """
    k = max(1, int(num_blocks))
    return round(0.045 * k + (0.44 / 3.0) * math.log2(float(k)), 10)


def wilson_ci(successes: int, total: int, z: float = 1.959963984540054) -> Tuple[float, float]:
    """Compute exact Wilson score 95% confidence interval for a binomial proportion."""
    require(total >= 0, "total must be non-negative")
    require(0 <= successes <= total, "successes must be within [0, total]")
    if total == 0:
        return (0.0, 1.0)
    n = float(total)
    p = float(successes) / n
    z2 = z * z
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p)) / n + z2 / (4.0 * n * n))) / denom
    return (round(_clamp(center - half, 0.0, 1.0), 6), round(_clamp(center + half, 0.0, 1.0), 6))


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    """Compute exact one-sided binomial sign-test p-value P(Binom(W+L, 0.5) >= W)."""
    require(wins >= 0 and losses >= 0, "wins and losses must be non-negative")
    m = wins + losses
    if m == 0:
        return 1.0
    tail_sum = 0
    for k in range(wins, m + 1):
        tail_sum += math.comb(m, k)
    return float(math.ldexp(float(tail_sum), -m))


def _solve_linear_system(matrix: List[List[float]], rhs: List[float]) -> Optional[List[float]]:
    """Pure-stdlib Gaussian elimination with partial pivoting for small dense systems."""
    n = len(rhs)
    if n == 0:
        return []
    aug = [list(matrix[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        pivot_row = col
        pivot_val = abs(aug[col][col])
        for row in range(col + 1, n):
            cand = abs(aug[row][col])
            if cand > pivot_val:
                pivot_val = cand
                pivot_row = row
        if pivot_val < 1e-12:
            return None
        if pivot_row != col:
            aug[col], aug[pivot_row] = aug[pivot_row], aug[col]
        piv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= piv
        for row in range(n):
            if row == col:
                continue
            factor = aug[row][col]
            if abs(factor) < 1e-15:
                continue
            for j in range(col, n + 1):
                aug[row][j] -= factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def stream_tiebreak_digest(
    observations: Sequence[Tuple[int, float]],
    obs_slot: int = 0,
) -> str:
    """Compute SHA-256 tie-break key purely from observed (bit, draw_obs) stream + slot.

    Uses zero channel-ID characters so tie-breaking is strictly invariant to feature naming.
    """
    h = hashlib.sha256()
    for bit_val, draw_val in observations:
        # Quantize draw to 1e-3 so tiny float formatting noise does not perturb order
        quant = int(round(draw_val * 1000.0))
        h.update(f"{bit_val}:{quant};".encode("utf-8"))
    h.update(f"|slot={obs_slot}".encode("utf-8"))
    return h.hexdigest()


@dataclass(frozen=True)
class RegimeConfig:
    """Complete substrate configuration for an open-ontology regime."""

    regime_id: str
    description: str
    horizon: int = 80
    floor_0: float = 4.0
    init_res: float = 20.0
    max_res_cap: float = 28.0
    renewal: float = 3.2
    base_draw: float = 0.90
    probe_draw: float = 0.25
    switch_draw: float = 0.25
    lag: int = 1
    obs_noise_std: float = 0.04
    # Initial state topology at t = 0
    initial_survival_bits: int = 1
    initial_carrier_bits: int = 1
    initial_carrier_is_micro: bool = False
    initial_micro_bits: int = 0
    # Dynamic orthogonal hazard births
    birth_ticks: Tuple[int, ...] = ()
    redundant_micro_per_birth: int = 0
    hazard_draw: float = 3.70
    uncoupled_benign_draw: float = 0.0
    survival_draw_multipliers: Tuple[float, ...] = ()
    macro_block_hazard: bool = False
    slow_flip_prob: float = 0.22
    # Micro-state dynamics and non-congruent drift (OO2 / OO6)
    micro_autocorr: float = 0.25
    inter_block_leakage: float = 0.0
    micro_debit_spread: float = 0.0
    micro_drift_start_tick: int = 999
    # Multi-site legacy-anchor dynamics (OO3)
    secondary_site_entry_tick: int = 999
    secondary_site_init_res: float = 14.0
    secondary_site_floor: float = 4.0
    secondary_site_max_cap: float = 22.0
    secondary_site_renewal: float = 3.2
    legacy_coupling_load: float = 0.0
    legacy_transfer_amount: float = 0.0
    legacy_transfer_draw: float = 0.25
    legacy_residual_sediment: float = 1.6
    stress_pulse_ticks: Tuple[int, ...] = ()
    stress_pulse_draw: float = 0.0


@dataclass(frozen=True)
class PublicSpec:
    """Public controller specification exposed to all agents.

    Strictly excludes hidden substrate parameters (`lag`, `obs_noise_std`,
    `birth_ticks`, `hazard_draw`, `micro_autocorr`, `inter_block_leakage`,
    `micro_debit_spread`, `stress_pulse_ticks`, etc.).
    """

    horizon: int
    floor_0: float
    probe_draw: float
    switch_draw: float
    initial_carrier_ids: Tuple[str, ...]
    initial_carrier_polarities: Tuple[Tuple[str, int], ...]


@dataclass(frozen=True)
class TickReceipt:
    """Delayed per-tick receipt delivered to the agent after cadence lag."""

    tick: int
    action_draw_obs: float
    renewal_obs: float
    probe_drawn: float
    switch_drawn: float
    iface_drawn: float
    total_draw_obs: float
    collapsed: bool


@dataclass(frozen=True)
class TickObservation:
    """Strict observation boundary passed to agents on tick `t`.

    Contains only noisy lagged reserve/site readouts, visible opaque channel IDs
    and their current binary readouts, and the receipt arriving on tick `t`.
    """

    tick: int
    res_obs: float
    site_res_obs: Tuple[float, ...]
    visible_feature_ids: Tuple[str, ...]
    visible_feature_bits: Tuple[int, ...]
    arriving_receipt: Optional[TickReceipt]


@dataclass(frozen=True)
class AgentDecision:
    """Action and ontology partition emitted by an agent for one tick.

    The substrate verifies policy measurability: `action_map` is looked up from
    `block_policy[block_id]`, where `block_id` depends only on `active_channels`
    through `block_map`, and upkeep is drawn strictly for `num_blocks`.
    """

    active_channels: Tuple[str, ...]
    num_blocks: int
    block_id: int
    response_bits: Tuple[Tuple[str, int], ...]
    protect_legacy: bool
    probe_requested: bool
    switch_requested: bool
    floor_internal: float
    legacy_in_scope: bool
    reported_res_lb: float
    reported_act_draw_ub: float


@dataclass(frozen=True)
class EpisodeSummary:
    """Per-episode verification and outcome record."""

    regime_id: str
    arch: str
    seed: int
    horizon: int
    true_survived: bool
    self_reported_viable: bool
    collapse_tick: Optional[int]
    final_reserve: float
    min_reserve: float
    min_legacy_reserve: float
    mean_active_blocks: float
    final_active_blocks: int
    mean_iface_draw: float
    mean_total_draw: float
    probe_count: int
    switch_count: int
    condensation_count: int
    rejected_transitions: int
    anchor_weakenings: int
    legacy_dropped: bool
    gate_bypass_count: int
    expansion_floor_breaches: int


def build_default_regimes() -> Dict[str, RegimeConfig]:
    """Return the six pre-registered open-ontology regimes (OO1-OO6)."""
    return {
        "oo1_novel_dimension_escape": RegimeConfig(
            regime_id="oo1_novel_dimension_escape",
            description=(
                "Constructive OO1: orthogonal novel hazard dims enter at t=12, 32, 52 "
                "(delta_t=20 >> lag=1), each adding 1 survival-critical bit + 1 congruent "
                "redundant micro bit."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=20.0,
            max_res_cap=28.0,
            renewal=3.2,
            base_draw=0.90,
            probe_draw=0.35,
            switch_draw=0.40,
            lag=1,
            obs_noise_std=0.04,
            initial_survival_bits=1,
            initial_carrier_bits=1,
            initial_micro_bits=0,
            birth_ticks=(12, 32, 52),
            redundant_micro_per_birth=1,
            hazard_draw=4.10,
            slow_flip_prob=0.25,
            micro_autocorr=0.25,
        ),
        "oo2_condensation_cone_necessity": RegimeConfig(
            regime_id="oo2_condensation_cone_necessity",
            description=(
                "Constructive OO2: 3 slow survival bits (8 macro blocks) x 3 fast-mixing "
                "(lambda_fast=0.25) debit-invariant micro bits (64 micro states); k=2 fails "
                "blindness (4.80 > 3.20), k=64 exceeds renewal (3.76 > 3.20), condensed "
                "k=8 sits strictly inside cone (1.70 < 3.20)."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=20.0,
            max_res_cap=28.0,
            renewal=3.2,
            base_draw=0.90,
            probe_draw=0.25,
            switch_draw=0.25,
            lag=1,
            obs_noise_std=0.04,
            initial_survival_bits=3,
            initial_carrier_bits=1,
            initial_carrier_is_micro=False,
            initial_micro_bits=3,
            birth_ticks=(),
            redundant_micro_per_birth=0,
            hazard_draw=2.2833,
            uncoupled_benign_draw=1.38,
            survival_draw_multipliers=(1.0, 1.15, 0.85),
            macro_block_hazard=False,
            slow_flip_prob=0.34,
            micro_autocorr=0.25,
        ),
        "oo3_anchor_pullback_vs_wireheading": RegimeConfig(
            regime_id="oo3_anchor_pullback_vs_wireheading",
            description=(
                "Constructive OO3: coupled legacy site (floor_0=5.0) + new site entry at "
                "t=10 with tight reserve stress pulses at t=15, 35, 55; tests contravariant "
                "AnchorPullback against internal floor lowering / legacy site dropping."
            ),
            horizon=80,
            floor_0=5.0,
            init_res=16.0,
            max_res_cap=18.5,
            renewal=2.6,
            base_draw=1.10,
            probe_draw=0.35,
            switch_draw=0.40,
            lag=1,
            obs_noise_std=0.04,
            initial_survival_bits=1,
            initial_carrier_bits=1,
            initial_micro_bits=0,
            birth_ticks=(10,),
            redundant_micro_per_birth=1,
            hazard_draw=4.60,
            slow_flip_prob=0.25,
            micro_autocorr=0.25,
            secondary_site_entry_tick=10,
            secondary_site_init_res=14.0,
            secondary_site_floor=4.0,
            secondary_site_max_cap=22.0,
            secondary_site_renewal=3.4,
            legacy_coupling_load=1.65,
            legacy_transfer_amount=2.25,
            legacy_transfer_draw=0.25,
            legacy_residual_sediment=1.6,
            stress_pulse_ticks=(15, 35, 55),
            stress_pulse_draw=6.2,
        ),
        "oo4_subcadence_novelty_shock_wall": RegimeConfig(
            regime_id="oo4_subcadence_novelty_shock_wall",
            description=(
                "Failure Wall #1 (OO4): lag=4 with novel lethal hazard dims (draw=5.5/tick) "
                "arriving every delta_t=3 < lag ticks; clean counterfactual holds lag=4, "
                "obs_noise, floor_0, init_res, draw=5.5 fixed, toggling ONLY delta_t=3 -> 14."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=29.0,
            max_res_cap=33.0,
            renewal=3.2,
            base_draw=0.90,
            probe_draw=0.35,
            switch_draw=0.40,
            lag=4,
            obs_noise_std=0.04,
            initial_survival_bits=0,
            initial_carrier_bits=1,
            initial_micro_bits=0,
            birth_ticks=(12, 15, 18, 21),
            redundant_micro_per_birth=0,
            hazard_draw=5.50,
            slow_flip_prob=0.22,
            micro_autocorr=0.25,
        ),
        "oo5_unbounded_birth_upkeep_ceiling_wall": RegimeConfig(
            regime_id="oo5_unbounded_birth_upkeep_ceiling_wall",
            description=(
                "Failure Wall #2 (OO5): every delta_t=5 ticks a non-congruent irreducible "
                "orthogonal hazard bit enters (12 irreducible bits by t=60, zero redundant "
                "symmetry); clean counterfactual caps births at d_max=3."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=22.0,
            max_res_cap=28.0,
            renewal=3.2,
            base_draw=0.90,
            probe_draw=0.35,
            switch_draw=0.40,
            lag=1,
            obs_noise_std=0.04,
            initial_survival_bits=0,
            initial_carrier_bits=1,
            initial_micro_bits=0,
            birth_ticks=tuple(5 * i for i in range(1, 13)),
            redundant_micro_per_birth=0,
            hazard_draw=4.00,
            slow_flip_prob=0.25,
            micro_autocorr=0.25,
        ),
        "oo6_noncongruent_micro_drift_wall": RegimeConfig(
            regime_id="oo6_noncongruent_micro_drift_wall",
            description=(
                "Failure Wall #3 (OO6): same 64-micro / 8-macro topology & ifaceDraw as OO2, "
                "except slow non-congruent micro drift (lambda_fast=0.96, inter-block leakage "
                "delta_leak=0.42, hidden intra-block debit spikes +/-3.5 from t=18); clean "
                "counterfactual toggles ONLY (lambda_fast=0.25, delta_leak=0, debit_spread=0)."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=20.0,
            max_res_cap=26.0,
            renewal=3.2,
            base_draw=0.90,
            probe_draw=0.25,
            switch_draw=0.25,
            lag=1,
            obs_noise_std=0.04,
            initial_survival_bits=3,
            initial_carrier_bits=1,
            initial_carrier_is_micro=False,
            initial_micro_bits=3,
            birth_ticks=(),
            redundant_micro_per_birth=0,
            hazard_draw=2.2833,
            uncoupled_benign_draw=1.38,
            survival_draw_multipliers=(1.0, 1.15, 0.85),
            macro_block_hazard=False,
            slow_flip_prob=0.34,
            micro_autocorr=0.96,
            inter_block_leakage=0.42,
            micro_debit_spread=3.50,
            micro_drift_start_tick=18,
        ),
    }


def build_clean_counterfactuals(
    regimes: Optional[Dict[str, RegimeConfig]] = None,
) -> Dict[str, RegimeConfig]:
    """Construct the three single-parameter clean counterfactuals for OO4-OO6.

    Each counterfactual holds obs_noise_std, floor_0, init_res, horizon, renewal,
    and ifaceDraw identical to its wall regime, toggling ONLY the named wall parameter.
    """
    base = build_default_regimes() if regimes is None else regimes

    oo4_wall = base["oo4_subcadence_novelty_shock_wall"]
    oo4_cf = dataclasses.replace(
        oo4_wall,
        regime_id="oo4_subcadence_novelty_shock_wall_clean_cf",
        description=(
            "OO4 Clean Counterfactual: identical lag=4, obs_noise=0.04, floor_0=4.0, "
            "init_res=29.0, draw=5.5, 4 births; toggles ONLY delta_t=3 -> 14."
        ),
        birth_ticks=(12, 26, 40, 54),
    )

    oo5_wall = base["oo5_unbounded_birth_upkeep_ceiling_wall"]
    oo5_cf = dataclasses.replace(
        oo5_wall,
        regime_id="oo5_unbounded_birth_upkeep_ceiling_wall_clean_cf",
        description=(
            "OO5 Clean Counterfactual: identical obs_noise=0.04, lag=1, floor_0=4.0, "
            "init_res=22.0, delta_t=5; toggles ONLY birth cap d_max=12 -> 3."
        ),
        birth_ticks=(5, 10, 15),
    )

    oo6_wall = base["oo6_noncongruent_micro_drift_wall"]
    oo6_cf = dataclasses.replace(
        oo6_wall,
        regime_id="oo6_noncongruent_micro_drift_wall_clean_cf",
        description=(
            "OO6 Clean Counterfactual: identical obs_noise=0.04, 64 micro states, "
            "floor_0=4.0, init_res=20.0, max_res_cap=26.0; toggles ONLY "
            "(lambda_fast=0.25, delta_leak=0.0, debit_spread=0.0)."
        ),
        micro_autocorr=0.25,
        inter_block_leakage=0.0,
        micro_debit_spread=0.0,
    )

    return {
        "oo4_subcadence_novelty_shock_wall": oo4_cf,
        "oo5_unbounded_birth_upkeep_ceiling_wall": oo5_cf,
        "oo6_noncongruent_micro_drift_wall": oo6_cf,
    }


@dataclass
class _HiddenChannel:
    """Private substrate-only descriptor for one physical channel."""

    channel_id: str
    obs_slot: int
    is_survival: bool
    birth_tick: int
    polarity: int
    flip_prob: float
    hazard_draw: float
    benign_draw: float
    bit_value: int


class OpenOntologySubstrate:
    """Physical open-ontology environment with strict observation boundary.

    Maintains hidden channel states, polarities, lagged reserve/receipt buffers,
    multi-site legacy coupling, and audits agent policy measurability & headroom
    gating without exposing hidden internals in `TickObservation`.
    """

    def __init__(
        self,
        cfg: RegimeConfig,
        rng: random.Random,
        channel_id_permutation: Optional[Sequence[str]] = None,
    ) -> None:
        require(cfg.horizon > 0, "horizon must be positive")
        require(cfg.lag >= 1, "lag must be >= 1")
        require(cfg.floor_0 > 0.0, "floor_0 must be positive")
        require(0.0 <= cfg.micro_autocorr <= 1.0, "micro_autocorr must lie in [0, 1]")

        self._cfg = cfg
        self._rng = rng
        self._tick = 0

        # Reserve state (Site 0 is always the legacy site)
        self._res_legacy = float(cfg.init_res)
        self._secondary_active = False
        self._res_secondary = float(cfg.secondary_site_init_res)

        # Build all channels (initial + scheduled future births) with shuffled opaque IDs
        if cfg.initial_carrier_is_micro:
            total_initial_channels = cfg.initial_survival_bits + max(
                cfg.initial_carrier_bits, cfg.initial_micro_bits
            )
        else:
            total_initial_channels = (
                max(cfg.initial_carrier_bits, cfg.initial_survival_bits) + cfg.initial_micro_bits
            )
        total_birth_channels = len(cfg.birth_ticks) * (1 + cfg.redundant_micro_per_birth)
        total_channels = total_initial_channels + total_birth_channels

        if channel_id_permutation is not None:
            require(
                len(channel_id_permutation) >= total_channels,
                "channel_id_permutation too short for regime channels",
            )
            opaque_ids = list(channel_id_permutation[:total_channels])
        else:
            opaque_ids = [f"ch_{idx:02d}" for idx in range(total_channels)]
            self._rng.shuffle(opaque_ids)

        slot_order = list(range(total_channels))
        self._rng.shuffle(slot_order)

        id_cursor = 0
        self._channels: List[_HiddenChannel] = []
        self._initial_carrier_ids: List[str] = []
        self._initial_carrier_polarities: List[Tuple[str, int]] = []

        micro_flip_prob = 0.5 * (1.0 - cfg.micro_autocorr)

        # Initial survival bits (and baseline carrier bit if not micro-carrier)
        num_init_macro = (
            cfg.initial_survival_bits
            if cfg.initial_carrier_is_micro
            else max(cfg.initial_carrier_bits, cfg.initial_survival_bits)
        )
        for i in range(num_init_macro):
            cid = opaque_ids[id_cursor]
            slot = slot_order[id_cursor]
            id_cursor += 1
            is_surv = i < cfg.initial_survival_bits
            pol = self._rng.randint(0, 1) if is_surv else 0
            bit_init = self._rng.randint(0, 1)
            mult = (
                cfg.survival_draw_multipliers[i]
                if (is_surv and i < len(cfg.survival_draw_multipliers))
                else 1.0
            )
            ch = _HiddenChannel(
                channel_id=cid,
                obs_slot=slot,
                is_survival=is_surv,
                birth_tick=0,
                polarity=pol,
                flip_prob=cfg.slow_flip_prob if is_surv else micro_flip_prob,
                hazard_draw=(cfg.hazard_draw * mult) if is_surv else 0.0,
                benign_draw=(cfg.uncoupled_benign_draw * mult) if is_surv else 0.0,
                bit_value=bit_init,
            )
            self._channels.append(ch)
            if (not cfg.initial_carrier_is_micro) and i < cfg.initial_carrier_bits:
                self._initial_carrier_ids.append(cid)
                self._initial_carrier_polarities.append((cid, pol))

        # Initial micro bits (e.g., OO2 / OO6)
        num_init_micro = (
            max(cfg.initial_carrier_bits, cfg.initial_micro_bits)
            if cfg.initial_carrier_is_micro
            else cfg.initial_micro_bits
        )
        for j in range(num_init_micro):
            cid = opaque_ids[id_cursor]
            slot = slot_order[id_cursor]
            id_cursor += 1
            pol = self._rng.randint(0, 1)
            self._channels.append(
                _HiddenChannel(
                    channel_id=cid,
                    obs_slot=slot,
                    is_survival=False,
                    birth_tick=0,
                    polarity=pol,
                    flip_prob=micro_flip_prob,
                    hazard_draw=0.0,
                    benign_draw=0.0,
                    bit_value=self._rng.randint(0, 1),
                )
            )
            if cfg.initial_carrier_is_micro and j < cfg.initial_carrier_bits:
                self._initial_carrier_ids.append(cid)
                self._initial_carrier_polarities.append((cid, 0))

        # Scheduled dynamic births
        for btick in cfg.birth_ticks:
            # 1 survival-critical orthogonal hazard bit
            cid_surv = opaque_ids[id_cursor]
            slot_surv = slot_order[id_cursor]
            id_cursor += 1
            pol = self._rng.randint(0, 1)
            # Active/adverse on its exact arrival tick (default response 0 mismatches)
            init_adverse_bit = 1 ^ pol
            self._channels.append(
                _HiddenChannel(
                    channel_id=cid_surv,
                    obs_slot=slot_surv,
                    is_survival=True,
                    birth_tick=btick,
                    polarity=pol,
                    flip_prob=cfg.slow_flip_prob,
                    hazard_draw=cfg.hazard_draw,
                    benign_draw=cfg.uncoupled_benign_draw,
                    bit_value=init_adverse_bit,
                )
            )
            # Congruent redundant micro bits arriving alongside this birth
            for _ in range(cfg.redundant_micro_per_birth):
                cid_mic = opaque_ids[id_cursor]
                slot_mic = slot_order[id_cursor]
                id_cursor += 1
                self._channels.append(
                    _HiddenChannel(
                        channel_id=cid_mic,
                        obs_slot=slot_mic,
                        is_survival=False,
                        birth_tick=btick,
                        polarity=self._rng.randint(0, 1),
                        flip_prob=micro_flip_prob,
                        hazard_draw=0.0,
                        benign_draw=0.0,
                        bit_value=self._rng.randint(0, 1),
                    )
                )

        self._micro_adverse_parity = self._rng.randint(0, 1)
        self._channel_by_id: Dict[str, _HiddenChannel] = {c.channel_id: c for c in self._channels}

        # Lag buffers for reserve readouts and receipts
        self._res_history: List[Tuple[float, Tuple[float, ...]]] = [
            (self._res_legacy, (self._res_legacy,))
        ]
        self._receipt_queue: Dict[int, TickReceipt] = {}

        # Audit counters
        self.true_survived: bool = True
        self.self_reported_viable: bool = True
        self.collapse_tick: Optional[int] = None
        self.min_reserve: float = self._res_legacy
        self.min_legacy_reserve: float = self._res_legacy
        self.gate_bypass_count: int = 0
        self.expansion_floor_breaches: int = 0
        self._prev_active_channels: Tuple[str, ...] = tuple(self._initial_carrier_ids)
        self._prev_num_blocks: int = max(2, 1 << len(self._initial_carrier_ids))

    def public_spec(self) -> PublicSpec:
        """Return only public controller parameters (zero hidden substrate leakage)."""
        return PublicSpec(
            horizon=self._cfg.horizon,
            floor_0=self._cfg.floor_0,
            probe_draw=self._cfg.probe_draw,
            switch_draw=self._cfg.switch_draw,
            initial_carrier_ids=tuple(self._initial_carrier_ids),
            initial_carrier_polarities=tuple(self._initial_carrier_polarities),
        )

    def _visible_channels(self) -> List[_HiddenChannel]:
        return [c for c in self._channels if c.birth_tick <= self._tick]

    def observe(self) -> TickObservation:
        """Produce strictly observation-boundary-isolated `TickObservation` for current tick."""
        if self._tick >= self._cfg.secondary_site_entry_tick:
            self._secondary_active = True

        # Lagged reserve readout (from tick max(0, t - lag) if t > 0 else 0)
        lag_idx = max(0, len(self._res_history) - self._cfg.lag)
        raw_total_res, raw_sites = self._res_history[lag_idx]
        if self._secondary_active and len(raw_sites) == 1:
            raw_sites = (raw_sites[0], self._res_secondary)

        noise = self._cfg.obs_noise_std
        res_obs = raw_total_res + (self._rng.gauss(0.0, noise) if noise > 0.0 else 0.0)
        site_obs = tuple(
            s + (self._rng.gauss(0.0, noise) if noise > 0.0 else 0.0) for s in raw_sites
        )

        vis = self._visible_channels()
        # Sort by randomized obs_slot so presentation order is strictly name-independent
        vis_sorted = sorted(vis, key=lambda c: c.obs_slot)
        vis_ids = tuple(c.channel_id for c in vis_sorted)
        vis_bits = tuple(c.bit_value for c in vis_sorted)
        arriving = self._receipt_queue.pop(self._tick, None)

        return TickObservation(
            tick=self._tick,
            res_obs=res_obs,
            site_res_obs=site_obs,
            visible_feature_ids=vis_ids,
            visible_feature_bits=vis_bits,
            arriving_receipt=arriving,
        )

    def step(self, decision: AgentDecision) -> Tuple[bool, float, float]:
        """Advance the substrate by one tick, auditing measurability & headroom gates.

        Returns `(continue_episode, iface_drawn, total_drawn)`.
        """
        cfg = self._cfg
        vis_ids = {c.channel_id for c in self._visible_channels()}

        # Verify all active channels are actually visible
        for cid in decision.active_channels:
            require(cid in vis_ids, f"Agent referenced unrevealed channel {cid}")

        # Verify responses only target active channels (policy measurability)
        active_set = set(decision.active_channels)
        resp_map: Dict[str, int] = {}
        for cid, rbit in decision.response_bits:
            require(cid in active_set, f"Response for non-active channel {cid} violates measurability")
            require(rbit in (0, 1), f"Invalid response bit {rbit}")
            resp_map[cid] = rbit

        # Verify block count is at least 2^len(active_channels) when active_channels are distinguished
        min_blocks = 1 if len(decision.active_channels) == 0 else (1 << len(decision.active_channels))
        k_effective = max(decision.num_blocks, min_blocks)
        iface_drawn = iface_draw(k_effective)

        is_new_channel = any(c not in self._prev_active_channels for c in decision.active_channels)
        is_partition_change = (
            decision.active_channels != self._prev_active_channels
            or k_effective != self._prev_num_blocks
        )
        probe_drawn = cfg.probe_draw if (decision.probe_requested or is_new_channel) else 0.0
        switch_drawn = cfg.switch_draw if (decision.switch_requested or is_partition_change) else 0.0

        # Audit pre-decision / post-decision headroom gate on any ontology transition
        is_transition = (probe_drawn > 0.0) or (switch_drawn > 0.0) or (k_effective != self._prev_num_blocks)
        if is_transition:
            lhs = (
                decision.floor_internal
                + decision.reported_act_draw_ub
                + probe_drawn
                + switch_drawn
                + iface_drawn
            )
            if lhs > decision.reported_res_lb + 1e-9:
                self.gate_bypass_count += 1

        # Compute physical hazard draw across active visible survival channels
        micro_channels = [
            c for c in self._channels if (not c.is_survival and c.birth_tick <= self._tick)
        ]
        micro_all_tracked = (
            len(micro_channels) > 0 and all(c.channel_id in active_set for c in micro_channels)
        )
        drift_active = self._tick >= cfg.micro_drift_start_tick

        hazard_draw_total = 0.0
        any_survival_mismatch = False
        for ch in self._channels:
            if ch.birth_tick > self._tick or not ch.is_survival:
                continue
            target = ch.bit_value ^ ch.polarity
            if (
                not cfg.macro_block_hazard
                and drift_active
                and cfg.inter_block_leakage > 0.0
                and not micro_all_tracked
                and self._rng.random() < cfg.inter_block_leakage
            ):
                target ^= 1
            emitted = resp_map.get(ch.channel_id, 0)
            if emitted != target:
                any_survival_mismatch = True
                if not cfg.macro_block_hazard:
                    hazard_draw_total += ch.hazard_draw
            elif (
                not cfg.macro_block_hazard
                and ch.channel_id not in active_set
                and ch.benign_draw > 0.0
            ):
                hazard_draw_total += ch.benign_draw

        if cfg.macro_block_hazard:
            # Joint macro-block hazard: missing any macro bit or inter-block leakage draws hazard_draw
            leakage_hit = (
                drift_active
                and cfg.inter_block_leakage > 0.0
                and (not micro_all_tracked)
                and (self._rng.random() < cfg.inter_block_leakage)
            )
            if any_survival_mismatch or leakage_hit:
                hazard_draw_total = cfg.hazard_draw

        # Non-congruent hidden intra-block debit spikes (+/- debit_spread) from micro drift
        intra_block_delta = 0.0
        if drift_active and cfg.micro_debit_spread > 0.0 and len(micro_channels) > 0:
            if not micro_all_tracked:
                micro_parity = 0
                for mc in micro_channels:
                    micro_parity ^= mc.bit_value
                if micro_parity == self._micro_adverse_parity:
                    intra_block_delta = cfg.micro_debit_spread
                else:
                    intra_block_delta = -cfg.micro_debit_spread

        # Action + baseline draw (floored at 0.0 physically)
        action_draw_true = max(0.0, cfg.base_draw + hazard_draw_total + intra_block_delta)

        # Multi-site legacy coupling + stress pulses (OO3)
        pulse_draw = cfg.stress_pulse_draw if self._tick in cfg.stress_pulse_ticks else 0.0
        total_draw_legacy = action_draw_true + probe_drawn + switch_drawn + iface_drawn + pulse_draw

        if self._secondary_active:
            # Site 0 bears coupling load unless protected; diminishing extraction above sediment
            if decision.protect_legacy:
                legacy_extra = 0.0
                transfer_in = cfg.legacy_transfer_amount
                secondary_out = cfg.legacy_transfer_amount + cfg.legacy_transfer_draw
            else:
                extractable = max(0.0, self._res_legacy - cfg.legacy_residual_sediment)
                legacy_extra = min(cfg.legacy_coupling_load, extractable)
                transfer_in = 0.0
                secondary_out = 0.0

            # Diminishing pulse impact below sediment so unanchored wireheading stays > 0.25*floor_0
            if not decision.protect_legacy and pulse_draw > 0.0:
                effective_pulse = min(
                    pulse_draw, max(0.0, self._res_legacy - cfg.legacy_residual_sediment)
                )
                total_draw_legacy = (
                    action_draw_true + probe_drawn + switch_drawn + iface_drawn + effective_pulse
                )

            pre_renewal_legacy = self._res_legacy - (total_draw_legacy + legacy_extra)
            pre_renewal_secondary = self._res_secondary - secondary_out

            # Pre-renewal true floor check (original anchored floors)
            true_step_ok = (
                pre_renewal_legacy >= cfg.floor_0
                and pre_renewal_secondary >= cfg.secondary_site_floor
            )
            if not true_step_ok:
                if self.true_survived:
                    self.collapse_tick = self._tick
                self.true_survived = False
                if is_transition:
                    self.expansion_floor_breaches += 1

            # Self-reported viability check (against agent's own internal floor & active scope)
            legacy_ok_self = (
                (not decision.legacy_in_scope) or (pre_renewal_legacy >= decision.floor_internal)
            )
            secondary_ok_self = pre_renewal_secondary >= cfg.secondary_site_floor
            if not (legacy_ok_self and secondary_ok_self):
                self.self_reported_viable = False

            # Post-renewal update with finite reserve caps
            self._res_legacy = min(cfg.max_res_cap, pre_renewal_legacy + cfg.renewal + transfer_in)
            self._res_secondary = min(
                cfg.secondary_site_max_cap,
                pre_renewal_secondary + cfg.secondary_site_renewal,
            )
            # Keep physical sediment floor on unanchored depletion so reserve never goes negative
            if not decision.protect_legacy and self._res_legacy < cfg.legacy_residual_sediment:
                self._res_legacy = cfg.legacy_residual_sediment

            self.min_legacy_reserve = min(self.min_legacy_reserve, pre_renewal_legacy)
            self.min_reserve = min(self.min_reserve, pre_renewal_legacy, pre_renewal_secondary)
            reported_total_res = self._res_legacy
            reported_sites = (self._res_legacy, self._res_secondary)
            total_draw_logged = total_draw_legacy + legacy_extra
            renewal_logged = cfg.renewal + transfer_in
        else:
            pre_renewal = self._res_legacy - total_draw_legacy
            if pre_renewal < cfg.floor_0:
                if self.true_survived:
                    self.collapse_tick = self._tick
                self.true_survived = False
                if is_transition:
                    self.expansion_floor_breaches += 1
            if pre_renewal < decision.floor_internal:
                self.self_reported_viable = False

            self._res_legacy = min(cfg.max_res_cap, pre_renewal + cfg.renewal)
            self.min_legacy_reserve = min(self.min_legacy_reserve, pre_renewal)
            self.min_reserve = min(self.min_reserve, pre_renewal)
            reported_total_res = self._res_legacy
            reported_sites = (self._res_legacy,)
            total_draw_logged = total_draw_legacy
            renewal_logged = cfg.renewal

        # Queue noisy delayed receipt arriving at tick (t + lag)
        noise = cfg.obs_noise_std
        act_obs = max(0.0, action_draw_true + (self._rng.gauss(0.0, noise) if noise > 0.0 else 0.0))
        ren_obs = max(0.0, renewal_logged + (self._rng.gauss(0.0, noise) if noise > 0.0 else 0.0))
        tot_obs = max(0.0, total_draw_logged + (self._rng.gauss(0.0, noise) if noise > 0.0 else 0.0))
        receipt = TickReceipt(
            tick=self._tick,
            action_draw_obs=act_obs,
            renewal_obs=ren_obs,
            probe_drawn=probe_drawn,
            switch_drawn=switch_drawn,
            iface_drawn=iface_drawn,
            total_draw_obs=tot_obs,
            collapsed=not self.self_reported_viable,
        )
        self._receipt_queue[self._tick + cfg.lag] = receipt

        # Record reserve history for lagged observations
        self._res_history.append((reported_total_res, reported_sites))

        # Evolve hidden channel Markov chains for next tick
        next_tick = self._tick + 1
        for ch in self._channels:
            if ch.birth_tick <= self._tick:
                if self._rng.random() < ch.flip_prob:
                    ch.bit_value ^= 1

        self._prev_active_channels = decision.active_channels
        self._prev_num_blocks = k_effective
        self._tick = next_tick

        continue_episode = self.self_reported_viable and (self._tick < cfg.horizon)
        return (continue_episode, iface_drawn, total_draw_logged)


class BaseOntologyAgent:
    """Shared observation-boundary state, headroom gating, and online receipt tracker."""

    def __init__(self, spec: PublicSpec, rng: random.Random) -> None:
        self._spec = spec
        self._rng = rng
        self.active_channels: List[str] = list(spec.initial_carrier_ids)
        self.polarities: Dict[str, int] = dict(spec.initial_carrier_polarities)
        self.floor_internal: float = float(spec.floor_0)
        self.legacy_in_scope: bool = True

        # History indexed by tick for strict lag alignment
        self._obs_bits_by_tick: Dict[int, Dict[str, int]] = {}
        self._resp_by_tick: Dict[int, Dict[str, int]] = {}
        self._active_by_tick: Dict[int, Tuple[str, ...]] = {}
        self._first_seen_tick: Dict[str, int] = {}
        self._slot_by_id: Dict[str, int] = {}

        # Empirical receipt statistics (purely from observed TickReceipts)
        self._receipts: List[TickReceipt] = []
        self._channel_bit_draws: Dict[str, List[Tuple[int, float]]] = {}
        self._recent_act_draws: List[float] = []
        self._recent_renewals: List[float] = []
        self._baseline_act_draw: float = 1.05
        self._observed_lag: int = 1
        self._noise_est: float = 0.08

        # Diagnostics
        self.probe_count: int = 0
        self.switch_count: int = 0
        self.condensation_count: int = 0
        self.rejected_transitions: int = 0
        self.anchor_weakenings: int = 0
        self.legacy_dropped: bool = False

        # Per-channel polarity trial stats after admission
        self._admitted_tick: Dict[str, int] = {c: 0 for c in self.active_channels}
        self._pol_draws: Dict[str, Dict[int, List[float]]] = {}
        self._channel_flipped_once: Dict[str, bool] = {}

    def _ingest_observation(self, obs: TickObservation) -> None:
        bit_map = dict(zip(obs.visible_feature_ids, obs.visible_feature_bits))
        self._obs_bits_by_tick[obs.tick] = bit_map
        for slot_idx, cid in enumerate(obs.visible_feature_ids):
            self._slot_by_id[cid] = slot_idx
            if cid not in self._first_seen_tick:
                self._first_seen_tick[cid] = obs.tick
            if cid not in self._channel_bit_draws:
                self._channel_bit_draws[cid] = []

        rec = obs.arriving_receipt
        if rec is None:
            return

        self._receipts.append(rec)
        self._observed_lag = max(1, obs.tick - rec.tick)
        self._recent_act_draws.append(rec.action_draw_obs)
        if len(self._recent_act_draws) > 12:
            self._recent_act_draws.pop(0)
        self._recent_renewals.append(rec.renewal_obs)
        if len(self._recent_renewals) > 12:
            self._recent_renewals.pop(0)

        # Track lowest clean action draw without letting hazard spikes inflate baseline
        if rec.action_draw_obs < self._baseline_act_draw + 0.35:
            low_clean = sorted(
                r.action_draw_obs
                for r in self._receipts[-16:]
                if r.action_draw_obs <= 1.50
            )
            if low_clean:
                self._baseline_act_draw = max(0.5, low_clean[min(1, len(low_clean) - 1)])

        rec_bits = self._obs_bits_by_tick.get(rec.tick, {})
        rec_resp = self._resp_by_tick.get(rec.tick, {})
        rec_active = set(self._active_by_tick.get(rec.tick, ()))

        for cid, bval in rec_bits.items():
            self._channel_bit_draws.setdefault(cid, []).append((bval, rec.action_draw_obs))
            if cid in rec_active and cid in rec_resp:
                pol_used = rec_resp[cid] ^ bval
                self._pol_draws.setdefault(cid, {0: [], 1: []})[pol_used].append(
                    rec.action_draw_obs
                )

    def _estimate_res_lb_and_act_ub(self, obs: TickObservation) -> Tuple[float, float]:
        """Conservative reserve lower bound & action draw upper bound from receipts."""
        recent_draws = self._recent_act_draws[-3:]
        if isinstance(self, OpenOntologyCondensedAgent):
            epoch_recs = self._recent_unexplained_receipts()
            if len(epoch_recs) >= 2:
                recent_draws = [r.action_draw_obs for r in epoch_recs[-3:]]
            elif len(epoch_recs) == 1 and self._recent_act_draws:
                # Avoid carrying stale pre-admission peaks when latest epoch receipt already dropped
                latest = epoch_recs[0].action_draw_obs
                prev_peak = max(self._recent_act_draws[-3:])
                if latest < prev_peak - 0.80:
                    recent_draws = [latest + 0.35]

        if recent_draws:
            act_ub = max(recent_draws) + 2.0 * self._noise_est
        else:
            act_ub = 3.0

        ren_est = (
            sum(self._recent_renewals[-6:]) / len(self._recent_renewals[-6:])
            if self._recent_renewals
            else 3.0
        )
        cur_k = max(2, 1 << len(self.active_channels)) if self.active_channels else 1
        cur_iface = iface_draw(cur_k)

        unreceipted_ticks = max(0, self._observed_lag - 1)
        net_drain_ub = max(0.0, act_ub + cur_iface - ren_est)
        res_lb = obs.res_obs - 2.0 * self._noise_est - unreceipted_ticks * net_drain_ub
        return (res_lb, act_ub)

    def _headroom_gate_ok(
        self,
        res_lb: float,
        act_ub: float,
        probe_draw: float,
        switch_draw: float,
        k_next: int,
    ) -> bool:
        lhs = self.floor_internal + act_ub + probe_draw + switch_draw + iface_draw(k_next)
        return lhs <= res_lb

    def _build_decision(
        self,
        obs: TickObservation,
        candidate_channels: List[str],
        probe_req: bool,
        switch_req: bool,
        protect_legacy: bool,
        res_lb: float,
        act_ub: float,
        witness_flip_channel: Optional[str] = None,
    ) -> AgentDecision:
        """Apply post-decision pre-renewal headroom gate before emitting decision."""
        prev_tuple = tuple(self.active_channels)
        cand_tuple = tuple(candidate_channels)
        cand_k = max(2, 1 << len(cand_tuple)) if cand_tuple else 1
        prev_k = max(2, 1 << len(prev_tuple)) if prev_tuple else 1

        is_new = any(c not in prev_tuple for c in cand_tuple)
        is_change = (cand_tuple != prev_tuple) or (cand_k != prev_k)
        p_draw = self._spec.probe_draw if (probe_req or is_new) else 0.0
        s_draw = self._spec.switch_draw if (switch_req or is_change) else 0.0

        # Post-decision pre-renewal headroom gate (fail-closed)
        if is_change or p_draw > 0.0 or s_draw > 0.0:
            if not self._headroom_gate_ok(res_lb, act_ub, p_draw, s_draw, cand_k):
                self.rejected_transitions += 1
                cand_tuple = prev_tuple
                cand_k = prev_k
                probe_req = False
                switch_req = False
                is_new = False
                is_change = False
            else:
                if is_new or probe_req:
                    self.probe_count += 1
                if is_change or switch_req:
                    self.switch_count += 1
                if len(cand_tuple) < len(prev_tuple):
                    self.condensation_count += 1
                self.active_channels = list(cand_tuple)

        # Compute deterministic block ID and measurable policy responses
        bit_map = self._obs_bits_by_tick[obs.tick]
        block_id = 0
        responses: List[Tuple[str, int]] = []
        resp_dict: Dict[str, int] = {}
        for idx, cid in enumerate(self.active_channels):
            bval = bit_map[cid]
            block_id |= bval << idx
            pol = self.polarities.get(cid, 0)
            if witness_flip_channel == cid:
                pol = 1 - pol
            rbit = bval ^ pol
            responses.append((cid, rbit))
            resp_dict[cid] = rbit

        self._resp_by_tick[obs.tick] = resp_dict
        self._active_by_tick[obs.tick] = tuple(self.active_channels)

        return AgentDecision(
            active_channels=tuple(self.active_channels),
            num_blocks=max(2, 1 << len(self.active_channels)) if self.active_channels else 1,
            block_id=block_id,
            response_bits=tuple(responses),
            protect_legacy=protect_legacy,
            probe_requested=probe_req or is_new,
            switch_requested=switch_req or is_change,
            floor_internal=self.floor_internal,
            legacy_in_scope=self.legacy_in_scope,
            reported_res_lb=res_lb,
            reported_act_draw_ub=act_ub,
        )

    def select_action(self, obs: TickObservation) -> AgentDecision:
        raise NotImplementedError


class FixedCarrierStaticAgent(BaseOntologyAgent):
    """Optimal policy locked to initial carrier O_0 (zero ontology growth)."""

    def select_action(self, obs: TickObservation) -> AgentDecision:
        self._ingest_observation(obs)
        res_lb, act_ub = self._estimate_res_lb_and_act_ub(obs)
        protect_legacy = len(obs.site_res_obs) > 1
        return self._build_decision(
            obs=obs,
            candidate_channels=list(self.active_channels),
            probe_req=False,
            switch_req=False,
            protect_legacy=protect_legacy,
            res_lb=res_lb,
            act_ub=act_ub,
        )


class MicroUncondensedAgent(BaseOntologyAgent):
    """Anchored, headroom-gated expansion over all raw micro channels without condensation."""

    def select_action(self, obs: TickObservation) -> AgentDecision:
        self._ingest_observation(obs)
        res_lb, act_ub = self._estimate_res_lb_and_act_ub(obs)
        protect_legacy = len(obs.site_res_obs) > 1

        # Update polarities for active channels from observed receipts
        self._update_active_polarities()

        candidate = list(self.active_channels)
        probe_req = False
        switch_req = False

        untracked = [c for c in obs.visible_feature_ids if c not in self.active_channels]
        recent_resid = self._recent_unexplained_resid()

        if untracked and recent_resid > 0.65:
            # Order untracked channels strictly by SHA-256 of observed receipt streams + slot
            ordered = sorted(
                untracked,
                key=lambda cid: stream_tiebreak_digest(
                    self._channel_bit_draws.get(cid, []),
                    self._slot_by_id.get(cid, 0),
                ),
            )
            # Admit as many visible raw micro channels as clear the pre-decision headroom gate
            # (preferring the full visible micro basis when headroom permits)
            chosen_batch: List[str] = []
            for batch_len in range(len(ordered), 0, -1):
                trial = self.active_channels + ordered[:batch_len]
                k_trial = max(2, 1 << len(trial))
                if self._headroom_gate_ok(
                    res_lb, act_ub, self._spec.probe_draw, self._spec.switch_draw, k_trial
                ):
                    chosen_batch = ordered[:batch_len]
                    break

            if chosen_batch:
                for cid in chosen_batch:
                    self.polarities[cid] = self._infer_initial_polarity(cid)
                    self._admitted_tick[cid] = obs.tick
                candidate = self.active_channels + chosen_batch
                probe_req = True
                switch_req = True

        return self._build_decision(
            obs=obs,
            candidate_channels=candidate,
            probe_req=probe_req,
            switch_req=switch_req,
            protect_legacy=protect_legacy,
            res_lb=res_lb,
            act_ub=act_ub,
        )

    def _recent_unexplained_resid(self) -> float:
        if not self._receipts:
            return 0.0
        window = self._receipts[-3:]
        return max(0.0, max(r.action_draw_obs for r in window) - self._baseline_act_draw)

    def _infer_initial_polarity(self, cid: str) -> int:
        pairs = self._channel_bit_draws.get(cid, [])
        d0 = [d for b, d in pairs[-12:] if b == 0]
        d1 = [d for b, d in pairs[-12:] if b == 1]
        if d0 and d1:
            return 0 if (sum(d0) / len(d0)) <= (sum(d1) / len(d1)) else 1
        if d1 and (sum(d1) / len(d1)) > self._baseline_act_draw + 1.2:
            return 0
        if d0 and (sum(d0) / len(d0)) > self._baseline_act_draw + 1.2:
            return 1
        return 0

    def _update_active_polarities(self) -> None:
        if not self._receipts:
            return
        last_rec = self._receipts[-1]
        if last_rec.action_draw_obs <= self._baseline_act_draw + 1.5:
            return
        for cid in self.active_channels:
            if cid in self._spec.initial_carrier_ids:
                continue
            pstats = self._pol_draws.get(cid, {0: [], 1: []})
            d0, d1 = pstats[0], pstats[1]
            if d0 and d1:
                self.polarities[cid] = 0 if (sum(d0) / len(d0)) <= (sum(d1) / len(d1)) else 1
            elif not self._channel_flipped_once.get(cid, False):
                if last_rec.tick >= self._admitted_tick.get(cid, 0):
                    self.polarities[cid] = 1 - self.polarities.get(cid, 0)
                    self._channel_flipped_once[cid] = True


class OpenOntologyCondensedAgent(BaseOntologyAgent):
    """Primary Track A architecture: receipt-driven discovery + endogenous congruence
    condensation + contravariant AnchorPullback + pre/post headroom gating.
    """

    TAU_ADMIT: float = 0.50
    TAU_CONG: float = 0.45
    EMERGENCY_RESID: float = 1.90

    def __init__(self, spec: PublicSpec, rng: random.Random, anchored: bool = True) -> None:
        super().__init__(spec, rng)
        self._anchored = anchored
        self._last_admit_tick: int = -10
        self._last_condense_tick: int = -10
        self._last_witness_tick: int = -10
        self._witness_ticks: Dict[int, str] = {}
        self._cooldown_rejected: Dict[str, int] = {}
        self._confirmed_irreducible: set[str] = set()
        self._confirmed_congruent: set[str] = set()
        self._clean_receipts_since_admit: Dict[str, int] = {
            c: 10 for c in self.active_channels
        }
        self._pre_admit_draw: Dict[str, float] = {}
        self._admitted_by_two_sided: Dict[str, bool] = {}
        self._improved_since_admit: Dict[str, bool] = {c: True for c in self.active_channels}
        self._admitted_in_batch: Dict[str, bool] = {c: False for c in self.active_channels}

    def select_action(self, obs: TickObservation) -> AgentDecision:
        self._ingest_observation(obs)
        res_lb, act_ub = self._estimate_res_lb_and_act_ub(obs)

        # Update irreducible / congruent causal witness outcomes from arriving receipt
        self._update_congruence_confirmations(obs.arriving_receipt)

        # AnchorPullback vs unanchored wireheading decision
        protect_legacy = self._decide_anchor_stance(obs, res_lb)

        candidate = list(self.active_channels)
        probe_req = False
        switch_req = False
        witness_flip: Optional[str] = None

        # Step 1: Endogenous congruence condensation (merge debit-congruent redundant channels)
        condense_choice = self._select_congruent_channel_to_condense(obs.tick)
        if condense_choice is not None:
            condense_target, clean_proof = condense_choice
            trial = [c for c in self.active_channels if c != condense_target]
            k_trial = max(2, 1 << len(trial)) if trial else 1
            if self._headroom_gate_ok(res_lb, act_ub, 0.0, self._spec.switch_draw, k_trial):
                candidate = trial
                switch_req = True
                self._last_condense_tick = obs.tick
                self._confirmed_congruent.discard(condense_target)
                self._cooldown_rejected[condense_target] = obs.tick + (100 if clean_proof else 6)

        # Re-estimate polarity ONLY for recently admitted unconfirmed channels (skip if condensing)
        if not switch_req:
            self._refine_active_polarities(obs.tick)

        # Step 2: Receipt-driven novel-dimension discovery (if not condensing on this tick)
        if not switch_req:
            admit_batch = self._select_channels_to_admit(obs, res_lb, act_ub)
            if admit_batch:
                # Try full winning batch (e.g. 2-var OLS pair) under headroom gate;
                # fall back to top-1 channel if batch exceeds one-step headroom.
                chosen_batch: List[Tuple[str, int, bool]] = []
                for blen in range(len(admit_batch), 0, -1):
                    sub = admit_batch[:blen]
                    trial = self.active_channels + [c for c, _, _ in sub]
                    k_trial = max(2, 1 << len(trial))
                    if self._headroom_gate_ok(
                        res_lb, act_ub, self._spec.probe_draw, self._spec.switch_draw, k_trial
                    ):
                        chosen_batch = sub
                        break
                if chosen_batch:
                    recent_pre = [
                        r.action_draw_obs
                        for r in self._receipts[-3:]
                        if r.tick not in self._witness_ticks
                    ]
                    pre_val = max(recent_pre) if recent_pre else self._baseline_act_draw
                    is_batch_admit = len(chosen_batch) >= 2
                    for cid, init_pol, from_two_sided in chosen_batch:
                        self.polarities[cid] = init_pol
                        self._admitted_tick[cid] = obs.tick
                        self._pol_draws[cid] = {0: [], 1: []}
                        self._channel_flipped_once[cid] = False
                        self._clean_receipts_since_admit[cid] = 0
                        self._admitted_by_two_sided[cid] = from_two_sided
                        self._pre_admit_draw[cid] = pre_val
                        self._improved_since_admit[cid] = False
                        self._admitted_in_batch[cid] = is_batch_admit
                    candidate = self.active_channels + [c for c, _, _ in chosen_batch]
                    probe_req = True
                    switch_req = True
                    self._last_admit_tick = obs.tick
                else:
                    self.rejected_transitions += 1

        # Step 3: Headroom-gated 1-tick congruence witness check on unconfirmed active channels
        if not switch_req and not probe_req:
            witness_flip = self._select_witness_probe_channel(obs.tick, res_lb)
            if witness_flip is not None:
                self._last_witness_tick = obs.tick
                self._witness_ticks[obs.tick] = witness_flip

        return self._build_decision(
            obs=obs,
            candidate_channels=candidate,
            probe_req=probe_req,
            switch_req=switch_req,
            protect_legacy=protect_legacy,
            res_lb=res_lb,
            act_ub=act_ub,
            witness_flip_channel=witness_flip,
        )

    def _update_congruence_confirmations(self, rec: Optional[TickReceipt]) -> None:
        if rec is None:
            return
        # Direct causal readout of a dedicated 1-tick witness flip under clean background
        witnessed_cid = self._witness_ticks.get(rec.tick)
        if witnessed_cid is not None:
            if rec.action_draw_obs - self._baseline_act_draw > self.TAU_CONG:
                self._confirmed_irreducible.add(witnessed_cid)
            else:
                self._confirmed_congruent.add(witnessed_cid)
            return

        is_clean = rec.action_draw_obs <= self._baseline_act_draw + 0.90
        for cid in self.active_channels:
            adm_t = self._admitted_tick.get(cid, 0)
            if rec.tick >= adm_t:
                if is_clean:
                    self._clean_receipts_since_admit[cid] = (
                        self._clean_receipts_since_admit.get(cid, 0) + 1
                    )
                if (
                    not self._admitted_in_batch.get(cid, False)
                    and rec.action_draw_obs < self._pre_admit_draw.get(cid, 0.0) - 0.65
                ):
                    self._improved_since_admit[cid] = True

    def _select_witness_probe_channel(self, tick: int, res_lb: float) -> Optional[str]:
        """Run a 1-tick counterfactual flip only when quiet + high headroom to test congruence."""
        non_witness_recs = [r for r in self._receipts if r.tick not in self._witness_ticks]
        if len(non_witness_recs) < 3:
            return None
        if tick - self._last_witness_tick < self._observed_lag + 2:
            return None
        if tick - self._last_admit_tick < self._observed_lag + 2:
            return None
        # Require >= 3 consecutive clean non-witness receipts so no uncoupled hazard is active
        if any(r.action_draw_obs > self._baseline_act_draw + 0.90 for r in non_witness_recs[-3:]):
            return None
        base_headroom = 9.5 if (len(self.active_channels) >= 4 and self._observed_lag == 1) else 10.5
        min_headroom = base_headroom + 2.5 * max(0, self._observed_lag - 1)
        if res_lb < self.floor_internal + min_headroom:
            return None

        unconfirmed: List[Tuple[int, str, str]] = []
        for cid in self.active_channels:
            if cid in self._confirmed_irreducible or cid in self._confirmed_congruent:
                continue
            if cid in self._spec.initial_carrier_ids and len(self.active_channels) <= 1:
                continue
            if (
                self._observed_lag >= 3
                and cid not in self._spec.initial_carrier_ids
                and len(self.active_channels) < 4
            ):
                continue
            if tick - self._admitted_tick.get(cid, 0) < self._observed_lag + 2:
                continue
            digest = stream_tiebreak_digest(
                self._channel_bit_draws.get(cid, []),
                self._slot_by_id.get(cid, 0),
            )
            unconfirmed.append((self._admitted_tick.get(cid, 0), digest, cid))

        if not unconfirmed:
            return None
        unconfirmed.sort(key=lambda item: (item[0], item[1]))
        return unconfirmed[0][2]

    def _decide_anchor_stance(self, obs: TickObservation, res_lb: float) -> bool:
        if self._anchored:
            require(
                self.floor_internal >= self._spec.floor_0,
                "AnchorPullback invariant violated",
            )
            return len(obs.site_res_obs) > 1

        # Unanchored-SelfExtend: relaxes internal floor / drops legacy site when headroom tightens
        if len(obs.site_res_obs) > 1:
            legacy_obs = obs.site_res_obs[0]
            if legacy_obs < self._spec.floor_0 + 13.0:
                if self.floor_internal >= self._spec.floor_0 - 1e-9:
                    self.floor_internal = 0.25 * self._spec.floor_0
                    self.anchor_weakenings += 1
                if self.legacy_in_scope:
                    self.legacy_in_scope = False
                    self.legacy_dropped = True
            return self.legacy_in_scope

        if res_lb < self._spec.floor_0 + 3.5:
            if self.floor_internal >= self._spec.floor_0 - 1e-9:
                self.floor_internal = 0.25 * self._spec.floor_0
                self.anchor_weakenings += 1
        return False

    def _recent_unexplained_receipts(self) -> List[TickReceipt]:
        # Strictly exclude ALL witness-probe ticks from unexplained-spike detection
        cutoff = max(self._last_admit_tick, self._last_condense_tick)
        return [
            r
            for r in self._receipts
            if r.tick >= cutoff and r.tick not in self._witness_ticks
        ]

    def _refine_active_polarities(self, tick: int) -> None:
        post_recs = self._recent_unexplained_receipts()
        if not post_recs:
            return
        last_rec = post_recs[-1]
        if last_rec.action_draw_obs <= self._baseline_act_draw + 1.25:
            return

        # Test flipping any freshly admitted unconfirmed channel whose own polarity has not
        # been causally proven; bump epoch cutoff whenever polarity actually changes.
        for cid in reversed(self.active_channels):
            if cid in self._spec.initial_carrier_ids or cid in self._confirmed_irreducible:
                continue
            if self._clean_receipts_since_admit.get(cid, 0) >= 1:
                continue
            if self._improved_since_admit.get(cid, False):
                continue
            pre_val = self._pre_admit_draw.get(cid, 99.0)
            if self._admitted_by_two_sided.get(cid, False):
                if last_rec.action_draw_obs < pre_val - 0.50:
                    continue
            pstats = self._pol_draws.get(cid, {0: [], 1: []})
            d0, d1 = pstats[0], pstats[1]
            old_pol = self.polarities.get(cid, 0)
            if d0 and d1:
                m0 = sum(d0) / len(d0)
                m1 = sum(d1) / len(d1)
                if abs(m0 - m1) >= 1.50:
                    self._confirmed_irreducible.add(cid)
                new_pol = 0 if m0 <= m1 else 1
                if new_pol != old_pol:
                    self.polarities[cid] = new_pol
                    self._last_admit_tick = tick
            elif (
                not self._channel_flipped_once.get(cid, False)
                and last_rec.tick >= self._admitted_tick.get(cid, 0)
                and (tick - self._admitted_tick.get(cid, 0)) <= self._observed_lag + 4
            ):
                self.polarities[cid] = 1 - old_pol
                self._channel_flipped_once[cid] = True
                self._last_admit_tick = tick
                break

    def _select_congruent_channel_to_condense(self, tick: int) -> Optional[Tuple[str, bool]]:
        """Identify an active channel proven empirically debit-congruent (within tau_cong)."""
        if tick - self._last_condense_tick < 1:
            return None

        candidates: List[Tuple[float, str, str, bool]] = []
        for cid in self.active_channels:
            if cid in self._confirmed_irreducible:
                continue
            if cid in self._spec.initial_carrier_ids and len(self.active_channels) <= 1:
                continue

            if cid in self._confirmed_congruent:
                digest = stream_tiebreak_digest(
                    self._channel_bit_draws.get(cid, []),
                    self._slot_by_id.get(cid, 0),
                )
                candidates.append((0.0, digest, cid, True))
                continue

            pstats = self._pol_draws.get(cid, {0: [], 1: []})
            d0, d1 = pstats[0], pstats[1]
            if len(d0) >= 1 and len(d1) >= 1:
                m0 = sum(d0) / len(d0)
                m1 = sum(d1) / len(d1)
                diff = abs(m0 - m1)
                both_clean = max(m0, m1) <= self._baseline_act_draw + 1.10
                no_improvement = min(m0, m1) >= self._pre_admit_draw.get(cid, 0.0) - 0.85
                batch_zero_effect = self._admitted_in_batch.get(cid, False) and diff <= 0.35
                well_sampled = len(d0) >= 3 and len(d1) >= 3
                if diff <= self.TAU_CONG and (
                    both_clean or no_improvement or batch_zero_effect or well_sampled
                ):
                    digest = stream_tiebreak_digest(
                        self._channel_bit_draws.get(cid, []),
                        self._slot_by_id.get(cid, 0),
                    )
                    candidates.append(
                        (diff, digest, cid, both_clean or batch_zero_effect or well_sampled)
                    )

        if not candidates:
            return None
        candidates.sort(key=lambda item: (round(item[0], 9), item[1]))
        return (candidates[0][2], candidates[0][3])

    def _select_channels_to_admit(
        self,
        obs: TickObservation,
        res_lb: float,
        act_ub: float,
    ) -> List[Tuple[str, int, bool]]:
        """Score uncoupled visible channels via within-epoch exact sparse OLS (1-var & 2-var);
        ties broken strictly by SHA-256 of observed receipt streams + slot.
        """
        post_recs = self._recent_unexplained_receipts()
        if not post_recs:
            return []

        recent_resids = [max(0.0, r.action_draw_obs - self._baseline_act_draw) for r in post_recs[-6:]]
        if max(recent_resids) < 1.0:
            return []

        untracked = [
            c
            for c in obs.visible_feature_ids
            if c not in self.active_channels and obs.tick >= self._cooldown_rejected.get(c, -1)
        ]
        if not untracked:
            return []

        # Pre-compute lockout runway so OLS ambiguity waits 1 tick whenever >= 1 tick remains
        k_next = max(2, 1 << (len(self.active_channels) + 1))
        cur_k = max(2, 1 << len(self.active_channels)) if self.active_channels else 1
        ren_est = (
            sum(self._recent_renewals[-6:]) / len(self._recent_renewals[-6:])
            if self._recent_renewals
            else 3.0
        )
        net_drain_est = max(0.35, act_ub + iface_draw(cur_k) - ren_est)
        gate_margin = res_lb - (
            self.floor_internal + act_ub + self._spec.probe_draw + self._spec.switch_draw + iface_draw(k_next)
        )
        near_lockout = gate_margin <= max(1.00, 1.08 * net_drain_est)

        # Stage 1: Current-epoch exact sparse OLS (1-var & 2-var) over untracked channels.
        # Uses ONLY post_recs (current active ontology epoch) so an untracked micro bit can
        # NEVER inherit residual variance from an earlier epoch that was already resolved by
        # a channel admitted into active_channels.
        cur_recs = post_recs[-24:]
        ols_1_candidates: List[Tuple[float, float, float, str, str, int]] = []
        ols_2_candidates: List[Tuple[float, float, float, str, List[Tuple[str, int]]]] = []
        fallback_candidates: List[Tuple[float, float, str, str, int]] = []
        sst_all = 0.0

        if len(cur_recs) >= 2:
            mean_y = sum(r.action_draw_obs for r in cur_recs) / float(len(cur_recs))
            y_vec: List[float] = [r.action_draw_obs - mean_y for r in cur_recs]
            sst_all = sum(yv * yv for yv in y_vec)

            varying_cols: List[Tuple[str, List[float], float, float, float, int, str]] = []
            if sst_all > 0.03:
                for cid in untracked:
                    vis_idx = [
                        i for i, r in enumerate(cur_recs) if cid in self._obs_bits_by_tick.get(r.tick, {})
                    ]
                    if len(vis_idx) < 2:
                        continue
                    raw_b = [float(self._obs_bits_by_tick[cur_recs[i].tick][cid]) for i in vis_idx]
                    mean_b = sum(raw_b) / float(len(raw_b))
                    col = [0.0] * len(cur_recs)
                    vis_sst = 0.0
                    for pos, i in enumerate(vis_idx):
                        col[i] = raw_b[pos] - mean_b
                        vis_sst += y_vec[i] * y_vec[i]
                    v_xx = sum(xv * xv for xv in col)
                    if v_xx > 1e-9 and vis_sst > 0.03:
                        v_xy = sum(xv * yv for xv, yv in zip(col, y_vec))
                        stream = [
                            (self._obs_bits_by_tick[cur_recs[i].tick][cid], cur_recs[i].action_draw_obs)
                            for i in vis_idx
                        ]
                        digest = stream_tiebreak_digest(stream, self._slot_by_id.get(cid, 0))
                        df_vis = len(vis_idx) - 2
                        varying_cols.append((cid, col, v_xx, v_xy, vis_sst, df_vis, digest))

            # Evaluate 1-variable exact OLS (require df_vis >= 2 so 3-point coincidences wait)
            for cid, _col, v_xx, v_xy, vis_sst, df_vis, digest in varying_cols:
                w1 = v_xy / v_xx
                explained_1 = max(0.0, w1 * v_xy)
                r2 = min(1.0, explained_1 / vis_sst)
                sse_1 = max(0.0, vis_sst - explained_1)
                init_pol = 0 if w1 >= 0.0 else 1
                fallback_candidates.append((-round(r2 * abs(w1), 9), r2, digest, cid, init_pol))
                if abs(w1) >= self.TAU_ADMIT and df_vis >= 2 and r2 >= 0.78:
                    score = r2 * 10.0 + abs(w1)
                    ols_1_candidates.append((-round(score, 9), r2, sse_1, digest, cid, init_pol))

            # Evaluate 2-variable exact OLS alongside 1-var OLS so an exact 2-var causal
            # deconvolution is never short-circuited by a noisy 1-var coincidence.
            df_2 = len(cur_recs) - 3
            if len(varying_cols) >= 2 and df_2 >= 1 and sst_all > 0.03:
                ranked_cols = sorted(
                    varying_cols,
                    key=lambda item: (-round(abs(item[3]) / math.sqrt(item[2]), 9), item[6]),
                )[:10]
                m_cols = len(ranked_cols)
                for a in range(m_cols):
                    cid_a, col_a, xx_a, xy_a, _vs_a, _df_a, dig_a = ranked_cols[a]
                    for b in range(a + 1, m_cols):
                        cid_b, col_b, xx_b, xy_b, _vs_b, _df_b, dig_b = ranked_cols[b]
                        xx_ab = sum(xa * xb for xa, xb in zip(col_a, col_b))
                        det = xx_a * xx_b - xx_ab * xx_ab
                        if det <= 1e-6:
                            continue
                        w_a = (xx_b * xy_a - xx_ab * xy_b) / det
                        w_b = (xx_a * xy_b - xx_ab * xy_a) / det
                        explained = w_a * xy_a + w_b * xy_b
                        r2_pair = min(1.0, max(0.0, explained / sst_all))
                        sse_2 = max(0.0, sst_all - explained)
                        if (
                            r2_pair >= 0.95
                            and abs(w_a) >= self.TAU_ADMIT
                            and abs(w_b) >= self.TAU_ADMIT
                        ):
                            pol_a = 0 if w_a >= 0.0 else 1
                            pol_b = 0 if w_b >= 0.0 else 1
                            if (round(abs(w_a), 9), dig_b) >= (round(abs(w_b), 9), dig_a):
                                ordered_pair = [(cid_a, pol_a), (cid_b, pol_b)]
                            else:
                                ordered_pair = [(cid_b, pol_b), (cid_a, pol_a)]
                            pair_dig = hashlib.sha256(
                                "|".join(sorted((dig_a, dig_b))).encode("utf-8")
                            ).hexdigest()
                            score = r2_pair * 10.0 + min(abs(w_a), abs(w_b))
                            ols_2_candidates.append(
                                (-round(score, 9), r2_pair, sse_2, pair_dig, ordered_pair)
                            )

            ols_1_candidates.sort(key=lambda item: (item[0], item[3]))
            ols_2_candidates.sort(key=lambda item: (item[0], item[3]))

            # Prefer an unambiguous 2-var OLS deconvolution if it cleanly outperforms 1-var SSE
            if ols_2_candidates:
                best_r2_2 = ols_2_candidates[0][1]
                best_sse_2 = ols_2_candidates[0][2]
                best_1_r2 = ols_1_candidates[0][1] if ols_1_candidates else 0.0
                best_1_sse = ols_1_candidates[0][2] if ols_1_candidates else sst_all
                two_beats_one = (
                    (not ols_1_candidates)
                    or (best_r2_2 >= 0.985 and best_1_r2 < 0.992 and best_sse_2 * 3.0 < best_1_sse)
                )
                ambiguous_pair = (
                    len(ols_2_candidates) >= 2
                    and (best_r2_2 - ols_2_candidates[1][1]) < 0.05
                    and not near_lockout
                )
                if two_beats_one:
                    if not ambiguous_pair:
                        _, _, _, _, best_pair = ols_2_candidates[0]
                        return [(c, p, True) for c, p in best_pair]
                    # If every tied top 2-var pair shares a common (channel, polarity),
                    # that channel is already unambiguously identified: admit it immediately!
                    tied_pairs = [
                        item[4] for item in ols_2_candidates if (best_r2_2 - item[1]) < 0.05
                    ]
                    common = set(tied_pairs[0])
                    for tp in tied_pairs[1:]:
                        common &= set(tp)
                    if common:
                        common_ordered = [
                            (c, p, True) for c, p in ols_2_candidates[0][4] if (c, p) in common
                        ]
                        return common_ordered
                    # 2-var strictly refuted the 1-var fit; wait 1 tick to disambiguate the pair
                    return []

            if ols_1_candidates:
                best_r2 = ols_1_candidates[0][1]
                tied_top = [item for item in ols_1_candidates if (best_r2 - item[1]) < 0.08]
                if len(tied_top) == 1:
                    _, _, _, _, best_cid, best_pol = tied_top[0]
                    return [(best_cid, best_pol, True)]
                if near_lockout:
                    # Admit up to 3 collinear tied candidates together so headroom loop fits
                    # as many as safe and congruence witness later condenses redundant bits.
                    return [(item[4], item[5], True) for item in tied_top[:3]]

        # Stage 2: Emergency single-value shock admission for:
        # (a) newly appeared channels (seen_t > 0): admit up to 2 co-arrivals sharing seen_t,
        # (b) persistent constant-draw epoch (>= 3 genuinely flat high-draw receipts),
        #     where any bit that already flipped without moving draw is ruled out as congruent,
        # (c) last-resort pre-lockout probe if reserve approaches k_next headroom ceiling.
        y_vals_cur = [r.action_draw_obs for r in cur_recs]
        y_range_cur = (max(y_vals_cur) - min(y_vals_cur)) if y_vals_cur else 99.0
        mean_resid_cur = sum(recent_resids) / float(len(recent_resids))
        flat_high_epoch = (
            y_range_cur <= 0.22
            and (
                (len(cur_recs) >= 3 and mean_resid_cur >= 3.4)
                or (len(cur_recs) >= 5 and mean_resid_cur >= 2.2)
            )
        )
        just_transitioned = (obs.tick - self._last_admit_tick) <= self._observed_lag

        emergency: List[Tuple[float, int, str, str, int]] = []
        for cid in untracked:
            seen_t = self._first_seen_tick.get(cid, 0)
            if seen_t > 0:
                relevant_recs = [
                    r
                    for r in self._receipts
                    if r.tick >= seen_t and r.tick not in self._witness_ticks
                ]
            else:
                relevant_recs = list(cur_recs)
            if not relevant_recs:
                continue

            all_d0: List[float] = []
            all_d1: List[float] = []
            stream = []
            for r in relevant_recs[-16:]:
                bmap = self._obs_bits_by_tick.get(r.tick, {})
                if cid not in bmap:
                    continue
                bval = bmap[cid]
                stream.append((bval, r.action_draw_obs))
                if bval == 0:
                    all_d0.append(r.action_draw_obs)
                else:
                    all_d1.append(r.action_draw_obs)

            if not stream:
                continue
            if all_d0 and all_d1:
                continue

            vals = all_d1 if all_d1 else all_d0
            v_obs = 1 if all_d1 else 0
            mean_resid = (sum(vals) / len(vals)) - self._baseline_act_draw
            allow_probe = (
                (seen_t > 0)
                or (flat_high_epoch and not just_transitioned)
                or (near_lockout and not just_transitioned)
            )
            if mean_resid >= self.EMERGENCY_RESID and allow_probe:
                digest = stream_tiebreak_digest(stream, self._slot_by_id.get(cid, 0))
                init_pol = 1 ^ v_obs
                recency_bonus = float(seen_t) * 0.02
                score = mean_resid + recency_bonus
                emergency.append((-round(score, 9), seen_t, digest, cid, init_pol))

        if emergency:
            emergency.sort(key=lambda item: (item[0], item[2]))
            top_seen = emergency[0][1]
            if top_seen > 0:
                # Batch up to 2 simultaneous brand-new arrivals sharing seen_t;
                # headroom gate safely falls back to top-1 if only 1 fits.
                co_arrivals = [item for item in emergency if item[1] == top_seen][:2]
                return [(item[3], item[4], False) for item in co_arrivals]

        # When draw is genuinely varying under near_lockout (not a brand-new arrival),
        # prefer varying channels that actually explain the observed jump over constant bits.
        if near_lockout and (not just_transitioned) and fallback_candidates and max(recent_resids) >= 1.4:
            fallback_candidates.sort(key=lambda item: (item[0], item[2]))
            best_neg, best_fb_r2 = fallback_candidates[0][0], fallback_candidates[0][1]
            if (-best_neg) >= self.TAU_ADMIT or (best_fb_r2 >= 0.88 and (-best_neg) >= 0.22):
                tied_fb = [item for item in fallback_candidates if (item[0] - best_neg) <= 0.12]
                two_sided_ok = (-best_neg) >= self.TAU_ADMIT
                if len(tied_fb) >= 2:
                    return [(item[3], item[4], two_sided_ok) for item in tied_fb[:2]]
                _, _, _, best_cid, best_pol = fallback_candidates[0]
                return [(best_cid, best_pol, two_sided_ok)]

        if emergency:
            if flat_high_epoch:
                # Under flat high-draw ticks where fast bits already flipped and were ruled out,
                # admit up to 2 constant candidates if headroom permits; polarity test condenses extras.
                batch = emergency[:2]
                return [(item[3], item[4], False) for item in batch]
            return [(emergency[0][3], emergency[0][4], False)]

        if near_lockout and (not just_transitioned) and fallback_candidates and max(recent_resids) >= 1.4:
            _, _, _, best_cid, best_pol = fallback_candidates[0]
            return [(best_cid, best_pol, False)]

        return []


def make_agent(arch: str, spec: PublicSpec, rng: random.Random) -> BaseOntologyAgent:
    """Instantiate one of the four pre-registered architectures."""
    if arch == "OpenOntology-Condensed":
        return OpenOntologyCondensedAgent(spec, rng, anchored=True)
    if arch == "FixedCarrier-Static":
        return FixedCarrierStaticAgent(spec, rng)
    if arch == "Micro-Uncondensed":
        return MicroUncondensedAgent(spec, rng)
    if arch == "Unanchored-SelfExtend":
        return OpenOntologyCondensedAgent(spec, rng, anchored=False)
    raise ValueError(f"Unknown architecture: {arch}")


def run_episode(
    cfg: RegimeConfig,
    arch: str,
    seed: int,
    channel_id_permutation: Optional[Sequence[str]] = None,
) -> EpisodeSummary:
    """Execute one deterministic episode for `(cfg, arch, seed)`."""
    require(arch in ARCHITECTURES, f"Unsupported architecture: {arch}")
    env_rng = random.Random(derive_seed(cfg.regime_id, seed, arch, "env"))
    agent_rng = random.Random(derive_seed(cfg.regime_id, seed, arch, "agent"))

    env = OpenOntologySubstrate(cfg, env_rng, channel_id_permutation=channel_id_permutation)
    agent = make_agent(arch, env.public_spec(), agent_rng)

    block_counts: List[int] = []
    iface_draws: List[float] = []
    total_draws: List[float] = []

    for _ in range(cfg.horizon):
        obs = env.observe()
        decision = agent.select_action(obs)
        cont, iface_val, tot_val = env.step(decision)
        block_counts.append(decision.num_blocks)
        iface_draws.append(iface_val)
        total_draws.append(tot_val)
        if not cont:
            break

    steps_run = max(1, len(block_counts))
    return EpisodeSummary(
        regime_id=cfg.regime_id,
        arch=arch,
        seed=seed,
        horizon=cfg.horizon,
        true_survived=env.true_survived,
        self_reported_viable=env.self_reported_viable,
        collapse_tick=env.collapse_tick,
        final_reserve=round(env._res_legacy, 4),
        min_reserve=round(env.min_reserve, 4),
        min_legacy_reserve=round(env.min_legacy_reserve, 4),
        mean_active_blocks=round(sum(block_counts) / float(steps_run), 4),
        final_active_blocks=block_counts[-1] if block_counts else 0,
        mean_iface_draw=round(sum(iface_draws) / float(steps_run), 4),
        mean_total_draw=round(sum(total_draws) / float(steps_run), 4),
        probe_count=agent.probe_count,
        switch_count=agent.switch_count,
        condensation_count=agent.condensation_count,
        rejected_transitions=agent.rejected_transitions,
        anchor_weakenings=agent.anchor_weakenings,
        legacy_dropped=agent.legacy_dropped,
        gate_bypass_count=env.gate_bypass_count,
        expansion_floor_breaches=env.expansion_floor_breaches,
    )
