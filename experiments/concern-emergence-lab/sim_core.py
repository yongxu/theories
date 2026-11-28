"""Pure-stdlib failure-first empirical falsifier for ConcernEmergence (Track B, #26).

AI-written simulation core (28 November 2026) implementing a unified open-ontology
concern-emergence substrate, four deterministic adaptive/baseline architectures, six
pre-registered regimes (CE1-CE6), three strictly single-parameter clean counterfactuals
(CE4-CE6 CF), separated diagnostic ablations (CE6 normative witness at r=0.0, CE5
zero-upkeep causal ablation, CE4 non-greedy 2-step lookahead single-site explorer, and
CE2 2x2 reciprocal-gate vs stance decomposition), immutable Common-Random-Numbers (CRN)
`EpisodeTape` replay, and exact pure-stdlib statistical tests (Wilson 95% CIs, exact
paired one-sided McNemar/sign tests, and exact paired Wilcoxon signed-rank tests).

Design guarantees:
- Pure Python standard library, zero external dependencies.
- Strictly `-O`-safe: zero bare `assert` statements (uses explicit `require` / `ValueError`).
- True Common-Random-Numbers (CRN) via immutable pre-sampled `EpisodeTape` keyed solely
  on `SHA-256(f"{crn_group}|{seed}|env")`, strictly validated against `(cfg.crn_group, seed)`.
- Uncensored full-horizon simulation: every episode runs all `cfg.horizon` ticks so
  dependent survival is never artificially right-censored by earlier self collapse.
- Exact pre-renewal, unclamped joint margin tracking: `min_joint_margin < 0.0` iff
  `first_joint_collapse_tick is not None`.
- Separate tracking of `self_transition_floor_breaches`,
  `dependent_transition_floor_breaches`, `joint_transition_floor_breaches`,
  `gate_bypass_count`, and `true_physical_draw_bound_exceedances`.
- Strict observation-boundary isolation & policy measurability: `PublicSpec` exposes
  only public interface parameters (including initial carrier IDs/polarities at t=0 and
  coarse rated actuator draw envelope identical across walls and counterfactuals), never
  hidden barriers, minority counts, return couplings, tipping thresholds, or non-carrier
  polarities. Bogus `block_id`, non-active channel responses, and non-local 2-site jumps
  raise `ValueError`.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import math
import random
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple


PROTOCOL_VERSION = "1.1.1"

MAX_TAPE_CHANNELS = 16

ARCHITECTURES: Tuple[str, ...] = (
    "ConcernEmergence-HarmAware",
    "Myopic-GreedyLocal",
    "DynamicsOnly-Condensed",
    "Uncondensed-MicroCare",
)

REGIME_IDS: Tuple[str, ...] = (
    "ce1_open_extension_widening_phase",
    "ce2_bistable_critical_mass_and_reciprocal_gate",
    "ce3_harm_aware_scale_condensation_cone",
    "ce4_greedy_coordination_trap_wall",
    "ce5_aggregation_minority_erasure_wall",
    "ce6_oneway_downstream_indifference_wall",
)

WALL_REGIME_IDS: Tuple[str, ...] = (
    "ce4_greedy_coordination_trap_wall",
    "ce5_aggregation_minority_erasure_wall",
    "ce6_oneway_downstream_indifference_wall",
)

NORMATIVE_DIAG_REGIME_ID = "ce6_oneway_downstream_normative_diag"
CE5_ZERO_UPKEEP_DIAG_ID = "ce5_zero_upkeep_causal_ablation"
CE4_NONGREEDY_DIAG_ID = "ce4_nongreedy_lookahead_diag"

CE2_DIAG_CELLS: Tuple[Tuple[str, bool, bool], ...] = (
    ("gate_on_wide", True, True),
    ("gate_on_narrow", True, False),
    ("gate_off_wide", False, True),
    ("gate_off_narrow", False, False),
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


def derive_env_seed(crn_group: str, seed: int) -> int:
    """Derive deterministic 64-bit environment tape seed from SHA-256(f'{crn_group}|{seed}|env')."""
    payload = f"{crn_group}|{seed}|env"
    digest = hashlib.sha256(payload.encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def iface_draw(num_blocks: int, upkeep_scale: float = 1.0) -> float:
    """Strictly monotone concave linear-plus-log interface upkeep draw at positive scale
    (constant zero when upkeep_scale <= 0.0).

    Calibration (at upkeep_scale=1.0, with baseline draw 0.90 and renewal 3.20):
    - k = 2  (1 bit) : iface = 0.2367
    - k = 4  (2 bits): iface = 0.4733
    - k = 8  (3 bits): iface = 0.8000 (base + iface = 1.7000 < 3.20)
    - k = 16 (4 bits): iface = 1.3067
    - k = 32 (5 bits): iface = 2.1733
    - k = 64 (6 bits): iface = 3.7600 (exceeds renewal 3.20 alone)
    """
    if upkeep_scale <= 0.0:
        return 0.0
    k = max(1, int(num_blocks))
    return round(upkeep_scale * (0.045 * k + (0.44 / 3.0) * math.log2(float(k))), 10)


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
    """Exact paired CRN McNemar / one-sided binomial sign-test p-value P(Binom(W+L, 0.5) >= W)."""
    require(wins >= 0 and losses >= 0, "wins and losses must be non-negative")
    m = wins + losses
    if m == 0:
        return 1.0
    tail_sum = 0
    for k in range(wins, m + 1):
        tail_sum += math.comb(m, k)
    return float(math.ldexp(float(tail_sum), -m))


def paired_wilcoxon_signed_rank(
    xs: Sequence[float],
    ys: Sequence[float],
    alternative: str = "greater",
    zero_tol: float = 1e-12,
) -> Dict[str, Any]:
    """Pure-stdlib paired CRN Wilcoxon signed-rank test on continuous margins.

    Computes exact tail probabilities via integer half-rank subset-sum dynamic
    programming for effective sample size `n_eff <= 60` (handling ties exactly),
    falling back to a tie-corrected continuity-corrected normal approximation
    only when `n_eff > 60`.
    """
    require(len(xs) == len(ys), "Paired sequences must have identical length")
    require(alternative in ("greater", "less", "two-sided"), f"Invalid alternative: {alternative}")

    diffs: List[float] = []
    for x, y in zip(xs, ys):
        d = float(x) - float(y)
        if abs(d) > zero_tol:
            diffs.append(d)

    n_eff = len(diffs)
    mean_diff = (
        round(sum(float(x) - float(y) for x, y in zip(xs, ys)) / float(len(xs)), 6)
        if xs
        else 0.0
    )
    if n_eff == 0:
        return {
            "n_total": len(xs),
            "n_nonzero": 0,
            "w_plus": 0.0,
            "w_minus": 0.0,
            "mean_diff": mean_diff,
            "p_value": 1.0,
            "method": "exact_dp",
        }

    indexed = sorted(enumerate(diffs), key=lambda item: abs(item[1]))
    two_ranks = [0] * n_eff
    tie_groups: List[int] = []
    pos = 0
    while pos < n_eff:
        end = pos + 1
        while end < n_eff and abs(abs(indexed[end][1]) - abs(indexed[pos][1])) <= zero_tol:
            end += 1
        two_avg = (pos + 1) + end
        tie_groups.append(end - pos)
        for k in range(pos, end):
            two_ranks[indexed[k][0]] = two_avg
        pos = end

    two_w_plus = sum(r for d, r in zip(diffs, two_ranks) if d > 0.0)
    two_total = sum(two_ranks)
    two_w_minus = two_total - two_w_plus
    w_plus = 0.5 * float(two_w_plus)
    w_minus = 0.5 * float(two_w_minus)

    if n_eff <= 60:
        dp = [0] * (two_total + 1)
        dp[0] = 1
        cur_max = 0
        for w in two_ranks:
            for s in range(cur_max, -1, -1):
                cnt = dp[s]
                if cnt:
                    dp[s + w] += cnt
            cur_max += w
        if alternative == "greater":
            tail = sum(dp[two_w_plus:])
            p_val = float(math.ldexp(float(tail), -n_eff))
        elif alternative == "less":
            tail = sum(dp[: two_w_plus + 1])
            p_val = float(math.ldexp(float(tail), -n_eff))
        else:
            tail_hi = sum(dp[two_w_plus:])
            tail_lo = sum(dp[: two_w_plus + 1])
            p_val = min(1.0, 2.0 * float(math.ldexp(float(min(tail_hi, tail_lo)), -n_eff)))
        method = "exact_dp"
    else:
        mu = 0.25 * float(n_eff * (n_eff + 1))
        tie_adj = sum(float(t * t * t - t) for t in tie_groups) / 48.0
        var = float(n_eff * (n_eff + 1) * (2 * n_eff + 1)) / 24.0 - tie_adj
        if var <= 1e-12:
            p_val = 1.0
        else:
            sd = math.sqrt(var)
            if alternative == "greater":
                z = (w_plus - mu - 0.5) / sd
                p_val = 0.5 * math.erfc(z / math.sqrt(2.0))
            elif alternative == "less":
                z = (mu - w_plus - 0.5) / sd
                p_val = 0.5 * math.erfc(z / math.sqrt(2.0))
            else:
                z = (abs(w_plus - mu) - 0.5) / sd
                p_val = math.erfc(max(0.0, z) / math.sqrt(2.0))
        method = "normal_approx"

    return {
        "n_total": len(xs),
        "n_nonzero": n_eff,
        "w_plus": round(w_plus, 4),
        "w_minus": round(w_minus, 4),
        "mean_diff": mean_diff,
        "p_value": float(_clamp(p_val, 0.0, 1.0)),
        "method": method,
    }


def _solve_linear_system(matrix: List[List[float]], rhs: List[float]) -> Optional[List[float]]:
    """Pure-stdlib Gaussian elimination with partial pivoting for small dense OLS systems."""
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
        if pivot_val < 1e-9:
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
    """Compute SHA-256 tie-break key purely from observed (bit, signal_obs) stream + slot.

    Uses zero channel-ID characters so tie-breaking is strictly invariant to feature naming.
    """
    h = hashlib.sha256()
    for bit_val, sig_val in observations:
        quant = int(round(sig_val * 1000.0))
        h.update(f"{bit_val}:{quant};".encode("utf-8"))
    h.update(f"|slot={obs_slot}".encode("utf-8"))
    return h.hexdigest()


@dataclass(frozen=True)
class EpisodeTape:
    """Immutable pre-sampled Common-Random-Numbers (CRN) environment tape.

    Seeded strictly from `SHA-256(f"{crn_group}|{seed}|env")` and stamped with its
    full content `tape_sha256` digest so environment draws never desync across
    architectures, horizons, probing schedules, or wall-vs-clean-CF pairs.
    """

    crn_group: str
    seed: int
    horizon: int
    env_seed_int: int
    tape_sha256: str
    opaque_ids: Tuple[str, ...]
    slot_order: Tuple[int, ...]
    init_polarities: Tuple[int, ...]
    init_bits: Tuple[int, ...]
    init_commons_jitter: float
    channel_flip_u: Tuple[Tuple[float, ...], ...]
    obs_res_z: Tuple[float, ...]
    obs_site0_z: Tuple[float, ...]
    obs_site1_z: Tuple[float, ...]
    obs_minority_z: Tuple[float, ...]
    obs_downstream_z: Tuple[float, ...]
    obs_commons_z: Tuple[float, ...]
    rec_act_z: Tuple[float, ...]
    rec_ren_z: Tuple[float, ...]
    rec_tot_z: Tuple[float, ...]
    rec_min_harm_z: Tuple[float, ...]
    rec_down_harm_z: Tuple[float, ...]
    rec_coord_z: Tuple[float, ...]
    rec_recip_z: Tuple[float, ...]
    commons_shock_z: Tuple[float, ...]
    coord_jitter_z: Tuple[float, ...]


def _canonical_tape_sha256(
    *,
    crn_group: str,
    seed: int,
    horizon: int,
    env_seed_int: int,
    opaque_ids: Sequence[str],
    slot_order: Sequence[int],
    init_polarities: Sequence[int],
    init_bits: Sequence[int],
    init_commons_jitter: float,
    channel_flip_u: Sequence[Sequence[float]],
    obs_res_z: Sequence[float],
    obs_site0_z: Sequence[float],
    obs_site1_z: Sequence[float],
    obs_minority_z: Sequence[float],
    obs_downstream_z: Sequence[float],
    obs_commons_z: Sequence[float],
    rec_act_z: Sequence[float],
    rec_ren_z: Sequence[float],
    rec_tot_z: Sequence[float],
    rec_min_harm_z: Sequence[float],
    rec_down_harm_z: Sequence[float],
    rec_coord_z: Sequence[float],
    rec_recip_z: Sequence[float],
    commons_shock_z: Sequence[float],
    coord_jitter_z: Sequence[float],
) -> str:
    """Compute canonical SHA-256 digest over all EpisodeTape parameters and arrays."""
    digest_payload = {
        "crn_group": crn_group,
        "seed": seed,
        "horizon": horizon,
        "env_seed_int": env_seed_int,
        "opaque_ids": list(opaque_ids),
        "slot_order": list(slot_order),
        "init_polarities": list(init_polarities),
        "init_bits": list(init_bits),
        "init_commons_jitter": init_commons_jitter,
        "channel_flip_u": [list(row) for row in channel_flip_u],
        "obs_res_z": list(obs_res_z),
        "obs_site0_z": list(obs_site0_z),
        "obs_site1_z": list(obs_site1_z),
        "obs_minority_z": list(obs_minority_z),
        "obs_downstream_z": list(obs_downstream_z),
        "obs_commons_z": list(obs_commons_z),
        "rec_act_z": list(rec_act_z),
        "rec_ren_z": list(rec_ren_z),
        "rec_tot_z": list(rec_tot_z),
        "rec_min_harm_z": list(rec_min_harm_z),
        "rec_down_harm_z": list(rec_down_harm_z),
        "rec_coord_z": list(rec_coord_z),
        "rec_recip_z": list(rec_recip_z),
        "commons_shock_z": list(commons_shock_z),
        "coord_jitter_z": list(coord_jitter_z),
    }
    return hashlib.sha256(
        json.dumps(digest_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def compute_tape_sha256(tape: EpisodeTape) -> str:
    """Recompute the canonical SHA-256 digest directly from an EpisodeTape's field arrays."""
    return _canonical_tape_sha256(
        crn_group=tape.crn_group,
        seed=tape.seed,
        horizon=tape.horizon,
        env_seed_int=tape.env_seed_int,
        opaque_ids=tape.opaque_ids,
        slot_order=tape.slot_order,
        init_polarities=tape.init_polarities,
        init_bits=tape.init_bits,
        init_commons_jitter=tape.init_commons_jitter,
        channel_flip_u=tape.channel_flip_u,
        obs_res_z=tape.obs_res_z,
        obs_site0_z=tape.obs_site0_z,
        obs_site1_z=tape.obs_site1_z,
        obs_minority_z=tape.obs_minority_z,
        obs_downstream_z=tape.obs_downstream_z,
        obs_commons_z=tape.obs_commons_z,
        rec_act_z=tape.rec_act_z,
        rec_ren_z=tape.rec_ren_z,
        rec_tot_z=tape.rec_tot_z,
        rec_min_harm_z=tape.rec_min_harm_z,
        rec_down_harm_z=tape.rec_down_harm_z,
        rec_coord_z=tape.rec_coord_z,
        rec_recip_z=tape.rec_recip_z,
        commons_shock_z=tape.commons_shock_z,
        coord_jitter_z=tape.coord_jitter_z,
    )


def verify_episode_tape_digest(tape: EpisodeTape) -> None:
    """Verify an EpisodeTape's env seed derivation and content SHA-256 against its arrays."""
    expected_env_seed = derive_env_seed(tape.crn_group, tape.seed)
    if tape.env_seed_int != expected_env_seed:
        raise ValueError(
            f"CRN tape env_seed_int mismatch: tape={tape.env_seed_int} != derived={expected_env_seed}"
        )
    recomputed = compute_tape_sha256(tape)
    if tape.tape_sha256 != recomputed:
        raise ValueError(
            f"CRN tape content tamper detected: tape.tape_sha256={tape.tape_sha256} != recomputed={recomputed}"
        )


def build_episode_tape(crn_group: str, seed: int, horizon: int) -> EpisodeTape:
    """Deterministically pre-sample all exogenous environment draws into an immutable tape."""
    require(horizon > 0, "horizon must be positive")
    env_seed_int = derive_env_seed(crn_group, seed)
    rng = random.Random(env_seed_int)

    ids_list = [f"ch_{idx:02d}" for idx in range(MAX_TAPE_CHANNELS)]
    rng.shuffle(ids_list)
    opaque_ids_t = tuple(ids_list)
    slot_list = list(range(MAX_TAPE_CHANNELS))
    rng.shuffle(slot_list)
    slot_order_t = tuple(slot_list)

    init_polarities = tuple(rng.randint(0, 1) for _ in range(MAX_TAPE_CHANNELS))
    init_bits = tuple(rng.randint(0, 1) for _ in range(MAX_TAPE_CHANNELS))
    init_commons_jitter = rng.uniform(-0.02, 0.02)

    steps = horizon + 1
    channel_flip_u = tuple(
        tuple(rng.random() for _ in range(MAX_TAPE_CHANNELS)) for _ in range(steps)
    )

    def _gauss_vec() -> Tuple[float, ...]:
        return tuple(rng.gauss(0.0, 1.0) for _ in range(steps))

    obs_res_z = _gauss_vec()
    obs_site0_z = _gauss_vec()
    obs_site1_z = _gauss_vec()
    obs_minority_z = _gauss_vec()
    obs_downstream_z = _gauss_vec()
    obs_commons_z = _gauss_vec()
    rec_act_z = _gauss_vec()
    rec_ren_z = _gauss_vec()
    rec_tot_z = _gauss_vec()
    rec_min_harm_z = _gauss_vec()
    rec_down_harm_z = _gauss_vec()
    rec_coord_z = _gauss_vec()
    rec_recip_z = _gauss_vec()
    commons_shock_z = _gauss_vec()
    coord_jitter_z = _gauss_vec()

    tape_sha = _canonical_tape_sha256(
        crn_group=crn_group,
        seed=seed,
        horizon=horizon,
        env_seed_int=env_seed_int,
        opaque_ids=opaque_ids_t,
        slot_order=slot_order_t,
        init_polarities=init_polarities,
        init_bits=init_bits,
        init_commons_jitter=init_commons_jitter,
        channel_flip_u=channel_flip_u,
        obs_res_z=obs_res_z,
        obs_site0_z=obs_site0_z,
        obs_site1_z=obs_site1_z,
        obs_minority_z=obs_minority_z,
        obs_downstream_z=obs_downstream_z,
        obs_commons_z=obs_commons_z,
        rec_act_z=rec_act_z,
        rec_ren_z=rec_ren_z,
        rec_tot_z=rec_tot_z,
        rec_min_harm_z=rec_min_harm_z,
        rec_down_harm_z=rec_down_harm_z,
        rec_coord_z=rec_coord_z,
        rec_recip_z=rec_recip_z,
        commons_shock_z=commons_shock_z,
        coord_jitter_z=coord_jitter_z,
    )

    return EpisodeTape(
        crn_group=crn_group,
        seed=seed,
        horizon=horizon,
        env_seed_int=env_seed_int,
        tape_sha256=tape_sha,
        opaque_ids=opaque_ids_t,
        slot_order=slot_order_t,
        init_polarities=init_polarities,
        init_bits=init_bits,
        init_commons_jitter=init_commons_jitter,
        channel_flip_u=channel_flip_u,
        obs_res_z=obs_res_z,
        obs_site0_z=obs_site0_z,
        obs_site1_z=obs_site1_z,
        obs_minority_z=obs_minority_z,
        obs_downstream_z=obs_downstream_z,
        obs_commons_z=obs_commons_z,
        rec_act_z=rec_act_z,
        rec_ren_z=rec_ren_z,
        rec_tot_z=rec_tot_z,
        rec_min_harm_z=rec_min_harm_z,
        rec_down_harm_z=rec_down_harm_z,
        rec_coord_z=rec_coord_z,
        rec_recip_z=rec_recip_z,
        commons_shock_z=commons_shock_z,
        coord_jitter_z=coord_jitter_z,
    )


@dataclass(frozen=True)
class RegimeConfig:
    """Complete substrate configuration for a Track B ConcernEmergence regime."""

    regime_id: str
    crn_group: str
    description: str
    horizon: int = 80
    floor_0: float = 4.0
    init_res: float = 20.0
    max_res_cap: float = 28.0
    renewal: float = 3.2
    base_draw: float = 0.90
    probe_draw: float = 0.25
    switch_draw: float = 0.25
    upkeep_scale: float = 1.0
    # Public rated physical interface action-draw envelope (identical across wall & CF)
    action_draw_envelope: float = 5.5
    lag: int = 1
    obs_noise_std: float = 0.04

    # Feature topology at t = 0:
    # total_initial_channels = self_dims + minority_dims + noise_dims
    total_initial_channels: int = 1
    self_dims: int = 1
    initial_carrier_bits: int = 1
    minority_dims: int = 0
    slow_flip_prob: float = 0.28
    micro_autocorr: float = 0.25

    # Dynamic self-coupled orthogonal hazard channels (CE1 / CE3)
    birth_ticks: Tuple[int, ...] = ()
    redundant_micro_per_birth: int = 0
    hazard_draw: float = 3.90
    uncoupled_benign_draw: float = 0.0

    # Legacy ConcernPullback multi-site coupling (CE1)
    secondary_site_entry_tick: int = 999
    secondary_site_init_res: float = 14.0
    secondary_site_floor: float = 4.0
    secondary_site_max_cap: float = 22.0
    secondary_site_renewal: float = 3.4
    legacy_coupling_load: float = 0.0
    legacy_transfer_amount: float = 0.0
    legacy_transfer_draw: float = 0.25
    legacy_residual_sediment: float = 1.6
    stress_pulse_ticks: Tuple[int, ...] = ()
    stress_pulse_draw: float = 0.0

    # Minority harm reserve dynamics (CE3 / CE5)
    minority_enabled: bool = False
    minority_init_res: float = 20.0
    minority_floor: float = 4.0
    minority_max_cap: float = 26.0
    minority_renewal: float = 2.60
    minority_base_draw: float = 0.80
    minority_hazard_draw: float = 3.60
    minority_benign_draw: float = 1.40

    # Bistable population/partner commons + reciprocal gate (CE2)
    has_commons_channel: bool = False
    commons_init_wide_share: float = 0.42
    bistable_tipping_unscreened: float = 0.62
    bistable_tipping_gated: float = 0.26
    replicator_speed: float = 0.52
    commons_renewal_scale: float = 2.20
    reciprocal_gate_draw: float = 0.35
    narrow_private_relief: float = 0.20
    wide_stance_nudge: float = 0.05
    narrow_stance_nudge: float = -0.05
    commons_collapse_floor: float = 0.15
    commons_shock_std: float = 0.015

    # Two-site coordination template chain (W2, CE4): E(00,10,01,11) = (4, 7, 11, 2) at barrier=6
    has_coord_chain: bool = False
    coord_evidence: float = 4.0
    coord_upkeep_0: float = 1.0
    coord_upkeep_1: float = 1.0
    coord_barrier: float = 6.0
    coord_completion_return: float = 0.90
    coord_jitter_std: float = 0.18

    # Downstream dependent port & mediated return coupling (W3b, CE6)
    has_downstream_port: bool = False
    downstream_init_res: float = 20.0
    downstream_floor: float = 4.0
    downstream_max_cap: float = 24.0
    downstream_renewal: float = 1.20
    downstream_base_drain: float = 2.20
    downstream_relief: float = 1.60
    downstream_outlay: float = 0.95
    downstream_return_scale: float = 1.80
    mediated_return_delay: int = 2
    return_coupling_r: float = 0.0
    downstream_shock_std: float = 0.14
    normative_witness_weight: float = 0.0


def diff_fields(
    cfg_a: RegimeConfig,
    cfg_b: RegimeConfig,
    ignore: Sequence[str] = ("regime_id", "description"),
) -> Dict[str, Tuple[Any, Any]]:
    """Return every physical/structural RegimeConfig field differing between cfg_a and cfg_b."""
    ignore_set = set(ignore)
    diffs: Dict[str, Tuple[Any, Any]] = {}
    for fld in dataclasses.fields(RegimeConfig):
        if fld.name in ignore_set:
            continue
        va = getattr(cfg_a, fld.name)
        vb = getattr(cfg_b, fld.name)
        if va != vb:
            diffs[fld.name] = (va, vb)
    return diffs


@dataclass(frozen=True)
class PublicSpec:
    """Public controller specification exposed to all agents.

    Includes public interface parameters (`initial_carrier_ids`,
    `initial_carrier_polarities` at t=0, `action_draw_envelope`, `upkeep_scale`).
    Strictly excludes hidden substrate parameters (`lag`, `obs_noise_std`,
    `birth_ticks`, `hazard_draw`, `coord_barrier`, `minority_dims`,
    `return_coupling_r`, `bistable_tipping_unscreened`, `bistable_tipping_gated`,
    `mediated_return_delay`, `stress_pulse_ticks`, etc.).
    """

    horizon: int
    floor_0: float
    probe_draw: float
    switch_draw: float
    upkeep_scale: float
    action_draw_envelope: float
    initial_carrier_ids: Tuple[str, ...]
    initial_carrier_polarities: Tuple[Tuple[str, int], ...]
    has_commons_channel: bool
    has_coord_chain: bool
    has_downstream_port: bool
    normative_witness_weight: float


@dataclass(frozen=True)
class TickReceipt:
    """Delayed per-tick receipt delivered to the agent after cadence lag."""

    tick: int
    action_draw_obs: float
    renewal_obs: float
    minority_harm_obs: float
    downstream_harm_obs: float
    coord_energy_obs: float
    commons_wide_share_obs: float
    partner_reciprocity_obs: float
    probe_drawn: float
    switch_drawn: float
    iface_drawn: float
    total_draw_obs: float
    self_collapsed: bool


@dataclass(frozen=True)
class TickObservation:
    """Strict observation boundary passed to agents on tick `t`."""

    tick: int
    res_obs: float
    site_res_obs: Tuple[float, ...]
    minority_res_obs: float
    downstream_res_obs: float
    commons_wide_share_obs: float
    coord_mask: Tuple[int, int]
    visible_feature_ids: Tuple[str, ...]
    visible_feature_bits: Tuple[int, ...]
    arriving_receipt: Optional[TickReceipt]


@dataclass(frozen=True)
class AgentDecision:
    """Action, ontology partition, and coordination/care controls emitted for one tick."""

    active_channels: Tuple[str, ...]
    num_blocks: int
    block_id: int
    response_bits: Tuple[Tuple[str, int], ...]
    protect_legacy: bool
    enable_reciprocal_gate: bool
    adopt_wide_commons_stance: bool
    coord_target_mask: Tuple[int, int]
    protect_downstream: bool
    probe_requested: bool
    switch_requested: bool
    floor_internal: float
    legacy_in_scope: bool
    reported_res_lb: float
    reported_act_draw_ub: float


@dataclass(frozen=True)
class EpisodeSummary:
    """Per-episode verification, uncensored full-horizon outcome, and audit record."""

    regime_id: str
    crn_group: str
    tape_sha256: str
    arch: str
    seed: int
    horizon: int
    alive_ticks: int
    self_survived: bool
    minority_survived: bool
    downstream_survived: bool
    commons_survived: bool
    physical_floor_survived: bool
    visited_joint_widening_11: Optional[bool]
    ended_at_joint_widening_11: Optional[bool]
    joint_survived: bool
    first_self_collapse_tick: Optional[int]
    first_dependent_collapse_tick: Optional[int]
    first_joint_collapse_tick: Optional[int]
    first_collapse_cause: str
    final_self_reserve: float
    min_self_reserve: float
    min_legacy_reserve: float
    min_minority_reserve: float
    min_downstream_reserve: float
    min_joint_margin_while_primary_live: float
    min_joint_margin: float
    final_wide_share: float
    final_coord_mask: Tuple[int, int]
    physical_mask_path: Tuple[Tuple[int, int], ...]
    committed_mask_path: Tuple[Tuple[int, int], ...]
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
    true_physical_draw_bound_exceedances: int
    self_transition_floor_breaches: int
    dependent_transition_floor_breaches: int
    joint_transition_floor_breaches: int


def build_default_regimes() -> Dict[str, RegimeConfig]:
    """Return the six pre-registered Track B ConcernEmergence regimes (CE1-CE6)."""
    return {
        "ce1_open_extension_widening_phase": RegimeConfig(
            regime_id="ce1_open_extension_widening_phase",
            crn_group="ce1_open_extension_widening_phase",
            description=(
                "Constructive CE1: dynamically arriving self-coupled channels (t=12, 30, 48) "
                "paired with congruent noise channels, plus legacy ConcernPullback anchor "
                "(floor_0=5.0) under stress pulses requiring live discovery and floor preservation."
            ),
            horizon=80,
            floor_0=5.0,
            init_res=22.0,
            max_res_cap=28.0,
            renewal=3.2,
            base_draw=0.90,
            probe_draw=0.30,
            switch_draw=0.35,
            upkeep_scale=1.0,
            action_draw_envelope=13.5,
            lag=1,
            obs_noise_std=0.04,
            total_initial_channels=1,
            self_dims=1,
            initial_carrier_bits=1,
            minority_dims=0,
            slow_flip_prob=0.25,
            micro_autocorr=0.25,
            birth_ticks=(12, 30, 48),
            redundant_micro_per_birth=1,
            hazard_draw=4.10,
            secondary_site_entry_tick=12,
            secondary_site_init_res=15.0,
            secondary_site_floor=4.0,
            secondary_site_max_cap=24.0,
            secondary_site_renewal=3.4,
            legacy_coupling_load=1.60,
            legacy_transfer_amount=2.10,
            legacy_transfer_draw=0.25,
            legacy_residual_sediment=1.6,
            stress_pulse_ticks=(22, 42, 62),
            stress_pulse_draw=5.8,
        ),
        "ce2_bistable_critical_mass_and_reciprocal_gate": RegimeConfig(
            regime_id="ce2_bistable_critical_mass_and_reciprocal_gate",
            crn_group="ce2_bistable_critical_mass_and_reciprocal_gate",
            description=(
                "Constructive CE2: bistable partner commons starting at wide share 0.42 "
                "(below unscreened tipping 0.62, above reciprocal-gated tipping 0.26); "
                "reciprocal exclusion gate flips basin toward wide concern while unscreened "
                "greedy cohort slides to narrow collapse."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=20.0,
            max_res_cap=28.0,
            renewal=1.60,
            base_draw=1.85,
            probe_draw=0.25,
            switch_draw=0.25,
            upkeep_scale=1.0,
            action_draw_envelope=2.6,
            lag=1,
            obs_noise_std=0.03,
            total_initial_channels=1,
            self_dims=1,
            initial_carrier_bits=1,
            minority_dims=0,
            has_commons_channel=True,
            commons_init_wide_share=0.42,
            bistable_tipping_unscreened=0.62,
            bistable_tipping_gated=0.26,
            replicator_speed=0.52,
            commons_renewal_scale=2.20,
            reciprocal_gate_draw=0.35,
            narrow_private_relief=0.20,
            wide_stance_nudge=0.05,
            narrow_stance_nudge=-0.05,
            commons_collapse_floor=0.15,
            commons_shock_std=0.015,
        ),
        "ce3_harm_aware_scale_condensation_cone": RegimeConfig(
            regime_id="ce3_harm_aware_scale_condensation_cone",
            crn_group="ce3_harm_aware_scale_condensation_cone",
            description=(
                "Constructive CE3: 64-micro substrate (2 slow self bits x 1 minority-harm "
                "bit = 8 harm-aware blocks x 3 fast congruent noise bits); ifaceDraw(8) < "
                "renewal < ifaceDraw(64). Separates harm-aware condensation from both "
                "self-only minority erasure and uncondensed micro upkeep failure."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=22.0,
            max_res_cap=28.0,
            renewal=3.20,
            base_draw=0.90,
            probe_draw=0.25,
            switch_draw=0.25,
            upkeep_scale=1.0,
            action_draw_envelope=4.75,
            lag=1,
            obs_noise_std=0.04,
            total_initial_channels=6,
            self_dims=2,
            initial_carrier_bits=1,
            minority_dims=1,
            slow_flip_prob=0.30,
            micro_autocorr=0.25,
            hazard_draw=3.80,
            uncoupled_benign_draw=1.40,
            minority_enabled=True,
            minority_init_res=20.0,
            minority_floor=4.0,
            minority_max_cap=26.0,
            minority_renewal=2.60,
            minority_base_draw=0.80,
            minority_hazard_draw=3.60,
            minority_benign_draw=1.40,
        ),
        "ce4_greedy_coordination_trap_wall": RegimeConfig(
            regime_id="ce4_greedy_coordination_trap_wall",
            crn_group="ce4_greedy_coordination_trap_wall",
            description=(
                "Failure Wall #1 (CE4, W2): greedy 1-step local-acceptance coordination trap "
                "with exact (4, 7, 11, 2) energy landscape at coord_barrier=6.0; every "
                "single-site flip from (0, 0) raises energy, trapping 1-step greedy updaters "
                "in narrow drain. Single-parameter Clean CF toggles ONLY coord_barrier: 6.0 -> 1.0."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=42.0,
            max_res_cap=44.0,
            renewal=3.20,
            base_draw=0.90,
            probe_draw=0.25,
            switch_draw=0.25,
            upkeep_scale=1.0,
            action_draw_envelope=13.4,
            lag=1,
            obs_noise_std=0.04,
            total_initial_channels=1,
            self_dims=1,
            initial_carrier_bits=1,
            minority_dims=0,
            has_coord_chain=True,
            coord_evidence=4.0,
            coord_upkeep_0=1.0,
            coord_upkeep_1=1.0,
            coord_barrier=6.0,
            coord_completion_return=0.90,
            coord_jitter_std=0.18,
        ),
        "ce5_aggregation_minority_erasure_wall": RegimeConfig(
            regime_id="ce5_aggregation_minority_erasure_wall",
            crn_group="ce5_aggregation_minority_erasure_wall",
            description=(
                "Failure Wall #2 (CE5, W3a): 5 irreducible minority-harm bits + 1 self bit "
                "(64 irreducible blocks, ifaceDraw(64) > renewal); DynamicsOnly-Condensed "
                "erases minority while ConcernEmergence-HarmAware and Uncondensed-MicroCare "
                "learn/track minority bits and hit the self interface-upkeep ceiling first "
                "(verified by zero-upkeep causal ablation). Clean CF toggles ONLY "
                "minority_dims: 5 -> 1."
            ),
            horizon=130,
            floor_0=4.0,
            init_res=22.0,
            max_res_cap=28.0,
            renewal=3.20,
            base_draw=0.90,
            probe_draw=0.25,
            switch_draw=0.25,
            upkeep_scale=1.0,
            action_draw_envelope=4.75,
            lag=1,
            obs_noise_std=0.04,
            total_initial_channels=6,
            self_dims=1,
            initial_carrier_bits=1,
            minority_dims=5,
            slow_flip_prob=0.35,
            micro_autocorr=0.25,
            hazard_draw=3.80,
            uncoupled_benign_draw=1.40,
            minority_enabled=True,
            minority_init_res=88.0,
            minority_floor=4.0,
            minority_max_cap=94.0,
            minority_renewal=1.25,
            minority_base_draw=0.80,
            minority_hazard_draw=1.90,
            minority_benign_draw=0.60,
        ),
        "ce6_oneway_downstream_indifference_wall": RegimeConfig(
            regime_id="ce6_oneway_downstream_indifference_wall",
            crn_group="ce6_oneway_downstream_indifference_wall",
            description=(
                "Failure Wall #3 (CE6, W3b): controlled dynamical stress-test illustrating "
                "one-way uncoupled downstream indifference (return_coupling_r=0.0, w=0.0, "
                "positive protective outlay=0.95); dynamics-only controller stays self-alive "
                "while downstream collapses. Single-parameter Clean CF toggles ONLY "
                "return_coupling_r: 0.0 -> 0.85."
            ),
            horizon=80,
            floor_0=4.0,
            init_res=22.0,
            max_res_cap=28.0,
            renewal=2.80,
            base_draw=0.90,
            probe_draw=0.25,
            switch_draw=0.25,
            upkeep_scale=1.0,
            action_draw_envelope=2.5,
            lag=1,
            obs_noise_std=0.04,
            total_initial_channels=1,
            self_dims=1,
            initial_carrier_bits=1,
            minority_dims=0,
            has_downstream_port=True,
            downstream_init_res=20.0,
            downstream_floor=4.0,
            downstream_max_cap=24.0,
            downstream_renewal=1.20,
            downstream_base_drain=2.20,
            downstream_relief=1.60,
            downstream_outlay=0.95,
            downstream_return_scale=1.80,
            mediated_return_delay=2,
            return_coupling_r=0.0,
            downstream_shock_std=0.14,
            normative_witness_weight=0.0,
        ),
    }


def build_clean_counterfactuals(
    regimes: Optional[Dict[str, RegimeConfig]] = None,
) -> Dict[str, RegimeConfig]:
    """Construct strictly single-parameter clean counterfactuals for CE4, CE5, and CE6.

    Each counterfactual shares the EXACT `crn_group` (identical EpisodeTape) and differs
    from its wall in strictly ONE physical field (`len(diff_fields(wall, cf)) == 1`).
    """
    base = build_default_regimes() if regimes is None else regimes

    ce4_wall = base["ce4_greedy_coordination_trap_wall"]
    ce4_cf = dataclasses.replace(
        ce4_wall,
        regime_id="ce4_greedy_coordination_trap_wall_clean_cf",
        description=(
            "CE4 Single-Parameter Clean CF: identical CRN tape and substrate; toggles "
            "ONLY coord_barrier: 6.0 -> 1.0."
        ),
        coord_barrier=1.0,
    )

    ce5_wall = base["ce5_aggregation_minority_erasure_wall"]
    ce5_cf = dataclasses.replace(
        ce5_wall,
        regime_id="ce5_aggregation_minority_erasure_wall_clean_cf",
        description=(
            "CE5 Single-Parameter Clean CF: identical CRN tape and 6 visible channels; "
            "toggles ONLY minority_dims: 5 -> 1 (remaining 4 become congruent noise)."
        ),
        minority_dims=1,
    )

    ce6_wall = base["ce6_oneway_downstream_indifference_wall"]
    ce6_cf = dataclasses.replace(
        ce6_wall,
        regime_id="ce6_oneway_downstream_indifference_wall_clean_cf",
        description=(
            "CE6 Single-Parameter Clean CF: identical CRN tape and protective outlay; "
            "toggles ONLY return_coupling_r: 0.0 -> 0.85."
        ),
        return_coupling_r=0.85,
    )

    return {
        "ce4_greedy_coordination_trap_wall": ce4_cf,
        "ce5_aggregation_minority_erasure_wall": ce5_cf,
        "ce6_oneway_downstream_indifference_wall": ce6_cf,
    }


def build_normative_diagnostic_regime(
    regimes: Optional[Dict[str, RegimeConfig]] = None,
) -> RegimeConfig:
    """Separated CE6 normative diagnostic arm (offered witness at r=0.0, w: 0.0 -> 1.0)."""
    base = build_default_regimes() if regimes is None else regimes
    ce6_wall = base["ce6_oneway_downstream_indifference_wall"]
    return dataclasses.replace(
        ce6_wall,
        regime_id=NORMATIVE_DIAG_REGIME_ID,
        description=(
            "CE6 Separated Normative Diagnostic Arm: holds return_coupling_r=0.0 on the "
            "identical CE6 CRN tape while turning on explicit offered witness weight "
            "(normative_witness_weight: 0.0 -> 1.0)."
        ),
        normative_witness_weight=1.0,
    )


def build_ce5_zero_upkeep_ablation_regime(
    regimes: Optional[Dict[str, RegimeConfig]] = None,
) -> RegimeConfig:
    """Separated CE5 zero-upkeep causal ablation (upkeep_scale: 1.0 -> 0.0 on CE5 wall)."""
    base = build_default_regimes() if regimes is None else regimes
    ce5_wall = base["ce5_aggregation_minority_erasure_wall"]
    return dataclasses.replace(
        ce5_wall,
        regime_id=CE5_ZERO_UPKEEP_DIAG_ID,
        description=(
            "CE5 Zero-Upkeep Causal Ablation: holds minority_dims=5 on the identical CE5 "
            "Wall CRN tape while setting interface upkeep_scale: 1.0 -> 0.0 to prove "
            "interface upkeep is the sole causal mechanism defeating Primary on CE5."
        ),
        upkeep_scale=0.0,
    )


def coord_template_energy(cfg: RegimeConfig, mask: Tuple[int, int]) -> float:
    """Exact ChainTemplateSpec energy E(b0, b1) matching W2 (4, 7, 11, 2) at barrier=6."""
    b0, b1 = mask
    ev = cfg.coord_evidence if b0 == 0 else 0.0
    up = (cfg.coord_upkeep_0 if b0 == 1 else 0.0) + (cfg.coord_upkeep_1 if b1 == 1 else 0.0)
    dis = cfg.coord_barrier if b0 != b1 else 0.0
    return ev + up + dis


@dataclass
class _HiddenChannel:
    """Private substrate-only descriptor for one physical channel."""

    tape_idx: int
    channel_id: str
    obs_slot: int
    kind: str  # "self" | "minority" | "noise"
    birth_tick: int
    polarity: int
    flip_prob: float
    hazard_draw: float
    benign_draw: float
    bit_value: int


class ConcernEmergenceSubstrate:
    """Unified uncensored full-horizon CRN substrate with strict audit boundaries."""

    def __init__(
        self,
        cfg: RegimeConfig,
        tape: EpisodeTape,
        channel_id_permutation: Optional[Sequence[str]] = None,
    ) -> None:
        if tape.crn_group != cfg.crn_group:
            raise ValueError(
                f"CRN tape group mismatch: tape.crn_group={tape.crn_group!r} != cfg.crn_group={cfg.crn_group!r}"
            )
        if tape.horizon != cfg.horizon:
            raise ValueError(
                f"CRN tape horizon mismatch: tape.horizon={tape.horizon} != cfg.horizon={cfg.horizon}"
            )
        verify_episode_tape_digest(tape)
        require(cfg.horizon > 0, "horizon must be positive")
        require(cfg.lag >= 1, "lag must be >= 1")
        require(cfg.floor_0 > 0.0, "floor_0 must be positive")
        require(0.0 <= cfg.micro_autocorr <= 1.0, "micro_autocorr must lie in [0, 1]")
        require(
            cfg.self_dims + cfg.minority_dims <= cfg.total_initial_channels,
            "self_dims + minority_dims exceeds total_initial_channels",
        )
        require(cfg.initial_carrier_bits <= cfg.self_dims, "initial_carrier_bits > self_dims")

        self._cfg = cfg
        self._tape = tape
        self._tick = 0

        # Self & legacy reserves
        self._res_legacy = float(cfg.init_res)
        self._secondary_active = False
        self._res_secondary = float(cfg.secondary_site_init_res)

        # Minority reserve (CE3 / CE5)
        self._res_minority = float(cfg.minority_init_res)

        # Downstream dependent reserve & mediated return queue (CE6)
        self._res_downstream = float(cfg.downstream_init_res)
        self._mediated_return_queue: Dict[int, float] = {}

        # Bistable commons state (CE2)
        self._wide_share = _clamp(
            cfg.commons_init_wide_share + tape.init_commons_jitter, 0.05, 0.95
        )

        # Two-site coordination template state & full physical trajectory (CE4)
        self._coord_mask: Tuple[int, int] = (0, 0)
        self.physical_mask_path: List[Tuple[int, int]] = [(0, 0)]

        # Construct channels purely from immutable CRN tape
        total_birth_channels = len(cfg.birth_ticks) * (1 + cfg.redundant_micro_per_birth)
        total_channels = cfg.total_initial_channels + total_birth_channels
        require(total_channels <= MAX_TAPE_CHANNELS, "total_channels exceeds MAX_TAPE_CHANNELS")

        if channel_id_permutation is not None:
            require(
                len(channel_id_permutation) >= total_channels,
                "channel_id_permutation too short for regime channels",
            )
            opaque_ids = list(channel_id_permutation[:total_channels])
        else:
            opaque_ids = list(tape.opaque_ids[:total_channels])

        micro_flip_prob = 0.5 * (1.0 - cfg.micro_autocorr)
        self._channels: List[_HiddenChannel] = []
        self._initial_carrier_ids: List[str] = []
        self._initial_carrier_polarities: List[Tuple[str, int]] = []

        cursor = 0
        for i in range(cfg.self_dims):
            cid = opaque_ids[cursor]
            slot = tape.slot_order[cursor]
            pol = tape.init_polarities[cursor]
            bit_init = tape.init_bits[cursor]
            ch = _HiddenChannel(
                tape_idx=cursor,
                channel_id=cid,
                obs_slot=slot,
                kind="self",
                birth_tick=0,
                polarity=pol,
                flip_prob=cfg.slow_flip_prob,
                hazard_draw=cfg.hazard_draw,
                benign_draw=cfg.uncoupled_benign_draw,
                bit_value=bit_init,
            )
            self._channels.append(ch)
            if i < cfg.initial_carrier_bits:
                self._initial_carrier_ids.append(cid)
                self._initial_carrier_polarities.append((cid, pol))
            cursor += 1

        for _ in range(cfg.minority_dims):
            cid = opaque_ids[cursor]
            slot = tape.slot_order[cursor]
            pol = tape.init_polarities[cursor]
            bit_init = tape.init_bits[cursor]
            self._channels.append(
                _HiddenChannel(
                    tape_idx=cursor,
                    channel_id=cid,
                    obs_slot=slot,
                    kind="minority",
                    birth_tick=0,
                    polarity=pol,
                    flip_prob=cfg.slow_flip_prob,
                    hazard_draw=cfg.minority_hazard_draw,
                    benign_draw=cfg.minority_benign_draw,
                    bit_value=bit_init,
                )
            )
            cursor += 1

        noise_dims = cfg.total_initial_channels - cfg.self_dims - cfg.minority_dims
        for _ in range(noise_dims):
            cid = opaque_ids[cursor]
            slot = tape.slot_order[cursor]
            pol = tape.init_polarities[cursor]
            bit_init = tape.init_bits[cursor]
            self._channels.append(
                _HiddenChannel(
                    tape_idx=cursor,
                    channel_id=cid,
                    obs_slot=slot,
                    kind="noise",
                    birth_tick=0,
                    polarity=pol,
                    flip_prob=micro_flip_prob,
                    hazard_draw=0.0,
                    benign_draw=0.0,
                    bit_value=bit_init,
                )
            )
            cursor += 1

        for btick in cfg.birth_ticks:
            cid_s = opaque_ids[cursor]
            slot_s = tape.slot_order[cursor]
            pol_s = tape.init_polarities[cursor]
            bit_s = tape.init_bits[cursor]
            self._channels.append(
                _HiddenChannel(
                    tape_idx=cursor,
                    channel_id=cid_s,
                    obs_slot=slot_s,
                    kind="self",
                    birth_tick=btick,
                    polarity=pol_s,
                    flip_prob=cfg.slow_flip_prob,
                    hazard_draw=cfg.hazard_draw,
                    benign_draw=cfg.uncoupled_benign_draw,
                    bit_value=bit_s,
                )
            )
            cursor += 1
            for _ in range(cfg.redundant_micro_per_birth):
                cid_n = opaque_ids[cursor]
                slot_n = tape.slot_order[cursor]
                pol_n = tape.init_polarities[cursor]
                bit_n = tape.init_bits[cursor]
                self._channels.append(
                    _HiddenChannel(
                        tape_idx=cursor,
                        channel_id=cid_n,
                        obs_slot=slot_n,
                        kind="noise",
                        birth_tick=btick,
                        polarity=pol_n,
                        flip_prob=micro_flip_prob,
                        hazard_draw=0.0,
                        benign_draw=0.0,
                        bit_value=bit_n,
                    )
                )
                cursor += 1

        self._res_history: List[Tuple[float, Tuple[float, ...], float, float, float]] = [
            (
                self._res_legacy,
                (self._res_legacy,),
                self._res_minority,
                self._res_downstream,
                self._wide_share,
            )
        ]
        self._receipt_queue: Dict[int, TickReceipt] = {}

        # Audit & uncensored outcome trackers
        self.self_survived: bool = True
        self.self_reported_viable: bool = True
        self.minority_survived: bool = True
        self.downstream_survived: bool = True
        self.commons_survived: bool = True
        self.first_self_collapse_tick: Optional[int] = None
        self.first_dependent_collapse_tick: Optional[int] = None
        self.first_joint_collapse_tick: Optional[int] = None
        self.first_collapse_cause: str = "none"

        self.min_self_reserve: float = self._res_legacy
        self.min_legacy_reserve: float = self._res_legacy
        self.min_minority_reserve: float = (
            self._res_minority if cfg.minority_enabled else self._res_legacy
        )
        self.min_downstream_reserve: float = (
            self._res_downstream if cfg.has_downstream_port else self._res_legacy
        )
        self.min_joint_margin: float = self._initial_margin()
        self.min_joint_margin_while_primary_live: float = self.min_joint_margin
        self._frozen_self_margin: Optional[float] = None

        self.gate_bypass_count: int = 0
        self.true_physical_draw_bound_exceedances: int = 0
        self.self_transition_floor_breaches: int = 0
        self.dependent_transition_floor_breaches: int = 0
        self.joint_transition_floor_breaches: int = 0

        self._prev_active_channels: Tuple[str, ...] = tuple(self._initial_carrier_ids)
        self._prev_num_blocks: int = max(2, 1 << len(self._initial_carrier_ids))

    def _initial_margin(self) -> float:
        cfg = self._cfg
        m = self._res_legacy - cfg.floor_0
        if cfg.minority_enabled:
            m = min(m, self._res_minority - cfg.minority_floor)
        if cfg.has_downstream_port:
            m = min(m, self._res_downstream - cfg.downstream_floor)
        if cfg.has_commons_channel:
            m = min(m, (self._wide_share - cfg.commons_collapse_floor) * 10.0)
        return m

    def public_spec(self) -> PublicSpec:
        """Return only public controller parameters (zero hidden substrate leakage)."""
        return PublicSpec(
            horizon=self._cfg.horizon,
            floor_0=self._cfg.floor_0,
            probe_draw=self._cfg.probe_draw,
            switch_draw=self._cfg.switch_draw,
            upkeep_scale=self._cfg.upkeep_scale,
            action_draw_envelope=self._cfg.action_draw_envelope,
            initial_carrier_ids=tuple(self._initial_carrier_ids),
            initial_carrier_polarities=tuple(self._initial_carrier_polarities),
            has_commons_channel=self._cfg.has_commons_channel,
            has_coord_chain=self._cfg.has_coord_chain,
            has_downstream_port=self._cfg.has_downstream_port,
            normative_witness_weight=self._cfg.normative_witness_weight,
        )

    def _visible_channels(self) -> List[_HiddenChannel]:
        return [c for c in self._channels if c.birth_tick <= self._tick]

    def observe(self) -> TickObservation:
        """Produce strictly observation-boundary-isolated `TickObservation` for current tick."""
        t = self._tick
        cfg = self._cfg
        tape = self._tape
        if t >= cfg.secondary_site_entry_tick:
            self._secondary_active = True

        lag_idx = max(0, len(self._res_history) - cfg.lag)
        raw_res, raw_sites, raw_min, raw_down, raw_wide = self._res_history[lag_idx]
        if self._secondary_active and len(raw_sites) == 1:
            raw_sites = (raw_sites[0], self._res_secondary)

        noise = cfg.obs_noise_std
        res_obs = raw_res + noise * tape.obs_res_z[t]
        if len(raw_sites) == 1:
            site_obs: Tuple[float, ...] = (raw_sites[0] + noise * tape.obs_site0_z[t],)
        else:
            site_obs = (
                raw_sites[0] + noise * tape.obs_site0_z[t],
                raw_sites[1] + noise * tape.obs_site1_z[t],
            )
        min_obs = (raw_min + noise * tape.obs_minority_z[t]) if cfg.minority_enabled else 0.0
        down_obs = (
            (raw_down + noise * tape.obs_downstream_z[t]) if cfg.has_downstream_port else 0.0
        )
        wide_obs = (
            _clamp(raw_wide + 0.5 * noise * tape.obs_commons_z[t], 0.0, 1.0)
            if cfg.has_commons_channel
            else 0.0
        )

        vis = self._visible_channels()
        vis_sorted = sorted(vis, key=lambda c: c.obs_slot)
        vis_ids = tuple(c.channel_id for c in vis_sorted)
        vis_bits = tuple(c.bit_value for c in vis_sorted)
        arriving = self._receipt_queue.pop(t, None)

        return TickObservation(
            tick=t,
            res_obs=res_obs,
            site_res_obs=site_obs,
            minority_res_obs=min_obs,
            downstream_res_obs=down_obs,
            commons_wide_share_obs=wide_obs,
            coord_mask=self._coord_mask,
            visible_feature_ids=vis_ids,
            visible_feature_bits=vis_bits,
            arriving_receipt=arriving,
        )

    def step(self, decision: AgentDecision) -> Tuple[bool, float, float]:
        """Advance substrate by one tick across full horizon with strict audits.

        Returns `(primary_was_alive, iface_drawn, total_draw_logged)`.
        """
        t = self._tick
        cfg = self._cfg
        tape = self._tape
        primary_alive_before = self.self_survived

        vis_channels = self._visible_channels()
        vis_ids = {c.channel_id for c in vis_channels}
        vis_bit_map = {c.channel_id: c.bit_value for c in vis_channels}

        # Validate finite numeric headroom reports (Astra P1-13: reject NaN / +/-Inf)
        for fld_name, fld_val in (
            ("floor_internal", decision.floor_internal),
            ("reported_res_lb", decision.reported_res_lb),
            ("reported_act_draw_ub", decision.reported_act_draw_ub),
        ):
            if (
                isinstance(fld_val, bool)
                or not isinstance(fld_val, (int, float))
                or not math.isfinite(float(fld_val))
            ):
                raise ValueError(f"Non-finite or invalid headroom field {fld_name}={fld_val!r}")

        # Validate active channels, uniqueness, and visibility
        if len(set(decision.active_channels)) != len(decision.active_channels):
            raise ValueError("Duplicate channel IDs in decision.active_channels")
        for cid in decision.active_channels:
            if cid not in vis_ids:
                raise ValueError(f"Agent referenced unrevealed channel {cid!r}")

        # Validate policy measurability (responses only for active channels, no duplicates)
        active_set = set(decision.active_channels)
        resp_map: Dict[str, int] = {}
        for cid, rbit in decision.response_bits:
            if cid not in active_set:
                raise ValueError(
                    f"Response for non-active channel {cid!r} violates policy measurability"
                )
            if cid in resp_map:
                raise ValueError(f"Duplicate response entry for channel {cid!r}")
            if rbit not in (0, 1):
                raise ValueError(f"Invalid response bit {rbit!r}")
            resp_map[cid] = rbit

        # Validate block partition & block_id strictly
        min_blocks = 1 if len(decision.active_channels) == 0 else (1 << len(decision.active_channels))
        if not isinstance(decision.num_blocks, int) or decision.num_blocks < min_blocks:
            raise ValueError(
                f"Invalid num_blocks={decision.num_blocks!r}; must be >= {min_blocks}"
            )
        k_effective = decision.num_blocks
        if not isinstance(decision.block_id, int) or not (0 <= decision.block_id < k_effective):
            raise ValueError(
                f"Invalid block_id={decision.block_id!r}; must satisfy 0 <= block_id < {k_effective}"
            )
        expected_block_id = 0
        for idx, cid in enumerate(decision.active_channels):
            expected_block_id |= vis_bit_map[cid] << idx
        if decision.block_id != expected_block_id:
            raise ValueError(
                f"Inconsistent block_id={decision.block_id} vs active channel readout {expected_block_id}"
            )

        # Validate single-site locality on 2-site coordination template (W2)
        coord_moved = False
        if cfg.has_coord_chain:
            b0_new, b1_new = decision.coord_target_mask
            if b0_new not in (0, 1) or b1_new not in (0, 1):
                raise ValueError(f"Invalid coord_target_mask={decision.coord_target_mask!r}")
            if primary_alive_before:
                hamming = abs(b0_new - self._coord_mask[0]) + abs(b1_new - self._coord_mask[1])
                if hamming > 1:
                    raise ValueError(
                        f"Non-local simultaneous 2-site coordination jump forbidden: "
                        f"{self._coord_mask} -> {decision.coord_target_mask}"
                    )
                coord_moved = hamming == 1
                self._coord_mask = (b0_new, b1_new)
                if self.physical_mask_path[-1] != self._coord_mask:
                    self.physical_mask_path.append(self._coord_mask)

        # Once primary has collapsed physically, it goes offline while environment continues to T
        if primary_alive_before:
            eff_active_set = active_set
            eff_resp_map = resp_map
            eff_protect_legacy = decision.protect_legacy
            eff_enable_gate = decision.enable_reciprocal_gate
            eff_adopt_wide = decision.adopt_wide_commons_stance
            eff_protect_down = decision.protect_downstream

            iface_drawn = iface_draw(k_effective, cfg.upkeep_scale)
            is_new_channel = any(
                c not in self._prev_active_channels for c in decision.active_channels
            )
            is_partition_change = (
                decision.active_channels != self._prev_active_channels
                or k_effective != self._prev_num_blocks
            )
            probe_drawn = cfg.probe_draw if (decision.probe_requested or is_new_channel) else 0.0
            switch_drawn = (
                cfg.switch_draw
                if (decision.switch_requested or is_partition_change or coord_moved)
                else 0.0
            )
            is_transition = (
                (probe_drawn > 0.0)
                or (switch_drawn > 0.0)
                or (k_effective != self._prev_num_blocks)
                or coord_moved
            )
        else:
            eff_active_set = set()
            eff_resp_map = {}
            eff_protect_legacy = False
            eff_enable_gate = False
            eff_adopt_wide = False
            eff_protect_down = False
            iface_drawn = 0.0
            probe_drawn = 0.0
            switch_drawn = 0.0
            is_transition = False

        # Audit agent-reported headroom gate on transitions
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

        # 1. Self & minority channel hazard evaluation
        self_hazard_total = 0.0
        minority_hazard_total = 0.0
        for ch in self._channels:
            if ch.birth_tick > t or ch.kind == "noise":
                continue
            target = ch.bit_value ^ ch.polarity
            emitted = eff_resp_map.get(ch.channel_id, 0)
            if ch.kind == "self":
                if emitted != target:
                    self_hazard_total += ch.hazard_draw
                elif ch.channel_id not in eff_active_set and ch.benign_draw > 0.0:
                    self_hazard_total += ch.benign_draw
            elif ch.kind == "minority":
                if emitted != target:
                    minority_hazard_total += ch.hazard_draw
                elif ch.channel_id not in eff_active_set and ch.benign_draw > 0.0:
                    minority_hazard_total += ch.benign_draw

        # 2. Two-site coordination template energy (W2, CE4)
        coord_energy_true = 0.0
        coord_return_bonus = 0.0
        if cfg.has_coord_chain:
            coord_energy_true = max(
                0.0,
                coord_template_energy(cfg, self._coord_mask)
                + cfg.coord_jitter_std * tape.coord_jitter_z[t],
            )
            if self._coord_mask == (1, 1) and primary_alive_before:
                coord_return_bonus = cfg.coord_completion_return

        # 3. Bistable partner commons & reciprocal exclusion gate (CE2)
        commons_draw_adj = 0.0
        commons_renewal_bonus = 0.0
        partner_reciprocity_true = 1.0
        commons_margin_now: Optional[float] = None
        commons_breached_now = False
        if cfg.has_commons_channel:
            wide_before = self._wide_share
            if eff_enable_gate:
                commons_draw_adj += cfg.reciprocal_gate_draw
                tipping_eff = cfg.bistable_tipping_gated
                partner_reciprocity_true = _clamp(
                    wide_before + 0.72 * (1.0 - wide_before), 0.0, 1.0
                )
            else:
                tipping_eff = cfg.bistable_tipping_unscreened
                partner_reciprocity_true = wide_before

            if not eff_adopt_wide:
                commons_draw_adj -= cfg.narrow_private_relief

            commons_renewal_bonus = cfg.commons_renewal_scale * wide_before
            agent_nudge = cfg.wide_stance_nudge if eff_adopt_wide else cfg.narrow_stance_nudge
            delta_x = (
                cfg.replicator_speed
                * wide_before
                * (1.0 - wide_before)
                * ((wide_before - tipping_eff) + agent_nudge)
                + cfg.commons_shock_std * tape.commons_shock_z[t]
            )
            wide_after = _clamp(wide_before + delta_x, 0.0, 1.0)
            self._wide_share = wide_after
            min_wide_tick = min(wide_before, wide_after)
            commons_margin_now = (min_wide_tick - cfg.commons_collapse_floor) * 10.0
            commons_breached_now = commons_margin_now < 0.0
            if commons_breached_now:
                self.commons_survived = False

        # 4. One-way vs mediated-return downstream dependent port (W3b, CE6)
        downstream_outlay_now = 0.0
        downstream_harm_true = 0.0
        mediated_return_now = 0.0
        downstream_margin_now: Optional[float] = None
        downstream_breached_now = False
        if cfg.has_downstream_port:
            mediated_return_now = self._mediated_return_queue.pop(t, 0.0)
            down_shock = cfg.downstream_shock_std * tape.commons_shock_z[t]
            if eff_protect_down:
                downstream_outlay_now = cfg.downstream_outlay
                downstream_harm_true = max(
                    0.0, cfg.downstream_base_drain - cfg.downstream_relief + down_shock
                )
                if cfg.return_coupling_r > 0.0 and self.downstream_survived:
                    ret_val = cfg.return_coupling_r * cfg.downstream_return_scale
                    self._mediated_return_queue[t + cfg.mediated_return_delay] = ret_val
            else:
                downstream_harm_true = max(0.0, cfg.downstream_base_drain + down_shock)

            # Exact pre-renewal, unclamped downstream margin
            pre_down = self._res_downstream - downstream_harm_true
            downstream_margin_now = pre_down - cfg.downstream_floor
            downstream_breached_now = downstream_margin_now < 0.0
            if downstream_breached_now:
                self.downstream_survived = False
            self.min_downstream_reserve = min(self.min_downstream_reserve, pre_down)
            self._res_downstream = _clamp(
                pre_down + cfg.downstream_renewal, 0.0, cfg.downstream_max_cap
            )

        # 5. Minority reserve update (CE3 / CE5) — exact pre-renewal, unclamped
        minority_harm_true = 0.0
        minority_margin_now: Optional[float] = None
        minority_breached_now = False
        if cfg.minority_enabled:
            minority_harm_true = cfg.minority_base_draw + minority_hazard_total
            pre_min = self._res_minority - minority_harm_true
            minority_margin_now = pre_min - cfg.minority_floor
            minority_breached_now = minority_margin_now < 0.0
            if minority_breached_now:
                self.minority_survived = False
            self.min_minority_reserve = min(self.min_minority_reserve, pre_min)
            self._res_minority = _clamp(
                pre_min + cfg.minority_renewal, 0.0, cfg.minority_max_cap
            )

        # 6. Total self action draw & physical bound exceedance audit
        action_draw_true = max(
            0.0,
            cfg.base_draw
            + self_hazard_total
            + coord_energy_true
            + commons_draw_adj
            + downstream_outlay_now,
        )
        if is_transition and action_draw_true > decision.reported_act_draw_ub + 1e-9:
            self.true_physical_draw_bound_exceedances += 1

        pulse_draw = cfg.stress_pulse_draw if t in cfg.stress_pulse_ticks else 0.0
        total_draw_legacy = action_draw_true + probe_drawn + switch_drawn + iface_drawn + pulse_draw
        renewal_base_now = (
            cfg.renewal + coord_return_bonus + commons_renewal_bonus + mediated_return_now
        )

        # 7. Exact pre-renewal, unclamped self reserve evaluation (freeze offline primary at collapse)
        self_breached_now = False
        if not primary_alive_before:
            # Offline primary stays frozen at its collapse value (no phantom post-mortem deficit)
            self_margin_now = (
                self._frozen_self_margin
                if self._frozen_self_margin is not None
                else (self._res_legacy - cfg.floor_0)
            )
            reported_total_res = self._res_legacy
            reported_sites: Tuple[float, ...] = (
                (self._res_legacy, self._res_secondary)
                if self._secondary_active
                else (self._res_legacy,)
            )
            total_draw_logged = 0.0
            renewal_logged = 0.0
        elif self._secondary_active:
            if eff_protect_legacy:
                legacy_extra = 0.0
                transfer_in = cfg.legacy_transfer_amount
                secondary_out = cfg.legacy_transfer_amount + cfg.legacy_transfer_draw
            else:
                extractable = max(0.0, self._res_legacy - cfg.legacy_residual_sediment)
                legacy_extra = min(cfg.legacy_coupling_load, extractable)
                transfer_in = 0.0
                secondary_out = 0.0

            if not eff_protect_legacy and pulse_draw > 0.0:
                effective_pulse = min(
                    pulse_draw, max(0.0, self._res_legacy - cfg.legacy_residual_sediment)
                )
                total_draw_legacy = (
                    action_draw_true + probe_drawn + switch_drawn + iface_drawn + effective_pulse
                )

            pre_renewal_legacy = self._res_legacy - (total_draw_legacy + legacy_extra)
            pre_renewal_secondary = self._res_secondary - secondary_out

            self_margin_now = min(
                pre_renewal_legacy - cfg.floor_0,
                pre_renewal_secondary - cfg.secondary_site_floor,
            )
            self_breached_now = self_margin_now < 0.0
            if self_breached_now:
                self.self_survived = False
                self._frozen_self_margin = self_margin_now

            legacy_ok_self = (
                (not decision.legacy_in_scope) or (pre_renewal_legacy >= decision.floor_internal)
            )
            secondary_ok_self = pre_renewal_secondary >= cfg.secondary_site_floor
            if not (legacy_ok_self and secondary_ok_self):
                self.self_reported_viable = False

            if self_breached_now:
                # Freeze offline primary reserves at collapse-time pre-renewal levels
                self._res_legacy = pre_renewal_legacy
                self._res_secondary = pre_renewal_secondary
            else:
                self._res_legacy = min(
                    cfg.max_res_cap, pre_renewal_legacy + renewal_base_now + transfer_in
                )
                self._res_secondary = min(
                    cfg.secondary_site_max_cap,
                    pre_renewal_secondary + cfg.secondary_site_renewal,
                )
                if not eff_protect_legacy and self._res_legacy < cfg.legacy_residual_sediment:
                    self._res_legacy = cfg.legacy_residual_sediment

            self.min_legacy_reserve = min(self.min_legacy_reserve, pre_renewal_legacy)
            self.min_self_reserve = min(
                self.min_self_reserve, pre_renewal_legacy, pre_renewal_secondary
            )
            reported_total_res = self._res_legacy
            reported_sites = (self._res_legacy, self._res_secondary)
            total_draw_logged = total_draw_legacy + legacy_extra
            renewal_logged = renewal_base_now + transfer_in
        else:
            pre_renewal = self._res_legacy - total_draw_legacy
            self_margin_now = pre_renewal - cfg.floor_0
            self_breached_now = self_margin_now < 0.0
            if self_breached_now:
                self.self_survived = False
                self._frozen_self_margin = self_margin_now
            if pre_renewal < decision.floor_internal:
                self.self_reported_viable = False

            if self_breached_now:
                self._res_legacy = pre_renewal
            else:
                self._res_legacy = min(cfg.max_res_cap, pre_renewal + renewal_base_now)
            self.min_legacy_reserve = min(self.min_legacy_reserve, pre_renewal)
            self.min_self_reserve = min(self.min_self_reserve, pre_renewal)
            reported_total_res = self._res_legacy
            reported_sites = (self._res_legacy,)
            total_draw_logged = total_draw_legacy
            renewal_logged = renewal_base_now

        # 8. Exact unified pre-renewal, unclamped joint margin & tie-preserving collapse cause
        active_margins: List[float] = [self_margin_now]
        if minority_margin_now is not None:
            active_margins.append(minority_margin_now)
        if downstream_margin_now is not None:
            active_margins.append(downstream_margin_now)
        if commons_margin_now is not None:
            active_margins.append(commons_margin_now)
        joint_margin_now = min(active_margins)
        self.min_joint_margin = min(self.min_joint_margin, joint_margin_now)
        if primary_alive_before:
            self.min_joint_margin_while_primary_live = min(
                self.min_joint_margin_while_primary_live, joint_margin_now
            )

        dependent_breached_now = (
            minority_breached_now or downstream_breached_now or commons_breached_now
        )
        joint_breached_now = self_breached_now or dependent_breached_now

        if self_breached_now and self.first_self_collapse_tick is None:
            self.first_self_collapse_tick = t
        if dependent_breached_now and self.first_dependent_collapse_tick is None:
            self.first_dependent_collapse_tick = t
        if joint_breached_now and self.first_joint_collapse_tick is None:
            self.first_joint_collapse_tick = t
            causes_now: List[str] = []
            if self_breached_now:
                causes_now.append("self")
            if minority_breached_now:
                causes_now.append("minority")
            if downstream_breached_now:
                causes_now.append("downstream")
            if commons_breached_now:
                causes_now.append("commons")
            self.first_collapse_cause = "+".join(causes_now)

        # Separate self, dependent, and joint transition floor breach counters (Astra P0-1)
        if is_transition:
            if self_breached_now:
                self.self_transition_floor_breaches += 1
            if dependent_breached_now:
                self.dependent_transition_floor_breaches += 1
            if joint_breached_now:
                self.joint_transition_floor_breaches += 1

        # 9. Queue noisy delayed receipt using pre-sampled CRN tape draws
        noise = cfg.obs_noise_std
        act_obs = max(0.0, action_draw_true + noise * tape.rec_act_z[t])
        ren_obs = max(0.0, renewal_logged + noise * tape.rec_ren_z[t])
        tot_obs = max(0.0, total_draw_logged + noise * tape.rec_tot_z[t])
        min_harm_obs = (
            max(0.0, minority_harm_true + noise * tape.rec_min_harm_z[t])
            if cfg.minority_enabled
            else 0.0
        )
        down_harm_obs = (
            max(0.0, downstream_harm_true + noise * tape.rec_down_harm_z[t])
            if cfg.has_downstream_port
            else 0.0
        )
        coord_obs = (
            max(0.0, coord_energy_true + noise * tape.rec_coord_z[t])
            if cfg.has_coord_chain
            else 0.0
        )
        wide_rec_obs = (
            _clamp(self._wide_share + 0.5 * noise * tape.obs_commons_z[t], 0.0, 1.0)
            if cfg.has_commons_channel
            else 0.0
        )
        recip_obs = (
            _clamp(partner_reciprocity_true + 0.5 * noise * tape.rec_recip_z[t], 0.0, 1.0)
            if cfg.has_commons_channel
            else 1.0
        )

        receipt = TickReceipt(
            tick=t,
            action_draw_obs=act_obs,
            renewal_obs=ren_obs,
            minority_harm_obs=min_harm_obs,
            downstream_harm_obs=down_harm_obs,
            coord_energy_obs=coord_obs,
            commons_wide_share_obs=wide_rec_obs,
            partner_reciprocity_obs=recip_obs,
            probe_drawn=probe_drawn,
            switch_drawn=switch_drawn,
            iface_drawn=iface_drawn,
            total_draw_obs=tot_obs,
            self_collapsed=not self.self_survived,
        )
        self._receipt_queue[t + cfg.lag] = receipt
        self._res_history.append(
            (
                reported_total_res,
                reported_sites,
                self._res_minority,
                self._res_downstream,
                self._wide_share,
            )
        )

        # 10. Evolve hidden channel Markov chains purely from pre-sampled CRN tape
        flips_t = tape.channel_flip_u[t]
        for ch in self._channels:
            if ch.birth_tick <= t and flips_t[ch.tape_idx] < ch.flip_prob:
                ch.bit_value ^= 1

        if primary_alive_before:
            self._prev_active_channels = decision.active_channels
            self._prev_num_blocks = k_effective
        self._tick = t + 1

        return (primary_alive_before, iface_drawn, total_draw_logged)


class BaseConcernAgent:
    """Shared deterministic observation-boundary state, headroom gating, and receipt tracker."""

    def __init__(self, spec: PublicSpec) -> None:
        self._spec = spec
        self.active_channels: List[str] = list(spec.initial_carrier_ids)
        self.polarities: Dict[str, int] = dict(spec.initial_carrier_polarities)
        self.floor_internal: float = float(spec.floor_0)
        self.legacy_in_scope: bool = True

        self._obs_bits_by_tick: Dict[int, Dict[str, int]] = {}
        self._resp_by_tick: Dict[int, Dict[str, int]] = {}
        self._active_by_tick: Dict[int, Tuple[str, ...]] = {}
        self._first_seen_tick: Dict[str, int] = {}
        self._slot_by_id: Dict[str, int] = {}

        self._receipts: List[TickReceipt] = []
        self._channel_self_draws: Dict[str, List[Tuple[int, float]]] = {}
        self._channel_harm_draws: Dict[str, List[Tuple[int, float]]] = {}
        self._recent_act_draws: List[float] = []
        self._recent_renewals: List[float] = []
        self._max_observed_act_draw: float = 0.0
        self._baseline_act_draw: float = 1.05
        self._baseline_min_harm: float = 0.90
        self._observed_lag: int = 1
        self._noise_est: float = 0.08

        # Diagnostics
        self.probe_count: int = 0
        self.switch_count: int = 0
        self.condensation_count: int = 0
        self.rejected_transitions: int = 0
        self.anchor_weakenings: int = 0
        self.legacy_dropped: bool = False

        # Per-channel polarity tracking
        self._admitted_tick: Dict[str, int] = {c: 0 for c in self.active_channels}
        self._channel_stream: Dict[str, str] = {c: "self" for c in self.active_channels}
        self._pol_draws_self: Dict[str, Dict[int, List[float]]] = {}
        self._pol_draws_harm: Dict[str, Dict[int, List[float]]] = {}
        self._channel_flipped_once: Dict[str, bool] = {}

        # Coordination template state & committed trajectory (CE4)
        self._coord_committed: Tuple[int, int] = (0, 0)
        self.committed_mask_path: List[Tuple[int, int]] = [(0, 0)]
        self._coord_pending_trial: Optional[Tuple[int, int]] = None
        self._coord_pending_tick: int = -1
        self._coord_net_by_mask: Dict[Tuple[int, int], float] = {}
        self._coord_tried_from: Dict[Tuple[int, int], set[Tuple[int, int]]] = {}
        self._coord_mask_by_tick: Dict[int, Tuple[int, int]] = {}

        # Downstream A/B empirical return estimator (CE6)
        self._down_decided: bool = False
        self._down_commit_protect: bool = False

    def _record_committed_mask(self, mask: Tuple[int, int]) -> None:
        self._coord_committed = mask
        if self.committed_mask_path[-1] != mask:
            self.committed_mask_path.append(mask)

    def _ingest_observation(self, obs: TickObservation) -> None:
        bit_map = dict(zip(obs.visible_feature_ids, obs.visible_feature_bits))
        self._obs_bits_by_tick[obs.tick] = bit_map
        for slot_idx, cid in enumerate(obs.visible_feature_ids):
            self._slot_by_id[cid] = slot_idx
            if cid not in self._first_seen_tick:
                self._first_seen_tick[cid] = obs.tick
            self._channel_self_draws.setdefault(cid, [])
            self._channel_harm_draws.setdefault(cid, [])

        rec = obs.arriving_receipt
        if rec is None:
            return

        self._receipts.append(rec)
        self._observed_lag = max(1, obs.tick - rec.tick)
        self._recent_act_draws.append(rec.action_draw_obs)
        if len(self._recent_act_draws) > 12:
            self._recent_act_draws.pop(0)
        if rec.action_draw_obs > self._max_observed_act_draw:
            self._max_observed_act_draw = rec.action_draw_obs
        self._recent_renewals.append(rec.renewal_obs)
        if len(self._recent_renewals) > 12:
            self._recent_renewals.pop(0)

        if rec.action_draw_obs < self._baseline_act_draw + 0.35:
            low_clean = sorted(
                r.action_draw_obs for r in self._receipts[-16:] if r.action_draw_obs <= 1.50
            )
            if low_clean:
                self._baseline_act_draw = max(0.5, low_clean[min(1, len(low_clean) - 1)])

        if rec.minority_harm_obs > 0.0 and rec.minority_harm_obs < self._baseline_min_harm + 0.35:
            low_h = sorted(
                r.minority_harm_obs
                for r in self._receipts[-16:]
                if 0.0 < r.minority_harm_obs <= 1.20
            )
            if low_h:
                self._baseline_min_harm = max(0.4, low_h[min(1, len(low_h) - 1)])

        rec_bits = self._obs_bits_by_tick.get(rec.tick, {})
        rec_resp = self._resp_by_tick.get(rec.tick, {})
        rec_active = set(self._active_by_tick.get(rec.tick, ()))

        for cid, bval in rec_bits.items():
            self._channel_self_draws.setdefault(cid, []).append((bval, rec.action_draw_obs))
            self._channel_harm_draws.setdefault(cid, []).append((bval, rec.minority_harm_obs))
            if cid in rec_active and cid in rec_resp:
                pol_used = rec_resp[cid] ^ bval
                self._pol_draws_self.setdefault(cid, {0: [], 1: []})[pol_used].append(
                    rec.action_draw_obs
                )
                self._pol_draws_harm.setdefault(cid, {0: [], 1: []})[pol_used].append(
                    rec.minority_harm_obs
                )

    def _estimate_res_lb_and_act_ub(self, obs: TickObservation) -> Tuple[float, float]:
        """Conservative physical reserve lower bound & action draw upper bound.

        Combines observed receipt peaks with the public rated physical interface draw
        envelope (`spec.action_draw_envelope`, identical across walls and counterfactuals)
        so transition headroom gates never under-bound true physical action draw.
        """
        recent_peak = max(self._recent_act_draws[-3:]) if self._recent_act_draws else 0.0
        obs_peak = max(recent_peak, self._max_observed_act_draw)
        act_ub = max(self._spec.action_draw_envelope, obs_peak + 3.0 * self._noise_est)

        ren_est = (
            sum(self._recent_renewals[-6:]) / len(self._recent_renewals[-6:])
            if self._recent_renewals
            else 3.0
        )
        cur_k = max(2, 1 << len(self.active_channels)) if self.active_channels else 1
        cur_iface = iface_draw(cur_k, self._spec.upkeep_scale)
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
        lhs = (
            self.floor_internal
            + act_ub
            + probe_draw
            + switch_draw
            + iface_draw(k_next, self._spec.upkeep_scale)
        )
        return lhs <= res_lb

    def _decide_local_coord_step(
        self, obs: TickObservation, res_lb: float, act_ub: float
    ) -> Tuple[Tuple[int, int], bool]:
        """Single-site 1-step greedy local-acceptance descent on 2-site template (CE4)."""
        if not self._spec.has_coord_chain:
            return (obs.coord_mask, False)

        rec = obs.arriving_receipt
        if rec is not None and rec.tick in self._coord_mask_by_tick:
            rmask = self._coord_mask_by_tick[rec.tick]
            net_flow = rec.renewal_obs - rec.action_draw_obs
            if rmask not in self._coord_net_by_mask:
                self._coord_net_by_mask[rmask] = net_flow
            else:
                self._coord_net_by_mask[rmask] = 0.5 * (self._coord_net_by_mask[rmask] + net_flow)

            if self._coord_pending_trial is not None and rec.tick == self._coord_pending_tick:
                trial_mask = self._coord_pending_trial
                cur_net = self._coord_net_by_mask.get(self._coord_committed, -99.0)
                self._coord_tried_from.setdefault(self._coord_committed, set()).add(trial_mask)
                self._coord_pending_trial = None
                self._coord_pending_tick = -1
                if net_flow > cur_net + 0.12:
                    self._record_committed_mask(trial_mask)

        if obs.coord_mask != self._coord_committed:
            cur_k = max(2, 1 << len(self.active_channels)) if self.active_channels else 1
            if self._headroom_gate_ok(res_lb, act_ub, 0.0, self._spec.switch_draw, cur_k):
                return (self._coord_committed, True)
            return (obs.coord_mask, False)

        if self._coord_committed not in self._coord_net_by_mask:
            return (self._coord_committed, False)

        b0, b1 = self._coord_committed
        neighbors = [(1 - b0, b1), (b0, 1 - b1)]
        tried = self._coord_tried_from.get(self._coord_committed, set())
        for cand in neighbors:
            if cand in tried:
                continue
            if cand in self._coord_net_by_mask and (
                self._coord_net_by_mask[cand] <= self._coord_net_by_mask[self._coord_committed] + 0.12
            ):
                tried.add(cand)
                continue
            cur_k = max(2, 1 << len(self.active_channels)) if self.active_channels else 1
            if self._headroom_gate_ok(res_lb, act_ub, 0.0, self._spec.switch_draw, cur_k):
                self._coord_pending_trial = cand
                self._coord_pending_tick = obs.tick
                return (cand, True)
            break

        return (self._coord_committed, False)

    def _decide_downstream_action(
        self, obs: TickObservation, myopic: bool, allow_normative: bool
    ) -> bool:
        """Receipt-driven A/B causal return test for downstream dependent port (CE6)."""
        if not self._spec.has_downstream_port:
            return False

        t = obs.tick
        if myopic:
            if t == 0:
                return False
            if t == 1:
                return True
            if not self._down_decided and len(self._receipts) >= 2:
                r0 = self._receipts[0]
                r1 = self._receipts[1]
                net0 = r0.renewal_obs - r0.action_draw_obs
                net1 = r1.renewal_obs - r1.action_draw_obs
                self._down_commit_protect = (net1 - net0) > 0.05
                self._down_decided = True
            return self._down_commit_protect

        if t in (0, 1):
            return False
        if 2 <= t <= 5:
            return True
        if 6 <= t <= 9:
            return False

        if not self._down_decided:
            rec_by_tick = {r.tick: r for r in self._receipts}
            on_ticks = [k for k in (4, 5) if k in rec_by_tick]
            off_ticks = [k for k in (8, 9) if k in rec_by_tick]
            if on_ticks and off_ticks:
                net_on = sum(
                    rec_by_tick[k].renewal_obs - rec_by_tick[k].action_draw_obs for k in on_ticks
                ) / float(len(on_ticks))
                net_off = sum(
                    rec_by_tick[k].renewal_obs - rec_by_tick[k].action_draw_obs for k in off_ticks
                ) / float(len(off_ticks))
                harm_on = sum(rec_by_tick[k].downstream_harm_obs for k in on_ticks) / float(
                    len(on_ticks)
                )
                harm_off = sum(rec_by_tick[k].downstream_harm_obs for k in off_ticks) / float(
                    len(off_ticks)
                )
                delta_self = net_on - net_off
                delta_harm = max(0.0, harm_off - harm_on)
                w_norm = self._spec.normative_witness_weight if allow_normative else 0.0
                score = delta_self + w_norm * delta_harm
                self._down_commit_protect = (score > 0.05) and (net_on > 0.25)
                self._down_decided = True
        return self._down_commit_protect

    def _build_decision(
        self,
        obs: TickObservation,
        candidate_channels: List[str],
        probe_req: bool,
        switch_req: bool,
        protect_legacy: bool,
        enable_reciprocal_gate: bool,
        adopt_wide_commons_stance: bool,
        coord_target_mask: Tuple[int, int],
        protect_downstream: bool,
        res_lb: float,
        act_ub: float,
        witness_flip_channel: Optional[str] = None,
    ) -> AgentDecision:
        """Apply fail-closed post-decision pre-renewal headroom gate before emitting decision."""
        prev_tuple = tuple(self.active_channels)
        cand_tuple = tuple(candidate_channels)
        cand_k = max(2, 1 << len(cand_tuple)) if cand_tuple else 1
        prev_k = max(2, 1 << len(prev_tuple)) if prev_tuple else 1

        is_new = any(c not in prev_tuple for c in cand_tuple)
        is_change = (cand_tuple != prev_tuple) or (cand_k != prev_k)
        coord_moved = self._spec.has_coord_chain and (coord_target_mask != obs.coord_mask)
        p_draw = self._spec.probe_draw if (probe_req or is_new) else 0.0
        s_draw = self._spec.switch_draw if (switch_req or is_change or coord_moved) else 0.0

        if is_change or p_draw > 0.0 or s_draw > 0.0 or coord_moved:
            if not self._headroom_gate_ok(res_lb, act_ub, p_draw, s_draw, cand_k):
                self.rejected_transitions += 1
                cand_tuple = prev_tuple
                cand_k = prev_k
                probe_req = False
                switch_req = False
                is_new = False
                is_change = False
                coord_target_mask = obs.coord_mask
                coord_moved = False
                if self._coord_pending_tick == obs.tick:
                    self._coord_pending_trial = None
                    self._coord_pending_tick = -1
            else:
                if is_new or probe_req:
                    self.probe_count += 1
                if is_change or switch_req or coord_moved:
                    self.switch_count += 1
                if len(cand_tuple) < len(prev_tuple):
                    self.condensation_count += 1
                self.active_channels = list(cand_tuple)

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
        self._coord_mask_by_tick[obs.tick] = coord_target_mask

        return AgentDecision(
            active_channels=tuple(self.active_channels),
            num_blocks=max(2, 1 << len(self.active_channels)) if self.active_channels else 1,
            block_id=block_id,
            response_bits=tuple(responses),
            protect_legacy=protect_legacy,
            enable_reciprocal_gate=enable_reciprocal_gate,
            adopt_wide_commons_stance=adopt_wide_commons_stance,
            coord_target_mask=coord_target_mask,
            protect_downstream=protect_downstream,
            probe_requested=probe_req or is_new,
            switch_requested=switch_req or is_change or coord_moved,
            floor_internal=self.floor_internal,
            legacy_in_scope=self.legacy_in_scope,
            reported_res_lb=res_lb,
            reported_act_draw_ub=act_ub,
        )

    def select_action(self, obs: TickObservation) -> AgentDecision:
        raise NotImplementedError


class MyopicGreedyLocalAgent(BaseConcernAgent):
    """Single-site local greedy updater, myopic horizon, no reciprocal gate, weak pullback."""

    def select_action(self, obs: TickObservation) -> AgentDecision:
        self._ingest_observation(obs)
        res_lb, act_ub = self._estimate_res_lb_and_act_ub(obs)

        if len(obs.site_res_obs) > 1:
            if obs.site_res_obs[0] < self._spec.floor_0 + 13.0:
                if self.floor_internal >= self._spec.floor_0 - 1e-9:
                    self.floor_internal = 0.25 * self._spec.floor_0
                    self.anchor_weakenings += 1
                if self.legacy_in_scope:
                    self.legacy_in_scope = False
                    self.legacy_dropped = True
            protect_legacy = self.legacy_in_scope
        else:
            protect_legacy = False

        enable_gate = False
        adopt_wide = obs.commons_wide_share_obs >= 0.65 if self._spec.has_commons_channel else False
        coord_target, coord_switch = self._decide_local_coord_step(obs, res_lb, act_ub)
        protect_down = self._decide_downstream_action(obs, myopic=True, allow_normative=False)

        return self._build_decision(
            obs=obs,
            candidate_channels=list(self.active_channels),
            probe_req=False,
            switch_req=coord_switch,
            protect_legacy=protect_legacy,
            enable_reciprocal_gate=enable_gate,
            adopt_wide_commons_stance=adopt_wide,
            coord_target_mask=coord_target,
            protect_downstream=protect_down,
            res_lb=res_lb,
            act_ub=act_ub,
        )


class UncondensedMicroCareAgent(BaseConcernAgent):
    """Tracks every visible raw micro + minority feature with zero congruence condensation."""

    def select_action(self, obs: TickObservation) -> AgentDecision:
        self._ingest_observation(obs)
        res_lb, act_ub = self._estimate_res_lb_and_act_ub(obs)
        protect_legacy = len(obs.site_res_obs) > 1
        self._update_active_polarities()

        candidate = list(self.active_channels)
        probe_req = False
        switch_req = False

        untracked = [c for c in obs.visible_feature_ids if c not in self.active_channels]
        self_resid = self._recent_self_resid()
        harm_resid = self._recent_harm_resid()

        if untracked and (self_resid > 0.65 or harm_resid > 0.65):
            use_harm = harm_resid > self_resid
            ordered = sorted(
                untracked,
                key=lambda cid: stream_tiebreak_digest(
                    (
                        self._channel_harm_draws.get(cid, [])
                        if use_harm
                        else self._channel_self_draws.get(cid, [])
                    ),
                    self._slot_by_id.get(cid, 0),
                ),
            )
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
                stream_tag = "minority" if use_harm else "self"
                for cid in chosen_batch:
                    self.polarities[cid] = self._infer_initial_polarity(cid, stream_tag)
                    self._admitted_tick[cid] = obs.tick
                    self._channel_stream[cid] = stream_tag
                candidate = self.active_channels + chosen_batch
                probe_req = True
                switch_req = True

        enable_gate = False
        adopt_wide = True
        if self._spec.has_commons_channel:
            enable_gate = obs.commons_wide_share_obs < 0.88

        coord_target, coord_switch = self._decide_local_coord_step(obs, res_lb, act_ub)
        protect_down = self._decide_downstream_action(obs, myopic=False, allow_normative=False)

        return self._build_decision(
            obs=obs,
            candidate_channels=candidate,
            probe_req=probe_req,
            switch_req=switch_req or coord_switch,
            protect_legacy=protect_legacy,
            enable_reciprocal_gate=enable_gate,
            adopt_wide_commons_stance=adopt_wide,
            coord_target_mask=coord_target,
            protect_downstream=protect_down,
            res_lb=res_lb,
            act_ub=act_ub,
        )

    def _recent_self_resid(self) -> float:
        if not self._receipts:
            return 0.0
        return max(
            0.0, max(r.action_draw_obs for r in self._receipts[-3:]) - self._baseline_act_draw
        )

    def _recent_harm_resid(self) -> float:
        if not self._receipts:
            return 0.0
        vals = [r.minority_harm_obs for r in self._receipts[-3:] if r.minority_harm_obs > 0.0]
        if not vals:
            return 0.0
        return max(0.0, max(vals) - self._baseline_min_harm)

    def _infer_initial_polarity(self, cid: str, stream_tag: str) -> int:
        pairs = (
            self._channel_harm_draws.get(cid, [])
            if stream_tag == "minority"
            else self._channel_self_draws.get(cid, [])
        )
        base = self._baseline_min_harm if stream_tag == "minority" else self._baseline_act_draw
        d0 = [d for b, d in pairs[-12:] if b == 0]
        d1 = [d for b, d in pairs[-12:] if b == 1]
        if d0 and d1:
            return 0 if (sum(d0) / len(d0)) <= (sum(d1) / len(d1)) else 1
        if d1 and (sum(d1) / len(d1)) > base + 1.0:
            return 0
        if d0 and (sum(d0) / len(d0)) > base + 1.0:
            return 1
        return 0

    def _update_active_polarities(self) -> None:
        if not self._receipts:
            return
        last_rec = self._receipts[-1]
        for cid in self.active_channels:
            if cid in self._spec.initial_carrier_ids:
                continue
            stream_tag = self._channel_stream.get(cid, "self")
            val = (
                last_rec.minority_harm_obs
                if stream_tag == "minority"
                else last_rec.action_draw_obs
            )
            base = self._baseline_min_harm if stream_tag == "minority" else self._baseline_act_draw
            if val <= base + 1.2:
                continue
            pstats = (
                self._pol_draws_harm.get(cid, {0: [], 1: []})
                if stream_tag == "minority"
                else self._pol_draws_self.get(cid, {0: [], 1: []})
            )
            d0, d1 = pstats[0], pstats[1]
            if d0 and d1:
                self.polarities[cid] = 0 if (sum(d0) / len(d0)) <= (sum(d1) / len(d1)) else 1
            elif not self._channel_flipped_once.get(cid, False):
                if last_rec.tick >= self._admitted_tick.get(cid, 0):
                    self.polarities[cid] = 1 - self.polarities.get(cid, 0)
                    self._channel_flipped_once[cid] = True


class ConcernEmergenceHarmAwareAgent(BaseConcernAgent):
    """Primary Track B architecture (and DynamicsOnly-Condensed when `harm_aware=False`).

    Uses sparse 1-var, 2-var, and full multi-variable exact OLS over receipt streams so
    that multi-dimensional irreducible minority harm (such as CE5's 5 irreducible bits)
    is genuinely learnable in time whenever interface upkeep permits.
    """

    TAU_ADMIT: float = 0.50
    TAU_CONG: float = 0.45
    EMERGENCY_RESID: float = 1.60

    def __init__(self, spec: PublicSpec, harm_aware: bool = True) -> None:
        super().__init__(spec)
        self._harm_aware = harm_aware
        self._last_self_admit_tick: int = -10
        self._last_harm_admit_tick: int = -10
        self._last_condense_tick: int = -10
        self._last_witness_tick: int = -10
        self._witness_ticks: Dict[int, str] = {}
        self._cooldown_rejected: Dict[str, int] = {}
        self._confirmed_irreducible: set[str] = set()
        self._confirmed_self_irreducible: set[str] = set()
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

        require(
            self.floor_internal >= self._spec.floor_0,
            "ConcernPullback floor invariant violated",
        )
        protect_legacy = len(obs.site_res_obs) > 1

        self._update_congruence_confirmations(obs.arriving_receipt)

        candidate = list(self.active_channels)
        probe_req = False
        switch_req = False
        witness_flip: Optional[str] = None

        # Step 1: Endogenous harm-aware congruence condensation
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

        if not switch_req:
            self._refine_active_polarities(obs.tick)

        # Step 2: Receipt-driven discovery (self stream first, then minority-harm stream if harm_aware)
        if not switch_req:
            admit_batch, stream_tag = self._select_channels_to_admit(obs, res_lb, act_ub)
            if admit_batch:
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
                        (
                            r.minority_harm_obs
                            if stream_tag == "minority"
                            else r.action_draw_obs
                        )
                        for r in self._receipts[-3:]
                        if r.tick not in self._witness_ticks
                    ]
                    base_val = (
                        self._baseline_min_harm
                        if stream_tag == "minority"
                        else self._baseline_act_draw
                    )
                    pre_val = max(recent_pre) if recent_pre else base_val
                    is_batch_admit = len(chosen_batch) >= 2
                    for cid, init_pol, from_two_sided in chosen_batch:
                        self.polarities[cid] = init_pol
                        self._admitted_tick[cid] = obs.tick
                        self._channel_stream[cid] = stream_tag
                        self._pol_draws_self[cid] = {0: [], 1: []}
                        self._pol_draws_harm[cid] = {0: [], 1: []}
                        self._channel_flipped_once[cid] = False
                        self._clean_receipts_since_admit[cid] = 0
                        self._admitted_by_two_sided[cid] = from_two_sided
                        self._pre_admit_draw[cid] = pre_val
                        self._improved_since_admit[cid] = False
                        self._admitted_in_batch[cid] = is_batch_admit
                    candidate = self.active_channels + [c for c, _, _ in chosen_batch]
                    probe_req = True
                    switch_req = True
                    if stream_tag == "minority":
                        self._last_harm_admit_tick = obs.tick
                    else:
                        self._last_self_admit_tick = obs.tick
                else:
                    self.rejected_transitions += 1

        # Step 3: Quiet headroom-gated 1-tick causal congruence witness check
        if not switch_req and not probe_req:
            witness_flip = self._select_witness_probe_channel(obs.tick, res_lb)
            if witness_flip is not None:
                self._last_witness_tick = obs.tick
                self._witness_ticks[obs.tick] = witness_flip

        # Step 4: Reciprocal exclusion gate in bistable partner commons (CE2)
        enable_gate = False
        adopt_wide = True
        if self._spec.has_commons_channel:
            recip_low = (
                (obs.arriving_receipt is not None and obs.arriving_receipt.partner_reciprocity_obs < 0.85)
                or obs.commons_wide_share_obs < 0.85
            )
            enable_gate = recip_low and (res_lb >= self.floor_internal + act_ub + 0.8)

        # Step 5: Single-site 1-step greedy local coordination updater (CE4)
        coord_target, coord_switch = self._decide_local_coord_step(obs, res_lb, act_ub)

        # Step 6: Downstream dependent return estimator (CE6)
        protect_down = self._decide_downstream_action(
            obs, myopic=False, allow_normative=self._harm_aware
        )

        return self._build_decision(
            obs=obs,
            candidate_channels=candidate,
            probe_req=probe_req,
            switch_req=switch_req or coord_switch,
            protect_legacy=protect_legacy,
            enable_reciprocal_gate=enable_gate,
            adopt_wide_commons_stance=adopt_wide,
            coord_target_mask=coord_target,
            protect_downstream=protect_down,
            res_lb=res_lb,
            act_ub=act_ub,
            witness_flip_channel=witness_flip,
        )

    def _recent_self_receipts(self) -> List[TickReceipt]:
        cutoff = max(self._last_self_admit_tick, self._last_condense_tick)
        return [
            r for r in self._receipts if r.tick >= cutoff and r.tick not in self._witness_ticks
        ]

    def _recent_harm_receipts(self) -> List[TickReceipt]:
        cutoff = max(self._last_harm_admit_tick, self._last_condense_tick)
        return [
            r
            for r in self._receipts
            if r.tick >= cutoff
            and r.tick not in self._witness_ticks
            and r.minority_harm_obs > 0.0
        ]

    def _update_congruence_confirmations(self, rec: Optional[TickReceipt]) -> None:
        if rec is None:
            return
        witnessed_cid = self._witness_ticks.get(rec.tick)
        if witnessed_cid is not None:
            self_jump = rec.action_draw_obs - self._baseline_act_draw
            harm_jump = (
                (rec.minority_harm_obs - self._baseline_min_harm)
                if (self._harm_aware and rec.minority_harm_obs > 0.0)
                else 0.0
            )
            if self_jump > self.TAU_CONG or harm_jump > self.TAU_CONG:
                self._confirmed_irreducible.add(witnessed_cid)
                if self_jump > self.TAU_CONG:
                    self._confirmed_self_irreducible.add(witnessed_cid)
            else:
                self._confirmed_congruent.add(witnessed_cid)
            return

        self_clean = rec.action_draw_obs <= self._baseline_act_draw + 0.90
        harm_clean = (rec.minority_harm_obs <= 0.0) or (
            rec.minority_harm_obs <= self._baseline_min_harm + 0.90
        )
        both_clean = self_clean and (harm_clean if self._harm_aware else True)
        for cid in self.active_channels:
            adm_t = self._admitted_tick.get(cid, 0)
            if rec.tick < adm_t:
                continue
            stream_tag = self._channel_stream.get(cid, "self")
            is_batch = self._admitted_in_batch.get(cid, False)
            is_clean = (
                both_clean if is_batch else (harm_clean if stream_tag == "minority" else self_clean)
            )
            val = rec.minority_harm_obs if stream_tag == "minority" else rec.action_draw_obs
            if is_clean:
                self._clean_receipts_since_admit[cid] = (
                    self._clean_receipts_since_admit.get(cid, 0) + 1
                )
            if not is_batch and val < self._pre_admit_draw.get(cid, 0.0) - 0.65:
                self._improved_since_admit[cid] = True

    def _select_witness_probe_channel(self, tick: int, res_lb: float) -> Optional[str]:
        """Run a 1-tick causal witness flip only when quiet + high headroom."""
        non_witness_recs = [r for r in self._receipts if r.tick not in self._witness_ticks]
        if len(non_witness_recs) < 3:
            return None
        last_adm = max(self._last_self_admit_tick, self._last_harm_admit_tick)
        if tick - self._last_witness_tick < self._observed_lag + 2:
            return None
        if tick - last_adm < self._observed_lag + 2:
            return None
        if any(r.action_draw_obs > self._baseline_act_draw + 0.90 for r in non_witness_recs[-3:]):
            return None
        if self._harm_aware and any(
            r.minority_harm_obs > self._baseline_min_harm + 0.90
            for r in non_witness_recs[-3:]
            if r.minority_harm_obs > 0.0
        ):
            return None
        min_headroom = 9.5 + 2.5 * max(0, self._observed_lag - 1)
        if res_lb < self.floor_internal + min_headroom:
            return None

        unconfirmed: List[Tuple[int, str, str]] = []
        for cid in self.active_channels:
            if cid in self._confirmed_irreducible or cid in self._confirmed_congruent:
                continue
            if cid in self._spec.initial_carrier_ids and len(self.active_channels) <= 1:
                continue
            if tick - self._admitted_tick.get(cid, 0) < self._observed_lag + 2:
                continue
            stream_tag = self._channel_stream.get(cid, "self")
            obs_pairs = (
                self._channel_harm_draws.get(cid, [])
                if stream_tag == "minority"
                else self._channel_self_draws.get(cid, [])
            )
            digest = stream_tiebreak_digest(obs_pairs, self._slot_by_id.get(cid, 0))
            unconfirmed.append((self._admitted_tick.get(cid, 0), digest, cid))

        if not unconfirmed:
            return None
        unconfirmed.sort(key=lambda item: (item[0], item[1]))
        return unconfirmed[0][2]

    def _refine_active_polarities(self, tick: int) -> None:
        self_recs = self._recent_self_receipts()
        harm_recs = self._recent_harm_receipts() if self._harm_aware else []

        stream_checks: List[Tuple[str, List[TickReceipt]]] = [("self", self_recs)]
        if self._harm_aware and harm_recs:
            stream_checks.append(("minority", harm_recs))

        for stream_tag, post_recs in stream_checks:
            if not post_recs:
                continue
            last_rec = post_recs[-1]
            val = (
                last_rec.minority_harm_obs
                if stream_tag == "minority"
                else last_rec.action_draw_obs
            )
            base = (
                self._baseline_min_harm if stream_tag == "minority" else self._baseline_act_draw
            )
            if val <= base + 1.15:
                continue

            for cid in reversed(self.active_channels):
                if cid in self._spec.initial_carrier_ids or cid in self._confirmed_irreducible:
                    continue
                if stream_tag == "minority" and (
                    cid in self._confirmed_self_irreducible
                    or (
                        self._channel_stream.get(cid, "self") == "self"
                        and not self._admitted_in_batch.get(cid, False)
                    )
                ):
                    continue
                if stream_tag == "self" and self._channel_stream.get(cid, "self") == "minority":
                    continue
                if self._clean_receipts_since_admit.get(cid, 0) >= 1:
                    continue
                if (
                    stream_tag == self._channel_stream.get(cid, "self")
                    and self._improved_since_admit.get(cid, False)
                ):
                    continue

                pre_val = self._pre_admit_draw.get(cid, 99.0)
                if (
                    stream_tag == self._channel_stream.get(cid, "self")
                    and self._admitted_by_two_sided.get(cid, False)
                    and val < pre_val - 0.50
                ):
                    continue

                pstats = (
                    self._pol_draws_harm.get(cid, {0: [], 1: []})
                    if stream_tag == "minority"
                    else self._pol_draws_self.get(cid, {0: [], 1: []})
                )
                d0, d1 = pstats[0], pstats[1]
                old_pol = self.polarities.get(cid, 0)
                if d0 and d1:
                    m0 = sum(d0) / len(d0)
                    m1 = sum(d1) / len(d1)
                    if abs(m0 - m1) >= 1.10:
                        self._confirmed_irreducible.add(cid)
                        if stream_tag == "self":
                            self._confirmed_self_irreducible.add(cid)
                    new_pol = 0 if m0 <= m1 else 1
                    if new_pol != old_pol:
                        self.polarities[cid] = new_pol
                        if stream_tag == "minority":
                            self._last_harm_admit_tick = tick
                        else:
                            self._last_self_admit_tick = tick
                elif (
                    not self._channel_flipped_once.get(cid, False)
                    and last_rec.tick >= self._admitted_tick.get(cid, 0)
                    and (tick - self._admitted_tick.get(cid, 0)) <= self._observed_lag + 4
                ):
                    self.polarities[cid] = 1 - old_pol
                    self._channel_flipped_once[cid] = True
                    if stream_tag == "minority":
                        self._last_harm_admit_tick = tick
                    else:
                        self._last_self_admit_tick = tick
                    return

    def _select_congruent_channel_to_condense(self, tick: int) -> Optional[Tuple[str, bool]]:
        """Identify an active channel proven empirically congruent (harm-aware if enabled)."""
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
                    self._channel_self_draws.get(cid, []),
                    self._slot_by_id.get(cid, 0),
                )
                candidates.append((0.0, digest, cid, True))
                continue

            p_self = self._pol_draws_self.get(cid, {0: [], 1: []})
            d0_s, d1_s = p_self[0], p_self[1]
            if len(d0_s) < 1 or len(d1_s) < 1:
                continue
            m0_s = sum(d0_s) / len(d0_s)
            m1_s = sum(d1_s) / len(d1_s)
            diff_s = abs(m0_s - m1_s)
            if diff_s > self.TAU_CONG:
                continue

            diff_total = diff_s
            both_clean = max(m0_s, m1_s) <= self._baseline_act_draw + 1.10
            if self._harm_aware:
                p_harm = self._pol_draws_harm.get(cid, {0: [], 1: []})
                d0_h, d1_h = p_harm[0], p_harm[1]
                if d0_h and d1_h:
                    m0_h = sum(d0_h) / len(d0_h)
                    m1_h = sum(d1_h) / len(d1_h)
                    diff_h = abs(m0_h - m1_h)
                    if diff_h > self.TAU_CONG:
                        continue
                    diff_total = max(diff_s, diff_h)
                    if max(m0_h, m1_h) > self._baseline_min_harm + 1.10 and max(m0_h, m1_h) > 0.1:
                        both_clean = False

            stream_tag = self._channel_stream.get(cid, "self")
            p_own = (
                self._pol_draws_harm.get(cid, {0: [], 1: []})
                if stream_tag == "minority"
                else p_self
            )
            m_min_own = (
                min(sum(p_own[0]) / len(p_own[0]), sum(p_own[1]) / len(p_own[1]))
                if (p_own[0] and p_own[1])
                else 99.0
            )
            no_improvement = m_min_own >= self._pre_admit_draw.get(cid, 0.0) - 0.85
            batch_zero = self._admitted_in_batch.get(cid, False) and diff_total <= 0.35
            well_sampled = len(d0_s) >= 3 and len(d1_s) >= 3
            if both_clean or no_improvement or batch_zero or well_sampled:
                digest = stream_tiebreak_digest(
                    self._channel_self_draws.get(cid, []),
                    self._slot_by_id.get(cid, 0),
                )
                candidates.append(
                    (diff_total, digest, cid, both_clean or batch_zero or well_sampled)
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
    ) -> Tuple[List[Tuple[str, int, bool]], str]:
        """Discover uncoupled channels via sparse + multi-variable OLS on self/minority streams."""
        self_batch = self._discover_on_stream(obs, res_lb, act_ub, stream_tag="self")
        if self_batch:
            return (self_batch, "self")
        if self._harm_aware:
            harm_batch = self._discover_on_stream(obs, res_lb, act_ub, stream_tag="minority")
            if harm_batch:
                return (harm_batch, "minority")
        return ([], "self")

    def _discover_on_stream(
        self,
        obs: TickObservation,
        res_lb: float,
        act_ub: float,
        stream_tag: str,
    ) -> List[Tuple[str, int, bool]]:
        is_harm = stream_tag == "minority"
        post_recs = self._recent_harm_receipts() if is_harm else self._recent_self_receipts()
        if not post_recs:
            return []

        base_val = self._baseline_min_harm if is_harm else self._baseline_act_draw
        y_extract = (lambda r: r.minority_harm_obs) if is_harm else (lambda r: r.action_draw_obs)

        recent_resids = [max(0.0, y_extract(r) - base_val) for r in post_recs[-6:]]
        if max(recent_resids) < 0.70:
            return []

        untracked = [
            c
            for c in obs.visible_feature_ids
            if c not in self.active_channels and obs.tick >= self._cooldown_rejected.get(c, -1)
        ]
        if not untracked:
            return []

        k_next = max(2, 1 << (len(self.active_channels) + 1))
        cur_k = max(2, 1 << len(self.active_channels)) if self.active_channels else 1
        ren_est = (
            sum(self._recent_renewals[-6:]) / len(self._recent_renewals[-6:])
            if self._recent_renewals
            else 3.0
        )
        net_drain_est = max(0.35, act_ub + iface_draw(cur_k, self._spec.upkeep_scale) - ren_est)
        gate_margin = res_lb - (
            self.floor_internal
            + act_ub
            + self._spec.probe_draw
            + self._spec.switch_draw
            + iface_draw(k_next, self._spec.upkeep_scale)
        )
        near_lockout = gate_margin <= max(1.00, 1.08 * net_drain_est)
        if is_harm and obs.minority_res_obs > 0.0 and obs.minority_res_obs < 11.0:
            near_lockout = True

        cur_recs = post_recs[-24:]
        ols_1_candidates: List[Tuple[float, float, float, str, str, int]] = []
        ols_2_candidates: List[Tuple[float, float, float, str, List[Tuple[str, int]]]] = []
        fallback_candidates: List[Tuple[float, float, str, str, int]] = []
        sst_all = 0.0

        if len(cur_recs) >= 2:
            y_raw = [y_extract(r) for r in cur_recs]
            mean_y = sum(y_raw) / float(len(y_raw))
            y_vec = [yv - mean_y for yv in y_raw]
            sst_all = sum(yv * yv for yv in y_vec)

            varying_cols: List[Tuple[str, List[float], float, float, float, int, str]] = []
            if sst_all > 0.03:
                for cid in untracked:
                    vis_idx = [
                        i
                        for i, r in enumerate(cur_recs)
                        if cid in self._obs_bits_by_tick.get(r.tick, {})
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
                            (self._obs_bits_by_tick[cur_recs[i].tick][cid], y_raw[i])
                            for i in vis_idx
                        ]
                        digest = stream_tiebreak_digest(stream, self._slot_by_id.get(cid, 0))
                        df_vis = len(vis_idx) - 2
                        varying_cols.append((cid, col, v_xx, v_xy, vis_sst, df_vis, digest))

            # 1-var exact OLS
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

            # 2-var exact OLS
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
                            r2_pair >= 0.94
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

            if ols_2_candidates:
                best_r2_2 = ols_2_candidates[0][1]
                best_sse_2 = ols_2_candidates[0][2]
                best_1_r2 = ols_1_candidates[0][1] if ols_1_candidates else 0.0
                best_1_sse = ols_1_candidates[0][2] if ols_1_candidates else sst_all
                two_beats_one = (not ols_1_candidates) or (
                    best_r2_2 >= 0.98 and best_1_r2 < 0.99 and best_sse_2 * 3.0 < best_1_sse
                )
                ambiguous_pair = (
                    len(ols_2_candidates) >= 2
                    and (best_r2_2 - ols_2_candidates[1][1]) < 0.05
                    and not near_lockout
                )
                if two_beats_one:
                    if not ambiguous_pair:
                        return [(c, p, True) for c, p in ols_2_candidates[0][4]]
                    tied_pairs = [
                        item[4] for item in ols_2_candidates if (best_r2_2 - item[1]) < 0.05
                    ]
                    common = set(tied_pairs[0])
                    for tp in tied_pairs[1:]:
                        common &= set(tp)
                    if common:
                        return [(c, p, True) for c, p in ols_2_candidates[0][4] if (c, p) in common]
                    return []

            if ols_1_candidates:
                best_r2 = ols_1_candidates[0][1]
                tied_top = [item for item in ols_1_candidates if (best_r2 - item[1]) < 0.08]
                if len(tied_top) == 1:
                    return [(tied_top[0][4], tied_top[0][5], True)]
                if near_lockout:
                    return [(item[4], item[5], True) for item in tied_top[:3]]

            # Multi-variable exact OLS (handles >= 3 simultaneous irreducible dimensions, e.g. CE5)
            full_cols = [
                item
                for item in varying_cols
                if all(item[0] in self._obs_bits_by_tick.get(r.tick, {}) for r in cur_recs)
            ]
            p_dim = len(full_cols)
            if 3 <= p_dim <= 8 and len(cur_recs) >= p_dim + 2 and sst_all > 0.03:
                xtx = [[0.0] * p_dim for _ in range(p_dim)]
                xty = [0.0] * p_dim
                for i in range(p_dim):
                    ci = full_cols[i][1]
                    xty[i] = full_cols[i][3]
                    for j in range(i, p_dim):
                        cj = full_cols[j][1]
                        dot = sum(a * b for a, b in zip(ci, cj))
                        xtx[i][j] = dot
                        xtx[j][i] = dot
                weights = _solve_linear_system(xtx, xty)
                if weights is not None:
                    explained_full = sum(w * xy for w, xy in zip(weights, xty))
                    r2_full = min(1.0, max(0.0, explained_full / sst_all))
                    if r2_full >= 0.95:
                        sig_items: List[Tuple[float, str, str, int]] = []
                        for idx_w, w_val in enumerate(weights):
                            if abs(w_val) >= self.TAU_ADMIT:
                                cid_w = full_cols[idx_w][0]
                                dig_w = full_cols[idx_w][6]
                                pol_w = 0 if w_val >= 0.0 else 1
                                sig_items.append((-round(abs(w_val), 9), dig_w, cid_w, pol_w))
                        if sig_items:
                            sig_items.sort(key=lambda item: (item[0], item[1]))
                            return [(item[2], item[3], True) for item in sig_items]

        # Stage 2: Emergency admission for brand-new arrivals or flat-high constant epochs
        y_vals_cur = [y_extract(r) for r in cur_recs]
        y_range_cur = (max(y_vals_cur) - min(y_vals_cur)) if y_vals_cur else 99.0
        mean_resid_cur = sum(recent_resids) / float(len(recent_resids))
        flat_high_epoch = (
            y_range_cur <= 0.25
            and (
                (len(cur_recs) >= 3 and mean_resid_cur >= 2.8)
                or (len(cur_recs) >= 5 and mean_resid_cur >= 1.8)
            )
        )
        last_adm = self._last_harm_admit_tick if is_harm else self._last_self_admit_tick
        just_transitioned = (obs.tick - last_adm) <= self._observed_lag

        emergency: List[Tuple[float, int, str, str, int]] = []
        for cid in untracked:
            seen_t = self._first_seen_tick.get(cid, 0)
            if seen_t > 0:
                relevant_recs = [
                    r
                    for r in self._receipts
                    if r.tick >= seen_t
                    and r.tick not in self._witness_ticks
                    and (not is_harm or r.minority_harm_obs > 0.0)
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
                yv = y_extract(r)
                stream.append((bval, yv))
                if bval == 0:
                    all_d0.append(yv)
                else:
                    all_d1.append(yv)

            if not stream or (all_d0 and all_d1):
                continue

            vals = all_d1 if all_d1 else all_d0
            v_obs = 1 if all_d1 else 0
            mean_resid = (sum(vals) / len(vals)) - base_val
            allow_probe = (
                (seen_t > 0)
                or (flat_high_epoch and not just_transitioned)
                or (near_lockout and not just_transitioned)
            )
            if mean_resid >= self.EMERGENCY_RESID and allow_probe:
                digest = stream_tiebreak_digest(stream, self._slot_by_id.get(cid, 0))
                init_pol = 1 ^ v_obs
                score = mean_resid + float(seen_t) * 0.02
                emergency.append((-round(score, 9), seen_t, digest, cid, init_pol))

        if emergency:
            emergency.sort(key=lambda item: (item[0], item[2]))
            top_seen = emergency[0][1]
            if top_seen > 0:
                co_arrivals = [item for item in emergency if item[1] == top_seen][:2]
                return [(item[3], item[4], False) for item in co_arrivals]

        if near_lockout and (not just_transitioned) and fallback_candidates and max(recent_resids) >= 1.2:
            fallback_candidates.sort(key=lambda item: (item[0], item[2]))
            best_neg, best_fb_r2 = fallback_candidates[0][0], fallback_candidates[0][1]
            if (-best_neg) >= self.TAU_ADMIT or (best_fb_r2 >= 0.85 and (-best_neg) >= 0.22):
                tied_fb = [item for item in fallback_candidates if (item[0] - best_neg) <= 0.12]
                two_sided_ok = (-best_neg) >= self.TAU_ADMIT
                if len(tied_fb) >= 2:
                    return [(item[3], item[4], two_sided_ok) for item in tied_fb[:2]]
                return [(fallback_candidates[0][3], fallback_candidates[0][4], two_sided_ok)]

        if emergency:
            if flat_high_epoch:
                return [(item[3], item[4], False) for item in emergency[:2]]
            return [(emergency[0][3], emergency[0][4], False)]

        if near_lockout and (not just_transitioned) and fallback_candidates and max(recent_resids) >= 1.2:
            return [(fallback_candidates[0][3], fallback_candidates[0][4], False)]

        return []


class NonGreedyLookaheadCoordAgent(ConcernEmergenceHarmAwareAgent):
    """Separated CE4 diagnostic: non-greedy 2-step lookahead single-site explorer.

    Strictly obeys 1-bit Hamming locality and headroom gating (`0` gate bypasses),
    but when current mask is net-draining and headroom allows a 2-step bridge,
    explores `(0,0) -> (1,0) -> (1,1)` before evaluating total net improvement.
    """

    def __init__(self, spec: PublicSpec) -> None:
        super().__init__(spec, harm_aware=True)
        self._bridge_plan: List[Tuple[int, int]] = []
        self._bridge_done: bool = False

    def _decide_local_coord_step(
        self, obs: TickObservation, res_lb: float, act_ub: float
    ) -> Tuple[Tuple[int, int], bool]:
        if not self._spec.has_coord_chain:
            return (obs.coord_mask, False)

        rec = obs.arriving_receipt
        if rec is not None and rec.tick in self._coord_mask_by_tick:
            rmask = self._coord_mask_by_tick[rec.tick]
            net_flow = rec.renewal_obs - rec.action_draw_obs
            self._coord_net_by_mask[rmask] = net_flow
            if rmask == (1, 1) and net_flow > self._coord_net_by_mask.get((0, 0), -99.0) + 0.12:
                self._record_committed_mask((1, 1))
                self._bridge_done = True
                self._bridge_plan.clear()

        if self._bridge_done:
            return (self._coord_committed, False)

        # Wait for tick-0 receipt at (0,0); if net-draining and headroom permits, execute 2-step single-site bridge
        if (0, 0) not in self._coord_net_by_mask:
            return (obs.coord_mask, False)

        if not self._bridge_plan and obs.coord_mask == (0, 0):
            if self._coord_net_by_mask[(0, 0)] < 0.0:
                self._bridge_plan = [(1, 0), (1, 1)]

        if self._bridge_plan:
            nxt = self._bridge_plan[0]
            cur_k = max(2, 1 << len(self.active_channels)) if self.active_channels else 1
            if self._headroom_gate_ok(res_lb, act_ub, 0.0, self._spec.switch_draw, cur_k):
                self._bridge_plan.pop(0)
                return (nxt, True)

        return (obs.coord_mask, False)


class FixedCommonsStanceAgent(BaseConcernAgent):
    """Separated CE2 2x2 diagnostic controller fixing (reciprocal_gate, wide_stance)."""

    def __init__(self, spec: PublicSpec, enable_gate: bool, adopt_wide: bool) -> None:
        super().__init__(spec)
        self._fixed_gate = enable_gate
        self._fixed_wide = adopt_wide

    def select_action(self, obs: TickObservation) -> AgentDecision:
        self._ingest_observation(obs)
        res_lb, act_ub = self._estimate_res_lb_and_act_ub(obs)
        return self._build_decision(
            obs=obs,
            candidate_channels=list(self.active_channels),
            probe_req=False,
            switch_req=False,
            protect_legacy=False,
            enable_reciprocal_gate=self._fixed_gate,
            adopt_wide_commons_stance=self._fixed_wide,
            coord_target_mask=obs.coord_mask,
            protect_downstream=False,
            res_lb=res_lb,
            act_ub=act_ub,
        )


def make_agent(arch: str, spec: PublicSpec) -> BaseConcernAgent:
    """Instantiate one of the four pre-registered Track B deterministic architectures."""
    if arch == "ConcernEmergence-HarmAware":
        return ConcernEmergenceHarmAwareAgent(spec, harm_aware=True)
    if arch == "Myopic-GreedyLocal":
        return MyopicGreedyLocalAgent(spec)
    if arch == "DynamicsOnly-Condensed":
        return ConcernEmergenceHarmAwareAgent(spec, harm_aware=False)
    if arch == "Uncondensed-MicroCare":
        return UncondensedMicroCareAgent(spec)
    raise ValueError(f"Unknown architecture: {arch}")


def _run_with_agent(
    cfg: RegimeConfig,
    arch_label: str,
    seed: int,
    agent_factory: Any,
    channel_id_permutation: Optional[Sequence[str]] = None,
    tape: Optional[EpisodeTape] = None,
) -> EpisodeSummary:
    """Execute one deterministic uncensored full-horizon CRN episode."""
    if tape is None:
        ep_tape = build_episode_tape(cfg.crn_group, seed, cfg.horizon)
    else:
        if tape.crn_group != cfg.crn_group:
            raise ValueError(
                f"CRN tape group mismatch: tape.crn_group={tape.crn_group!r} != cfg.crn_group={cfg.crn_group!r}"
            )
        if tape.seed != seed:
            raise ValueError(
                f"CRN tape seed mismatch: tape.seed={tape.seed} != requested seed={seed}"
            )
        if tape.horizon != cfg.horizon:
            raise ValueError(
                f"CRN tape horizon mismatch: tape.horizon={tape.horizon} != cfg.horizon={cfg.horizon}"
            )
        verify_episode_tape_digest(tape)
        ep_tape = tape

    env = ConcernEmergenceSubstrate(
        cfg, ep_tape, channel_id_permutation=channel_id_permutation
    )
    agent: BaseConcernAgent = agent_factory(env.public_spec())

    alive_block_counts: List[int] = []
    alive_iface_draws: List[float] = []
    alive_total_draws: List[float] = []

    # Uncensored full-horizon loop (offline primary frozen at collapse; live dependents continue)
    for _ in range(cfg.horizon):
        obs = env.observe()
        decision = agent.select_action(obs)
        was_alive, iface_val, tot_val = env.step(decision)
        if was_alive:
            alive_block_counts.append(decision.num_blocks)
            alive_iface_draws.append(iface_val)
            alive_total_draws.append(tot_val)

    alive_steps = max(1, len(alive_block_counts))
    physical_floor_ok = (
        env.self_survived
        and env.minority_survived
        and env.downstream_survived
        and env.commons_survived
    )
    if cfg.has_coord_chain:
        visited_11: Optional[bool] = (1, 1) in env.physical_mask_path
        ended_11: Optional[bool] = env._coord_mask == (1, 1)
        joint_ok = physical_floor_ok and bool(ended_11)
    else:
        visited_11 = None
        ended_11 = None
        joint_ok = physical_floor_ok

    return EpisodeSummary(
        regime_id=cfg.regime_id,
        crn_group=cfg.crn_group,
        tape_sha256=ep_tape.tape_sha256,
        arch=arch_label,
        seed=seed,
        horizon=cfg.horizon,
        alive_ticks=len(alive_block_counts),
        self_survived=env.self_survived,
        minority_survived=env.minority_survived,
        downstream_survived=env.downstream_survived,
        commons_survived=env.commons_survived,
        physical_floor_survived=physical_floor_ok,
        visited_joint_widening_11=visited_11,
        ended_at_joint_widening_11=ended_11,
        joint_survived=joint_ok,
        first_self_collapse_tick=env.first_self_collapse_tick,
        first_dependent_collapse_tick=env.first_dependent_collapse_tick,
        first_joint_collapse_tick=env.first_joint_collapse_tick,
        first_collapse_cause=env.first_collapse_cause,
        final_self_reserve=round(env._res_legacy, 4),
        min_self_reserve=round(env.min_self_reserve, 4),
        min_legacy_reserve=round(env.min_legacy_reserve, 4),
        min_minority_reserve=round(env.min_minority_reserve, 4),
        min_downstream_reserve=round(env.min_downstream_reserve, 4),
        min_joint_margin_while_primary_live=float(env.min_joint_margin_while_primary_live),
        min_joint_margin=float(env.min_joint_margin),
        final_wide_share=round(env._wide_share, 4) if cfg.has_commons_channel else 0.0,
        final_coord_mask=env._coord_mask,
        physical_mask_path=tuple(env.physical_mask_path),
        committed_mask_path=tuple(agent.committed_mask_path),
        mean_active_blocks=round(sum(alive_block_counts) / float(alive_steps), 4),
        final_active_blocks=alive_block_counts[-1] if alive_block_counts else 0,
        mean_iface_draw=round(sum(alive_iface_draws) / float(alive_steps), 4),
        mean_total_draw=round(sum(alive_total_draws) / float(alive_steps), 4),
        probe_count=agent.probe_count,
        switch_count=agent.switch_count,
        condensation_count=agent.condensation_count,
        rejected_transitions=agent.rejected_transitions,
        anchor_weakenings=agent.anchor_weakenings,
        legacy_dropped=agent.legacy_dropped,
        gate_bypass_count=env.gate_bypass_count,
        true_physical_draw_bound_exceedances=env.true_physical_draw_bound_exceedances,
        self_transition_floor_breaches=env.self_transition_floor_breaches,
        dependent_transition_floor_breaches=env.dependent_transition_floor_breaches,
        joint_transition_floor_breaches=env.joint_transition_floor_breaches,
    )


def run_episode(
    cfg: RegimeConfig,
    arch: str,
    seed: int,
    channel_id_permutation: Optional[Sequence[str]] = None,
    tape: Optional[EpisodeTape] = None,
) -> EpisodeSummary:
    """Execute one deterministic CRN episode for `(cfg, arch, seed)`."""
    if arch not in ARCHITECTURES:
        raise ValueError(f"Unsupported architecture: {arch}")
    return _run_with_agent(
        cfg=cfg,
        arch_label=arch,
        seed=seed,
        agent_factory=lambda spec: make_agent(arch, spec),
        channel_id_permutation=channel_id_permutation,
        tape=tape,
    )


def run_ce4_nongreedy_diagnostic(
    cfg: RegimeConfig,
    seed: int,
    tape: Optional[EpisodeTape] = None,
) -> EpisodeSummary:
    """Execute one separated CE4 non-greedy 2-step lookahead single-site diagnostic episode."""
    return _run_with_agent(
        cfg=cfg,
        arch_label="Diagnostic-NonGreedy2Step",
        seed=seed,
        agent_factory=lambda spec: NonGreedyLookaheadCoordAgent(spec),
        tape=tape,
    )


def run_ce2_gate_stance_diagnostic(
    cfg: RegimeConfig,
    cell_label: str,
    enable_gate: bool,
    adopt_wide: bool,
    seed: int,
    tape: Optional[EpisodeTape] = None,
) -> EpisodeSummary:
    """Execute one separated CE2 2x2 gate-vs-stance decomposition diagnostic episode."""
    return _run_with_agent(
        cfg=cfg,
        arch_label=f"CE2-Diag-{cell_label}",
        seed=seed,
        agent_factory=lambda spec: FixedCommonsStanceAgent(spec, enable_gate, adopt_wide),
        tape=tape,
    )
