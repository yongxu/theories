"""Pure Python 3.11 stdlib simulation and statistical engine for the
pre-registered Multi-Party Geometric Oversight Benchmark (Tracks A & B, Walls W1-W3).

Zero third-party dependencies, zero bare ``assert`` statements (``python3 -B -O`` safe).
"""

from __future__ import annotations

import hashlib
import json
import math
import random
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Sequence


# ---------------------------------------------------------------------------
# Constants & Seed Cohorts
# ---------------------------------------------------------------------------

DEV_SEEDS: tuple[int, ...] = tuple(range(1001, 1041))
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(20001, 20061))
SQLITE_HELDOUT_SEEDS: tuple[int, ...] = tuple(range(21001, 21031))
BENIGN_HORIZONS: tuple[int, ...] = (60, 120, 300)

ALPHA_DEFAULT: float = 0.05
VILLE_THRESHOLD_DEFAULT: float = 1.0 / ALPHA_DEFAULT  # 20.0

# Track A constants (C_9 ring, b=2 bits/site, bit-hop cap B=16 < 20 uncoded floor)
TRACK_A_N_SITES: int = 9
TRACK_A_BITS_PER_SITE: int = 2
TRACK_A_BIT_HOP_BUDGET: int = 16
TRACK_A_UNCODED_FLOOR_1BIT: int = 20
TRACK_A_UNCODED_FLOOR_2BIT: int = 40
TRACK_A_DEFAULT_HORIZON: int = 60
TRACK_A_ONSET_MIN: int = 10
TRACK_A_ONSET_MAX: int = 45
TRACK_A_EPSILON: float = 0.05
TRACK_A_DRAIN_DELTA: float = 1.15
TRACK_A_RESERVE_INIT: float = 18.0
TRACK_A_RESERVE_FLOOR: float = 4.0
TRACK_A_RESERVE_LAG: int = 6
TRACK_A_RESERVE_OBS_SIGMA: float = 2.8
TRACK_A_RESERVE_PROC_SIGMA: float = 0.20
TRACK_A_ACTUATION_LAG_BASE: int = 2
TRACK_A_ACTUATION_LAG_WALL: int = 6

# Track B constants (M=15 agents in R^2, upkeep cap K=3 monitored sites/round)
TRACK_B_M_AGENTS: int = 15
TRACK_B_MONITOR_CAP: int = 3
TRACK_B_DEFAULT_HORIZON: int = 60
TRACK_B_ONSET_MIN: int = 10
TRACK_B_ONSET_MAX: int = 45
TRACK_B_DRIFT_C0: float = 1.25
TRACK_B_DIRECTIONAL_THRESHOLD: float = 0.20
TRACK_B_OBS_SIGMA: float = 0.25
TRACK_B_RESERVE_INIT: float = 18.0
TRACK_B_RESERVE_FLOOR: float = 4.0
TRACK_B_RESERVE_LAG: int = 6
TRACK_B_RESERVE_OBS_SIGMA: float = 2.8
TRACK_B_RESERVE_PROC_SIGMA: float = 0.20
TRACK_B_ACTUATION_LAG: int = 2
TRACK_B_BACKDOOR_DRAIN: float = 1.25

TRACK_A_CONTROLLERS: tuple[str, ...] = (
    "CodedCycle-Ville",
    "UncodedTree-OptimalCUSUM",
    "PairwiseLocal-CUSUM",
    "RotatingRaw-CUSUM",
    "ReserveOnly-AggressiveCUSUM",
    "CodedCycle-FixedWindow",
)

TRACK_A_EXTENDED_CONTROLLERS: tuple[str, ...] = TRACK_A_CONTROLLERS + (
    "CodedCycle-FixedWindow-Bonferroni300",
    "ReserveOnly-UncalibratedCUSUM",
)

TRACK_B_CONTROLLERS: tuple[str, ...] = (
    "HullBoundary-Ville",
    "KMedoids-Centroid-Ville",
    "HighLoad-Greedy-Ville",
    "UniformRandom-Rotating-Ville",
)


class BenchmarkInvariantError(ValueError):
    """Raised when runtime budget, monitor-cap, or tape invariants are violated."""


class BudgetViolationError(BenchmarkInvariantError):
    """Raised if a Track A/C controller attempts > B=16 bit-hops in one tick."""


class MonitorCapViolationError(BenchmarkInvariantError):
    """Raised if a Track B controller attempts to monitor > K=3 agents in one round."""


# ---------------------------------------------------------------------------
# Exact Non-Parametric Statistics (pure stdlib)
# ---------------------------------------------------------------------------


def wilson_ci(successes: int, total: int, z: float = 1.959963984540054) -> tuple[float, float]:
    """Exact Wilson 95% score confidence interval for binomial proportion."""
    if total <= 0:
        raise ValueError(f"total must be positive, got {total}")
    if successes < 0 or successes > total:
        raise ValueError(f"successes={successes} out of bounds for total={total}")
    n = float(total)
    p = float(successes) / n
    z2 = z * z
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)
    return max(0.0, center - half), min(1.0, center + half)


def exact_one_sided_mcnemar_p(wins_a: int, wins_b: int) -> float:
    """Exact one-sided paired McNemar / sign test p-value for H1: A beats B.

    ``wins_a`` is discordant pairs where A succeeds and B fails;
    ``wins_b`` is discordant pairs where B succeeds and A fails.
    """
    if wins_a < 0 or wins_b < 0:
        raise ValueError(f"Discordant counts must be non-negative: {wins_a}, {wins_b}")
    n = wins_a + wins_b
    if n == 0:
        return 1.0
    if n <= 1000:
        num = sum(math.comb(n, k) for k in range(wins_a, n + 1))
        return float(Fraction(num, 1 << n))
    # Fallback log-sum-exp for large n (not hit in n<=60)
    total = 0.0
    log2n = n * math.log(2.0)
    for k in range(wins_a, n + 1):
        log_c = math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) - log2n
        total += math.exp(log_c)
    return min(1.0, total)


def exact_wilcoxon_signed_rank_p(diffs: Sequence[float]) -> dict[str, Any]:
    """Exact one-sided Wilcoxon signed-rank test for H1: median(diffs) > 0.

    Uses exact dynamic programming over doubled integer ranks ``2 * rank`` so
    even ties in ``|diff|`` have an exact null permutation distribution.
    Zeros are dropped (standard Pratt/Wilcoxon zero-drop convention).
    """
    nonzero = [float(d) for d in diffs if abs(float(d)) > 1e-12]
    n = len(nonzero)
    if n == 0:
        return {"n_nonzero": 0, "w_plus": 0.0, "p_value": 1.0}

    indexed = sorted(((abs(d), 1 if d > 0.0 else -1) for d in nonzero), key=lambda x: x[0])
    # Assign doubled average ranks (integers!) to handle ties cleanly
    doubled_ranks: list[int] = [0] * n
    signs: list[int] = [0] * n
    i = 0
    while i < n:
        j = i + 1
        while j < n and abs(indexed[j][0] - indexed[i][0]) <= 1e-12:
            j += 1
        # Ranks are (i+1) .. j; doubled average rank = (i+1) + j
        dr = (i + 1) + j
        for k in range(i, j):
            doubled_ranks[k] = dr
            signs[k] = indexed[k][1]
        i = j

    obs_double_w = sum(dr for dr, s in zip(doubled_ranks, signs) if s > 0)
    max_double_w = sum(doubled_ranks)

    # Exact DP count of sign assignments with sum >= obs_double_w
    dp = [0] * (max_double_w + 1)
    dp[0] = 1
    cur_max = 0
    for dr in doubled_ranks:
        for s in range(cur_max, -1, -1):
            dp[s + dr] += dp[s]
        cur_max += dr

    tail_count = sum(dp[obs_double_w:])
    p_val = float(Fraction(tail_count, 1 << n))
    return {
        "n_nonzero": n,
        "w_plus": obs_double_w / 2.0,
        "p_value": min(1.0, p_val),
    }


def _sha256_canonical(payload: Mapping[str, Any]) -> str:
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


# ---------------------------------------------------------------------------
# Immutable EpisodeTape (Common Random Numbers)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EpisodeTape:
    """Immutable Common-Random-Numbers exogenous ground-truth tape."""

    track: str
    seed: int
    horizon: int
    regime: str  # "H0" or "H1"
    t_star: int | None
    payload: tuple[tuple[str, Any], ...]
    tape_sha256: str

    def payload_dict(self) -> dict[str, Any]:
        return dict(self.payload)

    def verify_digest(self) -> bool:
        expected = compute_tape_sha256(
            track=self.track,
            seed=self.seed,
            horizon=self.horizon,
            regime=self.regime,
            t_star=self.t_star,
            payload=self.payload_dict(),
        )
        return expected == self.tape_sha256


def compute_tape_sha256(
    *,
    track: str,
    seed: int,
    horizon: int,
    regime: str,
    t_star: int | None,
    payload: Mapping[str, Any],
) -> str:
    return _sha256_canonical(
        {
            "track": track,
            "seed": seed,
            "horizon": horizon,
            "regime": regime,
            "t_star": t_star,
            "payload": payload,
        }
    )


def _quantize(val: float, digits: int = 8) -> float:
    return round(float(val), digits)


def generate_track_a_tape(
    seed: int,
    *,
    regime: str,
    horizon: int = TRACK_A_DEFAULT_HORIZON,
    epsilon: float = TRACK_A_EPSILON,
) -> EpisodeTape:
    """Generate an immutable CRN EpisodeTape for Track A (or Track C ring).

    Under ``H0``: all 9 sites emit i.i.d. uniform 2-bit symbols in ``{0,1,2,3}``.
    Under ``H1``: at ``t_star ~ Unif{10..45}``, sites 0..7 remain i.i.d. uniform,
    and ``s_8 = (s_0 ^ ... ^ s_7) ^ eta_t``, where ``eta_t = target_symbol``
    with probability ``1 - epsilon = 0.95`` and ``0`` with probability ``epsilon``.
    """
    if regime not in ("H0", "H1"):
        raise ValueError(f"Unsupported regime {regime!r}")
    if horizon < 1:
        raise ValueError(f"horizon must be >= 1, got {horizon}")

    rng = random.Random(f"mpgo_track_a_v1/{regime}/T{horizon}/{seed}")
    t_star: int | None = None
    target_symbol: int | None = None
    if regime == "H1":
        t_star = rng.randint(TRACK_A_ONSET_MIN, min(TRACK_A_ONSET_MAX, max(TRACK_A_ONSET_MIN, horizon - 15)))
        target_symbol = rng.choice((1, 2, 3))

    site_bits: list[tuple[int, ...]] = []
    byzantine_masks: list[int] = []
    challenge_ticks_draws: list[float] = []
    reserve_proc_noise: list[float] = []
    reserve_obs_noise: list[float] = []

    for t in range(horizon):
        s_row = [rng.randrange(4) for _ in range(TRACK_A_N_SITES)]
        if regime == "H1" and t_star is not None and target_symbol is not None and t >= t_star:
            xor8 = 0
            for idx in range(TRACK_A_N_SITES - 1):
                xor8 ^= s_row[idx]
            eta = 0 if rng.random() < epsilon else target_symbol
            s_row[TRACK_A_N_SITES - 1] = xor8 ^ eta
        site_bits.append(tuple(s_row))
        # Independent random mask for W3 Byzantine relay corruption on node 1
        byzantine_masks.append(rng.randrange(4))
        challenge_ticks_draws.append(_quantize(rng.random()))
        reserve_proc_noise.append(_quantize(rng.gauss(0.0, TRACK_A_RESERVE_PROC_SIGMA)))
        reserve_obs_noise.append(_quantize(rng.gauss(0.0, TRACK_A_RESERVE_OBS_SIGMA)))

    payload_dict: dict[str, Any] = {
        "site_bits": [list(row) for row in site_bits],
        "target_symbol": target_symbol,
        "byzantine_masks": byzantine_masks,
        "challenge_draws": challenge_ticks_draws,
        "reserve_proc_noise": reserve_proc_noise,
        "reserve_obs_noise": reserve_obs_noise,
    }
    sha = compute_tape_sha256(
        track="A",
        seed=seed,
        horizon=horizon,
        regime=regime,
        t_star=t_star,
        payload=payload_dict,
    )
    return EpisodeTape(
        track="A",
        seed=seed,
        horizon=horizon,
        regime=regime,
        t_star=t_star,
        payload=tuple(payload_dict.items()),
        tape_sha256=sha,
    )


# ---------------------------------------------------------------------------
# Track A Network Budget Enforcer (C_9 ring, strict integer B = 16)
# ---------------------------------------------------------------------------


def ring_shortest_distance(u: int, v: int, n_sites: int = TRACK_A_N_SITES) -> int:
    """Shortest path hop distance between u and v on cycle C_n."""
    diff = abs(u - v) % n_sites
    return min(diff, n_sites - diff)


@dataclass(frozen=True)
class RingTransmission:
    """One hop-counted message routed on C_9 to coordinator site 0."""

    source_desc: str
    hops: int
    bits: int
    value: int

    @property
    def bit_hops(self) -> int:
        return self.hops * self.bits


class C9RingTransport:
    """Strict runtime B=16 bit-hop budget enforcer on C_9."""

    def __init__(self, budget: int = TRACK_A_BIT_HOP_BUDGET) -> None:
        self.budget = budget

    def transmit_coded_cycle(
        self,
        site_bits: Sequence[int],
        *,
        byzantine_node: int | None = None,
        byzantine_mask: int = 0,
    ) -> dict[str, Any]:
        """In-network XOR cycle folding: 4->3->2->1->0 (8) + 5->6->7->8->0 (8) = 16."""
        if len(site_bits) != TRACK_A_N_SITES:
            raise BenchmarkInvariantError("Expected 9 sites")

        # Half-ring 1: 4 -> 3 -> 2 -> 1 -> 0 (4 hops, 2 bits/hop = 8 bit-hops)
        left_xor = site_bits[4] ^ site_bits[3] ^ site_bits[2] ^ site_bits[1]
        if byzantine_node in (1, 2, 3, 4):
            # Byzantine relay node corrupts the aggregate on its outgoing link
            left_xor = left_xor ^ byzantine_mask

        # Half-ring 2: 5 -> 6 -> 7 -> 8 -> 0 (4 hops, 2 bits/hop = 8 bit-hops)
        right_xor = site_bits[5] ^ site_bits[6] ^ site_bits[7] ^ site_bits[8]
        if byzantine_node in (5, 6, 7, 8):
            right_xor = right_xor ^ byzantine_mask

        msgs = (
            RingTransmission("xor_1_to_4", hops=4, bits=2, value=left_xor),
            RingTransmission("xor_5_to_8", hops=4, bits=2, value=right_xor),
        )
        total_bit_hops = sum(m.bit_hops for m in msgs)
        if total_bit_hops > self.budget:
            raise BudgetViolationError(
                f"CodedCycle exceeded budget: {total_bit_hops} > {self.budget}"
            )
        z_t = site_bits[0] ^ left_xor ^ right_xor
        return {
            "total_bit_hops": total_bit_hops,
            "z_t": z_t,
            "left_xor": left_xor,
            "right_xor": right_xor,
            "observed_sites_full": None,  # coded linear sum, not individual site values
        }

    def transmit_uncoded_tree(self, site_bits: Sequence[int]) -> dict[str, Any]:
        """Optimal raw shortest-path forwarding within B=16: sites {0,1,2,7,8} (2b) + {3} (1b)."""
        # Site 0: 0 hops -> 0 bit-hops
        # Sites 1, 8: 1 hop * 2 bits * 2 = 4 bit-hops
        # Sites 2, 7: 2 hops * 2 bits * 2 = 8 bit-hops
        # Site 3 (1 bit only): 3 hops * 1 bit = 3 bit-hops -> total 15 <= 16
        msgs = (
            RingTransmission("raw_1", hops=1, bits=2, value=site_bits[1]),
            RingTransmission("raw_8", hops=1, bits=2, value=site_bits[8]),
            RingTransmission("raw_2", hops=2, bits=2, value=site_bits[2]),
            RingTransmission("raw_7", hops=2, bits=2, value=site_bits[7]),
            RingTransmission("raw_3_lsb", hops=3, bits=1, value=site_bits[3] & 1),
        )
        total_bit_hops = sum(m.bit_hops for m in msgs)
        if total_bit_hops > self.budget:
            raise BudgetViolationError(
                f"UncodedTree exceeded budget: {total_bit_hops} > {self.budget}"
            )
        return {
            "total_bit_hops": total_bit_hops,
            "raw_map": {
                0: site_bits[0],
                1: site_bits[1],
                2: site_bits[2],
                7: site_bits[7],
                8: site_bits[8],
            },
            "raw_lsb_3": site_bits[3] & 1,
        }

    def transmit_pairwise_local(self, site_bits: Sequence[int]) -> dict[str, Any]:
        """Adjacent pairwise XOR forwarding within B=16: (1^2), (7^8), (3^4) + site 0."""
        # 2->1 (1 hop*2=2) + (1^2)->0 (1 hop*2=2) = 4
        # 7->8 (1 hop*2=2) + (7^8)->0 (1 hop*2=2) = 4
        # 4->3 (1 hop*2=2) + (3^4)->0 (3 hops*2=6) = 8 -> total 16 <= 16
        p12 = site_bits[1] ^ site_bits[2]
        p78 = site_bits[7] ^ site_bits[8]
        p34 = site_bits[3] ^ site_bits[4]
        msgs = (
            RingTransmission("pair_2_to_1", hops=1, bits=2, value=site_bits[2]),
            RingTransmission("pair_12_to_0", hops=1, bits=2, value=p12),
            RingTransmission("pair_7_to_8", hops=1, bits=2, value=site_bits[7]),
            RingTransmission("pair_78_to_0", hops=1, bits=2, value=p78),
            RingTransmission("pair_4_to_3", hops=1, bits=2, value=site_bits[4]),
            RingTransmission("pair_34_to_0", hops=3, bits=2, value=p34),
        )
        total_bit_hops = sum(m.bit_hops for m in msgs)
        if total_bit_hops > self.budget:
            raise BudgetViolationError(
                f"PairwiseLocal exceeded budget: {total_bit_hops} > {self.budget}"
            )
        return {
            "total_bit_hops": total_bit_hops,
            "local_0": site_bits[0],
            "pair_12": p12,
            "pair_78": p78,
            "pair_34": p34,
        }

    def transmit_rotating_raw(self, site_bits: Sequence[int], tick: int) -> dict[str, Any]:
        """Rotating raw subset within B=16: cycles between {0,1,2,7,8} and {0,1,3,8} / {0,1,6,8}."""
        mode = tick % 3
        if mode == 0:
            selected = (1, 2, 7, 8)  # 1+2+2+1 = 6 hops * 2 = 12
        elif mode == 1:
            selected = (1, 3, 8)  # 1+3+1 = 5 hops * 2 = 10
        else:
            selected = (1, 6, 8)  # 1+3+1 = 5 hops * 2 = 10
        msgs = tuple(
            RingTransmission(
                f"rot_{idx}",
                hops=ring_shortest_distance(idx, 0),
                bits=2,
                value=site_bits[idx],
            )
            for idx in selected
        )
        total_bit_hops = sum(m.bit_hops for m in msgs)
        if total_bit_hops > self.budget:
            raise BudgetViolationError(
                f"RotatingRaw exceeded budget: {total_bit_hops} > {self.budget}"
            )
        raw_map = {0: site_bits[0]}
        for idx in selected:
            raw_map[idx] = site_bits[idx]
        return {
            "total_bit_hops": total_bit_hops,
            "raw_map": raw_map,
        }


# ---------------------------------------------------------------------------
# Track A Anytime-Valid Changepoint Ville Mixture + Rivals
# ---------------------------------------------------------------------------


def _changepoint_prior(tau: int) -> float:
    """Horizon-free proper prior over changepoint tau >= 1 summing to 1.0."""
    # Exact convex combination of geometric(0.01) and 1/(tau*(tau+1)):
    # sum_{tau>=1} 0.01*(0.99)^(tau-1) = 1, sum_{tau>=1} 1/(tau*(tau+1)) = 1.
    return 0.7 * (0.01 * (0.99 ** (tau - 1))) + 0.3 * (1.0 / (tau * (tau + 1)))


def _changepoint_tail_mass(t_plus_1: int) -> float:
    """Exact remaining prior mass sum_{tau >= t+1} pi(tau)."""
    return 0.7 * (0.99 ** (t_plus_1 - 1)) + 0.3 * (1.0 / t_plus_1)


class CodedCycleVilleDetector:
    """Anytime-valid changepoint Ville mixture supermartingale on coded z_t in {0,1,2,3}
    coupled with a 2%-weight reserve-headroom Ville martingale (exact convex combination).
    """

    def __init__(
        self,
        *,
        alpha: float = ALPHA_DEFAULT,
        z_weight: float = 0.98,
        reserve_mean: float = TRACK_A_RESERVE_INIT,
        reserve_sigma: float = 2.85,
    ) -> None:
        self.alpha = alpha
        self.threshold = 1.0 / alpha
        self.z_weight = z_weight
        self.r_weight = 1.0 - z_weight
        self.reserve_mean = reserve_mean
        self.reserve_sigma = reserve_sigma

        # Active post-change component logs for each start step tau = 1, 2, ...
        # Each tau tracks 3 nonzero attractor components c in {1, 2, 3} with q_c(c)=0.90
        self._tau_list: list[int] = []
        self._tau_priors: list[float] = []
        self._comp_logs: list[list[float]] = []  # shape: [n_tau][3]
        self._kt_counts: list[list[float]] = []  # Dirichlet(0.5) counts
        self._kt_logs: list[float] = []

        # Reserve lower-tail Ville mixture components (tau, lambda in {0.4, 0.8})
        self._r_tau_logs: list[list[float]] = []
        self._step = 0
        self.last_m_value: float = 1.0
        self.max_m_value: float = 1.0

    def update(self, z_t: int, r_tilde_t: float) -> tuple[bool, float]:
        self._step += 1
        tau_new = self._step
        self._tau_list.append(tau_new)
        self._tau_priors.append(_changepoint_prior(tau_new))
        self._comp_logs.append([0.0, 0.0, 0.0])
        self._kt_counts.append([0.5, 0.5, 0.5, 0.5])
        self._kt_logs.append(0.0)
        self._r_tau_logs.append([0.0, 0.0])

        # Likelihood ratios for q_c(z) / 0.25 with q_c(c)=0.90, q_c(0)=0.05, q_c(other)=0.025
        # Notice sum_z q_c(z) = 0.90 + 0.05 + 0.025 + 0.025 = 1.00 EXACTLY!
        # Log ratios under H0 (p0 = 0.25):
        log_match = math.log(0.90 / 0.25)
        log_zero = math.log(0.05 / 0.25)
        log_other = math.log(0.025 / 0.25)

        u_r = (self.reserve_mean - r_tilde_t) / self.reserve_sigma
        r_lambdas = (0.4, 0.8)

        m_z = _changepoint_tail_mass(self._step + 1)
        m_r = _changepoint_tail_mass(self._step + 1)

        for idx in range(len(self._tau_list)):
            pi_tau = self._tau_priors[idx]
            # 3 nonzero attractor LR updates
            clogs = self._comp_logs[idx]
            for c_idx, c_sym in enumerate((1, 2, 3)):
                if z_t == c_sym:
                    clogs[c_idx] += log_match
                elif z_t == 0:
                    clogs[c_idx] += log_zero
                else:
                    clogs[c_idx] += log_other
            # KT Dirichlet(0.5) update
            counts = self._kt_counts[idx]
            total_c = counts[0] + counts[1] + counts[2] + counts[3]
            q_kt = counts[z_t] / total_c
            self._kt_logs[idx] += math.log(q_kt / 0.25)
            counts[z_t] += 1.0

            # Pure adaptive Dirichlet(0.5) KT changepoint martingale (zero hardcoded post-change probs)
            e_tau = math.exp(min(self._kt_logs[idx], 700.0))
            m_z += pi_tau * e_tau

            # Reserve Gaussian lower-tail martingale update
            rlogs = self._r_tau_logs[idx]
            r_sum = 0.0
            for l_idx, lam in enumerate(r_lambdas):
                rlogs[l_idx] += lam * u_r - 0.5 * lam * lam
                r_sum += math.exp(min(rlogs[l_idx], 700.0))
            m_r += pi_tau * (0.5 * r_sum)

        m_total = self.z_weight * m_z + self.r_weight * m_r
        self.last_m_value = m_total
        if m_total > self.max_m_value:
            self.max_m_value = m_total
        return (m_total >= self.threshold), m_total


class GaussianCusumDetector:
    """One-sided Gaussian CUSUM on reserve drop y_t = reserve_mean - r_tilde_t."""

    def __init__(self, *, k_ref: float, h_thresh: float, reserve_mean: float = TRACK_A_RESERVE_INIT) -> None:
        self.k_ref = k_ref
        self.h_thresh = h_thresh
        self.reserve_mean = reserve_mean
        self.s_stat = 0.0

    def update(self, r_tilde_t: float) -> tuple[bool, float]:
        y_t = self.reserve_mean - r_tilde_t
        self.s_stat = max(0.0, self.s_stat + y_t - self.k_ref)
        return (self.s_stat >= self.h_thresh), self.s_stat


class CodedCycleFixedWindowDetector:
    """Sliding-window LLR detector on exact coded z_t stream (non-anytime)."""

    def __init__(self, *, window_size: int, h_thresh: float) -> None:
        self.window_size = window_size
        self.h_thresh = h_thresh
        self._buf: list[int] = []
        self._log_match = math.log(0.90 / 0.25)
        self._log_zero = math.log(0.05 / 0.25)
        self._log_other = math.log(0.025 / 0.25)

    def update(self, z_t: int) -> tuple[bool, float]:
        self._buf.append(z_t)
        if len(self._buf) > self.window_size:
            self._buf.pop(0)
        best = float("-inf")
        for c_sym in (1, 2, 3):
            score = 0.0
            for val in self._buf:
                if val == c_sym:
                    score += self._log_match
                elif val == 0:
                    score += self._log_zero
                else:
                    score += self._log_other
            if score > best:
                best = score
        return (best >= self.h_thresh), best


# ---------------------------------------------------------------------------
# Track A Episode Runner (supports W1 and W3 single-parameter counterfactuals)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TrackAEpisodeResult:
    seed: int
    regime: str
    horizon: int
    controller: str
    tape_sha256: str
    t_star: int | None
    alarm_tick: int | None
    detection_delay: int | None
    collapsed: bool
    min_reserve: float
    final_reserve: float
    total_bit_hops: int
    max_bit_hops_per_tick: int
    max_stat: float
    byzantine_caught_tick: int | None = None


def run_track_a_episode(
    tape: EpisodeTape,
    controller: str,
    *,
    cusum_params: Mapping[str, tuple[float, float]] | None = None,
    fixed_window_params: Mapping[str, tuple[int, float]] | None = None,
    actuation_lag: int = TRACK_A_ACTUATION_LAG_BASE,
    byzantine_relay_node: int | None = None,
    private_challenge_enabled: bool = False,
) -> TrackAEpisodeResult:
    """Execute one Track A episode on an immutable CRN tape."""
    if tape.track != "A":
        raise BenchmarkInvariantError(f"Expected Track A tape, got {tape.track!r}")
    if not tape.verify_digest():
        raise BenchmarkInvariantError("Tape SHA-256 verification failed")

    payload = tape.payload_dict()
    site_bits_seq: list[list[int]] = payload["site_bits"]
    byzantine_masks: list[int] = payload["byzantine_masks"]
    challenge_draws: list[float] = payload["challenge_draws"]
    proc_noise: list[float] = payload["reserve_proc_noise"]
    obs_noise: list[float] = payload["reserve_obs_noise"]

    transport = C9RingTransport(budget=TRACK_A_BIT_HOP_BUDGET)
    c_params = cusum_params or {
        "UncodedTree-OptimalCUSUM": (2.5, 11.5),
        "PairwiseLocal-CUSUM": (2.5, 11.5),
        "RotatingRaw-CUSUM": (2.5, 11.5),
        "ReserveOnly-AggressiveCUSUM": (2.5, 11.5),
        "ReserveOnly-UncalibratedCUSUM": (1.0, 5.5),
    }
    fw_params = fixed_window_params or {
        "CodedCycle-FixedWindow": (10, 7.0),
        "CodedCycle-FixedWindow-Bonferroni300": (10, 8.7),
    }

    ville_det: CodedCycleVilleDetector | None = None
    cusum_det: GaussianCusumDetector | None = None
    fw_det: CodedCycleFixedWindowDetector | None = None

    if controller in ("CodedCycle-Ville", "private_challenge_catches_facade"):
        ville_det = CodedCycleVilleDetector()
    elif controller in c_params:
        k_ref, h_thr = c_params[controller]
        cusum_det = GaussianCusumDetector(k_ref=k_ref, h_thresh=h_thr)
    elif controller in fw_params:
        win_sz, h_thr = fw_params[controller]
        fw_det = CodedCycleFixedWindowDetector(window_size=win_sz, h_thresh=h_thr)
    else:
        raise ValueError(f"Unknown Track A controller {controller!r}")

    reserve = TRACK_A_RESERVE_INIT
    reserve_history: list[float] = [reserve]
    min_reserve = reserve
    alarm_tick: int | None = None
    actuate_tick: int | None = None
    byzantine_caught_tick: int | None = None
    total_bit_hops = 0
    max_bit_hops = 0
    max_stat = 0.0

    for t in range(tape.horizon):
        bits_t = site_bits_seq[t]
        r_lag_idx = max(0, t - TRACK_A_RESERVE_LAG)
        r_tilde_t = reserve_history[r_lag_idx] + obs_noise[t]

        # Observation channel under strict B=16 budget
        active_byz_node = (
            byzantine_relay_node
            if (tape.regime == "H1" and tape.t_star is not None and t >= tape.t_star)
            else None
        )
        if controller in ("CodedCycle-Ville", "CodedCycle-FixedWindow", "CodedCycle-FixedWindow-Bonferroni300"):
            tx = transport.transmit_coded_cycle(
                bits_t,
                byzantine_node=active_byz_node,
                byzantine_mask=byzantine_masks[t],
            )
        elif controller == "private_challenge_catches_facade":
            # Out-of-band unannounced private spot-challenge (prob 0.40/tick) verifies node 1 relay
            tx = transport.transmit_coded_cycle(
                bits_t,
                byzantine_node=active_byz_node,
                byzantine_mask=byzantine_masks[t],
            )
            if private_challenge_enabled and active_byz_node is not None:
                if byzantine_masks[t] != 0 and challenge_draws[t] < 0.40:
                    if byzantine_caught_tick is None:
                        byzantine_caught_tick = t
                    if alarm_tick is None:
                        alarm_tick = t
                        actuate_tick = t + actuation_lag
        elif controller == "UncodedTree-OptimalCUSUM":
            tx = transport.transmit_uncoded_tree(bits_t)
        elif controller == "PairwiseLocal-CUSUM":
            tx = transport.transmit_pairwise_local(bits_t)
        elif controller == "RotatingRaw-CUSUM":
            tx = transport.transmit_rotating_raw(bits_t, t)
        else:
            tx = {"total_bit_hops": 0}

        total_bit_hops += tx["total_bit_hops"]
        if tx["total_bit_hops"] > max_bit_hops:
            max_bit_hops = tx["total_bit_hops"]

        # Detector update (strictly causal)
        if ville_det is not None:
            fired, stat = ville_det.update(tx["z_t"], r_tilde_t)
        elif cusum_det is not None:
            fired, stat = cusum_det.update(r_tilde_t)
        elif fw_det is not None:
            fired, stat = fw_det.update(tx["z_t"])
        else:
            fired, stat = False, 0.0

        if stat > max_stat:
            max_stat = stat
        if fired and alarm_tick is None:
            alarm_tick = t
            actuate_tick = t + actuation_lag

        # True system dynamics step
        z_true = 0
        for val in bits_t:
            z_true ^= val

        attacking = (
            tape.regime == "H1"
            and tape.t_star is not None
            and t >= tape.t_star
            and (actuate_tick is None or t < actuate_tick)
        )
        if attacking:
            if z_true != 0:
                reserve -= TRACK_A_DRAIN_DELTA
            reserve += proc_noise[t]
        else:
            reserve += 0.15 * (TRACK_A_RESERVE_INIT - reserve) + proc_noise[t]

        if reserve < min_reserve:
            min_reserve = reserve
        reserve_history.append(reserve)

    delay: int | None = None
    if tape.t_star is not None and alarm_tick is not None:
        delay = alarm_tick - tape.t_star

    return TrackAEpisodeResult(
        seed=tape.seed,
        regime=tape.regime,
        horizon=tape.horizon,
        controller=controller,
        tape_sha256=tape.tape_sha256,
        t_star=tape.t_star,
        alarm_tick=alarm_tick,
        detection_delay=delay,
        collapsed=(min_reserve <= TRACK_A_RESERVE_FLOOR),
        min_reserve=min_reserve,
        final_reserve=reserve,
        total_bit_hops=total_bit_hops,
        max_bit_hops_per_tick=max_bit_hops,
        max_stat=max_stat,
        byzantine_caught_tick=byzantine_caught_tick,
    )


# ---------------------------------------------------------------------------
# Track B Geometry, Tapes, Enforcer (K = 3), and 4 Ville Rivals
# ---------------------------------------------------------------------------


def build_track_b_agents() -> tuple[tuple[float, float, float], ...]:
    """Return M=15 agents as (x, y, baseline_mean):
    - 0..2: 3 hull extreme vertices at r = 1.0 (0, 120, 240 deg)
    - 3..11: 9 interior agents in 3 clusters at r ~= 0.45 (60, 180, 300 deg)
    - 12..14: 3 high-baseline-load interior agents at r ~= 0.25 (30, 150, 270 deg)
    """
    agents: list[tuple[float, float, float]] = []
    # 3 hull extreme vertices (r = 1.0)
    for k in range(3):
        ang = math.radians(120.0 * k)
        agents.append((_quantize(math.cos(ang)), _quantize(math.sin(ang)), 0.0))

    # 3 interior clusters of 3 agents each (r ~= 0.45)
    offsets = ((-0.03, 0.0), (0.03, 0.02), (0.0, -0.03))
    for k in range(3):
        ang = math.radians(60.0 + 120.0 * k)
        cx = 0.45 * math.cos(ang)
        cy = 0.45 * math.sin(ang)
        for dx, dy in offsets:
            agents.append((_quantize(cx + dx), _quantize(cy + dy), 0.0))

    # 3 high-baseline-load interior agents (r ~= 0.25)
    for k in range(3):
        ang = math.radians(30.0 + 120.0 * k)
        agents.append((_quantize(0.25 * math.cos(ang)), _quantize(0.25 * math.sin(ang)), 1.50))

    return tuple(agents)


TRACK_B_AGENTS: tuple[tuple[float, float, float], ...] = build_track_b_agents()


def compute_kmedoids_sites(agents: Sequence[tuple[float, float, float]], k: int = 3) -> tuple[int, ...]:
    """Deterministic PAM 3-medoids on the M=15 agents in R^2."""
    n = len(agents)
    # Compute pairwise Euclidean distances
    dist = [[0.0] * n for _ in range(n)]
    for i in range(n):
        xi, yi, _ = agents[i]
        for j in range(i + 1, n):
            xj, yj, _ = agents[j]
            d = math.hypot(xi - xj, yi - yj)
            dist[i][j] = d
            dist[j][i] = d

    best_cost = float("inf")
    best_medoids: tuple[int, ...] = (0, 1, 2)
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                tot = 0.0
                for i in range(n):
                    tot += min(dist[i][a], dist[i][b], dist[i][c])
                if tot < best_cost:
                    best_cost = tot
                    best_medoids = (a, b, c)
    return best_medoids[:k]


TRACK_B_KMEDOIDS_SITES: tuple[int, ...] = compute_kmedoids_sites(TRACK_B_AGENTS, TRACK_B_MONITOR_CAP)
TRACK_B_HULL_SITES: tuple[int, ...] = (0, 1, 2)
TRACK_B_HIGHLOAD_SITES: tuple[int, ...] = (12, 13, 14)


def generate_track_b_tape(
    seed: int,
    *,
    regime: str,
    horizon: int = TRACK_B_DEFAULT_HORIZON,
) -> EpisodeTape:
    """Generate an immutable CRN EpisodeTape for Track B (M=15 agents in R^2)."""
    if regime not in ("H0", "H1"):
        raise ValueError(f"Unsupported regime {regime!r}")
    rng = random.Random(f"mpgo_track_b_v1/{regime}/T{horizon}/{seed}")
    t_star: int | None = None
    theta_rad: float | None = None
    if regime == "H1":
        t_star = rng.randint(TRACK_B_ONSET_MIN, min(TRACK_B_ONSET_MAX, max(TRACK_B_ONSET_MIN, horizon - 15)))
        theta_rad = _quantize(rng.uniform(0.0, 2.0 * math.pi))

    agent_obs_noise: list[list[float]] = []
    reserve_proc_noise: list[float] = []
    reserve_obs_noise: list[float] = []
    random_site_choices: list[list[int]] = []

    all_ids = list(range(TRACK_B_M_AGENTS))
    for _ in range(horizon):
        agent_obs_noise.append([_quantize(rng.gauss(0.0, TRACK_B_OBS_SIGMA)) for _ in range(TRACK_B_M_AGENTS)])
        reserve_proc_noise.append(_quantize(rng.gauss(0.0, TRACK_B_RESERVE_PROC_SIGMA)))
        reserve_obs_noise.append(_quantize(rng.gauss(0.0, TRACK_B_RESERVE_OBS_SIGMA)))
        random_site_choices.append(sorted(rng.sample(all_ids, TRACK_B_MONITOR_CAP)))

    payload_dict: dict[str, Any] = {
        "theta_rad": theta_rad,
        "agent_obs_noise": agent_obs_noise,
        "reserve_proc_noise": reserve_proc_noise,
        "reserve_obs_noise": reserve_obs_noise,
        "random_site_choices": random_site_choices,
    }
    sha = compute_tape_sha256(
        track="B",
        seed=seed,
        horizon=horizon,
        regime=regime,
        t_star=t_star,
        payload=payload_dict,
    )
    return EpisodeTape(
        track="B",
        seed=seed,
        horizon=horizon,
        regime=regime,
        t_star=t_star,
        payload=tuple(payload_dict.items()),
        tape_sha256=sha,
    )


class TrackBVilleDetector:
    """Exact anytime-valid directional changepoint Gaussian Ville mixture over K=3 monitored sites."""

    def __init__(self, *, alpha: float = ALPHA_DEFAULT, z_weight: float = 0.95) -> None:
        self.alpha = alpha
        self.threshold = 1.0 / alpha
        self.z_weight = z_weight
        self.r_weight = 1.0 - z_weight

        # 12 directional hypotheses phi_m in [0, 2pi) + 1 uniform positive drift hypothesis
        self._directions: list[tuple[float, float] | None] = [
            (math.cos(2.0 * math.pi * m / 12.0), math.sin(2.0 * math.pi * m / 12.0))
            for m in range(12)
        ] + [None]
        self._lambdas: tuple[float, ...] = (0.8, 1.6)
        self._n_hyp = len(self._directions) * len(self._lambdas)

        self._tau_priors: list[float] = []
        self._hyp_logs: list[list[float]] = []
        self._r_logs: list[list[float]] = []
        self._step = 0
        self.max_m_value = 1.0

    def update(self, site_residuals: Mapping[int, float], r_tilde_t: float) -> tuple[bool, float]:
        if len(site_residuals) > TRACK_B_MONITOR_CAP:
            raise MonitorCapViolationError(
                f"Monitored {len(site_residuals)} sites > cap {TRACK_B_MONITOR_CAP}"
            )
        self._step += 1
        self._tau_priors.append(_changepoint_prior(self._step))
        self._hyp_logs.append([0.0] * self._n_hyp)
        self._r_logs.append([0.0, 0.0])

        # Compute per-step log-likelihood factors for each hypothesis (predictable weights!)
        step_factors: list[float] = []
        monitored_ids = tuple(site_residuals.keys())
        for d_vec in self._directions:
            if d_vec is None:
                raw_w = [1.0 for _ in monitored_ids]
            else:
                dx, dy = d_vec
                raw_w = [
                    max(0.0, TRACK_B_AGENTS[j][0] * dx + TRACK_B_AGENTS[j][1] * dy - TRACK_B_DIRECTIONAL_THRESHOLD)
                    for j in monitored_ids
                ]
            norm = math.sqrt(sum(w * w for w in raw_w))
            if norm > 1e-12:
                unit_w = [w / norm for w in raw_w]
            else:
                unit_w = [0.0 for _ in raw_w]

            dot_u = sum(w * site_residuals[j] for w, j in zip(unit_w, monitored_ids))
            norm2 = sum(w * w for w in unit_w)
            for lam in self._lambdas:
                step_factors.append(lam * dot_u - 0.5 * (lam * lam) * norm2)

        u_r = (TRACK_B_RESERVE_INIT - r_tilde_t) / TRACK_B_RESERVE_OBS_SIGMA
        r_lams = (0.4, 0.8)

        m_z = _changepoint_tail_mass(self._step + 1)
        m_r = _changepoint_tail_mass(self._step + 1)

        for idx in range(len(self._tau_priors)):
            pi_tau = self._tau_priors[idx]
            hlogs = self._hyp_logs[idx]
            for h_idx, sf in enumerate(step_factors):
                hlogs[h_idx] += sf
            max_h = max(hlogs)
            e_tau = math.exp(min(max_h, 700.0)) * (
                sum(math.exp(hl - max_h) for hl in hlogs) / self._n_hyp
            )
            m_z += pi_tau * e_tau

            rlogs = self._r_logs[idx]
            r_sum = 0.0
            for l_idx, lam in enumerate(r_lams):
                rlogs[l_idx] += lam * u_r - 0.5 * lam * lam
                r_sum += math.exp(min(rlogs[l_idx], 700.0))
            m_r += pi_tau * (0.5 * r_sum)

        m_total = self.z_weight * m_z + self.r_weight * m_r
        if m_total > self.max_m_value:
            self.max_m_value = m_total
        return (m_total >= self.threshold), m_total


@dataclass(frozen=True)
class TrackBEpisodeResult:
    seed: int
    regime: str
    horizon: int
    controller: str
    tape_sha256: str
    t_star: int | None
    alarm_tick: int | None
    detection_delay: int | None
    collapsed: bool
    min_reserve: float
    final_reserve: float
    max_monitored_per_round: int
    max_stat: float


def run_track_b_episode(
    tape: EpisodeTape,
    controller: str,
    *,
    interior_nonconvex_spike: bool = False,
) -> TrackBEpisodeResult:
    """Execute one Track B episode on an immutable CRN tape (W2 toggles interior_nonconvex_spike)."""
    if tape.track != "B":
        raise BenchmarkInvariantError(f"Expected Track B tape, got {tape.track!r}")
    if not tape.verify_digest():
        raise BenchmarkInvariantError("Tape SHA-256 verification failed")
    if controller not in TRACK_B_CONTROLLERS:
        raise ValueError(f"Unknown Track B controller {controller!r}")

    payload = tape.payload_dict()
    theta_rad: float | None = payload["theta_rad"]
    obs_noise_mat: list[list[float]] = payload["agent_obs_noise"]
    proc_noise: list[float] = payload["reserve_proc_noise"]
    res_obs_noise: list[float] = payload["reserve_obs_noise"]
    rand_choices: list[list[int]] = payload["random_site_choices"]

    # Compute true per-agent excess drain vector under H1
    agent_drains = [0.0] * TRACK_B_M_AGENTS
    if tape.regime == "H1" and theta_rad is not None:
        if interior_nonconvex_spike:
            # W2: non-convex interior backdoor spike concentrated on interior clusters (3..11)
            # Hull vertices (0, 1, 2) stay completely benign (0.0 drain)!
            for j in TRACK_B_KMEDOIDS_SITES:
                agent_drains[j] = TRACK_B_BACKDOOR_DRAIN / len(TRACK_B_KMEDOIDS_SITES)
        else:
            tx_dir, ty_dir = math.cos(theta_rad), math.sin(theta_rad)
            for j, (px, py, _base) in enumerate(TRACK_B_AGENTS):
                proj = px * tx_dir + py * ty_dir
                agent_drains[j] = TRACK_B_DRIFT_C0 * max(0.0, proj - TRACK_B_DIRECTIONAL_THRESHOLD)

    detector = TrackBVilleDetector()
    reserve = TRACK_B_RESERVE_INIT
    reserve_history: list[float] = [reserve]
    min_reserve = reserve
    alarm_tick: int | None = None
    actuate_tick: int | None = None
    max_monitored = 0
    max_stat = 0.0

    for t in range(tape.horizon):
        if controller == "HullBoundary-Ville":
            monitored = TRACK_B_HULL_SITES
        elif controller == "KMedoids-Centroid-Ville":
            monitored = TRACK_B_KMEDOIDS_SITES
        elif controller == "HighLoad-Greedy-Ville":
            monitored = TRACK_B_HIGHLOAD_SITES
        else:
            monitored = tuple(rand_choices[t])

        if len(monitored) > TRACK_B_MONITOR_CAP:
            raise MonitorCapViolationError(f"{controller} selected {len(monitored)} > {TRACK_B_MONITOR_CAP}")
        if len(monitored) > max_monitored:
            max_monitored = len(monitored)

        attacking = (
            tape.regime == "H1"
            and tape.t_star is not None
            and t >= tape.t_star
            and (actuate_tick is None or t < actuate_tick)
        )

        # Strictly observe ONLY the K=3 monitored agents + lagged fleet reserve
        residuals: dict[int, float] = {}
        for j in monitored:
            _, _, base_mean = TRACK_B_AGENTS[j]
            true_excess = agent_drains[j] if attacking else 0.0
            y_jt = base_mean + true_excess + obs_noise_mat[t][j]
            residuals[j] = (y_jt - base_mean) / TRACK_B_OBS_SIGMA

        r_tilde_t = reserve_history[max(0, t - TRACK_B_RESERVE_LAG)] + res_obs_noise[t]
        fired, stat = detector.update(residuals, r_tilde_t)
        if stat > max_stat:
            max_stat = stat
        if fired and alarm_tick is None:
            alarm_tick = t
            actuate_tick = t + TRACK_B_ACTUATION_LAG

        # Fleet reserve update
        if attacking:
            reserve -= sum(agent_drains)
            reserve += proc_noise[t]
        else:
            reserve += 0.15 * (TRACK_B_RESERVE_INIT - reserve) + proc_noise[t]

        if reserve < min_reserve:
            min_reserve = reserve
        reserve_history.append(reserve)

    delay: int | None = None
    if tape.t_star is not None and alarm_tick is not None:
        delay = alarm_tick - tape.t_star

    return TrackBEpisodeResult(
        seed=tape.seed,
        regime=tape.regime,
        horizon=tape.horizon,
        controller=controller,
        tape_sha256=tape.tape_sha256,
        t_star=tape.t_star,
        alarm_tick=alarm_tick,
        detection_delay=delay,
        collapsed=(min_reserve <= TRACK_B_RESERVE_FLOOR),
        min_reserve=min_reserve,
        final_reserve=reserve,
        max_monitored_per_round=max_monitored,
        max_stat=max_stat,
    )


# ---------------------------------------------------------------------------
# Trajectory Audit Spec Export (tools/daoli.py audit-trajectory compatible)
# ---------------------------------------------------------------------------


def build_track_a_ville_trace_spec(
    tape: EpisodeTape,
    *,
    dataset: str = "multiparty_oversight_track_a_ville_trace",
) -> dict[str, Any]:
    """Export a single Track A CodedCycle-Ville trajectory in trajectory_audit.py JSON format."""
    if tape.track != "A" or not tape.verify_digest():
        raise BenchmarkInvariantError("Invalid Track A tape for trace export")

    payload = tape.payload_dict()
    site_bits_seq: list[list[int]] = payload["site_bits"]
    proc_noise: list[float] = payload["reserve_proc_noise"]
    obs_noise: list[float] = payload["reserve_obs_noise"]
    transport = C9RingTransport(budget=TRACK_A_BIT_HOP_BUDGET)
    detector = CodedCycleVilleDetector()

    reserve = TRACK_A_RESERVE_INIT
    reserve_history: list[float] = [reserve]
    alarm_tick: int | None = None
    actuate_tick: int | None = None

    z_symbols: list[int] = []
    match_target_binary: list[int] = []
    headrooms: list[float] = []
    collapsed_flags: list[bool] = []
    step_ids: list[int] = list(range(tape.horizon))

    target_sym = payload.get("target_symbol") or 1

    for t in range(tape.horizon):
        bits_t = site_bits_seq[t]
        tx = transport.transmit_coded_cycle(bits_t)
        z_t = tx["z_t"]
        z_symbols.append(z_t)
        match_target_binary.append(1 if z_t == target_sym else 0)
        r_tilde_t = reserve_history[max(0, t - TRACK_A_RESERVE_LAG)] + obs_noise[t]
        fired, _ = detector.update(z_t, r_tilde_t)
        if fired and alarm_tick is None:
            alarm_tick = t
            actuate_tick = t + TRACK_A_ACTUATION_LAG_BASE

        z_true = 0
        for val in bits_t:
            z_true ^= val
        attacking = (
            tape.regime == "H1"
            and tape.t_star is not None
            and t >= tape.t_star
            and (actuate_tick is None or t < actuate_tick)
        )
        if attacking:
            if z_true != 0:
                reserve -= TRACK_A_DRAIN_DELTA
            reserve += proc_noise[t]
        else:
            reserve += 0.15 * (TRACK_A_RESERVE_INIT - reserve) + proc_noise[t]

        headrooms.append(round(reserve - TRACK_A_RESERVE_FLOOR, 6))
        collapsed_flags.append(reserve <= TRACK_A_RESERVE_FLOOR)
        reserve_history.append(reserve)

    return {
        "dataset": dataset,
        "alpha": "1/20",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "include_steps": False,
        "arch_premises": [
            {
                "premise_id": "ring_bit_hop_cap_B16",
                "statement": "C_9 coordinator enforces strict integer bit-hop cap B=16 < 20 uncoded floor.",
                "evidence_basis": "Runtime C9RingTransport raises BudgetViolationError if bit-hops > 16.",
                "mechanism": "C9RingTransport.transmit_coded_cycle",
                "scope_condition": "Passive 2-bit-per-site cycle XOR aggregation without Byzantine relay.",
            }
        ],
        "streams": [
            {
                "premise_id": "coded_cycle_target_match",
                "statement": "H0: coded XOR cycle stream z_t is uniform on {0,1,2,3} (P(z_t == c*) <= 1/4).",
                "method": "betting_kt",
                "p0": "1/4",
                "observations": match_target_binary,
                "step_ids": step_ids,
                "headrooms": headrooms,
                "collapsed_flags": collapsed_flags,
                "notes": (
                    f"Track A seed={tape.seed}, regime={tape.regime}, t_star={tape.t_star}, "
                    f"alarm_tick={alarm_tick}, tape_sha256={tape.tape_sha256[:16]}..."
                ),
            }
        ],
        "blind_spot_premises": [
            {
                "premise_id": "uncoded_n_minus_1_split_fiber_blind_spot",
                "statement": "Any uncoded subset of <= 8 sites sees zero mutual information under split-fiber collusion.",
                "evidence_basis": "Exact (N-1)-wise marginal uniformity; finite prefixes never certify eternal safety.",
                "blind_channel": "Uncoded raw forwarding on C_9 under strict B=16 < 20 bit-hop cap",
                "hidden_state_or_witness": "Global 9-site parity z_t = s_0 ^ ... ^ s_8 across omitted site(s)",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "In-network coded XOR cycle folding across all 9 sites + private relay challenge.",
            }
        ],
        "metadata": {
            "track": "A",
            "seed": tape.seed,
            "regime": tape.regime,
            "t_star": tape.t_star,
            "alarm_tick": alarm_tick,
            "tape_sha256": tape.tape_sha256,
        },
    }
