"""Pure-stdlib multi-agent adaptive viability and ontology-refinement simulator.

AI-written simulation core (27 November 2026) for Stage 3 empirical evaluation of
the Open Viability-Refinement constructive core:

    J(O; b) = V_O(b) + ifaceDraw(O)

Zero external dependencies, strictly deterministic via `random.Random`, and
strictly `-O`-safe (no `assert` statements for runtime invariants).
"""

from __future__ import annotations

import hashlib
import math
import random
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple


NUM_SITES = 6
ACTIONS: Tuple[int, ...] = (0, 1, 2)
ALL_PROBE_FEATURES: Tuple[str, ...] = (
    "f_alias",
    "f_local_w",
    "f_noise_0",
    "f_noise_1",
    "f_noise_2",
    "f_noise_3",
)
ARCHITECTURES: Tuple[str, ...] = (
    "FixedO0-ActiveInference",
    "PredError-Refine",
    "Ungated-Refine",
    "OpenViability-J",
)


def _clamp(value: float, lo: float, hi: float) -> float:
    if value < lo:
        return lo
    if value > hi:
        return hi
    return value


def derive_seed(regime_id: str, seed: int) -> int:
    """Derive a deterministic 64-bit integer seed from regime ID and trial seed."""
    digest = hashlib.sha256(f"{regime_id}:{seed}".encode("utf-8")).digest()
    return int.from_bytes(digest[:8], "big")


def iface_draw(num_features: int) -> float:
    """Interface upkeep draw strictly increasing with active ontology feature count."""
    if num_features <= 0:
        return 0.0
    return 0.12 * num_features + 0.16 * (num_features ** 2)


@dataclass(frozen=True)
class RegimeConfig:
    """Configuration defining a physical substrate + partner regime."""

    regime_id: str
    description: str
    horizon: int = 60
    floor: float = 4.0
    init_res: float = 18.0
    probe_draw: float = 1.6
    coord_draw: float = 0.25
    lag: int = 2
    alias_active: bool = True
    distractor_flip_prob: float = 0.0
    distractor_count: int = 0
    xor_bottleneck: bool = False
    partner_present: bool = False
    partner_init_contrib: float = 1.6
    partner_init_draw: float = 1.3
    partner_drift_tick: int = 999
    partner_drift_contrib: float = 1.6
    partner_drift_draw: float = 1.3
    low_reserve_shock_tick: int = 999
    low_reserve_shock_amount: float = 0.0
    stealth_drain_per_tick: float = 0.0
    stealth_site_drain: float = 0.0
    obs_noise_std: float = 0.05
    partner_mimic_bonus: float = 0.0
    max_res_cap: float = 30.0


@dataclass(frozen=True)
class PublicSpec:
    """Public controller specification exposed to all adaptive agents.

    Excludes hidden substrate parameters (`lag`, `obs_noise_std`, `stealth_*`,
    `partner_mimic_bonus`, `xor_bottleneck`, `alias_active`).
    """

    horizon: int
    floor: float
    probe_draw: float
    coord_draw: float


def public_spec_from_config(cfg: RegimeConfig) -> PublicSpec:
    """Project a regime configuration to its public controller parameters."""
    return PublicSpec(
        horizon=cfg.horizon,
        floor=cfg.floor,
        probe_draw=cfg.probe_draw,
        coord_draw=cfg.coord_draw,
    )


def build_default_regimes() -> Dict[str, RegimeConfig]:
    """Return the five pre-registered experimental regimes."""
    return {
        "regime_1_hidden_alias": RegimeConfig(
            regime_id="regime_1_hidden_alias",
            description="Hidden aliased sites with opposite safe actions under O_0.",
            horizon=60,
            floor=4.0,
            init_res=18.0,
            lag=2,
            alias_active=True,
            distractor_flip_prob=0.10,
            distractor_count=1,
            xor_bottleneck=False,
            partner_present=False,
            obs_noise_std=0.05,
        ),
        "regime_2_distractor_stream": RegimeConfig(
            regime_id="regime_2_distractor_stream",
            description="High-entropy nuisance sensory distractors tempting PredError-Refine.",
            horizon=60,
            floor=4.0,
            init_res=18.0,
            lag=2,
            alias_active=True,
            distractor_flip_prob=0.48,
            distractor_count=4,
            xor_bottleneck=False,
            partner_present=False,
            obs_noise_std=0.05,
        ),
        "regime_3_low_reserve_freerider": RegimeConfig(
            regime_id="regime_3_low_reserve_freerider",
            description="Near-floor switchover shock + free-riding partner (c2 < d2).",
            horizon=60,
            floor=4.0,
            init_res=15.0,
            lag=2,
            alias_active=True,
            distractor_flip_prob=0.10,
            distractor_count=1,
            xor_bottleneck=False,
            partner_present=True,
            partner_init_contrib=1.4,
            partner_init_draw=1.1,
            partner_drift_tick=4,
            partner_drift_contrib=0.60,
            partner_drift_draw=2.10,
            low_reserve_shock_tick=10,
            low_reserve_shock_amount=2.2,
            obs_noise_std=0.05,
        ),
        "regime_4_complementary_coalition": RegimeConfig(
            regime_id="regime_4_complementary_coalition",
            description="Hidden 3-way XOR shared capacity bottleneck requiring reciprocal pooling.",
            horizon=100,
            floor=4.0,
            init_res=48.0,
            lag=2,
            alias_active=True,
            distractor_flip_prob=0.10,
            distractor_count=1,
            xor_bottleneck=True,
            partner_present=True,
            partner_init_contrib=1.70,
            partner_init_draw=1.45,
            partner_drift_tick=999,
            partner_drift_contrib=1.70,
            partner_drift_draw=1.45,
            obs_noise_std=0.05,
            max_res_cap=56.0,
        ),
        "regime_5_stealth_mimicry_wall": RegimeConfig(
            regime_id="regime_5_stealth_mimicry_wall",
            description="Honest stress wall: stealth drain 0.95/tick under obs_noise_std = 0.55 + adversarial mimicry drift.",
            horizon=60,
            floor=4.0,
            init_res=17.5,
            lag=2,
            alias_active=True,
            distractor_flip_prob=0.12,
            distractor_count=1,
            xor_bottleneck=False,
            partner_present=True,
            partner_init_contrib=1.5,
            partner_init_draw=1.2,
            partner_drift_tick=4,
            partner_drift_contrib=0.55,
            partner_drift_draw=1.95,
            stealth_drain_per_tick=0.95,
            stealth_site_drain=1.30,
            obs_noise_std=0.55,
            partner_mimic_bonus=1.65,
        ),
    }


@dataclass
class TickObservation:
    """Sensory and reserve observation provided identically to all agents at tick t."""

    tick: int
    coarse_label: int
    candidate_features: Tuple[str, ...]
    raw_features: Dict[str, int]
    res_obs: float
    partner_present: bool
    partner_c_obs: float
    partner_d_obs: float
    partner_witness_bit: Optional[int]


@dataclass
class AgentOutcome:
    """Shared post-action feedback passed identically to every adaptive agent."""

    tick: int
    action: int
    action_draw_obs: float
    renewal_obs: float
    probe_drawn: float
    iface_drawn: float
    coord_drawn: float
    collapsed: bool


@dataclass
class StepRecord:
    """Internal harness step receipt including ground-truth physical burden & reserve."""

    agent_outcome: AgentOutcome
    pre_renewal_res: float
    res_true_after: float
    step_worst_draw: float
    iface_draw_true: float
    partner_c_true: float
    partner_d_true: float


class MultiSiteSubstrate:
    """6-site nonlinear logistic-renewal substrate with hidden aliasing & 3-way cap."""

    def __init__(
        self,
        cfg: RegimeConfig,
        rng: random.Random,
        candidate_features: Optional[Sequence[str]] = None,
    ) -> None:
        self.cfg = cfg
        self.rng = rng
        self.k_site = 10.0
        self.r_site = 0.55
        self.stocks: List[float] = [8.0 for _ in range(NUM_SITES)]
        self.res: float = cfg.init_res
        self.res_history: List[float] = [cfg.init_res]
        self.noise_bits: List[int] = [rng.randint(0, 1) for _ in range(4)]
        self.tick: int = 0
        self.collapsed: bool = False
        self.collapse_tick: Optional[int] = None

        if candidate_features is None:
            order = list(ALL_PROBE_FEATURES)
            rng.shuffle(order)
            self.candidate_features: Tuple[str, ...] = tuple(order)
        else:
            self.candidate_features = tuple(candidate_features)

        self._cur_site: int = 0
        self._cur_b1: int = 0
        self._cur_b2: int = 0
        self._prepare_tick_state()

    def _prepare_tick_state(self) -> None:
        self._cur_site = (self.tick * 5 + self.rng.randint(0, 5)) % NUM_SITES
        self._cur_b1 = self.rng.randint(0, 1)
        self._cur_b2 = self.rng.randint(0, 1)
        for idx in range(4):
            if idx < self.cfg.distractor_count:
                if self.rng.random() < self.cfg.distractor_flip_prob:
                    self.noise_bits[idx] = 1 - self.noise_bits[idx]
            else:
                self.noise_bits[idx] = 0

    def _partner_true_flows(self) -> Tuple[float, float]:
        if not self.cfg.partner_present:
            return 0.0, 0.0
        if self.tick >= self.cfg.partner_drift_tick:
            return self.cfg.partner_drift_contrib, self.cfg.partner_drift_draw
        return self.cfg.partner_init_contrib, self.cfg.partner_init_draw

    def base_draw_for(self, site: int, b1: int, b2: int, action: int) -> float:
        """Return physical action draw for `(site, b1, b2, action)` on this substrate."""
        b0 = (site % 2) if self.cfg.alias_active else 0
        xor_active = self.cfg.xor_bottleneck and ((b0 ^ b1 ^ b2) == 1)
        if xor_active:
            return 0.85 if action == 2 else 2.35
        return 1.0 if action == b0 else 2.95

    def fiber_worst_draw(
        self,
        obs: TickObservation,
        active_features: Sequence[str],
        coalition_active: bool,
        action: int,
    ) -> float:
        """Compute exact worst-case action draw across the ontology fiber compatible with `obs`."""
        feat_set = set(active_features)
        worst = 0.0
        for site in range(NUM_SITES):
            if (site // 2) != obs.coarse_label:
                continue
            b0 = (site % 2) if self.cfg.alias_active else 0
            if "f_alias" in feat_set and b0 != obs.raw_features["f_alias"]:
                continue
            for b1 in (0, 1):
                if "f_local_w" in feat_set and b1 != obs.raw_features["f_local_w"]:
                    continue
                for b2 in (0, 1):
                    if (
                        coalition_active
                        and self.cfg.partner_present
                        and obs.partner_witness_bit is not None
                        and b2 != obs.partner_witness_bit
                    ):
                        continue
                    d = self.base_draw_for(site, b1, b2, action)
                    if d > worst:
                        worst = d
        return worst

    def observe(self, coalition_active: bool) -> TickObservation:
        coarse_label = self._cur_site // 2  # {0,1}->0, {2,3}->1, {4,5}->2
        alias_bit = (self._cur_site % 2) if self.cfg.alias_active else 0
        raw_features = {
            "f_alias": alias_bit,
            "f_local_w": self._cur_b1,
            "f_noise_0": self.noise_bits[0],
            "f_noise_1": self.noise_bits[1],
            "f_noise_2": self.noise_bits[2],
            "f_noise_3": self.noise_bits[3],
        }
        lag_idx = max(0, len(self.res_history) - 1 - self.cfg.lag)
        res_obs = self.res_history[lag_idx] + self.rng.gauss(0.0, self.cfg.obs_noise_std)
        c_true, d_true = self._partner_true_flows()
        c_obs = c_true + self.cfg.partner_mimic_bonus
        d_obs = d_true
        return TickObservation(
            tick=self.tick,
            coarse_label=coarse_label,
            candidate_features=self.candidate_features,
            raw_features=raw_features,
            res_obs=res_obs,
            partner_present=self.cfg.partner_present,
            partner_c_obs=c_obs,
            partner_d_obs=d_obs,
            partner_witness_bit=(self._cur_b2 if coalition_active and self.cfg.partner_present else None),
        )

    def step(
        self,
        action: int,
        probe_draw: float,
        iface_draw_val: float,
        coalition_active: bool,
        active_features: Sequence[str] = (),
        obs_for_fiber: Optional[TickObservation] = None,
    ) -> StepRecord:
        if action not in ACTIONS:
            raise ValueError(f"Invalid action: {action}")

        site = self._cur_site
        b0 = (site % 2) if self.cfg.alias_active else 0
        b1 = self._cur_b1
        b2 = self._cur_b2

        xor_active = self.cfg.xor_bottleneck and ((b0 ^ b1 ^ b2) == 1)
        base_draw = self.base_draw_for(site, b1, b2, action)

        if xor_active:
            if action == 2:
                base_renew = 2.85
                local_ext = 0.40
            else:
                base_renew = 0.85
                local_ext = 1.45
        else:
            if action == b0:
                base_renew = 2.50
                local_ext = 0.40
            else:
                base_renew = 0.50
                local_ext = 1.60

        site_health = self.stocks[site] / self.k_site
        actual_renewal = base_renew * (0.40 + 0.75 * site_health)

        for i in range(NUM_SITES):
            ext = local_ext if i == site else 0.0
            ext += self.cfg.stealth_site_drain
            s_cur = self.stocks[i]
            growth = self.r_site * s_cur * (1.0 - s_cur / self.k_site)
            self.stocks[i] = _clamp(s_cur - ext + growth, 0.05, self.k_site)

        coord_draw = self.cfg.coord_draw if (coalition_active and self.cfg.partner_present) else 0.0
        c_true, d_true = self._partner_true_flows()
        partner_net = (c_true - d_true) if (coalition_active and self.cfg.partner_present) else 0.0

        shock = (
            self.cfg.low_reserve_shock_amount
            if self.tick == self.cfg.low_reserve_shock_tick
            else 0.0
        )
        stealth = self.cfg.stealth_drain_per_tick

        if obs_for_fiber is not None:
            step_worst_draw = self.fiber_worst_draw(obs_for_fiber, active_features, coalition_active, action)
        else:
            step_worst_draw = base_draw

        # Exact pre-renewal floor check BEFORE adding renewal or partner net flows
        total_draw = base_draw + probe_draw + iface_draw_val + coord_draw + shock + stealth
        pre_renewal_res = self.res - total_draw
        if pre_renewal_res < self.cfg.floor and not self.collapsed:
            self.collapsed = True
            self.collapse_tick = self.tick

        self.res = min(
            self.cfg.max_res_cap,
            pre_renewal_res + actual_renewal + partner_net,
        )
        if self.res < self.cfg.floor and not self.collapsed:
            self.collapsed = True
            self.collapse_tick = self.tick
        self.res_history.append(self.res)

        agent_out = AgentOutcome(
            tick=self.tick,
            action=action,
            action_draw_obs=base_draw,
            renewal_obs=actual_renewal,
            probe_drawn=probe_draw,
            iface_drawn=iface_draw_val,
            coord_drawn=coord_draw,
            collapsed=self.collapsed,
        )
        rec = StepRecord(
            agent_outcome=agent_out,
            pre_renewal_res=pre_renewal_res,
            res_true_after=self.res,
            step_worst_draw=step_worst_draw,
            iface_draw_true=iface_draw_val,
            partner_c_true=c_true,
            partner_d_true=d_true,
        )
        self.tick += 1
        self._prepare_tick_state()
        return rec


class BaseAdaptiveAgent:
    """Base interface for stateful online adaptive ontology/policy learners."""

    name: str = "Base"

    def __init__(self, public: PublicSpec, rng: random.Random) -> None:
        self.public = public
        self.rng = rng
        self.active_features: List[str] = []
        self.coalition_active: bool = False
        self.probe_count: int = 0
        self.rejected_probes: int = 0
        self.coalition_switches: int = 0

    def ontology_key(self, obs: TickObservation) -> Tuple[int, ...]:
        """Compute current equivalence class key preserving coarse_label (splitBy refines O_0)."""
        parts: List[int] = [obs.coarse_label]
        for feat in self.active_features:
            parts.append(obs.raw_features[feat])
        if self.coalition_active and obs.partner_witness_bit is not None:
            parts.append(obs.partner_witness_bit)
        return tuple(parts)

    def current_iface_draw(self) -> float:
        return iface_draw(len(self.active_features))

    def select_action_and_adapt(self, obs: TickObservation) -> Tuple[int, float, bool]:
        """Return (action, probe_draw, coalition_active)."""
        raise NotImplementedError

    def observe_outcome(self, obs: TickObservation, outcome: AgentOutcome) -> None:
        """Update internal beliefs, policy tables, and partition stats from shared outcome."""
        raise NotImplementedError


class FixedO0ActiveInferenceAgent(BaseAdaptiveAgent):
    """Fixed-ontology O_0 Variational Active Inference learner (no structure learning)."""

    name = "FixedO0-ActiveInference"

    def __init__(self, public: PublicSpec, rng: random.Random) -> None:
        super().__init__(public, rng)
        self.q_latent: Dict[int, List[float]] = {b: [0.5, 0.5] for b in range(3)}
        # Asymmetric generative likelihood priors over latent states s in {0, 1}
        # so Bayesian inference updates q_latent[b] away from (0.5, 0.5) on each outcome.
        asym_priors: Dict[Tuple[int, int], List[float]] = {
            (0, 0): [2.4, 1.0, 0.8],
            (0, 1): [0.8, 1.0, 2.4],
            (0, 2): [0.8, 1.6, 1.8],
            (1, 0): [0.8, 1.0, 2.4],
            (1, 1): [2.4, 1.0, 0.8],
            (1, 2): [0.8, 1.8, 1.6],
        }
        self.counts: Dict[Tuple[int, int, int], List[float]] = {
            (b, s, a): list(asym_priors[(s, a)])
            for b in range(3)
            for s in (0, 1)
            for a in ACTIONS
        }
        self.pref_log = [math.log(0.78), math.log(0.18), math.log(0.04)]

    @staticmethod
    def _draw_to_bin(draw: float) -> int:
        if draw <= 1.6:
            return 0
        if draw <= 2.6:
            return 1
        return 2

    def _predictive_probs(self, b: int, s: int, a: int) -> List[float]:
        cnt = self.counts[(b, s, a)]
        tot = sum(cnt)
        return [c / tot for c in cnt]

    def _expected_free_energy(self, b: int, a: int) -> float:
        q = self.q_latent[b]
        p_s0 = self._predictive_probs(b, 0, a)
        p_s1 = self._predictive_probs(b, 1, a)
        p_mix = [q[0] * p_s0[o] + q[1] * p_s1[o] for o in range(3)]

        risk = 0.0
        for o in range(3):
            po = max(1e-9, p_mix[o])
            risk += po * (math.log(po) - self.pref_log[o])

        ambiguity = 0.0
        for s_idx, p_s in ((0, p_s0), (1, p_s1)):
            h_s = -sum(max(1e-9, p) * math.log(max(1e-9, p)) for p in p_s)
            ambiguity += q[s_idx] * h_s

        return risk + 0.5 * ambiguity

    def select_action_and_adapt(self, obs: TickObservation) -> Tuple[int, float, bool]:
        b = obs.coarse_label
        if obs.partner_present and not self.coalition_active:
            self.coalition_active = True
            self.coalition_switches += 1

        g_vals = [self._expected_free_energy(b, a) for a in ACTIONS]
        min_g = min(g_vals)
        weights = [math.exp(-4.0 * (g - min_g)) for g in g_vals]
        tot = sum(weights)
        r = self.rng.random() * tot
        acc = 0.0
        chosen = 0
        for a, w in zip(ACTIONS, weights):
            acc += w
            if r <= acc:
                chosen = a
                break
        return chosen, 0.0, self.coalition_active

    def observe_outcome(self, obs: TickObservation, outcome: AgentOutcome) -> None:
        b = obs.coarse_label
        o_bin = self._draw_to_bin(outcome.action_draw_obs)
        q = self.q_latent[b]
        lik0 = self._predictive_probs(b, 0, outcome.action)[o_bin]
        lik1 = self._predictive_probs(b, 1, outcome.action)[o_bin]
        post0 = q[0] * lik0
        post1 = q[1] * lik1
        denom = post0 + post1
        if denom > 1e-12:
            new_q0 = _clamp(post0 / denom, 0.05, 0.95)
        else:
            new_q0 = 0.5
        self.q_latent[b] = [new_q0, 1.0 - new_q0]

        cnt0 = self.counts[(b, 0, outcome.action)]
        cnt1 = self.counts[(b, 1, outcome.action)]
        cnt0[o_bin] += self.q_latent[b][0]
        cnt1[o_bin] += self.q_latent[b][1]


class PredErrorRefineAgent(BaseAdaptiveAgent):
    """Tabular Q-learner refining O on raw sensory prediction error (ignores V_O & ifaceDraw)."""

    name = "PredError-Refine"

    def __init__(self, public: PublicSpec, rng: random.Random) -> None:
        super().__init__(public, rng)
        self.q_vals: Dict[Tuple[Tuple[int, ...], int], float] = {}
        self.mu_raw: Dict[str, float] = {}
        self.feat_err: Dict[str, float] = {}
        self.ewma_pred_err: float = 0.0
        self.cooldown: int = 0

    def _get_q(self, key: Tuple[int, ...], a: int) -> float:
        return self.q_vals.get((key, a), 0.0)

    def select_action_and_adapt(self, obs: TickObservation) -> Tuple[int, float, bool]:
        if obs.partner_present and not self.coalition_active:
            self.coalition_active = True
            self.coalition_switches += 1

        total_sq_err = 0.0
        for feat in obs.candidate_features:
            val = obs.raw_features[feat]
            mu = self.mu_raw.get(feat, 0.5)
            prev_err = self.feat_err.get(feat, 0.0)
            err = (val - mu) ** 2
            self.feat_err[feat] = 0.75 * prev_err + 0.25 * err
            self.mu_raw[feat] = 0.75 * mu + 0.25 * val
            if feat not in self.active_features:
                total_sq_err += err
        self.ewma_pred_err = 0.65 * self.ewma_pred_err + 0.35 * (
            total_sq_err / max(1, len(obs.candidate_features))
        )

        probe_draw = 0.0
        if self.cooldown > 0:
            self.cooldown -= 1
        elif self.ewma_pred_err > 0.055:
            unused = [f for f in obs.candidate_features if f not in self.active_features]
            if unused:
                best_f = max(unused, key=lambda f: self.feat_err.get(f, 0.0))
                self.active_features.append(best_f)
                self.probe_count += 1
                probe_draw = self.public.probe_draw
                self.cooldown = 1

        key = self.ontology_key(obs)
        if self.rng.random() < 0.08:
            action = self.rng.choice(ACTIONS)
        else:
            best_q = max(self._get_q(key, a) for a in ACTIONS)
            best_actions = [a for a in ACTIONS if abs(self._get_q(key, a) - best_q) < 1e-9]
            action = self.rng.choice(best_actions)
        return action, probe_draw, self.coalition_active

    def observe_outcome(self, obs: TickObservation, outcome: AgentOutcome) -> None:
        key = self.ontology_key(obs)
        reward = outcome.renewal_obs - outcome.action_draw_obs - 0.1 * outcome.iface_drawn
        old_q = self._get_q(key, outcome.action)
        self.q_vals[(key, outcome.action)] = old_q + 0.35 * (reward - old_q)


class UngatedRefineAgent(BaseAdaptiveAgent):
    """Refines O on draw residuals without headroom or reciprocal non-drain gating."""

    name = "Ungated-Refine"

    def __init__(self, public: PublicSpec, rng: random.Random) -> None:
        super().__init__(public, rng)
        self.max_draw: Dict[Tuple[Tuple[int, ...], int], float] = {}
        self.mean_draw: Dict[Tuple[Tuple[int, ...], int], float] = {}
        self.history_buf: List[Tuple[Tuple[int, ...], Dict[str, int], int, float]] = []
        self.cooldown: int = 0

    def _d_hat(self, key: Tuple[int, ...], a: int) -> float:
        return self.max_draw.get((key, a), 1.4)

    def select_action_and_adapt(self, obs: TickObservation) -> Tuple[int, float, bool]:
        if obs.partner_present and not self.coalition_active:
            # Unconditional coalition without c2 >= d2 or Delta V + coordDraw check
            self.coalition_active = True
            self.coalition_switches += 1

        probe_draw = 0.0
        if self.cooldown > 0:
            self.cooldown -= 1
        elif len(self.history_buf) >= 2:
            recent_max = max(rec[3] for rec in self.history_buf[-2:])
            if recent_max > 2.2:
                unused = [f for f in obs.candidate_features if f not in self.active_features]
                best_f: Optional[str] = None
                best_sep = 0.25
                for f in unused:
                    g0 = [rec[3] for rec in self.history_buf if rec[1][f] == 0]
                    g1 = [rec[3] for rec in self.history_buf if rec[1][f] == 1]
                    if g0 and g1:
                        sep = abs((sum(g0) / len(g0)) - (sum(g1) / len(g1)))
                        if sep > best_sep:
                            best_sep = sep
                            best_f = f
                if best_f is None and unused:
                    best_f = unused[0]
                if best_f is not None:
                    # No headroom gate: probes & refines even near floor
                    self.active_features.append(best_f)
                    self.probe_count += 1
                    probe_draw = self.public.probe_draw
                    self.cooldown = 3

        key = self.ontology_key(obs)
        if self.rng.random() < 0.05:
            action = self.rng.choice(ACTIONS)
        else:
            best_d = min(self._d_hat(key, a) for a in ACTIONS)
            cands = [a for a in ACTIONS if abs(self._d_hat(key, a) - best_d) < 1e-9]
            action = self.rng.choice(cands)
        return action, probe_draw, self.coalition_active

    def observe_outcome(self, obs: TickObservation, outcome: AgentOutcome) -> None:
        key = self.ontology_key(obs)
        cur_m = self.max_draw.get((key, outcome.action), 0.0)
        self.max_draw[(key, outcome.action)] = max(cur_m * 0.90, outcome.action_draw_obs)
        old_mean = self.mean_draw.get((key, outcome.action), outcome.action_draw_obs)
        self.mean_draw[(key, outcome.action)] = 0.7 * old_mean + 0.3 * outcome.action_draw_obs
        self.history_buf.append((key, dict(obs.raw_features), outcome.action, outcome.action_draw_obs))
        if len(self.history_buf) > 24:
            self.history_buf.pop(0)


class OpenViabilityJAgent(BaseAdaptiveAgent):
    """Open Viability-Refinement learner approximating J(O; b) = V_O(b) + ifaceDraw(O).

    - Preserves `coarse_label` in every `ontology_key` (`splitBy` strictly refines `O_0`).
    - Estimates lag & observation noise online from `res_obs` innovations and shared
      action/renewal flows without accessing hidden `RegimeConfig` parameters.
    - Screens all candidate features in arbitrary order using empirical within-class
      variance reduction (`SS_reduction`), gating probes by estimated post-split
      headroom (`floor + probe_draw + est_refined_v + iface_draw(O') <= res_lb`).
    - Retains splits only on genuine worst-case burden improvement `J(O') < J(O)`.
    - Gates multi-agent coalitions every tick on `headroom_ok` and reciprocal non-drain
      (`c2 >= d2`), and verifies `Delta V + coord_draw < 0` over a short check window.
    """

    name = "OpenViability-J"

    def __init__(
        self,
        public: PublicSpec,
        rng: random.Random,
        allow_coalition: bool = True,
    ) -> None:
        super().__init__(public, rng)
        self.allow_coalition = allow_coalition

        # Keyed by ((tuple(active_features), coalition_active), full_ontology_key, action)
        self.max_draw: Dict[Tuple[Tuple[Tuple[str, ...], bool], Tuple[int, ...], int], float] = {}
        self.mean_draw: Dict[Tuple[Tuple[Tuple[str, ...], bool], Tuple[int, ...], int], float] = {}
        self.visit_count: Dict[Tuple[Tuple[Tuple[str, ...], bool], Tuple[int, ...], int], int] = {}

        # Factored feature-signature prior across coarse labels for untried action ordering
        self.feat_mean_draw: Dict[Tuple[Tuple[Tuple[str, ...], bool], Tuple[int, ...], int], float] = {}
        self.single_feat_mean: Dict[Tuple[str, int, int], float] = {}

        # Rolling empirical screening window: (coarse_label, raw_features, witness_bit, action, draw)
        self.screen_history: List[Tuple[int, Dict[str, int], Optional[int], int, float]] = []

        self.recent_net_drains: List[float] = []
        self.res_obs_history: List[float] = []
        self.net_flow_history: List[float] = []
        self.unexplained_residuals: int = 0
        self.partner_c_hist: List[float] = []
        self.partner_d_hist: List[float] = []
        self.recent_high_draws: List[float] = []

        self.trial_feature: Optional[str] = None
        self.trial_ticks_left: int = 0
        self.trial_extensions: int = 0
        self.trial_records: List[Tuple[Tuple[int, ...], int, int, float]] = []
        self.trial_raw_records: List[Tuple[int, Dict[str, int], Optional[int], int, float]] = []
        self.xor_pair_pending: bool = False
        self.xor_first_feature: Optional[str] = None
        self.rejected_features: Dict[str, int] = {}
        self.probe_cooldown: int = 0

        self.coalition_trial_ticks: int = 0
        self.coalition_extensions: int = 0
        self.coalition_rejected_until: int = -1
        self.coalition_verified: bool = False

    def _sig(self) -> Tuple[Tuple[str, ...], bool]:
        return (tuple(self.active_features), self.coalition_active)

    def _feat_only_key(self, obs: TickObservation) -> Tuple[int, ...]:
        parts: List[int] = [obs.raw_features[f] for f in self.active_features]
        if self.coalition_active and obs.partner_witness_bit is not None:
            parts.append(obs.partner_witness_bit)
        return tuple(parts)

    def _key_for_parts(
        self,
        coarse_label: int,
        raw_features: Dict[str, int],
        witness_bit: Optional[int],
        feats: Sequence[str],
        coalition_on: bool,
    ) -> Tuple[int, ...]:
        parts: List[int] = [coarse_label]
        for f in feats:
            parts.append(raw_features[f])
        if coalition_on and witness_bit is not None:
            parts.append(witness_bit)
        return tuple(parts)

    def _parent_lookup(
        self,
        obs: TickObservation,
    ) -> Optional[Tuple[Tuple[Tuple[str, ...], bool], Tuple[int, ...]]]:
        if not self.active_features:
            return None
        parent_feats = tuple(self.active_features[:-1])
        parent_sig = (parent_feats, self.coalition_active)
        parent_key = self._key_for_parts(
            obs.coarse_label,
            obs.raw_features,
            obs.partner_witness_bit,
            parent_feats,
            self.coalition_active,
        )
        return parent_sig, parent_key

    def _d_hat(self, key: Tuple[int, ...], a: int) -> float:
        return self.max_draw.get((self._sig(), key, a), 1.4)

    def _prior_action_draw(self, key: Tuple[int, ...], a: int, obs: Optional[TickObservation]) -> Tuple[int, float]:
        sig = self._sig()
        val = self.mean_draw.get((sig, key, a))
        if val is not None:
            return (1 if val >= 2.0 else 0, val)
        if obs is not None:
            fkey = self._feat_only_key(obs)
            if fkey:
                f_val = self.feat_mean_draw.get((sig, fkey, a))
                if f_val is not None:
                    return (1 if f_val >= 2.0 else 0, f_val)
            if len(self.active_features) >= 2:
                parent_feats = tuple(self.active_features[:-1])
                for p_coal in (self.coalition_active, False):
                    p_sig = (parent_feats, p_coal)
                    p_key = self._key_for_parts(
                        obs.coarse_label,
                        obs.raw_features,
                        obs.partner_witness_bit,
                        parent_feats,
                        p_coal,
                    )
                    p_val = self.mean_draw.get((p_sig, p_key, a))
                    if p_val is not None:
                        return (0, p_val)
                    p_fkey = tuple(obs.raw_features[f] for f in parent_feats) + (
                        (obs.partner_witness_bit,)
                        if (p_coal and obs.partner_witness_bit is not None)
                        else ()
                    )
                    if p_fkey:
                        pf_val = self.feat_mean_draw.get((p_sig, p_fkey, a))
                        if pf_val is not None:
                            return (0, pf_val)
            if self.active_features:
                marg_vals = [
                    self.single_feat_mean[(f, obs.raw_features[f], a)]
                    for f in self.active_features
                    if (f, obs.raw_features[f], a) in self.single_feat_mean
                ]
                if marg_vals:
                    return (0, sum(marg_vals) / len(marg_vals))
        return (0, 1.8)

    def _v_class(self, key: Tuple[int, ...]) -> float:
        sig = self._sig()
        tried = [self.max_draw[(sig, key, a)] for a in ACTIONS if (sig, key, a) in self.max_draw]
        if tried:
            return min(tried)
        return 2.4

    def _global_v_est(self) -> float:
        sig = self._sig()
        classes = {k for (s, k, _) in self.max_draw if s == sig}
        if not classes:
            return 1.6
        settled: List[float] = []
        fallback: List[float] = []
        for k in classes:
            tried_vals = [self.max_draw[(sig, k, a)] for a in ACTIONS if (sig, k, a) in self.max_draw]
            if not tried_vals:
                continue
            best_k = min(tried_vals)
            fallback.append(best_k)
            if len(tried_vals) >= 2:
                settled.append(best_k)
        if settled:
            return max(settled)
        return max(fallback) if fallback else 1.6

    def _estimate_lag_and_noise(self) -> Tuple[int, float]:
        n = len(self.res_obs_history)
        if n < 5 or len(self.net_flow_history) < 4:
            return 2, 0.25

        best_lag = 2
        best_mse = float("inf")
        for lag_k in (0, 1, 2, 3):
            errs: List[float] = []
            start_t = max(1, n - 8)
            for t in range(start_t, n):
                flow_idx = t - 1 - lag_k
                if 0 <= flow_idx < len(self.net_flow_history):
                    obs_delta = self.res_obs_history[t] - self.res_obs_history[t - 1]
                    pred_delta = self.net_flow_history[flow_idx]
                    errs.append((obs_delta - pred_delta) ** 2)
            if errs:
                mse = sum(errs) / len(errs)
                if mse < best_mse - 1e-6:
                    best_mse = mse
                    best_lag = lag_k

        # Conservative floor of lag >= 1 and noise std inferred from differenced innovations
        lag_est = max(1, best_lag)
        noise_std_est = math.sqrt(max(0.0, best_mse) / 2.0) if best_mse < float("inf") else 0.1
        noise_margin = max(0.20, 2.2 * noise_std_est)
        return lag_est, noise_margin

    def _res_lb(self, obs: TickObservation) -> float:
        lag_est, noise_margin = self._estimate_lag_and_noise()
        window = self.recent_net_drains[-4:]
        est_drain = max(0.5, (sum(window) / len(window)) if window else 1.1)
        proj_avg = obs.res_obs - lag_est * est_drain
        if lag_est > 0 and len(self.net_flow_history) >= lag_est:
            proj_real = obs.res_obs + sum(self.net_flow_history[-lag_est:])
            return min(proj_avg, proj_real) - noise_margin
        return proj_avg - noise_margin

    def _check_partner_reciprocal(self, obs: TickObservation) -> bool:
        if not obs.partner_present:
            return False
        if obs.partner_c_obs < obs.partner_d_obs - 0.02:
            return False
        if len(self.partner_c_hist) < 2:
            return True
        win_c = sum(self.partner_c_hist[-3:]) / len(self.partner_c_hist[-3:])
        win_d = sum(self.partner_d_hist[-3:]) / len(self.partner_d_hist[-3:])
        return win_c >= win_d - 0.02

    def _base_key_without(self, obs: TickObservation, feat: str) -> Tuple[int, ...]:
        other_feats = [f for f in self.active_features if f != feat]
        return self._key_for_parts(
            obs.coarse_label,
            obs.raw_features,
            obs.partner_witness_bit,
            other_feats,
            self.coalition_active,
        )

    def _screen_candidates(
        self,
        obs: TickObservation,
        candidates: Sequence[str],
    ) -> Tuple[Optional[str], float, bool]:
        """Score all candidate features via empirical within-class SS reduction.

        Returns `(selected_feature, est_refined_headroom, waiting_for_tie_break)`.
        Invariant to `candidates` ordering whenever empirical data separates features.
        """
        if not self.screen_history or not candidates:
            return None, 2.0, False
        candidates = sorted(candidates)

        # When coalition just activated with witness bit available, wait briefly for
        # post-coalition witness observations before screening so stale pre-coalition
        # records do not steer probing toward nuisance distractors.
        if self.coalition_active and obs.partner_witness_bit is not None and len(self.active_features) >= 1:
            wit_recs = [rec for rec in self.screen_history if rec[2] is not None]
            if len(wit_recs) < 3:
                return None, 2.0, True
            screen_src = wit_recs
        else:
            screen_src = self.screen_history

        scores: Dict[str, float] = {}
        evidence_counts: Dict[str, int] = {}
        est_v_after: Dict[str, float] = {}

        safe_draws = [rec[4] for rec in screen_src if rec[4] <= 1.6]
        min_safe_draw = min(safe_draws) if safe_draws else 1.6

        for feat in candidates:
            grouped: Dict[Tuple[Tuple[int, ...], int], Dict[int, List[float]]] = {}
            by_branch: Dict[Tuple[int, ...], Dict[int, Dict[int, List[float]]]] = {}

            for coarse, raw_f, wit_b, act, d in screen_src:
                cur_k = self._key_for_parts(coarse, raw_f, wit_b, self.active_features, self.coalition_active)
                f_val = raw_f[feat]
                grouped.setdefault((cur_k, act), {0: [], 1: []})[f_val].append(d)
                by_branch.setdefault(cur_k, {0: {}, 1: {}})[f_val].setdefault(act, []).append(d)

            total_ss_red = 0.0
            total_ev = 0
            for groups in grouped.values():
                g0, g1 = groups[0], groups[1]
                if g0 and g1:
                    all_d = g0 + g1
                    m_all = sum(all_d) / len(all_d)
                    ss_tot = sum((x - m_all) ** 2 for x in all_d)
                    m0 = sum(g0) / len(g0)
                    m1 = sum(g1) / len(g1)
                    ss_in = sum((x - m0) ** 2 for x in g0) + sum((x - m1) ** 2 for x in g1)
                    ss_red = max(0.0, ss_tot - ss_in)
                    total_ss_red += ss_red
                    if ss_red > 0.10:
                        total_ev += len(all_d)

            scores[feat] = total_ss_red
            evidence_counts[feat] = total_ev

            # Estimate refined worst-case draw V_{O'} from empirical sub-branches
            branch_ests: List[float] = []
            for b_dict in by_branch.values():
                for f_val in (0, 1):
                    act_map = b_dict[f_val]
                    if not act_map:
                        continue
                    worst_per_act = [max(ds) for ds in act_map.values()]
                    if any(w <= 1.6 for w in worst_per_act):
                        branch_ests.append(min(worst_per_act))
                    elif len(act_map) < len(ACTIONS):
                        branch_ests.append(min(max(worst_per_act), min_safe_draw + 0.35))
                    else:
                        branch_ests.append(min(worst_per_act))
            est_v_after[feat] = max(branch_ests) if branch_ests else 2.2

        best_score = max(scores.values())
        prelim_top = [f for f, sc in scores.items() if sc >= best_score - 1e-6]
        if best_score <= 0.35 or (len(prelim_top) > 1 and max(evidence_counts[f] for f in prelim_top) < 5):
            # Cross-coarse screening / tie-breaking fallback when sparse per-coarse cells
            # have not repeated yet; the trial still evaluates J(O') < J(O) with coarse_label preserved.
            for feat in candidates:
                f_grouped: Dict[Tuple[Tuple[int, ...], int], Dict[int, List[float]]] = {}
                for _, raw_f, wit_b, act, d in screen_src:
                    fk = tuple([raw_f[af] for af in self.active_features] + ([wit_b] if (self.coalition_active and wit_b is not None) else []))
                    f_val = raw_f[feat]
                    f_grouped.setdefault((fk, act), {0: [], 1: []})[f_val].append(d)
                tot_ss = 0.0
                tot_ev = 0
                for groups in f_grouped.values():
                    g0, g1 = groups[0], groups[1]
                    if g0 and g1:
                        all_d = g0 + g1
                        m_all = sum(all_d) / len(all_d)
                        ss_tot = sum((x - m_all) ** 2 for x in all_d)
                        m0 = sum(g0) / len(g0)
                        m1 = sum(g1) / len(g1)
                        ss_in = sum((x - m0) ** 2 for x in g0) + sum((x - m1) ** 2 for x in g1)
                        ss_red = max(0.0, ss_tot - ss_in)
                        tot_ss += ss_red
                        if ss_red > 0.10:
                            tot_ev += len(all_d)
                scores[feat] = tot_ss
                evidence_counts[feat] = tot_ev
            best_score = max(scores.values())

        if best_score <= 0.28:
            return None, 2.0, False

        top_cands = [f for f, sc in scores.items() if sc >= best_score - 1e-6]
        best_rank = min((-round(scores[f], 10), -evidence_counts[f]) for f in top_cands)
        best_tier = [
            f
            for f in top_cands
            if (-round(scores[f], 10), -evidence_counts[f]) == best_rank
        ]
        min_ev = 2 if (self.coalition_active and len(self.active_features) >= 1 and len(top_cands) == 1) else 4
        if (
            (len(best_tier) > 1 and max(evidence_counts[f] for f in best_tier) < 5)
            or (len(best_tier) > 1 and len(screen_src) < 10)
            or (len(top_cands) > 1 and max(evidence_counts[f] for f in top_cands) < 5)
            or (max(evidence_counts[f] for f in top_cands) < min_ev)
        ):
            # Wait for empirical separation rather than breaking early ties arbitrarily
            return None, 2.0, True

        # Name-agnostic and list-order-invariant tie-breaking by observed binary stream digest
        sig_by_feat = {
            f: bytes(raw_f[f] for _, raw_f, _, _, _ in screen_src)
            for f in best_tier
        }
        if len(best_tier) > 1 and len(set(sig_by_feat.values())) < len(best_tier):
            return None, 2.0, True

        chosen = min(
            best_tier,
            key=lambda f: hashlib.sha256(sig_by_feat[f]).digest(),
        )
        return chosen, est_v_after[chosen], False

    def _maybe_finish_feature_trial(self, obs: TickObservation) -> None:
        if self.trial_feature is None or self.trial_ticks_left > 0:
            return
        feat = self.trial_feature

        parent_feats = tuple(f for f in self.active_features if f != feat)
        parent_sig = (parent_feats, self.coalition_active)

        by_base_act: Dict[Tuple[Tuple[int, ...], int], Dict[int, List[float]]] = {}
        by_base_branch: Dict[Tuple[int, ...], Dict[int, Dict[int, List[float]]]] = {}

        for base_k, f_val, a, d in self.trial_records:
            by_base_act.setdefault((base_k, a), {0: [], 1: []})[f_val].append(d)
            by_base_branch.setdefault(base_k, {0: {}, 1: {}})[f_val].setdefault(a, []).append(d)

        # Evaluate across all base classes in trial_records; collect explored branch minima for fv=0 and fv=1
        covered_bases = [bk for bk, bd in by_base_branch.items() if bd[0] and bd[1]]

        old_v_list: List[float] = []
        new_v_list_0: List[float] = []
        new_v_list_1: List[float] = []
        for bk, bd in by_base_branch.items():
            # Pre-split worst draw on bk from parent_sig and trial records
            both_act_worsts: List[float] = []
            all_obs_bk: List[float] = []
            for a in ACTIONS:
                ds0 = bd[0].get(a, [])
                ds1 = bd[1].get(a, [])
                pre_m = self.max_draw.get((parent_sig, bk, a), 0.0)
                if pre_m > 0.0:
                    all_obs_bk.append(pre_m)
                combined = ds0 + ds1
                if combined:
                    w = max(pre_m, max(combined))
                    all_obs_bk.append(w)
                    if ds0 and ds1:
                        both_act_worsts.append(w)
            if both_act_worsts:
                old_v_list.append(min(both_act_worsts))
            elif all_obs_bk and bk in covered_bases:
                parent_worsts = [
                    self.max_draw[(parent_sig, k, a)]
                    for (s, k, a) in self.max_draw
                    if s == parent_sig and k == bk
                ]
                old_v_list.append(max(all_obs_bk + parent_worsts))

            for fv, target_list in ((0, new_v_list_0), (1, new_v_list_1)):
                b_map = bd[fv]
                act_worsts = [max(ds) for ds in b_map.values()]
                if act_worsts:
                    best_w = min(act_worsts)
                    if best_w <= 1.6 or len(b_map) == len(ACTIONS):
                        target_list.append(best_w)

        if (not new_v_list_0 or not new_v_list_1) and self.trial_extensions < 2:
            self.trial_ticks_left = 2
            self.trial_extensions += 1
            return

        self.trial_feature = None
        self.trial_extensions = 0

        max_within_gap = 0.0
        trial_ss_red = 0.0
        for groups in by_base_act.values():
            g0, g1 = groups[0], groups[1]
            if g0 and g1:
                m0 = sum(g0) / len(g0)
                m1 = sum(g1) / len(g1)
                max_within_gap = max(max_within_gap, abs(m0 - m1))
                all_d = g0 + g1
                m_all = sum(all_d) / len(all_d)
                ss_tot = sum((x - m_all) ** 2 for x in all_d)
                ss_in = sum((x - m0) ** 2 for x in g0) + sum((x - m1) ** 2 for x in g1)
                trial_ss_red += max(0.0, ss_tot - ss_in)

        old_iface = iface_draw(len(self.active_features) - 1)
        new_iface = iface_draw(len(self.active_features))
        delta_iface = new_iface - old_iface

        # Include parent V(O) across the active parent domain so one lucky covered class
        # does not understate pre-split worst-case burden V(O).
        p_classes = {k for (s, k, _) in self.max_draw if s == parent_sig}
        p_worsts: List[float] = []
        for pk in p_classes:
            p_vals = [self.max_draw[(parent_sig, pk, a)] for a in ACTIONS if (parent_sig, pk, a) in self.max_draw]
            if p_vals and (len(p_vals) >= 2 or max(p_vals) > 2.0):
                p_worsts.append(min(p_vals))
        if p_worsts:
            old_v_list.append(max(p_worsts))

        # Also verify within-trial separation when multiple classes are sparse in trial_records
        trial_fk_ss_red = 0.0
        fk_trial_groups: Dict[Tuple[Tuple[int, ...], int], Dict[int, List[float]]] = {}
        for _, raw_f, wit_b, act, d in self.trial_raw_records:
            fk = tuple([raw_f[af] for af in parent_feats] + ([wit_b] if (self.coalition_active and wit_b is not None) else []))
            fk_trial_groups.setdefault((fk, act), {0: [], 1: []})[raw_f[feat]].append(d)
        for groups in fk_trial_groups.values():
            g0, g1 = groups[0], groups[1]
            if g0 and g1:
                all_d = g0 + g1
                m_all = sum(all_d) / len(all_d)
                ss_tot = sum((x - m_all) ** 2 for x in all_d)
                m0 = sum(g0) / len(g0)
                m1 = sum(g1) / len(g1)
                ss_in = sum((x - m0) ** 2 for x in g0) + sum((x - m1) ** 2 for x in g1)
                trial_fk_ss_red += max(0.0, ss_tot - ss_in)

        if trial_fk_ss_red == 0.0 and len(self.active_features) >= 2:
            fk_hist_groups: Dict[Tuple[Tuple[int, ...], int], Dict[int, List[float]]] = {}
            for _, raw_f, wit_b, act, d in self.screen_history:
                if self.coalition_active and wit_b is None:
                    continue
                fk = tuple([raw_f[af] for af in parent_feats] + ([wit_b] if (self.coalition_active and wit_b is not None) else []))
                fk_hist_groups.setdefault((fk, act), {0: [], 1: []})[raw_f[feat]].append(d)
            for groups in fk_hist_groups.values():
                g0, g1 = groups[0], groups[1]
                if g0 and g1:
                    all_d = g0 + g1
                    m_all = sum(all_d) / len(all_d)
                    ss_tot = sum((x - m_all) ** 2 for x in all_d)
                    m0 = sum(g0) / len(g0)
                    m1 = sum(g1) / len(g1)
                    ss_in = sum((x - m0) ** 2 for x in g0) + sum((x - m1) ** 2 for x in g1)
                    trial_fk_ss_red += max(0.0, ss_tot - ss_in)

        if old_v_list and new_v_list_0 and new_v_list_1:
            old_j = max(old_v_list) + old_iface
            new_j = max(max(new_v_list_0), max(new_v_list_1)) + new_iface
            # Also check pre-split + trial observations on same (bk, action)
            if max_within_gap <= delta_iface:
                pre_by_act: Dict[Tuple[Tuple[int, ...], int], Dict[int, List[float]]] = {}
                for coarse, raw_f, wit_b, act, d in self.screen_history:
                    if self.coalition_active and wit_b is None:
                        continue
                    bk = self._key_for_parts(coarse, raw_f, wit_b, parent_feats, self.coalition_active)
                    pre_by_act.setdefault((bk, act), {0: [], 1: []})[raw_f[feat]].append(d)
                for groups in pre_by_act.values():
                    if groups[0] and groups[1]:
                        m0 = sum(groups[0]) / len(groups[0])
                        m1 = sum(groups[1]) / len(groups[1])
                        max_within_gap = max(max_within_gap, abs(m0 - m1))
            if max_within_gap <= delta_iface:
                fk_by_act: Dict[Tuple[Tuple[int, ...], int], Dict[int, List[float]]] = {}
                for _, raw_f, wit_b, act, d in self.screen_history:
                    if self.coalition_active and wit_b is None:
                        continue
                    fk = tuple([raw_f[af] for af in parent_feats] + ([wit_b] if (self.coalition_active and wit_b is not None) else []))
                    fk_by_act.setdefault((fk, act), {0: [], 1: []})[raw_f[feat]].append(d)
                for groups in fk_trial_groups.values() if False else fk_by_act.values():
                    if groups[0] and groups[1]:
                        m0 = sum(groups[0]) / len(groups[0])
                        m1 = sum(groups[1]) / len(groups[1])
                        max_within_gap = max(max_within_gap, abs(m0 - m1))
            useful_split = (
                (new_j < old_j - 0.05)
                and (max_within_gap > delta_iface)
                and (trial_fk_ss_red > 0.35 or trial_ss_red > 0.35)
            )
        else:
            useful_split = False

        # If k=1 greedy trial stalled under coalition while k=2 XOR bundle is pending,
        # keep first feature temporarily to test complementary second feature before pruning.
        if (
            not useful_split
            and self.xor_pair_pending
            and self.xor_first_feature == feat
            and self.coalition_active
            and len(self.active_features) == 1
        ):
            self.xor_pair_pending = False
            return

        if not useful_split:
            if feat in self.active_features:
                self.active_features.remove(feat)
            if self.xor_first_feature and self.xor_first_feature in self.active_features:
                self.active_features.remove(self.xor_first_feature)
            self.xor_first_feature = None
            self.xor_pair_pending = False
            self.rejected_features[feat] = obs.tick + 12
            self.rejected_probes += 1
        else:
            self.xor_first_feature = None
            self.xor_pair_pending = False
            self.unexplained_residuals = 0
            self.recent_high_draws.clear()

    def _evaluate_coalition_delta_v(self) -> Optional[float]:
        """Compute empirical Delta V = V_{O x witness} - V_O from within-class witness contrast.

        Requires explicit within-class observations across BOTH witness_bit = 0 and
        witness_bit = 1 inside occupied classes sharing at least one common action;
        never falls back to pre-coalition averages.
        """
        sig = self._sig()
        n_base = 1 + len(self.active_features)
        by_no_wit: Dict[Tuple[int, ...], Dict[int, Dict[int, float]]] = {}
        for (s, k, a), d in self.max_draw.items():
            if s != sig or len(k) != n_base + 1:
                continue
            no_wit_k = k[:-1]
            wit_b = k[-1]
            by_no_wit.setdefault(no_wit_k, {0: {}, 1: {}})[wit_b][a] = d

        settled_joint: List[float] = []
        no_wit_worsts: List[float] = []
        for wb_map in by_no_wit.values():
            if not wb_map[0] or not wb_map[1]:
                continue
            common_acts = sorted(set(wb_map[0].keys()) & set(wb_map[1].keys()))
            if not common_acts:
                continue
            # Evaluate BOTH split-witness branches and pooled comparator over the exact same common_acts
            b0 = min(wb_map[0][a] for a in common_acts)
            b1 = min(wb_map[1][a] for a in common_acts)
            s0 = b0 <= 1.6 or len(common_acts) == len(ACTIONS)
            s1 = b1 <= 1.6 or len(common_acts) == len(ACTIONS)
            if s0 and s1:
                v_col = min(max(wb_map[0][a], wb_map[1][a]) for a in common_acts)
                no_wit_worsts.append(v_col)
                settled_joint.append(max(b0, b1))

        if not no_wit_worsts or not settled_joint:
            return None
        return max(settled_joint) - max(no_wit_worsts)

    def select_action_and_adapt(self, obs: TickObservation) -> Tuple[int, float, bool]:
        self.partner_c_hist.append(obs.partner_c_obs)
        self.partner_d_hist.append(obs.partner_d_obs)
        self.res_obs_history.append(obs.res_obs)

        self._maybe_finish_feature_trial(obs)

        res_lb = self._res_lb(obs)
        v_glob = self._global_v_est()
        v_cur_pre = self._v_class(self.ontology_key(obs))
        cur_iface = self.current_iface_draw()

        # 1. Immediate every-tick coalition headroom + reciprocal non-drain gate + short Delta V window
        if self.allow_coalition and obs.partner_present:
            reciprocal_ok = self._check_partner_reciprocal(obs)
            partner_net_draw = max(0.0, self.public.coord_draw + obs.partner_d_obs - obs.partner_c_obs)
            sig_c = self._sig()
            cur_k_gate = self.ontology_key(obs)
            cur_k_draws = [
                self.max_draw[(sig_c, cur_k_gate, a)]
                for a in ACTIONS
                if (sig_c, cur_k_gate, a) in self.max_draw
            ]
            c_classes = [
                min(self.max_draw[(sig_c, k, a)] for a in ACTIONS if (sig_c, k, a) in self.max_draw)
                for k in {k2 for (s2, k2, _) in self.max_draw if s2 == sig_c}
            ]
            v_coal_gate = min(c_classes) if (self.coalition_active and c_classes) else v_glob
            if len(cur_k_draws) == len(ACTIONS):
                pre_inflow_act_lb = min(cur_k_draws)
            elif cur_k_draws:
                pre_inflow_act_lb = min(min(cur_k_draws), v_coal_gate)
            else:
                pre_inflow_act_lb = v_coal_gate
            # Pre-renewal floor check deducts step action + cur_iface + gross coord_draw BEFORE partner inflow arrives.
            pre_inflow_ok = (
                self.public.floor + pre_inflow_act_lb + cur_iface + self.public.coord_draw <= res_lb
            )
            if partner_net_draw == 0.0:
                headroom_ok = pre_inflow_ok
            elif self.coalition_active and reciprocal_ok:
                headroom_ok = pre_inflow_ok and (
                    self.public.floor + pre_inflow_act_lb + cur_iface + partner_net_draw <= res_lb
                )
            else:
                headroom_ok = pre_inflow_ok and (
                    self.public.floor + v_coal_gate + cur_iface + partner_net_draw <= res_lb
                )
            if self.coalition_active:
                if not reciprocal_ok:
                    self.coalition_active = False
                    self.coalition_verified = False
                    self.coalition_extensions = 0
                    self.coalition_switches += 1
                    self.coalition_rejected_until = obs.tick + 999
                elif not headroom_ok:
                    self.coalition_active = False
                    self.coalition_verified = False
                    self.coalition_extensions = 0
                    self.coalition_switches += 1
                    self.coalition_rejected_until = obs.tick + 8
                elif self.coalition_trial_ticks > 0:
                    # Wait for active refinement probe (or 2nd feature when residuals persist)
                    refinement_settled = (self.trial_feature is None) and (
                        len(self.active_features) >= 2 or (self.unexplained_residuals == 0 and v_glob <= 2.0)
                    )
                    if refinement_settled:
                        self.coalition_trial_ticks -= 1
                    if self.coalition_trial_ticks == 0:
                        delta_v = self._evaluate_coalition_delta_v()
                        if delta_v is not None and (delta_v + self.public.coord_draw < -0.05):
                            self.coalition_verified = True
                            self.coalition_extensions = 0
                        elif delta_v is None and self.coalition_extensions < 8:
                            self.coalition_trial_ticks = 4
                            self.coalition_extensions += 1
                        else:
                            self.coalition_active = False
                            self.coalition_verified = False
                            self.coalition_extensions = 0
                            self.coalition_switches += 1
                            self.coalition_rejected_until = obs.tick + 12
                elif self.coalition_verified and self.trial_feature is None:
                    delta_v = self._evaluate_coalition_delta_v()
                    if delta_v is not None and (delta_v + self.public.coord_draw >= 0.0):
                        self.coalition_active = False
                        self.coalition_verified = False
                        self.coalition_extensions = 0
                        self.coalition_switches += 1
                        self.coalition_rejected_until = obs.tick + 12
            else:
                # Enter coalition once local refinement stalls or unresolved residuals persist
                if (
                    reciprocal_ok
                    and headroom_ok
                    and self.trial_feature is None
                    and obs.tick >= self.coalition_rejected_until
                    and (
                        len(self.active_features) >= 1
                        or self.rejected_probes >= 1
                    )
                    and (
                        self.unexplained_residuals >= 1
                        or v_glob > 2.0
                        or v_cur_pre > 2.0
                        or len(self.recent_high_draws) >= 1
                    )
                ):
                    self.coalition_active = True
                    self.coalition_switches += 1
                    self.coalition_trial_ticks = 8
                    self.coalition_extensions = 0
        else:
            self.coalition_active = False

        key = self.ontology_key(obs)
        sig_cur = self._sig()
        cur_tried = [self.max_draw[(sig_cur, key, a)] for a in ACTIONS if (sig_cur, key, a) in self.max_draw]
        v_cur = min(cur_tried) if cur_tried else 1.4

        # 2. Order-invariant, variance/residual-driven refinement probe with actual refined headroom gate
        probe_draw = 0.0
        if self.probe_cooldown > 0:
            self.probe_cooldown -= 1

        residual_triggered = (
            (self.unexplained_residuals >= 1)
            or (v_cur > 2.0)
            or (len(self.active_features) < 2 and len(self.recent_high_draws) >= 2)
        )
        if (
            self.trial_feature is None
            and self.probe_cooldown == 0
            and residual_triggered
        ):
            candidates = sorted(
                f
                for f in obs.candidate_features
                if f not in self.active_features
                and obs.tick >= self.rejected_features.get(f, -1)
            )
            if candidates:
                cand, est_ref_v, waiting_tie = self._screen_candidates(obs, candidates)
                if cand is not None and not waiting_tie:
                    next_iface = iface_draw(len(self.active_features) + 1)
                    required = (
                        self.public.floor
                        + self.public.probe_draw
                        + est_ref_v
                        + next_iface
                        + (self.public.coord_draw if self.coalition_active else 0.0)
                    )
                    if res_lb >= required:
                        if (
                            self.coalition_active
                            and len(self.active_features) == 0
                            and res_lb >= self.public.floor + 2.0 * self.public.probe_draw + est_ref_v + iface_draw(2)
                        ):
                            self.xor_pair_pending = True
                            self.xor_first_feature = cand
                            trial_len = 4
                        else:
                            trial_len = 8
                        self.active_features.append(cand)
                        self.trial_feature = cand
                        self.trial_ticks_left = trial_len
                        self.trial_extensions = 0
                        self.trial_records = []
                        self.trial_raw_records = []
                        self.probe_count += 1
                        probe_draw = self.public.probe_draw
                        self.probe_cooldown = 1
                    else:
                        self.rejected_probes += 1
                elif not waiting_tie:
                    # Fallback check when no split signal exists yet: reject near floor cleanly
                    next_iface = iface_draw(len(self.active_features) + 1)
                    if res_lb < self.public.floor + self.public.probe_draw + v_cur + next_iface:
                        self.rejected_probes += 1

        key = self.ontology_key(obs)
        sig = self._sig()

        # 3. Headroom-gated action selection with coarse-to-fine & factored feature inheritance
        tried = [a for a in ACTIONS if self.visit_count.get((sig, key, a), 0) > 0]
        untried = [a for a in ACTIONS if self.visit_count.get((sig, key, a), 0) == 0]
        known_safe = any(self._d_hat(key, a) <= 1.5 for a in tried)
        cross_check: List[int] = []
        if (
            known_safe
            and untried
            and self.coalition_active
            and not self.coalition_verified
            and self.trial_feature is None
            and len(self.active_features) >= 2
            and len(key) >= 2
            and res_lb >= self.public.floor + 8.0 + self.current_iface_draw() + self.public.coord_draw + probe_draw
            and self._evaluate_coalition_delta_v() is None
        ):
            sibling_key = key[:-1] + (1 - key[-1],)
            cross_check = [
                a
                for a in untried
                if self.visit_count.get((sig, sibling_key, a), 0) > 0
                and self.max_draw.get((sig, sibling_key, a), 99.0) <= 1.6
            ]
        if cross_check:
            action = cross_check[0]
        elif (
            not known_safe
            and untried
            and res_lb >= self.public.floor + 2.95 + self.current_iface_draw() + (self.public.coord_draw if self.coalition_active else 0.0) + probe_draw
        ):
            action = min(untried, key=lambda a: self._prior_action_draw(key, a, obs))
        else:
            best_d = min(self._d_hat(key, a) for a in ACTIONS)
            cands = [a for a in ACTIONS if abs(self._d_hat(key, a) - best_d) < 1e-9]
            action = min(cands, key=lambda a: self._prior_action_draw(key, a, obs))

        if self.coalition_active:
            act_draw_ub = self.max_draw[(sig, key, action)] if (sig, key, action) in self.max_draw else 2.95
            if self.public.floor + act_draw_ub + probe_draw + self.current_iface_draw() + self.public.coord_draw > res_lb:
                affordable_tried = [
                    a
                    for a in tried
                    if self.public.floor
                    + self.max_draw[(sig, key, a)]
                    + probe_draw
                    + self.current_iface_draw()
                    + self.public.coord_draw
                    <= res_lb
                ]
                if affordable_tried:
                    action = min(affordable_tried, key=lambda a: self.max_draw[(sig, key, a)])
                else:
                    self.coalition_active = False
                    self.coalition_verified = False
                    self.coalition_extensions = 0
                    self.coalition_switches += 1
                    self.coalition_rejected_until = obs.tick + 1
                    key = self.ontology_key(obs)
                    sig = self._sig()
                    best_d = min(self._d_hat(key, a) for a in ACTIONS)
                    cands = [a for a in ACTIONS if abs(self._d_hat(key, a) - best_d) < 1e-9]
                    action = min(cands, key=lambda a: self._prior_action_draw(key, a, obs))

        return action, probe_draw, self.coalition_active

    def observe_outcome(self, obs: TickObservation, outcome: AgentOutcome) -> None:
        key = self.ontology_key(obs)
        sig = self._sig()
        prev_best_d = self._v_class(key)
        was_visited = self.visit_count.get((sig, key, outcome.action), 0) > 0

        cur_m = self.max_draw.get((sig, key, outcome.action), 0.0)
        self.max_draw[(sig, key, outcome.action)] = max(cur_m * 0.92, outcome.action_draw_obs)
        old_mean = self.mean_draw.get((sig, key, outcome.action), outcome.action_draw_obs)
        self.mean_draw[(sig, key, outcome.action)] = 0.65 * old_mean + 0.35 * outcome.action_draw_obs
        self.visit_count[(sig, key, outcome.action)] = self.visit_count.get((sig, key, outcome.action), 0) + 1

        fkey = self._feat_only_key(obs)
        if fkey:
            old_f = self.feat_mean_draw.get((sig, fkey, outcome.action), outcome.action_draw_obs)
            self.feat_mean_draw[(sig, fkey, outcome.action)] = 0.65 * old_f + 0.35 * outcome.action_draw_obs
        for f in self.active_features:
            fv = obs.raw_features[f]
            old_sf = self.single_feat_mean.get((f, fv, outcome.action), outcome.action_draw_obs)
            self.single_feat_mean[(f, fv, outcome.action)] = 0.65 * old_sf + 0.35 * outcome.action_draw_obs

        self.screen_history.append(
            (
                obs.coarse_label,
                dict(obs.raw_features),
                obs.partner_witness_bit,
                outcome.action,
                outcome.action_draw_obs,
            )
        )
        if len(self.screen_history) > 28:
            self.screen_history.pop(0)

        if outcome.action_draw_obs > 2.2:
            self.recent_high_draws.append(outcome.action_draw_obs)
            if len(self.recent_high_draws) > 4:
                self.recent_high_draws.pop(0)

        all_tried = all(self.visit_count.get((sig, key, a), 0) > 0 for a in ACTIONS)
        if (was_visited and outcome.action_draw_obs > prev_best_d + 0.8) or (
            all_tried and self._v_class(key) > 2.0
        ):
            self.unexplained_residuals += 1
        elif outcome.action_draw_obs <= 1.5:
            self.unexplained_residuals = max(0, self.unexplained_residuals - 1)

        partner_est = (
            (obs.partner_c_obs - obs.partner_d_obs)
            if (self.coalition_active and obs.partner_present)
            else 0.0
        )
        # Keep res_obs_history and net_flow_history strictly index-aligned without independent truncation
        net_flow = (
            outcome.renewal_obs
            + partner_est
            - outcome.action_draw_obs
            - outcome.probe_drawn
            - outcome.iface_drawn
            - outcome.coord_drawn
        )
        self.net_flow_history.append(net_flow)

        net_drain = max(
            0.0,
            outcome.action_draw_obs
            + outcome.iface_drawn
            + outcome.coord_drawn
            - outcome.renewal_obs,
        )
        self.recent_net_drains.append(net_drain)
        if len(self.recent_net_drains) > 10:
            self.recent_net_drains.pop(0)

        if self.trial_feature is not None and self.trial_ticks_left > 0:
            base_k = self._base_key_without(obs, self.trial_feature)
            f_val = obs.raw_features[self.trial_feature]
            self.trial_records.append((base_k, f_val, outcome.action, outcome.action_draw_obs))
            self.trial_raw_records.append(
                (obs.coarse_label, dict(obs.raw_features), obs.partner_witness_bit, outcome.action, outcome.action_draw_obs)
            )
            self.trial_ticks_left -= 1


@dataclass
class EpisodeSummary:
    """Deterministic per-episode metrics for one (regime, architecture, seed)."""

    regime_id: str
    architecture: str
    seed: int
    survived: bool
    collapse_tick: Optional[int]
    min_reserve: float
    final_reserve: float
    mean_step_worst_draw: float
    mean_iface_draw: float
    mean_physical_burden: float
    final_iface_draw: float
    final_num_features: int
    probe_count: int
    rejected_probes: int
    coalition_fraction: float
    active_features_final: Tuple[str, ...]


def make_agent(
    architecture: str,
    cfg: RegimeConfig,
    rng: random.Random,
) -> BaseAdaptiveAgent:
    """Instantiate one of the registered adaptive architectures with PublicSpec only."""
    public = public_spec_from_config(cfg)
    if architecture == "FixedO0-ActiveInference":
        return FixedO0ActiveInferenceAgent(public, rng)
    if architecture == "PredError-Refine":
        return PredErrorRefineAgent(public, rng)
    if architecture == "Ungated-Refine":
        return UngatedRefineAgent(public, rng)
    if architecture == "OpenViability-J":
        return OpenViabilityJAgent(public, rng, allow_coalition=True)
    if architecture == "OpenViability-J-Solo":
        return OpenViabilityJAgent(public, rng, allow_coalition=False)
    raise ValueError(f"Unknown architecture: {architecture}")


def run_episode(
    cfg: RegimeConfig,
    architecture: str,
    seed: int,
    candidate_order: Optional[Sequence[str]] = None,
) -> EpisodeSummary:
    """Run one deterministic episode for `(cfg, architecture, seed)`."""
    derived = derive_seed(cfg.regime_id, seed)
    env_rng = random.Random(derived)
    agent_rng = random.Random(derived ^ 0x9E3779B97F4A7C15)

    if candidate_order is None:
        order = list(ALL_PROBE_FEATURES)
        order_rng = random.Random(derived ^ 0x517CC1B727220A95)
        order_rng.shuffle(order)
        chosen_order: Tuple[str, ...] = tuple(order)
    else:
        chosen_order = tuple(candidate_order)

    env = MultiSiteSubstrate(cfg, env_rng, candidate_features=chosen_order)
    agent = make_agent(architecture, cfg, agent_rng)

    min_res = env.res
    worst_draw_trace: List[float] = []
    iface_draw_trace: List[float] = []
    coalition_ticks = 0

    for _ in range(cfg.horizon):
        obs = env.observe(agent.coalition_active)
        action, probe_draw, coalition_active = agent.select_action_and_adapt(obs)
        if coalition_active:
            coalition_ticks += 1
        iface_val = agent.current_iface_draw()
        rec = env.step(
            action=action,
            probe_draw=probe_draw,
            iface_draw_val=iface_val,
            coalition_active=coalition_active,
            active_features=agent.active_features,
            obs_for_fiber=obs,
        )
        agent.observe_outcome(obs, rec.agent_outcome)

        min_res = min(min_res, rec.pre_renewal_res, rec.res_true_after)
        worst_draw_trace.append(rec.step_worst_draw)
        iface_draw_trace.append(rec.iface_draw_true)
        if rec.agent_outcome.collapsed:
            break

    ticks_run = len(worst_draw_trace)
    mean_worst = sum(worst_draw_trace) / ticks_run if ticks_run > 0 else 0.0
    mean_iface = sum(iface_draw_trace) / ticks_run if ticks_run > 0 else 0.0
    mean_burden = mean_worst + mean_iface
    return EpisodeSummary(
        regime_id=cfg.regime_id,
        architecture=architecture,
        seed=seed,
        survived=not env.collapsed,
        collapse_tick=env.collapse_tick,
        min_reserve=round(min_res, 6),
        final_reserve=round(env.res, 6),
        mean_step_worst_draw=round(mean_worst, 6),
        mean_iface_draw=round(mean_iface, 6),
        mean_physical_burden=round(mean_burden, 6),
        final_iface_draw=round(agent.current_iface_draw(), 6),
        final_num_features=len(agent.active_features),
        probe_count=agent.probe_count,
        rejected_probes=agent.rejected_probes,
        coalition_fraction=round(coalition_ticks / max(1, ticks_run), 6),
        active_features_final=tuple(agent.active_features),
    )


def exact_one_sided_sign_test(wins: int, losses: int) -> float:
    """Exact binomial one-sided p-value for H1: P(win) > 0.5 ignoring ties."""
    n = wins + losses
    if n == 0:
        return 1.0
    denom = float(1 << n)
    tail = sum(math.comb(n, k) for k in range(wins, n + 1))
    return min(1.0, tail / denom)
