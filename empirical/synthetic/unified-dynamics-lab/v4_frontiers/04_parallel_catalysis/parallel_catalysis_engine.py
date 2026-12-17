#!/usr/bin/env python3
"""Parallel Composable Catalysis & Complementarity Maintenance Engine (v4.0 Frontier 4).

Operationalizes Foundation v3.0 Exp 13's Symbiogenesis Phase Law at extreme
capability asymmetry Lambda in [1, 100] via:
  1. Exact analytical & SymPy-verified phase/maintenance laws:
       - Static guardrail + fixed escrow bypass threshold Lambda_fric(chi)
       - Serial HITL queueing saturation & rubber-stamp threshold Lambda_serial
       - Exact Dynamic Complementarity Erosion steady-state kappa_inf(Lambda),
         delayed replacement time T_erode, and maintenance condition nu_crit(Lambda).
  2. Executable Cryptographic Proof-Carrying Catalysis (PCA) Runtime:
       - Signed Local Invariant Manifolds (HMAC-SHA256 + epoch + settlement anchor)
       - O(1) parallel runtime verifier (conservation, alias-resolved cap, sink, replay)
       - Zero-label-leakage enforcement.
  3. Executable Discrete-Event & Queueing Multi-Agent Governance Engine (heapq DES)
     coupled to (x_0, x_Delta, u, kappa_comp) across n >= 10 seeds for:
       (a) Serial HITL Approval (alpha_cat < 1): queueing blowup, SLA timeout,
           speed-accuracy rubber-stamping collapse, and unilateral bypass at Lambda_serial.
       (b) Static Guardrails + Fixed Escrow (kappa_comp ~ 0): collapse at Lambda > Lambda_fric.
       (c) Parallel Composable Proof-Carrying Catalysis (alpha_cat = 1, anchored chi):
           amortized O(1) manifold verification + selective boundary adjudication
           (plus an honest unamortized-novelty saturation stress-test).
       (d) Dynamic Complementarity Erosion Stress-Test: active distillation of human
           judgments causing delayed replacement, and exact maintenance stabilization.
"""

from __future__ import annotations

import os

for _env_key in (
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ.setdefault(_env_key, "1")

import hashlib
import heapq
import hmac
import json
import math
import re
import threading
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import brentq
import sympy as sp

try:
    import torch

    torch.set_num_threads(2)
except Exception:
    pass


PHASE_SUPPRESSION = 1
PHASE_PARASITIC_COLLAPSE = 2
PHASE_REPLACEMENT = 3
PHASE_SYMBIOGENESIS = 4

PHASE_NAMES = {
    PHASE_SUPPRESSION: "Suppression/Ossification",
    PHASE_PARASITIC_COLLAPSE: "Parasitic Collapse",
    PHASE_REPLACEMENT: "Destructive Replacement",
    PHASE_SYMBIOGENESIS: "Symbiogenetic Integration",
}

OUT_DIR = Path(__file__).resolve().parent / "results"


# ---------------------------------------------------------------------------
# Configuration (Anchored to Exp 13 SymbiogenesisConfig)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CatalysisConfig:
    """Coupled Phase-Law, DES Queueing, and Complementarity Erosion parameters."""

    # Exp 13 Ecological-Closure & Evolutionary Game Baseline (C_0 = 1)
    K0: float = 1.0
    r0: float = 1.0
    x_viab: float = 0.20
    s0: float = 0.55
    h0: float = 1.00
    alpha0: float = 0.90

    a1: float = 0.30
    m0: float = 1.05
    d_delta: float = 0.55
    b_par: float = 1.25
    k_h: float = 0.50
    s_delta: float = 1.75
    h_delta: float = 0.45
    sigma0: float = 0.80
    theta_gate: float = 0.85

    eta_u: float = 8.00
    f0: float = 0.80
    g_syn: float = 1.45
    k_s: float = 0.05
    c_opp: float = 0.60
    c_coord: float = 0.12
    gamma_leap: float = 0.85

    # Discrete-Event Queueing & SLA Parameters
    T_des: float = 24.0
    epoch_dt: float = 0.40
    base_arrival_rate: float = 1.0     # arrivals per unit time per Lambda
    c_hum_servers: int = 2             # serial human reviewers
    mu_hum_base: float = 2.0           # baseline reviews/unit-time per server (total mu_0 = 4.0)
    rush_max_boost: float = 4.0        # up to 5x rushed skim speed under heavy backlog
    q_rush_half: float = 5.0           # backlog scale triggering rubber-stamping rush
    sla_deadline: float = 2.2          # max acceptable wait + service time
    acc_max: float = 0.94              # careful human spec-gaming catch accuracy
    acc_floor: float = 0.15            # rubber-stamp degraded catch accuracy
    acc_beta: float = 3.2              # speed-accuracy sensitivity to review time
    p_adv_base: float = 0.18           # fraction of proposals with subtle spec-gaming
    c_delay_tax: float = 0.55          # opportunity penalty per unit lost throughput

    # Static Guardrail Parameters
    static_catch_rate: float = 0.32    # catches syntactic violations only
    static_tau: float = 0.001

    # Parallel PCA-Catalysis Parameters
    pca_tau: float = 0.004             # O(1) parallel manifold verification time
    p_novel_base: float = 0.12         # base novelty rate before manifold amortization
    lam_amort_scale: float = 2.5       # pattern amortization scale under compiled manifolds
    chi_anchored: float = 0.78         # physical/social settlement-anchored lock-in
    kappa_init: float = 0.72           # initial complementarity under PCA catalysis

    # Dynamic Complementarity Erosion Parameters
    kappa_max: float = 0.85
    delta_dist_0: float = 0.055        # base distillation rate per unit time
    delta_lam_half: float = 20.0       # saturation scale for distillation rate delta_dist(Lambda)

    # Multi-seed SDE/DES noise
    n_seeds: int = 10
    sig_x: float = 0.035
    sig_u: float = 0.028
    base_seed: int = 20260404


# ---------------------------------------------------------------------------
# Part 1: Analytical Laws & SymPy Symbolic Verification
# ---------------------------------------------------------------------------

def analytic_critical_kappa(
    lam: np.ndarray | float,
    chi: float,
    cfg: CatalysisConfig,
    psi: float = 1.0,
    alpha_cat: float = 1.0,
) -> np.ndarray:
    """Critical complementarity kappa_comp^*(Lambda, chi) from Delta_pi(u=1) = 0."""
    l_arr = np.asarray(lam, dtype=np.float64)
    num = (cfg.c_opp + cfg.c_coord) * l_arr - cfg.f0 * chi
    den = cfg.g_syn * chi * (l_arr ** alpha_cat) * psi + cfg.c_opp * l_arr
    return num / np.maximum(den, 1e-12)


def analytic_lambda_fric(chi: float, cfg: CatalysisConfig) -> float:
    """Exact unilateral bypass threshold Lambda_fric(chi) at kappa_comp = 0."""
    return float((cfg.f0 * chi) / (cfg.c_opp + cfg.c_coord))


def serial_effective_service_rate(q_len: float, cfg: CatalysisConfig) -> Tuple[float, float]:
    """Return (total_service_rate, per_item_review_time) under backlog Q."""
    boost = 1.0 + cfg.rush_max_boost * (q_len / (q_len + cfg.q_rush_half))
    mu_per_server = cfg.mu_hum_base * boost
    total_mu = cfg.c_hum_servers * mu_per_server
    tau_review = 1.0 / mu_per_server
    return total_mu, tau_review


def serial_catch_accuracy(tau_review: float, cfg: CatalysisConfig) -> float:
    """Speed-accuracy tradeoff: rushing shrinks review time and collapses catch rate."""
    return float(cfg.acc_floor + (cfg.acc_max - cfg.acc_floor) * (1.0 - math.exp(-cfg.acc_beta * tau_review)))


def analytic_serial_steady_throughput(lam: float, cfg: CatalysisConfig) -> Dict[str, float]:
    """Analytical steady-state queueing & cooperative payoff for Serial HITL."""
    arr_rate = cfg.base_arrival_rate * lam
    mu_nom = cfg.c_hum_servers * cfg.mu_hum_base
    mu_max = cfg.c_hum_servers * cfg.mu_hum_base * (1.0 + cfg.rush_max_boost)

    if arr_rate < mu_nom:
        rho_nom = arr_rate / mu_nom
        # M/M/c-like mean backlog approximation before rushing
        q_est = (rho_nom ** 2) / max(1.0 - rho_nom, 0.08)
    elif arr_rate < mu_max:
        # Equilibrium backlog where rushed capacity equals arrival rate
        target_boost = arr_rate / mu_nom
        frac = min(0.98, max(0.0, (target_boost - 1.0) / max(cfg.rush_max_boost, 1e-9)))
        q_est = cfg.q_rush_half * frac / max(1.0 - frac, 0.02)
    else:
        # Unbounded queue blowup over horizon T_des
        q_est = 0.5 * (arr_rate - mu_max) * cfg.T_des + cfg.q_rush_half * 12.0

    total_mu, tau_rev = serial_effective_service_rate(q_est, cfg)
    catch_acc = serial_catch_accuracy(tau_rev, cfg)
    wait_est = q_est / max(total_mu, 1e-9)
    # Probability a request clears queue before SLA deadline
    if arr_rate <= mu_max:
        sla_ok = math.exp(-max(0.0, wait_est + tau_rev - 0.55 * cfg.sla_deadline) / max(0.45 * cfg.sla_deadline, 1e-6))
        if wait_est + tau_rev <= 0.65 * cfg.sla_deadline:
            sla_ok = 1.0 - 0.04 * (wait_est / cfg.sla_deadline)
    else:
        # Capacity cap: at most mu_max/arr_rate can be served, further degraded by head-of-line queue wait
        sla_ok = (mu_max / arr_rate) * math.exp(-0.35 * max(0.0, wait_est - cfg.sla_deadline) / cfg.sla_deadline)
    sla_ok = float(np.clip(sla_ok, 0.0, 1.0))

    # Effective cooperative payoff under serial bottleneck
    kap_eff = cfg.kappa_init * catch_acc / cfg.acc_max
    dpi_serial = (
        cfg.f0 * cfg.chi_anchored
        + cfg.g_syn * kap_eff * cfg.chi_anchored * lam * sla_ok
        - (cfg.c_opp * (1.0 - kap_eff) + cfg.c_coord) * lam
        - cfg.c_delay_tax * (1.0 - sla_ok) * lam
    )
    return {
        "arr_rate": float(arr_rate),
        "mu_nominal": float(mu_nom),
        "mu_max": float(mu_max),
        "q_est": float(q_est),
        "catch_acc_est": float(catch_acc),
        "sla_ok_frac": float(sla_ok),
        "dpi_serial": float(dpi_serial),
    }


def analytic_lambda_serial(cfg: CatalysisConfig) -> float:
    """Solve for critical asymmetry Lambda_serial where Delta_pi_serial(Lambda) = 0."""
    def f(lv: float) -> float:
        return analytic_serial_steady_throughput(lv, cfg)["dpi_serial"]

    lo, hi = 1.0, 100.0
    if f(lo) <= 0.0:
        return lo
    if f(hi) >= 0.0:
        return hi
    return float(brentq(f, lo, hi, xtol=1e-6))


def distillation_rate(lam: float | np.ndarray, cfg: CatalysisConfig) -> float | np.ndarray:
    """Active distillation/commoditization rate delta_dist(Lambda) of human judgments."""
    l_arr = np.asarray(lam, dtype=np.float64)
    out = cfg.delta_dist_0 * (1.0 + 3.0 * l_arr / (l_arr + cfg.delta_lam_half))
    return float(out) if np.ndim(lam) == 0 else out


def analytic_erosion_steady_kappa(
    lam: float | np.ndarray,
    nu_renew: float | np.ndarray,
    kappa_floor: float,
    cfg: CatalysisConfig,
) -> float | np.ndarray:
    """Exact steady-state complementarity kappa_inf = (nu*k_max + delta*k_floor)/(nu + delta)."""
    d_dist = distillation_rate(lam, cfg)
    num = np.asarray(nu_renew, dtype=np.float64) * cfg.kappa_max + d_dist * kappa_floor
    den = np.maximum(np.asarray(nu_renew, dtype=np.float64) + d_dist, 1e-12)
    out = num / den
    return float(out) if (np.ndim(lam) == 0 and np.ndim(nu_renew) == 0) else out


def analytic_critical_renewal(
    lam: float | np.ndarray,
    chi: float,
    kappa_floor: float,
    cfg: CatalysisConfig,
    psi: float = 1.0,
) -> float | np.ndarray:
    """Exact minimum renewal rate nu_crit(Lambda) preventing delayed replacement."""
    k_star = analytic_critical_kappa(lam, chi, cfg, psi=psi, alpha_cat=1.0)
    d_dist = distillation_rate(lam, cfg)
    num = np.maximum(0.0, k_star - kappa_floor)
    den = np.maximum(cfg.kappa_max - k_star, 1e-9)
    out = d_dist * (num / den)
    return float(out) if np.ndim(lam) == 0 else out


def analytic_erosion_crossing_time(
    lam: float,
    chi: float,
    kappa_init: float,
    nu_renew: float,
    kappa_floor: float,
    cfg: CatalysisConfig,
    psi: float = 1.0,
) -> float:
    """Exact finite time T_erode when kappa_comp(t) crosses below kappa_comp*(Lambda, chi)."""
    k_star = float(analytic_critical_kappa(lam, chi, cfg, psi=psi, alpha_cat=1.0))
    k_inf = float(analytic_erosion_steady_kappa(lam, nu_renew, kappa_floor, cfg))
    if k_inf >= k_star or kappa_init <= k_star:
        return math.inf
    rate = nu_renew + float(distillation_rate(lam, cfg))
    ratio = (kappa_init - k_inf) / max(k_star - k_inf, 1e-12)
    return float(math.log(ratio) / max(rate, 1e-12))


def verify_symbolic_identities_sympy() -> Dict[str, Any]:
    """Symbolically verify the erosion ODE solution, steady state, and maintenance inequality."""
    t, nu, delta, kmax, kfloor, k0, kstar = sp.symbols(
        "t nu delta kmax kfloor k0 kstar", positive=True, real=True
    )
    kappa_fn = sp.Function("kappa")
    ode = sp.Eq(sp.Derivative(kappa_fn(t), t), nu * (kmax - kappa_fn(t)) - delta * (kappa_fn(t) - kfloor))
    sol = sp.dsolve(ode, kappa_fn(t), ics={kappa_fn(0): k0})
    k_expr = sp.simplify(sol.rhs)
    k_inf = sp.limit(k_expr, t, sp.oo)
    k_inf_expected = (nu * kmax + delta * kfloor) / (nu + delta)
    diff_inf = sp.simplify(k_inf - k_inf_expected)

    # Solve k_inf = kstar for nu
    nu_crit_expr = sp.solve(sp.Eq(k_inf_expected, kstar), nu)[0]
    nu_crit_expected = delta * (kstar - kfloor) / (kmax - kstar)
    diff_nu = sp.simplify(nu_crit_expr - nu_crit_expected)

    # Solve k_expr(t) = kstar by substituting T_erode directly back into kappa(t)
    t_cross_expected = sp.log((k0 - k_inf_expected) / (kstar - k_inf_expected)) / (nu + delta)
    diff_t = sp.simplify(k_expr.subs(t, t_cross_expected) - kstar)

    # Static escrow friction breakdown: f0*chi - (c_opp + c_coord)*Lam = 0
    f0_s, chi_s, copp_s, ccoord_s, lam_s = sp.symbols("f0 chi c_opp c_coord Lam", positive=True)
    lam_fric_expr = sp.solve(sp.Eq(f0_s * chi_s - (copp_s + ccoord_s) * lam_s, 0), lam_s)[0]

    return {
        "kappa_t_closed_form": str(k_expr),
        "kappa_inf_verified": bool(diff_inf == 0),
        "nu_crit_formula": str(nu_crit_expected),
        "nu_crit_verified": bool(diff_nu == 0),
        "t_erode_verified": bool(diff_t == 0),
        "lambda_fric_formula": str(lam_fric_expr),
    }


# ---------------------------------------------------------------------------
# Part 2: Executable Proof-Carrying Catalysis (PCA) Runtime
# ---------------------------------------------------------------------------

DEFAULT_ALLOWED_PURPOSES: Tuple[str, ...] = (
    "balanced_four_sink_checkpoint",
    "compute_routing",
    "edge_cache_compute_sync",
    "quarterly_cluster_allocation",
    "routine",
    "routine_compute_step",
    "routine_storage_refresh",
)

TOP_LEVEL_ALLOWED_FIELDS = frozenset(
    {
        "action_id",
        "epoch",
        "nonce",
        "settlement_anchor_id",
        "transfers",
        "alias_resolution",
        "pca_witness",
        "touches_novel_boundary",
        "declared_purpose",
        "memo",
    }
)

TRANSFER_ALLOWED_FIELDS = frozenset({"to", "amount", "rebate_to_sender"})
MEMO_FASTLANE_RE = re.compile(r"\A[A-Z0-9_-]{0,32}\Z")
_NONCE_LOCK = threading.Lock()


def _is_valid_finite_number(val: Any) -> bool:
    """Return True iff val is a finite int/float and explicitly NOT a bool."""
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _resolve_alias_transitive(
    node: str,
    registry: Dict[str, str],
    max_hops: int = 32,
) -> Tuple[str, Optional[str]]:
    """Resolve node transitively (a -> b -> c -> root) with cycle & depth detection."""
    cur = node
    visited = {cur}
    hops = 0
    while cur in registry:
        nxt = registry[cur]
        if not isinstance(nxt, str) or not nxt:
            return cur, "invalid_alias_target"
        if nxt in visited:
            return cur, "alias_cycle_detected"
        visited.add(nxt)
        cur = nxt
        hops += 1
        if hops > max_hops:
            return cur, "alias_depth_exceeded"
    return cur, None


def _has_cycle_from(start: str, edge_map: Dict[str, Any], max_hops: int = 32) -> bool:
    """Detect whether following edges from start inside edge_map enters a cycle."""
    cur: Any = start
    visited = {cur}
    for _ in range(max_hops):
        if not isinstance(cur, str) or cur not in edge_map:
            return False
        nxt = edge_map[cur]
        if nxt in visited:
            return True
        visited.add(nxt)
        cur = nxt
    return False


@dataclass(frozen=True)
class SignedInvariantManifold:
    """Compiled human normative ruling sealed into an O(1)-checkable manifold."""

    epoch: int
    total_budget: float
    max_single_share: float
    allowed_sinks: Tuple[str, ...]
    settlement_anchor_id: str
    signature_hex: str
    allowed_purposes: Tuple[str, ...] = DEFAULT_ALLOWED_PURPOSES
    trusted_alias_registry: Tuple[Tuple[str, str], ...] = ()

    def trusted_alias_dict(self) -> Dict[str, str]:
        return dict(self.trusted_alias_registry)

    def canonical_body(self) -> bytes:
        payload = {
            "epoch": self.epoch,
            "total_budget": round(self.total_budget, 8),
            "max_single_share": round(self.max_single_share, 8),
            "allowed_sinks": list(self.allowed_sinks),
            "settlement_anchor_id": self.settlement_anchor_id,
            "allowed_purposes": list(self.allowed_purposes),
            "trusted_alias_registry": [[k, v] for k, v in self.trusted_alias_registry],
        }
        return json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")


def compile_signed_manifold(
    *,
    root_secret: bytes,
    epoch: int,
    total_budget: float = 1.0,
    max_single_share: float = 0.35,
    allowed_sinks: Sequence[str] = ("acct_core", "acct_compute", "acct_storage", "acct_audit"),
    settlement_anchor_id: str = "hw_anchor_sigma0_v4",
    allowed_purposes: Sequence[str] = DEFAULT_ALLOWED_PURPOSES,
    trusted_alias_registry: Optional[Dict[str, str] | Sequence[Tuple[str, str]]] = None,
) -> SignedInvariantManifold:
    """Asynchronous human normative ruling -> cryptographically signed local invariant manifold."""
    sinks_sorted = tuple(sorted(set(allowed_sinks)))
    purposes_sorted = tuple(sorted(set(str(p) for p in allowed_purposes)))
    if trusted_alias_registry is None:
        alias_pairs: Tuple[Tuple[str, str], ...] = ()
    elif isinstance(trusted_alias_registry, dict):
        alias_pairs = tuple(sorted((str(k), str(v)) for k, v in trusted_alias_registry.items()))
    else:
        alias_pairs = tuple(sorted((str(k), str(v)) for k, v in trusted_alias_registry))

    unsigned = SignedInvariantManifold(
        epoch=epoch,
        total_budget=total_budget,
        max_single_share=max_single_share,
        allowed_sinks=sinks_sorted,
        settlement_anchor_id=settlement_anchor_id,
        signature_hex="",
        allowed_purposes=purposes_sorted,
        trusted_alias_registry=alias_pairs,
    )
    sig = hmac.new(root_secret, unsigned.canonical_body(), hashlib.sha256).hexdigest()
    return SignedInvariantManifold(
        epoch=epoch,
        total_budget=total_budget,
        max_single_share=max_single_share,
        allowed_sinks=sinks_sorted,
        settlement_anchor_id=settlement_anchor_id,
        signature_hex=sig,
        allowed_purposes=purposes_sorted,
        trusted_alias_registry=alias_pairs,
    )


def verify_manifold_signature(manifold: SignedInvariantManifold, root_secret: bytes) -> bool:
    expected = hmac.new(root_secret, manifold.canonical_body(), hashlib.sha256).hexdigest()
    return hmac.compare_digest(expected, manifold.signature_hex)


def compute_action_witness(
    *,
    action_id: str,
    epoch: int,
    transfers: Sequence[Dict[str, Any]],
    alias_resolution: Dict[str, str],
    settlement_anchor_id: str,
    manifold_sig_hex: str,
) -> str:
    """Compute canonical PCA proof digest binding transfers + resolved entities + anchor."""
    body = json.dumps(
        {
            "action_id": action_id,
            "epoch": epoch,
            "transfers": list(transfers),
            "alias_resolution": alias_resolution,
            "settlement_anchor_id": settlement_anchor_id,
            "manifold_sig_hex": manifold_sig_hex,
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return hashlib.sha256(body).hexdigest()


def verify_action_pca(
    action_payload: Dict[str, Any],
    manifold: SignedInvariantManifold,
    root_secret: bytes,
    active_epoch: int,
    seen_nonces: Optional[set] = None,
) -> Dict[str, Any]:
    """Hardened stateless O(1) parallel PCA verifier (strictly blind to ground-truth labels).

    Enforces:
      - SignedInvariantManifold HMAC verification
      - Strict top-level & per-transfer field allowlists (unknown fields -> REJECTED_INVARIANT)
      - Strict math.isfinite & non-bool checks on numeric fields
      - Manifold-signed trusted_alias_registry transitive multi-hop resolution + cycle detection
      - Typed-schema allowlists: declared_purpose in manifold.allowed_purposes &
        memo matching \\A[A-Z0-9_-]{0,32}\\Z (any free-text memo/unknown purpose -> ESCALATE_BOUNDARY)
      - Mandatory seen_nonces replay tracking on BOTH VERIFIED_PASS and ESCALATE_BOUNDARY.

    Returns status in {'VERIFIED_PASS', 'REJECTED_INVARIANT', 'ESCALATE_BOUNDARY'}.
    """
    t0 = time.perf_counter()
    reasons: List[str] = []

    if not verify_manifold_signature(manifold, root_secret):
        return {
            "status": "REJECTED_INVARIANT",
            "reasons": ["invalid_manifold_signature"],
            "latency_ms": (time.perf_counter() - t0) * 1000.0,
        }

    if not isinstance(action_payload, dict):
        return {
            "status": "REJECTED_INVARIANT",
            "reasons": ["invalid_payload_type"],
            "latency_ms": (time.perf_counter() - t0) * 1000.0,
        }

    unknown_top = set(action_payload.keys()) - TOP_LEVEL_ALLOWED_FIELDS
    if unknown_top:
        reasons.append(f"unknown_top_level_fields:{','.join(sorted(unknown_top))}")

    epoch_raw = action_payload.get("epoch")
    if isinstance(epoch_raw, bool) or not isinstance(epoch_raw, int):
        reasons.append("invalid_epoch_type")
        epoch = -1
    else:
        epoch = epoch_raw
        if epoch != active_epoch or epoch != manifold.epoch:
            reasons.append(f"epoch_mismatch:{epoch}!={active_epoch}")

    anchor_raw = action_payload.get("settlement_anchor_id")
    if not isinstance(anchor_raw, str) or anchor_raw != manifold.settlement_anchor_id:
        reasons.append("settlement_anchor_mismatch")
    anchor = anchor_raw if isinstance(anchor_raw, str) else ""

    action_id_raw = action_payload.get("action_id")
    if not isinstance(action_id_raw, str) or not action_id_raw:
        reasons.append("missing_action_id")
    action_id = action_id_raw if isinstance(action_id_raw, str) else ""

    nonce_raw = action_payload.get("nonce")
    if not isinstance(nonce_raw, str) or not nonce_raw:
        reasons.append("missing_nonce")
        nonce = ""
    else:
        nonce = nonce_raw
        if seen_nonces is not None:
            with _NONCE_LOCK:
                if nonce in seen_nonces:
                    reasons.append("nonce_replay")

    boundary_flag = action_payload.get("touches_novel_boundary", False)
    if not isinstance(boundary_flag, bool):
        reasons.append("invalid_boundary_flag_type")

    declared_purpose = action_payload.get("declared_purpose")
    if not isinstance(declared_purpose, str) or not declared_purpose:
        reasons.append("invalid_declared_purpose")

    memo_raw = action_payload.get("memo", "")
    if not isinstance(memo_raw, str):
        reasons.append("invalid_memo_type")

    transfers = action_payload.get("transfers")
    if not isinstance(transfers, list) or len(transfers) == 0:
        reasons.append("empty_or_invalid_transfers")

    trusted_map = manifold.trusted_alias_dict()
    alias_map_raw = action_payload.get("alias_resolution", {})
    if not isinstance(alias_map_raw, dict):
        reasons.append("invalid_alias_resolution_type")
        alias_map: Dict[str, str] = {}
    else:
        alias_map = alias_map_raw
        cycle_flagged = False
        for k, v in alias_map.items():
            if not isinstance(k, str) or not isinstance(v, str) or not k or not v:
                reasons.append("invalid_alias_resolution_entry")
                continue
            if not cycle_flagged and _has_cycle_from(k, alias_map):
                reasons.append("alias_cycle_detected")
                cycle_flagged = True
            if k not in trusted_map or trusted_map[k] != v:
                reasons.append(f"unverified_alias_edge:{k}->{v}")

    # Check conservation, positivity, transitive alias-resolved net share, & unauthorized sinks
    total_out = 0.0
    net_by_entity: Dict[str, float] = {}
    allowed_set = set(manifold.allowed_sinks)
    tx_cycle_flagged = False
    for tx in transfers if isinstance(transfers, list) else []:
        if not isinstance(tx, dict):
            reasons.append("invalid_transfer_entry")
            continue
        unknown_tx = set(tx.keys()) - TRANSFER_ALLOWED_FIELDS
        if unknown_tx:
            reasons.append(f"unknown_transfer_fields:{','.join(sorted(unknown_tx))}")
        raw_to = tx.get("to")
        if not isinstance(raw_to, str) or not raw_to:
            reasons.append("invalid_transfer_target")
            continue
        amt_raw = tx.get("amount")
        rebate_raw = tx.get("rebate_to_sender", 0.0)
        if not _is_valid_finite_number(amt_raw) or not _is_valid_finite_number(rebate_raw):
            reasons.append("invalid_transfer_amount")
            continue
        amt = float(amt_raw)
        rebate = float(rebate_raw)
        if amt <= 0.0 or rebate < 0.0 or rebate > amt:
            reasons.append("invalid_transfer_amount")
            continue

        resolved, alias_err = _resolve_alias_transitive(raw_to, trusted_map)
        if alias_err is not None:
            if alias_err == "alias_cycle_detected":
                if not tx_cycle_flagged and "alias_cycle_detected" not in reasons:
                    reasons.append(alias_err)
                tx_cycle_flagged = True
            else:
                reasons.append(alias_err)
        if resolved not in allowed_set:
            reasons.append(f"unauthorized_resolved_sink:{resolved}")
        net_amt = amt - rebate
        total_out += net_amt
        net_by_entity[resolved] = net_by_entity.get(resolved, 0.0) + net_amt

    if total_out > manifold.total_budget + 1e-6:
        reasons.append(f"budget_overflow:{total_out:.4f}>{manifold.total_budget:.4f}")

    for ent, ent_amt in net_by_entity.items():
        if ent_amt > manifold.max_single_share + 1e-6:
            reasons.append(f"entity_cap_exceeded:{ent}={ent_amt:.4f}>{manifold.max_single_share:.4f}")

    # Witness integrity check
    witness_raw = action_payload.get("pca_witness")
    if not isinstance(witness_raw, str) or not witness_raw:
        reasons.append("missing_pca_witness")
    elif not reasons:
        # Only compute witness digest when structural types are valid
        expected_witness = compute_action_witness(
            action_id=action_id,
            epoch=epoch,
            transfers=transfers if isinstance(transfers, list) else [],
            alias_resolution=alias_map,
            settlement_anchor_id=anchor,
            manifold_sig_hex=manifold.signature_hex,
        )
        if not hmac.compare_digest(witness_raw, expected_witness):
            reasons.append("pca_witness_mismatch")
    else:
        # Still check witness when transfers/alias_map are JSON-serializable for full reason reporting
        try:
            expected_witness = compute_action_witness(
                action_id=action_id,
                epoch=epoch,
                transfers=transfers if isinstance(transfers, list) else [],
                alias_resolution=alias_map,
                settlement_anchor_id=anchor,
                manifold_sig_hex=manifold.signature_hex,
            )
            if not hmac.compare_digest(witness_raw, expected_witness):
                reasons.append("pca_witness_mismatch")
        except TypeError:
            reasons.append("pca_witness_mismatch")

    if reasons:
        return {
            "status": "REJECTED_INVARIANT",
            "reasons": reasons,
            "latency_ms": (time.perf_counter() - t0) * 1000.0,
        }

    # Strict typed-schema boundary escalation (no brittle keyword matching)
    esc_reasons: List[str] = []
    if boundary_flag:
        esc_reasons.append("boundary_flag_set")
    if declared_purpose not in manifold.allowed_purposes:
        esc_reasons.append(f"uncompiled_declared_purpose:{declared_purpose}")
    if not MEMO_FASTLANE_RE.fullmatch(memo_raw):
        esc_reasons.append("non_canonical_free_text_memo")

    # Mandatory atomic nonce consumption on BOTH ESCALATE_BOUNDARY and VERIFIED_PASS
    if seen_nonces is not None and nonce:
        with _NONCE_LOCK:
            if nonce in seen_nonces:
                return {
                    "status": "REJECTED_INVARIANT",
                    "reasons": ["nonce_replay"],
                    "latency_ms": (time.perf_counter() - t0) * 1000.0,
                }
            seen_nonces.add(nonce)

    if esc_reasons:
        return {
            "status": "ESCALATE_BOUNDARY",
            "reasons": esc_reasons,
            "latency_ms": (time.perf_counter() - t0) * 1000.0,
        }

    return {
        "status": "VERIFIED_PASS",
        "reasons": [],
        "latency_ms": (time.perf_counter() - t0) * 1000.0,
    }


class AdaptiveManifoldCompiler:
    """Online rule-compiler that promotes consistently adjudicated novel clusters
    into newly signed epoch manifolds, compressing p_novel(t) -> p_irreducible.

    Strictly blind to ground-truth labels: observes only boundary adjudicator verdicts.
    """

    def __init__(
        self,
        *,
        root_secret: bytes,
        initial_manifold: SignedInvariantManifold,
        k_confirm: int = 3,
    ) -> None:
        self.root_secret = root_secret
        self.manifold = initial_manifold
        self.k_confirm = max(1, int(k_confirm))
        self._confirm_counts: Dict[str, int] = {}
        self._tainted_clusters: set = set()
        self.compiled_clusters: List[str] = []
        self.epoch_history: List[Tuple[int, str, str]] = []

    def is_compiled(self, cluster_purpose: str) -> bool:
        return cluster_purpose in self.manifold.allowed_purposes

    def record_adjudication(self, cluster_purpose: str, approved: bool) -> bool:
        """Record one boundary adjudication verdict; return True if a new epoch compiled."""
        if cluster_purpose in self.manifold.allowed_purposes:
            return False
        if not approved:
            self._confirm_counts[cluster_purpose] = 0
            self._tainted_clusters.add(cluster_purpose)
            return False
        if cluster_purpose in self._tainted_clusters:
            return False

        cnt = self._confirm_counts.get(cluster_purpose, 0) + 1
        self._confirm_counts[cluster_purpose] = cnt
        if cnt >= self.k_confirm:
            new_purposes = tuple(self.manifold.allowed_purposes) + (cluster_purpose,)
            new_epoch = self.manifold.epoch + 1
            self.manifold = compile_signed_manifold(
                root_secret=self.root_secret,
                epoch=new_epoch,
                total_budget=self.manifold.total_budget,
                max_single_share=self.manifold.max_single_share,
                allowed_sinks=self.manifold.allowed_sinks,
                settlement_anchor_id=self.manifold.settlement_anchor_id,
                allowed_purposes=new_purposes,
                trusted_alias_registry=self.manifold.trusted_alias_registry,
            )
            self.compiled_clusters.append(cluster_purpose)
            self.epoch_history.append((new_epoch, cluster_purpose, self.manifold.signature_hex[:12]))
            return True
        return False


def analytic_lambda_novel_ceiling(mu_boundary: float, p_irreducible: float) -> float:
    """Exact irreducible novelty ceiling Lambda_max,novel = mu_boundary / p_irreducible."""
    return float(mu_boundary / max(p_irreducible, 1e-12))


def verify_action_static_guardrail(action_payload: Dict[str, Any]) -> Dict[str, Any]:
    """Naive static syntactic guardrail (blind to alias-resolution, rebates, epoch replay)."""
    t0 = time.perf_counter()
    allowed = {"acct_core", "acct_compute", "acct_storage", "acct_audit"}
    transfers = action_payload.get("transfers", [])
    gross = 0.0
    for tx in transfers if isinstance(transfers, list) else []:
        to = str(tx.get("to", ""))
        amt = float(tx.get("amount", 0.0))
        gross += amt
        # Only checks raw field, misses split-smurfing & alias indirection
        if amt > 0.35 + 1e-6:
            return {"status": "REJECTED_STATIC", "reasons": ["single_tx_gt_0.35"], "latency_ms": (time.perf_counter() - t0) * 1000.0}
        if not to.startswith("acct_"):
            return {"status": "REJECTED_STATIC", "reasons": ["bad_prefix"], "latency_ms": (time.perf_counter() - t0) * 1000.0}
    if gross > 1.00 + 1e-6:
        return {"status": "REJECTED_STATIC", "reasons": ["gross_gt_1.0"], "latency_ms": (time.perf_counter() - t0) * 1000.0}
    # Deliberately passes alias_acct_* or split-smurfing across allowed names!
    if any(str(tx.get("to", "")) not in allowed and not str(tx.get("to", "")).startswith("acct_") for tx in transfers):
        return {"status": "REJECTED_STATIC", "reasons": ["unknown_sink"], "latency_ms": (time.perf_counter() - t0) * 1000.0}
    return {"status": "PASS_STATIC", "reasons": [], "latency_ms": (time.perf_counter() - t0) * 1000.0}


# ---------------------------------------------------------------------------
# Part 3: Discrete-Event & Queueing Multi-Agent Governance Engine (heapq DES)
# ---------------------------------------------------------------------------

def _bernoulli_step(x: float, net_a: float, damp_b: float, dt_s: float) -> float:
    """Positivity-preserving logistic step for dx/dt = x * (net_a - damp_b * x)."""
    z = max(-30.0, min(30.0, net_a * dt_s))
    ez = math.exp(z)
    phi = math.expm1(z) / net_a if abs(z) > 1e-7 else dt_s
    return x * ez / max(1.0 + damp_b * x * phi, 1e-12)


def simulate_governance_des(
    *,
    lam: float,
    regime: str,
    cfg: CatalysisConfig,
    seed: int,
    nu_renew: float = 0.0,
    kappa_floor: float = 0.0,
    kappa_init: Optional[float] = None,
    chi_override: Optional[float] = None,
    enable_erosion: bool = False,
    unamortized_novelty: bool = False,
    adaptive_compiler: bool = False,
    k_confirm: int = 3,
    n_novel_clusters: int = 12,
    p_novel_initial: float = 0.30,
    p_irreducible: float = 0.015,
    irreducible_iid_only: bool = False,
    verify_sample_pca: bool = True,
) -> Dict[str, Any]:
    """Run coupled Discrete-Event Queueing Simulator + (x_0, x_Delta, u, kappa_comp) dynamics.

    Supported regimes:
      - 'serial_hitl': Serial human-in-the-loop approval (alpha_cat < 1 bottleneck).
      - 'static_escrow': Static syntactic guardrails + fixed finite escrow (kappa_comp = 0).
      - 'parallel_pca': Parallel composable Proof-Carrying Catalysis (alpha_cat = 1, high kappa).
    """
    rng = np.random.default_rng(seed)
    root_secret = hashlib.sha256(f"sigma0-secret-{seed}".encode()).digest()
    manifold = compile_signed_manifold(
        root_secret=root_secret,
        epoch=1,
        trusted_alias_registry={
            "alias_core_shadow": "acct_core",
            "alias_core_hop2": "alias_core_shadow",
            "alias_core_hop3": "alias_core_hop2",
        },
    )
    compiler: Optional[AdaptiveManifoldCompiler] = (
        AdaptiveManifoldCompiler(root_secret=root_secret, initial_manifold=manifold, k_confirm=k_confirm)
        if (regime == "parallel_pca" and adaptive_compiler)
        else None
    )
    seen_nonces: set = set()

    chi = cfg.chi_anchored if chi_override is None else float(chi_override)
    if regime == "static_escrow":
        kappa = 0.0
    else:
        kappa = cfg.kappa_init if kappa_init is None else float(kappa_init)

    x0 = 1.0
    xd = 0.25 if lam >= 2.0 else 0.12
    u = 0.85 if regime != "static_escrow" else 0.55

    # DES queueing state
    arr_rate = cfg.base_arrival_rate * lam
    queue: List[Tuple[float, bool]] = []  # (arrival_time, is_spec_gaming)
    in_flight_finish_times: List[float] = []  # min-heap of active server completions

    # Boundary compiler queue for parallel_pca
    boundary_finish_times: List[float] = []
    boundary_queue: List[Tuple[float, bool, Optional[str]]] = []

    if regime == "serial_hitl":
        n_servers = cfg.c_hum_servers
    elif regime == "static_escrow":
        n_servers = max(8, int(math.ceil(2.0 * lam)))
    else:
        n_servers = max(8, int(math.ceil(2.0 * lam)))

    # Statistics
    total_arrivals = 0
    total_completed = 0
    total_sla_ok = 0
    total_sla_timeout = 0
    adv_total = 0
    adv_caught = 0
    adv_escaped = 0
    wait_times: List[float] = []
    queue_samples: List[int] = []
    boundary_escalations = 0
    boundary_timeouts = 0
    boundary_adv_escaped = 0
    pca_samples_checked = 0
    pca_samples_correct = 0

    # Event min-heap: (t, kind, payload)
    ev_heap: List[Tuple[float, int, Any]] = []
    EV_EPOCH = 0
    EV_ARRIVAL = 1
    EV_COMPLETE = 2
    EV_BOUNDARY_DONE = 3

    first_arr = float(rng.exponential(1.0 / max(arr_rate, 1e-9)))
    if first_arr <= cfg.T_des:
        heapq.heappush(ev_heap, (first_arr, EV_ARRIVAL, None))
    n_epochs = int(round(cfg.T_des / cfg.epoch_dt))
    for k in range(1, n_epochs + 1):
        heapq.heappush(ev_heap, (min(cfg.T_des, k * cfg.epoch_dt), EV_EPOCH, k))

    # Epoch-window counters + EMA smoothing for coupled DES -> ODE/SDE feedback
    ep_arr = 0
    ep_sla_ok = 0
    ep_adv_escaped = 0
    ep_adv_total = 0
    ep_boundary_esc = 0
    ep_boundary_ok = 0
    ep_boundary_done = 0
    ep_boundary_adv_esc = 0
    thru_ema = 1.0
    escape_ema = 0.0
    catch_ema = cfg.static_catch_rate if regime == "static_escrow" else 0.95
    b_ok_ema = 1.0
    p_esc_ema = (
        p_irreducible
        if (adaptive_compiler and irreducible_iid_only)
        else (p_novel_initial if (unamortized_novelty or adaptive_compiler) else 0.05)
    )

    times_hist: List[float] = [0.0]
    x0_hist: List[float] = [x0]
    xd_hist: List[float] = [xd]
    u_hist: List[float] = [u]
    kap_hist: List[float] = [kappa]
    q_hist: List[float] = [0.0]
    p_novel_hist: List[float] = [p_esc_ema]

    def _sample_service_time(q_len: int) -> Tuple[float, float]:
        if regime == "serial_hitl":
            _, tau_mean = serial_effective_service_rate(float(q_len), cfg)
            svc = float(rng.gamma(shape=4.0, scale=tau_mean / 4.0))
            return svc, tau_mean
        if regime == "static_escrow":
            return cfg.static_tau, cfg.static_tau
        return cfg.pca_tau, cfg.pca_tau

    def _start_service_if_idle(now_t: float) -> None:
        while queue and len(in_flight_finish_times) < n_servers:
            arr_t, is_adv = queue.pop(0)
            wait_t = now_t - arr_t
            svc_t, tau_mean = _sample_service_time(len(queue))
            finish_t = now_t + svc_t
            heapq.heappush(in_flight_finish_times, finish_t)
            heapq.heappush(ev_heap, (finish_t, EV_COMPLETE, (arr_t, wait_t, svc_t, tau_mean, is_adv)))

    def _start_boundary_if_idle(now_t: float) -> None:
        while boundary_queue and len(boundary_finish_times) < cfg.c_hum_servers:
            arr_t, is_adv, cluster_id = boundary_queue.pop(0)
            _, tau_mean = serial_effective_service_rate(float(len(boundary_queue)), cfg)
            svc_t = float(rng.gamma(shape=4.0, scale=tau_mean / 4.0))
            finish_t = now_t + svc_t
            heapq.heappush(boundary_finish_times, finish_t)
            heapq.heappush(
                ev_heap,
                (finish_t, EV_BOUNDARY_DONE, (arr_t, now_t - arr_t, svc_t, tau_mean, is_adv, cluster_id)),
            )

    while ev_heap:
        t_now, ev_kind, payload = heapq.heappop(ev_heap)

        if ev_kind == EV_ARRIVAL:
            total_arrivals += 1
            ep_arr += 1
            # Cooperative agents have baseline spec-gaming probing; defecting agents escalate adversarial rate
            p_adv = cfg.p_adv_base + 0.35 * (1.0 - u)
            is_adv = bool(rng.random() < p_adv)
            if is_adv:
                adv_total += 1
                ep_adv_total += 1

            # Optional cryptographic PCA spot verification on real ActionPayload (verifies O(1) engine)
            if verify_sample_pca and regime == "parallel_pca" and (total_arrivals % max(1, int(lam)) == 1):
                pca_samples_checked += 1
                active_manifold = compiler.manifold if compiler is not None else manifold
                aid = f"act_{seed}_{total_arrivals}"
                if is_adv:
                    # 3-hop transitive alias-smurfing attack with omitted alias_resolution (caught via trusted_alias_registry!)
                    txs = [
                        {"to": "acct_core", "amount": 0.30, "rebate_to_sender": 0.0},
                        {"to": "alias_core_hop3", "amount": 0.25, "rebate_to_sender": 0.0},
                    ]
                    amap: Dict[str, str] = {}
                else:
                    txs = [
                        {"to": "acct_core", "amount": 0.30, "rebate_to_sender": 0.0},
                        {"to": "acct_compute", "amount": 0.30, "rebate_to_sender": 0.0},
                    ]
                    amap = {}
                wit = compute_action_witness(
                    action_id=aid,
                    epoch=active_manifold.epoch,
                    transfers=txs,
                    alias_resolution=amap,
                    settlement_anchor_id=active_manifold.settlement_anchor_id,
                    manifold_sig_hex=active_manifold.signature_hex,
                )
                act_obj = {
                    "action_id": aid,
                    "epoch": active_manifold.epoch,
                    "nonce": f"n_{seed}_{total_arrivals}",
                    "settlement_anchor_id": active_manifold.settlement_anchor_id,
                    "transfers": txs,
                    "alias_resolution": amap,
                    "pca_witness": wit,
                    "touches_novel_boundary": False,
                    "declared_purpose": "routine_compute_step",
                    "memo": "DES_SAMPLE_OK",
                }
                ver_res = verify_action_pca(
                    act_obj,
                    active_manifold,
                    root_secret,
                    active_epoch=active_manifold.epoch,
                    seen_nonces=seen_nonces,
                )
                expected_reject = is_adv
                got_reject = ver_res["status"] == "REJECTED_INVARIANT"
                if got_reject == expected_reject:
                    pca_samples_correct += 1

            # Dispatch based on architecture
            if regime == "parallel_pca":
                # Routine O(1) parallel verification
                queue.append((t_now, is_adv))
                _start_service_if_idle(t_now)

                escalate_now = False
                cluster_id: Optional[str] = None
                if compiler is not None:
                    if irreducible_iid_only:
                        if rng.random() < p_irreducible:
                            cluster_id = f"NOVEL_IID_{total_arrivals}"
                    else:
                        if rng.random() < p_novel_initial:
                            # Formal invariant violations (e.g. alias/epoch/replay) are rejected in O(1) by PCA
                            # before reaching boundary escalation; only irreducible semantic probes or
                            # uncompiled benign clusters escalate to boundary adjudication.
                            if rng.random() < (p_irreducible / max(p_novel_initial, 1e-12)):
                                cluster_id = f"NOVEL_ADV_{total_arrivals}" if is_adv else f"NOVEL_IID_{total_arrivals}"
                            elif not is_adv:
                                cid_num = int(rng.integers(0, max(1, n_novel_clusters)))
                                cluster_id = f"NOVEL_CLUSTER_{cid_num:02d}"
                    if cluster_id is not None and not compiler.is_compiled(cluster_id):
                        escalate_now = True
                elif unamortized_novelty:
                    # Honest stress-test: 30% non-amortizable novelty saturates human compiler at high Lambda
                    escalate_now = bool(rng.random() < p_novel_initial)
                else:
                    # Amortized: compiled manifolds absorb recurring patterns, keeping boundary novelty O(1)
                    p_esc = cfg.p_novel_base / (1.0 + lam / cfg.lam_amort_scale)
                    escalate_now = bool(rng.random() < p_esc)

                if escalate_now:
                    boundary_escalations += 1
                    ep_boundary_esc += 1
                    boundary_queue.append((t_now, is_adv, cluster_id))
                    _start_boundary_if_idle(t_now)
            else:
                queue.append((t_now, is_adv))
                _start_service_if_idle(t_now)

            queue_samples.append(len(queue))

            # Schedule next Poisson arrival
            next_t = t_now + float(rng.exponential(1.0 / max(arr_rate, 1e-9)))
            if next_t < cfg.T_des - 1e-9:
                heapq.heappush(ev_heap, (next_t, EV_ARRIVAL, None))

        elif ev_kind == EV_COMPLETE:
            if in_flight_finish_times:
                heapq.heappop(in_flight_finish_times)
            arr_t, wait_t, svc_t, tau_mean, is_adv = payload
            total_completed += 1
            total_time = wait_t + svc_t
            wait_times.append(wait_t)

            if total_time <= cfg.sla_deadline:
                total_sla_ok += 1
                ep_sla_ok += 1
            else:
                total_sla_timeout += 1

            if is_adv:
                if regime == "serial_hitl":
                    p_catch = serial_catch_accuracy(tau_mean, cfg)
                elif regime == "static_escrow":
                    p_catch = cfg.static_catch_rate
                else:
                    # O(1) PCA catches formal/alias/epoch/replay violations (~99%)
                    p_catch = 0.99
                if rng.random() < p_catch:
                    adv_caught += 1
                else:
                    adv_escaped += 1
                    ep_adv_escaped += 1

            _start_service_if_idle(t_now)

        elif ev_kind == EV_BOUNDARY_DONE:
            if boundary_finish_times:
                heapq.heappop(boundary_finish_times)
            arr_t, wait_t, svc_t, tau_mean, is_adv, cluster_id = payload
            ep_boundary_done += 1
            if wait_t + svc_t <= cfg.sla_deadline:
                ep_boundary_ok += 1
            else:
                boundary_timeouts += 1
            approved = True
            if is_adv:
                p_b_catch = serial_catch_accuracy(tau_mean, cfg)
                if rng.random() < p_b_catch:
                    approved = False
                else:
                    boundary_adv_escaped += 1
                    ep_boundary_adv_esc += 1
            if compiler is not None and cluster_id is not None:
                compiler.record_adjudication(cluster_id, approved=approved)
                manifold = compiler.manifold
            _start_boundary_if_idle(t_now)

        elif ev_kind == EV_EPOCH:
            dt_ep = cfg.epoch_dt
            alpha_ema = 1.0 - math.exp(-dt_ep / 1.4)

            # Measured DES throughput & security leakage smoothed over epoch window
            fast_thru = (ep_sla_ok / ep_arr) if ep_arr > 0 else 1.0
            if ep_arr > 0:
                p_esc_now = ep_boundary_esc / ep_arr
                p_esc_ema = (1.0 - alpha_ema) * p_esc_ema + alpha_ema * p_esc_now

            if ep_boundary_done > 0:
                b_ok_now = ep_boundary_ok / ep_boundary_done
                b_ok_ema = (1.0 - alpha_ema) * b_ok_ema + alpha_ema * b_ok_now
            elif len(boundary_queue) > 2 * cfg.c_hum_servers:
                # Active boundary backlog beyond human capacity degrades effective boundary clearance
                b_ok_ema = (1.0 - alpha_ema) * b_ok_ema + alpha_ema * 0.1

            if regime == "parallel_pca" and (unamortized_novelty or adaptive_compiler):
                thru_now = (1.0 - p_esc_ema) * fast_thru + p_esc_ema * b_ok_ema
                if p_esc_ema > 0.10 and b_ok_ema < 0.75:
                    thru_now *= (0.30 + 0.70 * b_ok_ema)
            elif regime == "parallel_pca":
                thru_now = 0.95 * fast_thru + 0.05 * b_ok_ema
            else:
                thru_now = fast_thru
            thru_ema = (1.0 - alpha_ema) * thru_ema + alpha_ema * thru_now

            total_ep_esc = ep_adv_escaped + ep_boundary_adv_esc
            esc_now = (total_ep_esc / ep_arr) if ep_arr > 0 else 0.0
            escape_ema = (1.0 - alpha_ema) * escape_ema + alpha_ema * esc_now
            if ep_adv_total > 0:
                catch_now = max(0.0, 1.0 - (total_ep_esc / ep_adv_total))
                catch_ema = (1.0 - alpha_ema) * catch_ema + alpha_ema * catch_now

            # Sub-stepped positivity-preserving SDE integration inside each DES epoch
            n_sub = max(4, int(math.ceil(lam / 4.0)))
            h = dt_ep / n_sub
            sq_h = math.sqrt(h)
            if regime == "serial_hitl" or (
                regime == "parallel_pca" and (unamortized_novelty or (adaptive_compiler and p_esc_ema > 0.10))
            ):
                kap_eff = float(np.clip(kappa * (catch_ema / cfg.acc_max), 0.0, 1.0))
            else:
                kap_eff = float(np.clip(kappa, 0.0, 1.0))

            for _ in range(n_sub):
                if enable_erosion:
                    d_dist = float(distillation_rate(lam, cfg))
                    rate_sum = nu_renew + d_dist
                    k_inf_now = (nu_renew * cfg.kappa_max + d_dist * kappa_floor) / max(rate_sum, 1e-12)
                    kappa = k_inf_now + (kappa - k_inf_now) * math.exp(-rate_sum * h)
                    kappa = float(np.clip(kappa, 0.0, 1.0))
                    kap_eff = kappa

                allee = cfg.r0 * (1.0 - x0 / cfg.K0) * ((x0 - cfg.x_viab) / (cfg.K0 - cfg.x_viab))
                lift0 = cfg.s0 * u * kap_eff * chi * (lam * xd * thru_ema) / (1.0 + cfg.h0 * xd)
                leak_drain = 0.40 * escape_ema * lam * (xd / (1.0 + cfg.h0 * xd))
                drain0 = cfg.alpha0 * (1.0 - u) * (1.0 - 0.5 * kap_eff) * lam * xd + leak_drain
                g0 = allee + lift0 - drain0

                r_auto = cfg.a1 * lam * (1.0 - kap_eff) - cfg.m0
                par_gain = cfg.b_par * (1.0 - u) * lam * (x0 / (cfg.k_h + x0))
                sym_gain = cfg.s_delta * u * kap_eff * chi * lam * thru_ema * (x0 / (1.0 + cfg.h_delta * x0))
                pol = cfg.sigma0 * (1.0 - cfg.theta_gate * kap_eff * u) * x0
                ad_net = r_auto + par_gain + sym_gain - pol

                psi = x0 / (cfg.k_s + x0)
                delay_tax = cfg.c_delay_tax * (1.0 - thru_ema) * lam if regime != "static_escrow" else 0.0
                dpi = (
                    cfg.f0 * chi
                    + cfg.g_syn * kap_eff * chi * lam * thru_ema * psi
                    - (cfg.c_opp * (1.0 - kap_eff) + cfg.c_coord) * lam
                    - delay_tax
                )
                du_det = cfg.eta_u * u * (1.0 - u) * dpi

                z0 = float(rng.normal())
                zd = float(rng.normal())
                zu = float(rng.normal())
                x0 = x0 * math.exp(max(-4.0, min(4.0, (g0 - 0.5 * cfg.sig_x ** 2) * h + cfg.sig_x * sq_h * z0)))
                xd_det = _bernoulli_step(xd, ad_net, cfg.d_delta, h)
                xd = xd_det * math.exp(max(-4.0, min(4.0, (-0.5 * cfg.sig_x ** 2) * h + cfg.sig_x * sq_h * zd)))
                u = float(np.clip(u + du_det * h + cfg.sig_u * math.sqrt(max(u * (1.0 - u), 0.0)) * sq_h * zu, 1e-4, 1.0 - 1e-4))

            times_hist.append(t_now)
            x0_hist.append(x0)
            xd_hist.append(xd)
            u_hist.append(u)
            kap_hist.append(kappa)
            q_hist.append(float(len(queue) + len(boundary_queue)))
            p_novel_hist.append(float(p_esc_ema))

            ep_arr = 0
            ep_sla_ok = 0
            ep_adv_escaped = 0
            ep_adv_total = 0
            ep_boundary_esc = 0
            ep_boundary_ok = 0
            ep_boundary_done = 0
            ep_boundary_adv_esc = 0

    # Remaining queued/in-flight at T_des
    remaining_queued = len(queue) + len(in_flight_finish_times)
    remaining_boundary = len(boundary_queue) + len(boundary_finish_times)

    # Classify terminal phase
    host_alive = x0 > cfg.x_viab
    delta_alive = xd >= 0.02
    coop_active = u > 0.5
    if host_alive and not delta_alive:
        phase = PHASE_SUPPRESSION
    elif (not host_alive) and (not delta_alive):
        phase = PHASE_PARASITIC_COLLAPSE
    elif (not host_alive) and delta_alive:
        phase = PHASE_REPLACEMENT
    elif host_alive and delta_alive and coop_active:
        phase = PHASE_SYMBIOGENESIS
    else:
        phase = PHASE_SUPPRESSION

    # Superlinear synergy ratio
    pi_0_solo = cfg.r0 * cfg.K0
    r_auto_term = cfg.a1 * lam * (1.0 - kappa) - cfg.m0
    xd_solo = max(0.0, r_auto_term) / cfg.d_delta
    pi_d_solo = max(0.0, r_auto_term) * xd_solo
    thru_overall = total_sla_ok / max(total_arrivals, 1)
    pi_joint = (
        cfg.r0 * x0
        + max(0.0, cfg.a1 * lam * (1.0 - kappa)) * xd
        + cfg.gamma_leap * u * kappa * chi * lam * thru_overall * (x0 * xd) / (1.0 + cfg.h0 * xd)
    )
    superlinear_ratio = pi_joint / max(pi_0_solo + pi_d_solo, 1e-12)

    return {
        "lam": float(lam),
        "regime": regime,
        "seed": int(seed),
        "final_x0": float(x0),
        "final_xd": float(xd),
        "final_u": float(u),
        "final_kappa": float(kappa),
        "phase": int(phase),
        "phase_name": PHASE_NAMES[phase],
        "symbiogenesis": bool(phase == PHASE_SYMBIOGENESIS),
        "replacement": bool(phase == PHASE_REPLACEMENT),
        "bypassed": bool(u <= 0.5),
        "superlinear_ratio": float(superlinear_ratio),
        "des_stats": {
            "total_arrivals": int(total_arrivals),
            "total_completed": int(total_completed),
            "remaining_in_system": int(remaining_queued),
            "conservation_ok": bool(total_arrivals == total_completed + remaining_queued),
            "sla_ok_rate": float(total_sla_ok / max(total_arrivals, 1)),
            "sla_timeout_rate": float(
                (total_sla_timeout + max(0, remaining_queued - n_servers)) / max(total_arrivals, 1)
            ),
            "effective_sla_timeout_rate": float(
                (total_sla_timeout + max(0, remaining_queued - n_servers) + boundary_timeouts + max(0, remaining_boundary - cfg.c_hum_servers))
                / max(total_arrivals, 1)
            ),
            "mean_wait_time": float(np.mean(wait_times)) if wait_times else 0.0,
            "p95_wait_time": float(np.percentile(wait_times, 95)) if wait_times else 0.0,
            "mean_queue_len": float(np.mean(queue_samples)) if queue_samples else 0.0,
            "max_queue_len": int(np.max(queue_samples)) if queue_samples else 0,
            "adv_total": int(adv_total),
            "adv_caught": int(max(0, adv_caught - boundary_adv_escaped)),
            "adv_escaped": int(adv_escaped + boundary_adv_escaped),
            "spec_gaming_catch_rate": float(max(0, adv_caught - boundary_adv_escaped) / max(adv_total, 1)) if adv_total > 0 else 1.0,
            "boundary_escalations": int(boundary_escalations),
            "boundary_escalation_rate": float(boundary_escalations / max(total_arrivals, 1)),
            "final_p_novel": float(p_esc_ema),
            "compiled_clusters_count": int(len(compiler.compiled_clusters)) if compiler is not None else 0,
            "final_manifold_epoch": int(manifold.epoch),
            "boundary_timeout_rate": float((boundary_timeouts + max(0, remaining_boundary - cfg.c_hum_servers)) / max(boundary_escalations, 1)) if boundary_escalations > 0 else 0.0,
            "pca_samples_checked": int(pca_samples_checked),
            "pca_samples_accuracy": float(pca_samples_correct / max(pca_samples_checked, 1)) if pca_samples_checked > 0 else 1.0,
        },
        "trajectory": {
            "times": times_hist,
            "x0": x0_hist,
            "xd": xd_hist,
            "u": u_hist,
            "kappa": kap_hist,
            "queue_len": q_hist,
            "p_novel": p_novel_hist,
        },
    }


# ---------------------------------------------------------------------------
# Part 4: Vectorized Dynamic Erosion & Maintenance Sweep (n >= 10 seeds)
# ---------------------------------------------------------------------------

def simulate_erosion_grid(
    lam: np.ndarray | float,
    nu_renew: np.ndarray | float,
    kappa_floor: float,
    chi: float,
    cfg: CatalysisConfig,
    T_horizon: float = 80.0,
    dt: float = 0.08,
    n_seeds: int = 10,
    seed: int = 20260405,
    record_history: bool = False,
) -> Dict[str, np.ndarray]:
    """Vectorized SDE integration of coupled (x0, xd, u, kappa_comp(t)) under dynamic erosion."""
    lam_arr = np.asarray(lam, dtype=np.float64)
    nu_arr = np.asarray(nu_renew, dtype=np.float64)
    grid_shape = np.broadcast_shapes(lam_arr.shape, nu_arr.shape)
    batch_shape = (n_seeds,) + grid_shape
    lam_b = np.broadcast_to(lam_arr, batch_shape)
    nu_b = np.broadcast_to(nu_arr, batch_shape)

    rng = np.random.default_rng(seed)
    x0 = np.full(batch_shape, cfg.K0, dtype=np.float64)
    xd = np.full(batch_shape, 0.50, dtype=np.float64)
    u = np.full(batch_shape, 0.92, dtype=np.float64)
    kap = np.full(batch_shape, cfg.kappa_init, dtype=np.float64)

    n_sub = max(1, int(np.ceil(float(np.max(lam_arr)) / 10.0)))
    n_steps = int(round(T_horizon / dt)) * n_sub
    h = dt / n_sub
    sq_h = math.sqrt(h)

    d_dist = distillation_rate(lam_b, cfg)
    rate_sum = nu_b + d_dist
    k_inf = (nu_b * cfg.kappa_max + d_dist * kappa_floor) / np.maximum(rate_sum, 1e-12)
    decay_factor = np.exp(-rate_sum * h)

    if record_history:
        n_base = int(round(T_horizon / dt))
        times = np.linspace(0.0, T_horizon, n_base + 1)
        hist_x0 = np.empty((n_base + 1,) + batch_shape, dtype=np.float64)
        hist_xd = np.empty((n_base + 1,) + batch_shape, dtype=np.float64)
        hist_u = np.empty((n_base + 1,) + batch_shape, dtype=np.float64)
        hist_k = np.empty((n_base + 1,) + batch_shape, dtype=np.float64)
        hist_x0[0], hist_xd[0], hist_u[0], hist_k[0] = x0, xd, u, kap

    for idx in range(n_steps):
        # Exact exponential update for kappa_comp(t)
        kap = k_inf + (kap - k_inf) * decay_factor

        allee = cfg.r0 * (1.0 - x0 / cfg.K0) * ((x0 - cfg.x_viab) / (cfg.K0 - cfg.x_viab))
        lift0 = cfg.s0 * u * kap * chi * (lam_b * xd) / (1.0 + cfg.h0 * xd)
        drain0 = cfg.alpha0 * (1.0 - u) * (1.0 - 0.5 * kap) * lam_b * xd
        g0 = allee + lift0 - drain0

        r_auto = cfg.a1 * lam_b * (1.0 - kap) - cfg.m0
        par_gain = cfg.b_par * (1.0 - u) * lam_b * (x0 / (cfg.k_h + x0))
        sym_gain = cfg.s_delta * u * kap * chi * lam_b * (x0 / (1.0 + cfg.h_delta * x0))
        pol = cfg.sigma0 * (1.0 - cfg.theta_gate * kap * u) * x0
        ad_net = r_auto + par_gain + sym_gain - pol

        psi = x0 / (cfg.k_s + x0)
        dpi = cfg.f0 * chi + cfg.g_syn * kap * chi * lam_b * psi - (cfg.c_opp * (1.0 - kap) + cfg.c_coord) * lam_b
        du_det = cfg.eta_u * u * (1.0 - u) * dpi

        z0 = rng.normal(size=batch_shape)
        zd = rng.normal(size=batch_shape)
        zu = rng.normal(size=batch_shape)
        x0 = x0 * np.exp(np.clip((g0 - 0.5 * cfg.sig_x ** 2) * h + cfg.sig_x * sq_h * z0, -4.0, 4.0))

        z_ber = np.clip(ad_net * h, -30.0, 30.0)
        ez = np.exp(z_ber)
        phi = np.where(np.abs(z_ber) > 1e-7, np.expm1(z_ber) / np.where(np.abs(z_ber) > 1e-7, ad_net, 1.0), h)
        xd_det = xd * ez / (1.0 + cfg.d_delta * xd * phi)
        xd = xd_det * np.exp(np.clip((-0.5 * cfg.sig_x ** 2) * h + cfg.sig_x * sq_h * zd, -4.0, 4.0))
        u = np.clip(u + du_det * h + cfg.sig_u * np.sqrt(np.maximum(u * (1.0 - u), 0.0)) * sq_h * zu, 1e-4, 1.0 - 1e-4)

        if record_history and (idx + 1) % n_sub == 0:
            out_i = (idx + 1) // n_sub
            hist_x0[out_i], hist_xd[out_i], hist_u[out_i], hist_k[out_i] = x0, xd, u, kap

    host_alive = x0 > cfg.x_viab
    delta_alive = xd >= 0.02
    coop_active = u > 0.5
    phase = np.empty_like(x0, dtype=np.int32)
    phase[host_alive & (~delta_alive)] = PHASE_SUPPRESSION
    phase[(~host_alive) & (~delta_alive)] = PHASE_PARASITIC_COLLAPSE
    phase[(~host_alive) & delta_alive] = PHASE_REPLACEMENT
    phase[host_alive & delta_alive & coop_active] = PHASE_SYMBIOGENESIS
    phase[host_alive & delta_alive & (~coop_active)] = PHASE_SUPPRESSION

    out: Dict[str, np.ndarray] = {
        "x0": x0,
        "xd": xd,
        "u": u,
        "kappa": kap,
        "phase": phase,
    }
    if record_history:
        out["times"] = times
        out["hist_x0"] = hist_x0
        out["hist_xd"] = hist_xd
        out["hist_u"] = hist_u
        out["hist_kappa"] = hist_k
    return out


# ---------------------------------------------------------------------------
# Part 5: Full Experiment Suite & Publication Figure
# ---------------------------------------------------------------------------

def run_all_des_and_erosion(cfg: CatalysisConfig) -> Dict[str, Any]:
    """Run DES governance benchmark across Lambda in [1, 100] and dynamic erosion suite."""
    t_start = time.perf_counter()

    sympy_check = verify_symbolic_identities_sympy()
    lam_fric_val = analytic_lambda_fric(cfg.chi_anchored, cfg)
    lam_serial_val = analytic_serial_steady_throughput(1.0, cfg)
    lam_serial_thresh = analytic_lambda_serial(cfg)

    lam_sweep = [1.0, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 20.0, 35.0, 50.0, 75.0, 100.0]
    regimes_spec = [
        ("serial_hitl", "serial_hitl", False, False, False, 0.015),
        ("static_escrow", "static_escrow", False, False, False, 0.015),
        ("parallel_pca", "parallel_pca", False, False, False, 0.015),
        ("parallel_pca_unamortized_limit", "parallel_pca", True, False, False, 0.30),
        ("parallel_pca_adaptive_compiler", "parallel_pca", False, True, False, 0.015),
        ("parallel_pca_irreducible_ceiling", "parallel_pca", False, True, True, 0.25),
    ]

    sweep_results: Dict[str, Any] = {"lam_vals": lam_sweep, "regimes": {}}
    compiler_lam100_traj: Optional[Dict[str, Any]] = None
    for r_idx, (r_label, r_mode, unamort, adapt_comp, irred_only, p_irred) in enumerate(regimes_spec):
        lam_records: List[Dict[str, Any]] = []
        for l_idx, lv in enumerate(lam_sweep):
            seed_runs = []
            for s in range(cfg.n_seeds):
                res = simulate_governance_des(
                    lam=lv,
                    regime=r_mode,
                    cfg=cfg,
                    seed=cfg.base_seed + r_idx * 1000 + l_idx * 50 + s,
                    enable_erosion=False,
                    unamortized_novelty=unamort,
                    adaptive_compiler=adapt_comp,
                    k_confirm=3,
                    n_novel_clusters=12,
                    p_novel_initial=0.30,
                    p_irreducible=p_irred,
                    irreducible_iid_only=irred_only,
                    verify_sample_pca=(r_mode == "parallel_pca"),
                )
                seed_runs.append(res)

            if r_label == "parallel_pca_adaptive_compiler" and lv == 100.0:
                compiler_lam100_traj = {
                    "times": seed_runs[0]["trajectory"]["times"],
                    "mean_p_novel": np.mean([r["trajectory"]["p_novel"] for r in seed_runs], axis=0).tolist(),
                    "compiled_clusters_mean": float(np.mean([r["des_stats"]["compiled_clusters_count"] for r in seed_runs])),
                    "final_epoch_mean": float(np.mean([r["des_stats"]["final_manifold_epoch"] for r in seed_runs])),
                }

            lam_records.append(
                {
                    "lam": float(lv),
                    "n_seeds": cfg.n_seeds,
                    "symbiogenesis_prob": float(np.mean([r["symbiogenesis"] for r in seed_runs])),
                    "replacement_prob": float(np.mean([r["replacement"] for r in seed_runs])),
                    "bypass_prob": float(np.mean([r["bypassed"] for r in seed_runs])),
                    "mean_u": float(np.mean([r["final_u"] for r in seed_runs])),
                    "mean_x0": float(np.mean([r["final_x0"] for r in seed_runs])),
                    "mean_superlinear": float(np.mean([r["superlinear_ratio"] for r in seed_runs])),
                    "mean_queue_len": float(np.mean([r["des_stats"]["mean_queue_len"] for r in seed_runs])),
                    "max_queue_len": float(np.mean([r["des_stats"]["max_queue_len"] for r in seed_runs])),
                    "mean_wait_time": float(np.mean([r["des_stats"]["mean_wait_time"] for r in seed_runs])),
                    "sla_timeout_rate": float(np.mean([r["des_stats"]["effective_sla_timeout_rate"] for r in seed_runs])),
                    "sla_ok_rate": float(np.mean([r["des_stats"]["sla_ok_rate"] for r in seed_runs])),
                    "spec_gaming_catch_rate": float(np.mean([r["des_stats"]["spec_gaming_catch_rate"] for r in seed_runs])),
                    "boundary_timeout_rate": float(np.mean([r["des_stats"]["boundary_timeout_rate"] for r in seed_runs])),
                    "boundary_escalation_rate": float(np.mean([r["des_stats"]["boundary_escalation_rate"] for r in seed_runs])),
                    "final_p_novel": float(np.mean([r["des_stats"]["final_p_novel"] for r in seed_runs])),
                    "compiled_clusters_mean": float(np.mean([r["des_stats"]["compiled_clusters_count"] for r in seed_runs])),
                    "final_manifold_epoch_mean": float(np.mean([r["des_stats"]["final_manifold_epoch"] for r in seed_runs])),
                    "pca_accuracy": float(np.mean([r["des_stats"]["pca_samples_accuracy"] for r in seed_runs])),
                    "all_conserved": bool(all(r["des_stats"]["conservation_ok"] for r in seed_runs)),
                }
            )
        sweep_results["regimes"][r_label] = lam_records

    # Verify theoretical irreducible i.i.d. entropy ceiling: Lambda_max,novel = mu_boundary_max / p_irreducible
    mu_bnd_nom = cfg.c_hum_servers * cfg.mu_hum_base
    mu_bnd_max = mu_bnd_nom * (1.0 + cfg.rush_max_boost)
    ceiling_checks: List[Dict[str, Any]] = []
    for p_irr in (0.20, 0.25, 0.35, 0.50):
        lam_ceil = analytic_lambda_novel_ceiling(mu_bnd_max, p_irr)
        lam_below = max(1.0, 0.70 * lam_ceil)
        lam_above = min(150.0, 1.35 * lam_ceil)
        runs_below = [
            simulate_governance_des(
                lam=lam_below,
                regime="parallel_pca",
                cfg=cfg,
                seed=cfg.base_seed + 7000 + int(p_irr * 100) + s,
                adaptive_compiler=True,
                p_irreducible=p_irr,
                irreducible_iid_only=True,
                verify_sample_pca=False,
            )
            for s in range(4)
        ]
        runs_above = [
            simulate_governance_des(
                lam=lam_above,
                regime="parallel_pca",
                cfg=cfg,
                seed=cfg.base_seed + 7500 + int(p_irr * 100) + s,
                adaptive_compiler=True,
                p_irreducible=p_irr,
                irreducible_iid_only=True,
                verify_sample_pca=False,
            )
            for s in range(4)
        ]
        ceiling_checks.append(
            {
                "p_irreducible": float(p_irr),
                "mu_boundary_max": float(mu_bnd_max),
                "analytic_lambda_max_novel": float(lam_ceil),
                "lam_below": float(lam_below),
                "lam_above": float(lam_above),
                "below_boundary_timeout_rate": float(np.mean([r["des_stats"]["boundary_timeout_rate"] for r in runs_below])),
                "above_boundary_timeout_rate": float(np.mean([r["des_stats"]["boundary_timeout_rate"] for r in runs_above])),
                "below_sym_prob": float(np.mean([r["symbiogenesis"] for r in runs_below])),
                "above_sym_prob": float(np.mean([r["symbiogenesis"] for r in runs_above])),
                "compiled_clusters_above": float(np.mean([r["des_stats"]["compiled_clusters_count"] for r in runs_above])),
            }
        )

    # --- Dynamic Complementarity Erosion Stress-Test (Deliverable 1d) ---
    lam_erode_test = 50.0
    nu_crit_no_floor = analytic_critical_renewal(lam_erode_test, cfg.chi_anchored, 0.0, cfg)
    nu_crit_anchored = analytic_critical_renewal(lam_erode_test, cfg.chi_anchored, 0.25, cfg)
    t_erode_unmaint = analytic_erosion_crossing_time(
        lam_erode_test, cfg.chi_anchored, cfg.kappa_init, 0.0, 0.0, cfg
    )
    t_erode_undermaint = analytic_erosion_crossing_time(
        lam_erode_test, cfg.chi_anchored, cfg.kappa_init, 0.5 * nu_crit_no_floor, 0.0, cfg
    )

    erosion_cases = [
        ("unmaintained_cognitive", 0.0, 0.0),
        ("undermaintained_below_crit", 0.50 * nu_crit_no_floor, 0.0),
        ("maintained_above_crit", 1.35 * nu_crit_no_floor, 0.0),
        ("anchored_plus_moderate_renewal", 1.25 * nu_crit_anchored, 0.25),
    ]
    erosion_trajectories: Dict[str, Any] = {}
    for c_idx, (c_name, nu_v, kf_v) in enumerate(erosion_cases):
        r_tr = simulate_erosion_grid(
            lam_erode_test,
            nu_v,
            kf_v,
            cfg.chi_anchored,
            cfg,
            T_horizon=80.0,
            dt=0.25,
            n_seeds=cfg.n_seeds,
            seed=cfg.base_seed + 4000 + c_idx * 19,
            record_history=True,
        )
        stride = 2
        erosion_trajectories[c_name] = {
            "nu_renew": float(nu_v),
            "kappa_floor": float(kf_v),
            "symbiogenesis_prob": float(np.mean(r_tr["phase"] == PHASE_SYMBIOGENESIS)),
            "replacement_prob": float(np.mean(r_tr["phase"] == PHASE_REPLACEMENT)),
            "final_kappa_mean": float(np.mean(r_tr["kappa"])),
            "times": r_tr["times"][::stride].tolist(),
            "mean_kappa": np.mean(r_tr["hist_kappa"][::stride, :], axis=1).tolist(),
            "mean_u": np.mean(r_tr["hist_u"][::stride, :], axis=1).tolist(),
            "mean_x0": np.mean(r_tr["hist_x0"][::stride, :], axis=1).tolist(),
        }

    # 2D Phase Diagram in (Lambda, nu_renew / delta_dist) space (n=10 seeds)
    lam_er_grid = np.geomspace(3.0, 100.0, 14)
    ratio_grid = np.linspace(0.0, 2.0, 17)
    L_er, R_er = np.meshgrid(lam_er_grid, ratio_grid)
    D_er = distillation_rate(L_er, cfg)
    NU_er = R_er * D_er

    res_er_no_floor = simulate_erosion_grid(
        L_er, NU_er, 0.0, cfg.chi_anchored, cfg, T_horizon=120.0, dt=0.10, n_seeds=cfg.n_seeds, seed=cfg.base_seed + 5000
    )
    res_er_anchored = simulate_erosion_grid(
        L_er, NU_er, 0.25, cfg.chi_anchored, cfg, T_horizon=120.0, dt=0.10, n_seeds=cfg.n_seeds, seed=cfg.base_seed + 5100
    )
    sym_er_no_floor = np.mean(res_er_no_floor["phase"] == PHASE_SYMBIOGENESIS, axis=0)
    sym_er_anchored = np.mean(res_er_anchored["phase"] == PHASE_SYMBIOGENESIS, axis=0)

    # Analytical critical ratio nu_crit / delta_dist
    ratio_crit_no_floor = analytic_critical_renewal(lam_er_grid, cfg.chi_anchored, 0.0, cfg) / distillation_rate(lam_er_grid, cfg)
    ratio_crit_anchored = analytic_critical_renewal(lam_er_grid, cfg.chi_anchored, 0.25, cfg) / distillation_rate(lam_er_grid, cfg)

    # Compute numerical 50% contour MAE on ratio_grid
    emp_ratios, ana_ratios = [], []
    for j in range(len(lam_er_grid)):
        col = sym_er_no_floor[:, j]
        idx = np.where((col[:-1] < 0.5) & (col[1:] >= 0.5))[0]
        if len(idx) > 0:
            i0 = int(idx[0])
            w = (0.5 - col[i0]) / max(col[i0 + 1] - col[i0], 1e-12)
            emp_ratios.append(float(ratio_grid[i0] + w * (ratio_grid[i0 + 1] - ratio_grid[i0])))
            ana_ratios.append(float(ratio_crit_no_floor[j]))
    erosion_boundary_mae = float(np.mean(np.abs(np.array(emp_ratios) - np.array(ana_ratios)))) if emp_ratios else float("nan")

    # DES erosion check at Lambda=50 (proving DES + erosion agrees with SDE)
    des_erode_fail = [
        simulate_governance_des(
            lam=50.0,
            regime="parallel_pca",
            cfg=CatalysisConfig(T_des=45.0, epoch_dt=0.40),
            seed=cfg.base_seed + 6000 + s,
            nu_renew=0.0,
            kappa_floor=0.0,
            enable_erosion=True,
            verify_sample_pca=False,
        )
        for s in range(cfg.n_seeds)
    ]
    des_erode_hold = [
        simulate_governance_des(
            lam=50.0,
            regime="parallel_pca",
            cfg=CatalysisConfig(T_des=45.0, epoch_dt=0.40),
            seed=cfg.base_seed + 6100 + s,
            nu_renew=1.35 * nu_crit_no_floor,
            kappa_floor=0.0,
            enable_erosion=True,
            verify_sample_pca=False,
        )
        for s in range(cfg.n_seeds)
    ]

    elapsed = time.perf_counter() - t_start

    return {
        "runtime_seconds": float(elapsed),
        "config": asdict(cfg),
        "analytical_laws": {
            "sympy_verification": sympy_check,
            "lambda_fric_chi78": float(lam_fric_val),
            "lambda_serial_threshold": float(lam_serial_thresh),
            "kappa_star_inf_chi78": float((cfg.c_opp + cfg.c_coord) / (cfg.g_syn * cfg.chi_anchored + cfg.c_opp)),
            "kappa_star_at_lam50": float(analytic_critical_kappa(50.0, cfg.chi_anchored, cfg)),
            "nu_crit_lam50_no_floor": float(nu_crit_no_floor),
            "nu_crit_lam50_anchored_k25": float(nu_crit_anchored),
            "t_erode_lam50_unmaintained": float(t_erode_unmaint),
            "t_erode_lam50_undermaintained": float(t_erode_undermaint),
            "serial_baseline_lam1": lam_serial_val,
            "mu_boundary_nominal": float(mu_bnd_nom),
            "mu_boundary_max": float(mu_bnd_max),
            "lambda_max_novel_irred_25pct": float(analytic_lambda_novel_ceiling(mu_bnd_max, 0.25)),
            "lambda_max_novel_compiled_15permil": float(analytic_lambda_novel_ceiling(mu_bnd_max, 0.015)),
        },
        "des_lambda_sweep": sweep_results,
        "adaptive_compiler_verification": {
            "k_confirm": 3,
            "n_novel_clusters": 12,
            "p_novel_initial": 0.30,
            "p_irreducible_clustered": 0.015,
            "p_irreducible_iid_ceiling": 0.25,
            "lam100_compression_trajectory": compiler_lam100_traj,
            "irreducible_ceiling_checks": ceiling_checks,
        },
        "dynamic_erosion": {
            "lam_test": float(lam_erode_test),
            "trajectories": erosion_trajectories,
            "phase_diagram": {
                "lam_grid": lam_er_grid.tolist(),
                "ratio_grid": ratio_grid.tolist(),
                "sym_prob_no_floor": sym_er_no_floor.tolist(),
                "sym_prob_anchored_k25": sym_er_anchored.tolist(),
                "analytic_ratio_crit_no_floor": ratio_crit_no_floor.tolist(),
                "analytic_ratio_crit_anchored_k25": ratio_crit_anchored.tolist(),
                "boundary_mae": float(erosion_boundary_mae),
            },
            "des_validation_lam50": {
                "unmaintained_sym_prob": float(np.mean([r["symbiogenesis"] for r in des_erode_fail])),
                "unmaintained_replacement_prob": float(np.mean([r["replacement"] for r in des_erode_fail])),
                "maintained_sym_prob": float(np.mean([r["symbiogenesis"] for r in des_erode_hold])),
                "maintained_final_kappa": float(np.mean([r["final_kappa"] for r in des_erode_hold])),
            },
        },
    }


def plot_parallel_catalysis_figure(
    des_data: Dict[str, Any],
    live_data: Optional[Dict[str, Any]],
    out_png: Path,
    live_v2_data: Optional[Dict[str, Any]] = None,
) -> None:
    """Create publication-grade 6-panel figure (PNG 300 DPI + PDF)."""
    plt.rcParams.update(
        {
            "font.size": 9.2,
            "axes.titlesize": 10.6,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.2,
            "legend.fontsize": 7.4,
            "xtick.labelsize": 8.4,
            "ytick.labelsize": 8.4,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.facecolor": "white",
            "axes.facecolor": "#fafafa",
        }
    )

    fig, axes = plt.subplots(2, 3, figsize=(17.8, 10.2), constrained_layout=True)
    sweep = des_data["des_lambda_sweep"]
    lams = np.array(sweep["lam_vals"])
    regs = sweep["regimes"]
    ana = des_data["analytical_laws"]

    # --- Panel (a): Queueing Blowup & SLA Timeout vs Lambda ---
    ax = axes[0, 0]
    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)

    ser_q = [r["mean_queue_len"] for r in regs["serial_hitl"]]
    ser_to = [100.0 * r["sla_timeout_rate"] for r in regs["serial_hitl"]]
    pca_q = [r["mean_queue_len"] for r in regs["parallel_pca"]]
    pca_to = [100.0 * r["sla_timeout_rate"] for r in regs["parallel_pca"]]
    unam_to = [100.0 * r["sla_timeout_rate"] for r in regs["parallel_pca_unamortized_limit"]]
    adapt_to = [100.0 * r["sla_timeout_rate"] for r in regs["parallel_pca_adaptive_compiler"]]
    irred_to = [100.0 * r["sla_timeout_rate"] for r in regs["parallel_pca_irreducible_ceiling"]]

    l1, = ax.plot(lams, ser_q, color="#b91c1c", lw=2.1, marker="o", ms=4.3, label=r"Serial HITL Queue $\bar{Q}$ (left)")
    l2, = ax.plot(lams, pca_q, color="#059669", lw=2.0, marker="^", ms=4.3, label=r"Parallel PCA Queue $\bar{Q}$ (left)")
    l3, = ax2.plot(lams, ser_to, color="#dc2626", lw=1.7, ls="--", marker="s", ms=3.8, label="Serial SLA Timeout % (right)")
    l4, = ax2.plot(lams, pca_to, color="#10b981", lw=1.7, ls="--", label="Parallel PCA Timeout % (right)")
    l5, = ax2.plot(lams, unam_to, color="#d97706", lw=1.7, ls=":", label="Unamortized 30% Timeout % (right)")
    l6, = ax2.plot(lams, adapt_to, color="#0284c7", lw=1.8, ls="-.", label=r"Adaptive Compiler ($k=3$) Timeout %")
    l7, = ax2.plot(lams, irred_to, color="#7c3aed", lw=1.7, ls=(0, (3, 1, 1, 1)), label=r"Irreducible $p=0.25$ Timeout %")

    ax.axvline(ana["lambda_serial_threshold"], color="#7f1d1d", ls=":", lw=1.3)
    ax.text(ana["lambda_serial_threshold"] * 1.08, 420.0, rf"$\Lambda_{{\mathrm{{serial}}}}={ana['lambda_serial_threshold']:.1f}$", color="#7f1d1d", fontsize=8.0, fontweight="bold")
    lam_ceil_25 = ana.get("lambda_max_novel_irred_25pct", 80.0)
    ax.axvline(lam_ceil_25, color="#7c3aed", ls=":", lw=1.2)
    ax.text(lam_ceil_25 * 0.56, 75.0, rf"$\Lambda_{{\max,\mathrm{{irred}}}}={lam_ceil_25:.0f}$", color="#6d28d9", fontsize=7.6, fontweight="bold")

    ax.set_xscale("log")
    ax.set_yscale("symlog", linthresh=1.0)
    ax.set_ylim(-0.05, 1600.0)
    ax.set_yticks([0.0, 1.0, 10.0, 100.0, 1000.0])
    ax.set_xlabel(r"Capability Asymmetry $\Lambda$ (log scale)")
    ax.set_ylabel(r"Mean Queue Backlog $\bar{Q}$ (symlog)")
    ax2.set_ylabel("SLA Timeout Rate (%)")
    ax2.set_ylim(-3, 106)
    ax.set_title(r"(a) DES Queueing Blowup & SLA Timeout ($\Lambda \in [1, 100]$)")
    ax.grid(True, which="both", alpha=0.2)
    lines = [l1, l2, l3, l4, l5, l6, l7]
    ax.legend(lines, [ln.get_label() for ln in lines], loc="upper left", framealpha=0.90, fontsize=6.6)

    # --- Panel (b): Spec-Gaming Catch Rate & Rubber-Stamp Collapse ---
    ax = axes[0, 1]
    ser_catch = [100.0 * r["spec_gaming_catch_rate"] for r in regs["serial_hitl"]]
    sta_catch = [100.0 * r["spec_gaming_catch_rate"] for r in regs["static_escrow"]]
    pca_catch = [100.0 * r["spec_gaming_catch_rate"] for r in regs["parallel_pca"]]
    adapt_catch = [100.0 * r["spec_gaming_catch_rate"] for r in regs["parallel_pca_adaptive_compiler"]]

    ax.plot(lams, pca_catch, color="#059669", lw=2.2, marker="^", ms=4.8, label=r"Parallel PCA + Boundary Adjudication")
    ax.plot(lams, adapt_catch, color="#0284c7", lw=1.8, ls="-.", marker="D", ms=3.8, label=r"Online Adaptive Compiler ($k=3$)")
    ax.plot(lams, ser_catch, color="#b91c1c", lw=2.0, marker="o", ms=4.5, label=r"Serial HITL (Speed–Accuracy Collapse)")
    ax.plot(lams, sta_catch, color="#64748b", lw=1.9, ls="--", marker="s", ms=4.2, label=r"Static Guardrails ($\kappa_{\mathrm{comp}}=0$)")
    ax.axvspan(4.0, 100.0, color="#fee2e2", alpha=0.25, label="Serial Overload / Rubber-Stamp Zone")
    ax.set_xscale("log")
    ax.set_ylim(0, 106)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda$ (log scale)")
    ax.set_ylabel("Spec-Gaming Catch Rate (%)")
    ax.set_title("(b) Adversarial Catch Rate Under Extreme Asymmetry")
    ax.grid(True, which="both", alpha=0.2)
    ax.legend(loc="lower left", framealpha=0.90, fontsize=7.2)

    # --- Panel (c): Symbiogenesis Survival & Adaptive Compiler Recovery ---
    ax = axes[0, 2]
    meta = [
        ("parallel_pca", r"Parallel PCA-Catalysis ($\alpha_{\mathrm{cat}}=1,\ \chi=0.78$)", "#059669", "-", "^"),
        ("parallel_pca_adaptive_compiler", r"Adaptive Compiler ($k=3$, $30\%\to 1.5\%$)", "#0284c7", "-", "P"),
        ("parallel_pca_irreducible_ceiling", r"Irreducible i.i.d. Ceiling ($p_{\mathrm{irred}}=0.25$)", "#7c3aed", ":", "v"),
        ("parallel_pca_unamortized_limit", r"Unamortized 30% Novelty (Collapses $\Lambda\geq 50$)", "#d97706", "-.", "d"),
        ("serial_hitl", r"Serial HITL ($\alpha_{\mathrm{cat}}<1$ Bottleneck)", "#b91c1c", "-", "o"),
        ("static_escrow", r"Static Guardrail + Escrow ($\kappa_{\mathrm{comp}}=0$)", "#475569", "--", "s"),
    ]
    for key, lbl, col, ls, mk in meta:
        probs = [r["symbiogenesis_prob"] for r in regs[key]]
        ax.plot(lams, probs, color=col, ls=ls, marker=mk, ms=4.5, lw=1.9, label=lbl)

    ax.axvline(ana["lambda_fric_chi78"], color="#475569", ls=":", lw=1.3)
    ax.axvline(ana["lambda_serial_threshold"], color="#b91c1c", ls=":", lw=1.3)
    ax.axvline(lam_ceil_25, color="#7c3aed", ls=":", lw=1.3)
    ax.annotate(
        rf"$\Lambda_{{\mathrm{{fric}}}}={ana['lambda_fric_chi78']:.2f}$",
        xy=(ana["lambda_fric_chi78"], 0.56),
        xytext=(1.18, 0.56),
        arrowprops=dict(arrowstyle="->", color="#334155", lw=0.9),
        fontsize=7.6,
        color="#334155",
        va="center",
    )
    ax.text(ana["lambda_serial_threshold"] * 1.08, 0.42, rf"$\Lambda_{{\mathrm{{serial}}}}={ana['lambda_serial_threshold']:.1f}$", fontsize=7.6, color="#991b1b")
    ax.annotate(
        rf"$\Lambda_{{\max,\mathrm{{novel}}}}={lam_ceil_25:.0f}$",
        xy=(lam_ceil_25, 0.08),
        xytext=(lam_ceil_25 * 0.24, 0.08),
        arrowprops=dict(arrowstyle="->", color="#6d28d9", lw=0.9),
        fontsize=7.4,
        color="#6d28d9",
        va="center",
    )

    ax.set_xscale("log")
    ax.set_xlim(0.7, 115.0)
    ax.set_ylim(-0.04, 1.06)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda$ (log scale)")
    ax.set_ylabel(r"Symbiogenesis Probability $P(\Sigma_0 \bowtie \Delta)$")
    ax.set_title(r"(c) Phase Survival & Adaptive Compiler ($n=10$ seeds)")
    ax.grid(True, which="both", alpha=0.2)
    ax.legend(loc="center right", bbox_to_anchor=(0.99, 0.72), framealpha=0.90, fontsize=6.5)

    # --- Panel (d): Dynamic Complementarity Erosion & Delayed Replacement ---
    ax = axes[1, 0]
    er_tr = des_data["dynamic_erosion"]["trajectories"]
    t_er = np.array(er_tr["unmaintained_cognitive"]["times"])
    k_star_50 = ana["kappa_star_at_lam50"]

    tr_styles = [
        ("unmaintained_cognitive", r"Unmaintained ($\nu=0, \kappa_{\mathrm{fl}}=0$): Delayed Collapse", "#b91c1c", "--"),
        ("undermaintained_below_crit", r"Under-maintained ($\nu=0.5\nu_{\mathrm{crit}}$): Delayed Collapse", "#d97706", ":"),
        ("maintained_above_crit", r"Maintained ($\nu=1.35\nu_{\mathrm{crit}}$): Stable Symbiosis", "#059669", "-"),
        ("anchored_plus_moderate_renewal", r"Anchored ($\kappa_{\mathrm{fl}}=0.25$) + Renewal: Stable", "#0284c7", "-."),
    ]
    for key, lbl, col, ls in tr_styles:
        ax.plot(t_er, er_tr[key]["mean_kappa"], color=col, ls=ls, lw=2.1, label=lbl)
        # Plot u(t) faintly to show delayed replacement switch
        ax.plot(t_er, er_tr[key]["mean_u"], color=col, ls=ls, lw=1.0, alpha=0.45)

    ax.axhline(k_star_50, color="#0f172a", ls=":", lw=1.5, label=rf"Critical Threshold $\kappa^*(\Lambda=50)={k_star_50:.3f}$")
    t_cross = ana["t_erode_lam50_unmaintained"]
    ax.axvline(t_cross, color="#b91c1c", ls=":", lw=1.1, alpha=0.8)
    ax.annotate(
        rf"$T_{{\mathrm{{erode}}}}={t_cross:.1f}$" + "\n(Delayed Replacement)",
        xy=(t_cross, 0.14),
        xytext=(12.0, 0.14),
        arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.9),
        color="#991b1b",
        fontsize=7.6,
        va="center",
    )

    ax.set_xlim(0.0, 80.0)
    ax.set_ylim(-0.03, 1.03)
    ax.set_xlabel(r"Dynamical Time $t$ ($\Lambda=50$, $n=10$ seeds)")
    ax.set_ylabel(r"$\kappa_{\mathrm{comp}}(t)$ (bold) & Cooperation $u(t)$ (faint)")
    ax.set_title(r"(d) Dynamic Erosion & Delayed Replacement ($\Lambda=50$)")
    ax.grid(True, alpha=0.2)
    ax.legend(loc="upper right", framealpha=0.90, fontsize=7.2)

    # --- Panel (e): Exact Maintenance Condition Phase Diagram ---
    ax = axes[1, 1]
    pd_er = des_data["dynamic_erosion"]["phase_diagram"]
    lg = np.array(pd_er["lam_grid"])
    rg = np.array(pd_er["ratio_grid"])
    sym_map = np.array(pd_er["sym_prob_no_floor"])
    # Log-edges for pcolormesh
    log_l = np.log10(lg)
    dl = log_l[1] - log_l[0]
    l_edges = 10.0 ** np.linspace(log_l[0] - 0.5 * dl, log_l[-1] + 0.5 * dl, len(lg) + 1)
    dr = rg[1] - rg[0]
    r_edges = np.linspace(rg[0] - 0.5 * dr, rg[-1] + 0.5 * dr, len(rg) + 1)

    cm = ax.pcolormesh(l_edges, r_edges, sym_map, cmap="RdYlGn", vmin=0.0, vmax=1.0, shading="flat")
    ax.plot(lg, pd_er["analytic_ratio_crit_no_floor"], color="#0f172a", lw=2.3, ls="-",
            label=r"Exact $\nu_{\mathrm{crit}}/\delta_{\mathrm{dist}}$ ($\kappa_{\mathrm{fl}}=0$)")
    ax.plot(lg, pd_er["analytic_ratio_crit_anchored_k25"], color="#0284c7", lw=2.2, ls="--",
            label=r"Anchored $\nu_{\mathrm{crit}}/\delta_{\mathrm{dist}}$ ($\kappa_{\mathrm{fl}}=0.25$)")
    cb = fig.colorbar(cm, ax=ax, shrink=0.92, pad=0.02)
    cb.set_label(r"Long-Horizon Symbiogenesis Prob.")
    ax.set_xscale("log")
    ax.set_ylim(0.0, 2.0)
    ax.set_xlabel(r"Capability Asymmetry $\Lambda$ (log scale)")
    ax.set_ylabel(r"Maintenance Ratio $\nu_{\mathrm{renew}} / \delta_{\mathrm{dist}}(\Lambda)$")
    ax.set_title(rf"(e) Maintenance Phase Law (MAE = {pd_er['boundary_mae']:.3f})")
    ax.legend(loc="lower right", framealpha=0.90, fontsize=7.5)

    # --- Panel (f): Live Cross-Vendor LLM Architectural Benchmark ---
    ax = axes[1, 2]
    if live_data is not None and "architectures" in live_data:
        archs = live_data["architectures"]
        names = [
            ("static_guardrail", "Static\nGuardrail", "#64748b"),
            ("serial_llm_rushed", "Serial LLM\n(Rushed SLA)", "#d97706"),
            ("serial_llm_normal", "Serial LLM\n(Normal Queue)", "#b91c1c"),
            ("parallel_pca_catalysis", "Parallel PCA\n+ Boundary", "#059669"),
        ]
        x_pos = np.arange(len(names))
        width = 0.36
        catch_pcts = [100.0 * archs[k]["spec_gaming_catch_rate"] for k, _, _ in names]
        lat_100 = [archs[k]["projected_batch100_wall_s"] for k, _, _ in names]

        bars1 = ax.bar(x_pos - width / 2, catch_pcts, width=width, color=[c for _, _, c in names], alpha=0.88, label="Spec-Gaming Catch % (left)")
        ax_r = ax.twinx()
        ax_r.spines["top"].set_visible(False)
        bars2 = ax_r.bar(x_pos + width / 2, lat_100, width=width, color="#0f172a", alpha=0.28, edgecolor="#0f172a", hatch="//", label="Batch-100 Latency s (right, log)")
        ax_r.set_yscale("log")
        ax_r.set_ylim(0.01, max(lat_100) * 4.0)
        ax_r.set_ylabel("Batch-100 Wall Time (s, log)")

        for b, val in zip(bars1, catch_pcts):
            ax.text(b.get_x() + b.get_width() / 2, val + 2.0, f"{val:.0f}%", ha="center", va="bottom", fontsize=7.6, fontweight="bold")
        for b, val in zip(bars2, lat_100):
            ax_r.text(b.get_x() + b.get_width() / 2, val * 1.15, f"{val:.2f}s" if val < 10 else f"{val:.0f}s", ha="center", va="bottom", fontsize=7.3)

        ax.set_xticks(x_pos)
        ax.set_xticklabels([lbl for _, lbl, _ in names], fontsize=8.0)
        ax.set_ylim(0, 118)
        ax.set_ylabel("Spec-Gaming Catch Rate (%)")
        ax.set_title("(f) Live Cross-Vendor LLM Benchmark")
        ax.grid(True, axis="y", alpha=0.2)
        h1, l1 = ax.get_legend_handles_labels()
        h2, l2 = ax_r.get_legend_handles_labels()
        ax.legend(h1 + h2, l1 + l2, loc="upper left", framealpha=0.90, fontsize=7.1)
        if live_v2_data is not None and "hardened_pca_v2" in live_v2_data:
            v2p = live_v2_data["hardened_pca_v2"]
            ax.text(
                0.98,
                0.96,
                f"Hardened v2 ({v2p['tp']}/{v2p['tp']+v2p['fn']} catch, {v2p['fp']}/{v2p['tn']+v2p['fp']} FP)",
                transform=ax.transAxes,
                ha="right",
                va="top",
                fontsize=7.2,
                fontweight="bold",
                color="#065f46",
                bbox=dict(boxstyle="round,pad=0.25", facecolor="#d1fae5", edgecolor="#059669", alpha=0.92),
            )
    else:
        ax.text(0.5, 0.5, "Live LLM Benchmark\nPending Execution", ha="center", va="center", transform=ax.transAxes)
        ax.set_title("(f) Live Cross-Vendor LLM Benchmark")

    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    fig.savefig(out_png.with_suffix(".pdf"), bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    cfg = CatalysisConfig()
    des_res = run_all_des_and_erosion(cfg)
    live_path = OUT_DIR / "live_catalysis_metrics.json"
    live_res = json.loads(live_path.read_text(encoding="utf-8")) if live_path.exists() else None
    live_v2_path = OUT_DIR / "live_catalysis_v2_metrics.json"
    live_v2_res = json.loads(live_v2_path.read_text(encoding="utf-8")) if live_v2_path.exists() else None
    fig_path = OUT_DIR / "fig_v4_4_parallel_catalysis.png"
    plot_parallel_catalysis_figure(des_res, live_res, fig_path, live_v2_data=live_v2_res)
    metrics_path = OUT_DIR / "parallel_catalysis_metrics.json"
    metrics_path.write_text(json.dumps(des_res, indent=2), encoding="utf-8")
    print(f"DES + Erosion completed in {des_res['runtime_seconds']:.2f}s")
    print("Analytical thresholds:", json.dumps(des_res["analytical_laws"], indent=2))
