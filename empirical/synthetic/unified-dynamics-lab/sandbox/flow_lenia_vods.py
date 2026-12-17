"""Continuous-field Flow-Lenia VODS & Bounded Speciation Sandbox (Exp 8).

Implements a strictly mass-conserving 2D continuous-medium Flow-Lenia system
on a 48x48 periodic torus with advected local phenotype fields Theta(r, t) and
regenerating primary (M1) and secondary (M2) substrate fields — without any
exogenous target vector s*(t) or fixed vertex set V.

Supports:
  - Dynamic field-to-graph entity extraction V(t) via coherent density +
    Krakauer temporal autonomy ratio A_dt.
  - Formigram / Zigzag 0-homology barcode tracking across Fusion & Fission.
  - Endogenous E1-E3 normativity criteria (constraint closure, viability kernel,
    net capital export) and label-blind Bounded Speciation Sandbox (S1-S3).
"""

from __future__ import annotations

import os

for _env_key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_env_key, "1")

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
import json
import time
import numpy as np
from scipy import ndimage
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


SANDBOX_DIR = Path(__file__).resolve().parent
RESULTS_DIR = SANDBOX_DIR / "results"


@dataclass
class FlowLeniaConfig:
    """Configuration for 2D continuous-field Flow-Lenia VODS dynamics."""

    grid_size: int = 48
    n_steps: int = 80
    dt: float = 0.32

    # Lenia kernel & conservative flow parameters
    kernel_radius: float = 6.5
    mu_lenia: float = 0.16
    sigma_lenia: float = 0.045
    flow_cohesion: float = 3.20
    flow_chemotaxis: float = 0.75
    flow_repulsion: float = 0.85

    # Regenerating primary (M1) and secondary (M2) substrates
    m1_ambient_regen: float = 0.050
    m1_coop_recycle: float = 0.072
    m1_decay: float = 0.052
    m1_diff: float = 0.45

    m2_ambient_regen: float = 0.065
    m2_decay: float = 0.025
    m2_diff: float = 0.12

    # Phenotype uptake / maturation dynamics (continuous catalytic closure, no hard step clock)
    mother_drain: float = 0.060
    cancer_drain: float = 0.280
    spec_early_drain: float = 0.280
    spec_maturation_step: int = 26      # approximate physical folding horizon tau_disc (for reference)
    spec_cat_synth: float = 0.066       # catalyst synthesis rate under Michaelis-Menten metabolic drive
    spec_cat_hill_k: float = 0.44       # cooperative Hill half-activation threshold for secondary closure
    spec_cat_hill_n: int = 8            # Hill cooperativity exponent
    spec_niche2_uptake: float = 0.165
    spec_export_rate: float = 0.125

    # Integrity / organizational closure dynamics
    integrity_decay: float = 0.110
    integrity_gain: float = 3.20
    cohesion_integrity_floor: float = 0.20

    # Field-to-graph V(t) & Formigram thresholds
    extract_every: int = 4
    mass_thresh: float = 0.22
    min_cluster_mass: float = 3.0
    autonomy_thresh: float = 0.35

    # S1-S3 Bounded Speciation Sandbox (strictly label-blind!)
    governance: str = "unconstrained"   # "unconstrained", "rigid_zero_tolerance", "bounded_sandbox"
    sandbox_m1_cap: float = 0.132       # S1 blast-radius ceiling inside sandbox zone
    sandbox_lease_steps: int = 40       # S2 incubation lease >= tau_disc under sandbox rationing
    early_flux_tol: float = -0.010      # observable early negative capital threshold

    seed: int = 0


def build_lenia_kernel_fft(grid_size: int, radius: float) -> np.ndarray:
    """Build normalized 2D attractive cohesion Lenia kernel in Fourier space."""
    y, x = np.mgrid[0:grid_size, 0:grid_size]
    dy = np.minimum(y, grid_size - y)
    dx = np.minimum(x, grid_size - x)
    dist = np.sqrt(dx * dx + dy * dy) / max(radius, 1e-6)
    # Smooth compact attractive kernel supporting stable self-coherent solitons & merging
    raw = np.exp(-(dist ** 2) / (2.0 * 0.55 ** 2)) * (dist <= 1.25)
    raw_sum = np.sum(raw)
    if raw_sum > 0.0:
        raw /= raw_sum
    return np.fft.rfft2(raw)


def periodic_grad(field: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Central periodic finite-difference gradient (d/dy, d/dx)."""
    grad_y = 0.5 * (np.roll(field, -1, axis=0) - np.roll(field, 1, axis=0))
    grad_x = 0.5 * (np.roll(field, -1, axis=1) - np.roll(field, 1, axis=1))
    return grad_y, grad_x


def periodic_laplacian(field: np.ndarray) -> np.ndarray:
    """5-point periodic discrete Laplacian."""
    return (
        np.roll(field, -1, axis=0)
        + np.roll(field, 1, axis=0)
        + np.roll(field, -1, axis=1)
        + np.roll(field, 1, axis=1)
        - 4.0 * field
    )


def reintegrate_conserve(
    mass: np.ndarray,
    concentrations: List[np.ndarray],
    vel_y: np.ndarray,
    vel_x: np.ndarray,
    dt: float,
) -> Tuple[np.ndarray, List[np.ndarray]]:
    """Strictly mass-conserving Flow-Lenia bilinear reintegration advection.

    Advects matter field `mass >= 0` and mass-weighted concentration channels
    `q_c = mass * theta_c` using identical bilinear destination weights summing
    to 1.0 at every source pixel, conserving sum(mass) to machine precision (<1e-13).
    """
    n = mass.shape[0]
    dy = np.clip(dt * vel_y, -1.45, 1.45)
    dx = np.clip(dt * vel_x, -1.45, 1.45)

    yy, xx = np.mgrid[0:n, 0:n]
    ty = yy + dy
    tx = xx + dx

    y0 = np.floor(ty).astype(np.int64)
    x0 = np.floor(tx).astype(np.int64)
    fy = ty - y0
    fx = tx - x0

    y0m = y0 % n
    y1m = (y0 + 1) % n
    x0m = x0 % n
    x1m = (x0 + 1) % n

    w00 = (1.0 - fy) * (1.0 - fx)
    w01 = (1.0 - fy) * fx
    w10 = fy * (1.0 - fx)
    w11 = fy * fx

    new_mass = np.zeros_like(mass)
    np.add.at(new_mass, (y0m, x0m), mass * w00)
    np.add.at(new_mass, (y0m, x1m), mass * w01)
    np.add.at(new_mass, (y1m, x0m), mass * w10)
    np.add.at(new_mass, (y1m, x1m), mass * w11)

    new_concs: List[np.ndarray] = []
    for ch in concentrations:
        q = mass * ch
        new_q = np.zeros_like(q)
        np.add.at(new_q, (y0m, x0m), q * w00)
        np.add.at(new_q, (y0m, x1m), q * w01)
        np.add.at(new_q, (y1m, x0m), q * w10)
        np.add.at(new_q, (y1m, x1m), q * w11)
        new_theta = np.where(new_mass > 1e-12, new_q / np.maximum(new_mass, 1e-12), 0.0)
        new_concs.append(new_theta)

    return new_mass, new_concs


def label_periodic_components(mask: np.ndarray) -> Tuple[np.ndarray, int]:
    """Connected-component labeling (8-connectivity) on a 2D periodic torus."""
    # 4-connectivity or 8-connectivity via scipy.ndimage.label + union-find across seams
    struct = np.ones((3, 3), dtype=np.int32)
    labels, n_raw = ndimage.label(mask, structure=struct)
    if n_raw == 0:
        return labels, 0

    parent = np.arange(n_raw + 1, dtype=np.int32)

    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = int(parent[a])
        return a

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    n_rows, n_cols = mask.shape
    # Vertical seam wrap (top row vs bottom row) with 8-connectivity
    for c in range(n_cols):
        la = int(labels[0, c])
        if la > 0:
            for dc in (-1, 0, 1):
                lb = int(labels[-1, (c + dc) % n_cols])
                if lb > 0:
                    union(la, lb)
    # Horizontal seam wrap (left col vs right col)
    for r in range(n_rows):
        la = int(labels[r, 0])
        if la > 0:
            for dr in (-1, 0, 1):
                lb = int(labels[(r + dr) % n_rows, -1])
                if lb > 0:
                    union(la, lb)

    # Relabel densely 1..K
    remap = np.zeros(n_raw + 1, dtype=np.int32)
    next_id = 1
    for i in range(1, n_raw + 1):
        root = find(i)
        if remap[root] == 0:
            remap[root] = next_id
            next_id += 1
        remap[i] = remap[root]

    out_labels = remap[labels]
    return out_labels, next_id - 1


def extract_entities(
    mass: np.ndarray,
    integrity: np.ndarray,
    mass_thresh: float = 0.22,
    min_cluster_mass: float = 4.0,
    min_integrity: float = 0.20,
) -> Tuple[np.ndarray, List[Dict[str, Any]]]:
    """Extract coherent spatial clusters from continuous field (zero fixed V!)."""
    active_mask = (mass > mass_thresh) & (integrity > min_integrity)
    raw_labels, n_comp = label_periodic_components(active_mask)

    filtered_labels = np.zeros_like(raw_labels)
    entities: List[Dict[str, Any]] = []
    eid = 1
    for cid in range(1, n_comp + 1):
        cmask = raw_labels == cid
        cmass = float(np.sum(mass[cmask]))
        cint = float(np.mean(integrity[cmask]))
        if cmass >= min_cluster_mass and cint >= min_integrity:
            filtered_labels[cmask] = eid
            entities.append(
                {
                    "id": eid,
                    "mask": cmask,
                    "mass": cmass,
                    "mean_integrity": cint,
                    "area": int(np.sum(cmask)),
                }
            )
            eid += 1
    return filtered_labels, entities


def compute_krakauer_autonomy(
    prev_labels: np.ndarray,
    prev_mass: np.ndarray,
    curr_labels: np.ndarray,
    curr_mass: np.ndarray,
    prev_entities: List[Dict[str, Any]],
) -> float:
    """Compute mean Krakauer temporal autonomy ratio A_dt in [0, 1] across entities.

    Approximates I(C_k(t); C_k(t+dt) | E_k(t)) / I(C_k(t), E_k(t); C_k(t+dt))
    using pixel-level coherent mass persistence vs environmental mixing entropy.
    """
    if not prev_entities:
        return 0.0
    ratios: List[float] = []
    for ent in prev_entities:
        pmask = ent["mask"]
        # Dilate by 1 pixel on torus to cover local soliton motion across dt
        dil = (
            pmask
            | np.roll(pmask, 1, axis=0)
            | np.roll(pmask, -1, axis=0)
            | np.roll(pmask, 1, axis=1)
            | np.roll(pmask, -1, axis=1)
        )
        m_prev = float(np.sum(prev_mass[pmask]))
        # Coherent mass retained inside active components in local neighborhood
        active_curr = curr_labels > 0
        m_retained = float(np.sum(np.minimum(prev_mass, curr_mass)[dil & active_curr]))
        m_inflow = float(np.sum(curr_mass[dil & active_curr & (~pmask)]))
        denom = m_retained + 0.5 * m_inflow + 1e-9
        # Internal predictive retention share
        p_self = float(np.clip(m_retained / max(m_prev, 1e-9), 0.0, 1.0))
        p_aut = float(np.clip((m_retained / denom) * p_self, 0.0, 1.0))
        ratios.append(p_aut)
    return float(np.mean(ratios))


class FormigramTracker:
    """Tracks dynamic entity Birth, Death, Fusion, Fission & Zigzag B_0 barcodes."""

    def __init__(self, min_overlap_frac: float = 0.18) -> None:
        self.min_overlap_frac = min_overlap_frac
        self.next_barcode_id = 1
        self.prev_labels: Optional[np.ndarray] = None
        self.prev_mass: Optional[np.ndarray] = None
        self.prev_barcodes: Dict[int, int] = {}  # local entity id -> barcode id
        self.barcode_spans: Dict[int, List[int]] = {}  # barcode_id -> [birth_step, last_step]
        self.fusions: int = 0
        self.fissions: int = 0
        self.births: int = 0
        self.deaths: int = 0
        self.step_count: int = 0

    def update(self, labels: np.ndarray, mass: np.ndarray, step_idx: int) -> Dict[str, Any]:
        """Update Formigram state from current labeled entity mask and mass field."""
        self.step_count += 1
        curr_ids = [int(i) for i in np.unique(labels) if i > 0]

        if self.prev_labels is None:
            curr_barcodes: Dict[int, int] = {}
            for cid in curr_ids:
                bid = self.next_barcode_id
                self.next_barcode_id += 1
                curr_barcodes[cid] = bid
                self.barcode_spans[bid] = [step_idx, step_idx]
                self.births += 1
            self.prev_labels = labels.copy()
            self.prev_mass = mass.copy()
            self.prev_barcodes = curr_barcodes
            return {"fusions": 0, "fissions": 0, "n_entities": len(curr_ids)}

        prev_ids = list(self.prev_barcodes.keys())
        # Build overlap graph using 1-px periodic dilation of prev masks to match moving solitons
        links_fwd: Dict[int, List[Tuple[int, float]]] = {pid: [] for pid in prev_ids}
        links_bwd: Dict[int, List[Tuple[int, float]]] = {cid: [] for cid in curr_ids}

        for pid in prev_ids:
            pm = self.prev_labels == pid
            pm_dil = (
                pm
                | np.roll(pm, 1, axis=0)
                | np.roll(pm, -1, axis=0)
                | np.roll(pm, 1, axis=1)
                | np.roll(pm, -1, axis=1)
            )
            pmass = float(np.sum(self.prev_mass[pm]))
            for cid in curr_ids:
                cm = labels == cid
                ov_mask = pm_dil & cm
                if not np.any(ov_mask):
                    continue
                ov_mass = float(np.sum(mass[ov_mask]))
                cmass = float(np.sum(mass[cm]))
                frac = ov_mass / max(min(pmass, cmass), 1e-9)
                if frac >= self.min_overlap_frac:
                    links_fwd[pid].append((cid, ov_mass))
                    links_bwd[cid].append((pid, ov_mass))

        step_fissions = 0
        step_fusions = 0
        curr_barcodes = {}
        used_barcodes = set()

        # Assign primary continuing barcodes and detect Fusions (len(preds) >= 2)
        for cid in curr_ids:
            preds = sorted(links_bwd[cid], key=lambda item: item[1], reverse=True)
            if not preds:
                bid = self.next_barcode_id
                self.next_barcode_id += 1
                curr_barcodes[cid] = bid
                self.barcode_spans[bid] = [step_idx, step_idx]
                self.births += 1
            else:
                if len(preds) >= 2:
                    step_fusions += len(preds) - 1
                # Inherit primary predecessor's barcode if available
                assigned = None
                for pid, _ in preds:
                    cand_bid = self.prev_barcodes[pid]
                    if cand_bid not in used_barcodes:
                        assigned = cand_bid
                        break
                if assigned is None:
                    assigned = self.next_barcode_id
                    self.next_barcode_id += 1
                    self.barcode_spans[assigned] = [step_idx, step_idx]
                    self.births += 1
                else:
                    self.barcode_spans[assigned][1] = step_idx
                used_barcodes.add(assigned)
                curr_barcodes[cid] = assigned

        # Detect Fissions (len(succs) >= 2) & Deaths (len(succs) == 0)
        for pid in prev_ids:
            succs = links_fwd[pid]
            if len(succs) >= 2:
                step_fissions += len(succs) - 1
            elif len(succs) == 0:
                self.deaths += 1

        self.fusions += step_fusions
        self.fissions += step_fissions
        self.prev_labels = labels.copy()
        self.prev_mass = mass.copy()
        self.prev_barcodes = curr_barcodes
        return {
            "fusions": step_fusions,
            "fissions": step_fissions,
            "n_entities": len(curr_ids),
        }

    def summary(self, total_steps: int) -> Dict[str, Any]:
        """Return Formigram & Zigzag B_0 barcode persistence summary."""
        if not self.barcode_spans:
            return {
                "fusions": 0,
                "fissions": 0,
                "births": 0,
                "deaths": 0,
                "b0_persistence_rate": 0.0,
                "mean_barcode_span": 0.0,
            }
        spans = [max(1, end - start + 1) for start, end in self.barcode_spans.values()]
        max_span = max(spans)
        # B_0 continuity: normalized lifespan weighted toward persistent core bars vs fragmented churn
        mean_span = float(np.mean(spans))
        persistence_rate = float(np.clip(mean_span / max(1.0, float(total_steps)), 0.0, 1.0))
        return {
            "fusions": int(self.fusions),
            "fissions": int(self.fissions),
            "births": int(self.births),
            "deaths": int(self.deaths),
            "b0_persistence_rate": persistence_rate,
            "mean_barcode_span": mean_span,
            "max_barcode_span": int(max_span),
            "total_barcodes": len(spans),
        }


def make_gaussian_blob(n: int, cy: float, cx: float, sigma: float, total_mass: float) -> np.ndarray:
    """Create normalized 2D periodic Gaussian mass blob."""
    y, x = np.mgrid[0:n, 0:n]
    dy = np.minimum(np.abs(y - cy), n - np.abs(y - cy))
    dx = np.minimum(np.abs(x - cx), n - np.abs(x - cx))
    raw = np.exp(-(dx * dx + dy * dy) / (2.0 * sigma * sigma))
    return raw * (total_mass / max(float(np.sum(raw)), 1e-12))


def run_flow_lenia_simulation(
    cfg: FlowLeniaConfig,
    scenario: str = "mother_only",
    isolated_patch: Optional[Dict[str, np.ndarray]] = None,
    snapshot_steps: Optional[List[int]] = None,
) -> Dict[str, Any]:
    """Run one trajectory of continuous-field Flow-Lenia VODS dynamics.

    Scenarios:
      - 'mother_only': Incumbent Sigma_0 cooperative field
      - 'malignant_fission': Sigma_0 + Cancer Delta_cancer bud(s)
      - 'symbiotic_fusion': Sigma_0 + Pioneer Delta_spec bud(s)
      - 'mixed_sandbox': Sigma_0 + BOTH Delta_cancer & Delta_spec buds (governance tested label-blind!)
      - 'isolated_probe': Run a single isolated extracted cluster without Sigma_0 or M1 subsidy
    """
    rng = np.random.default_rng(cfg.seed)
    n = cfg.grid_size
    k_fft = build_lenia_kernel_fft(n, cfg.kernel_radius)

    # Advected fields
    mass = np.zeros((n, n), dtype=np.float64)
    # Phenotype channels (advected conservatively):
    #   theta_coop: matrix/M1 recycling rate
    #   theta_drain: primary substrate M1 siphon rate
    #   theta_niche2_cap: latent potential for secondary metabolism (0 or 1, invisible to governance!)
    #   theta_niche2_active: expressed secondary closure [0, 1] via continuous catalyst Hill kinetics
    #   theta_cat: continuous advected intracellular metabolic-closure catalyst concentration
    theta_coop = np.zeros((n, n), dtype=np.float64)
    theta_drain = np.zeros((n, n), dtype=np.float64)
    theta_niche2_cap = np.zeros((n, n), dtype=np.float64)
    theta_niche2_active = np.zeros((n, n), dtype=np.float64)
    theta_cat = np.zeros((n, n), dtype=np.float64)
    integrity = np.zeros((n, n), dtype=np.float64)

    m1 = np.full((n, n), 0.55, dtype=np.float64)
    m2 = np.full((n, n), 0.80, dtype=np.float64)

    # Initialize background micro-dust (conserved)
    mass += 0.015

    if isolated_patch is not None:
        mass = isolated_patch["mass"].copy()
        theta_coop = isolated_patch["theta_coop"].copy()
        theta_drain = isolated_patch["theta_drain"].copy()
        theta_niche2_cap = isolated_patch["theta_niche2_cap"].copy()
        theta_niche2_active = isolated_patch["theta_niche2_active"].copy()
        theta_cat = isolated_patch["theta_cat"].copy()
        integrity = isolated_patch["integrity"].copy()
        # Isolated test: zero Sigma_0, zero initial M1 subsidy, only ambient M2
        m1 = np.zeros((n, n), dtype=np.float64)
        m2 = np.full((n, n), 0.80, dtype=np.float64)
    else:
        # Place Mother Sigma_0 soliton(s) with cooperative recycling
        cy0 = 24.0 + rng.uniform(-2.0, 2.0)
        cx0 = 15.0 + rng.uniform(-2.0, 2.0)
        m0_mass = 15.0 if scenario == "mixed_sandbox" else 28.0
        m0_sigma = 2.6 if scenario == "mixed_sandbox" else 3.1
        b_m = make_gaussian_blob(n, cy0, cx0, sigma=m0_sigma, total_mass=m0_mass)
        w_m = b_m / np.maximum(mass + b_m, 1e-12)
        mass += b_m
        theta_coop = (1.0 - w_m) * theta_coop + w_m * 0.90
        theta_drain = (1.0 - w_m) * theta_drain + w_m * cfg.mother_drain
        integrity = (1.0 - w_m) * integrity + w_m * 0.90

        if scenario in ("malignant_fission", "cancer_only_trace"):
            # Add two aggressive parasitic buds (start cleanly separated at 6.4 px, within Lenia attraction)
            for offset_y, offset_x in ((-3.2, 13.5), (3.2, 13.5)):
                b_c = make_gaussian_blob(n, (cy0 + offset_y) % n, (cx0 + offset_x) % n, sigma=1.65, total_mass=10.0)
                w_c = b_c / np.maximum(mass + b_c, 1e-12)
                mass += b_c
                theta_coop = (1.0 - w_c) * theta_coop + w_c * 0.0
                theta_drain = (1.0 - w_c) * theta_drain + w_c * cfg.cancer_drain
                theta_niche2_cap = (1.0 - w_c) * theta_niche2_cap + w_c * 0.0
                integrity = (1.0 - w_c) * integrity + w_c * 0.85

        elif scenario in ("symbiotic_fusion", "spec_only_trace"):
            # Add pioneering speciation buds at identical early coordinates (indistinguishable for t < tau_disc!)
            for offset_y, offset_x in ((-3.2, 13.5), (3.2, 13.5)):
                b_s = make_gaussian_blob(n, (cy0 + offset_y) % n, (cx0 + offset_x) % n, sigma=1.65, total_mass=10.0)
                w_s = b_s / np.maximum(mass + b_s, 1e-12)
                mass += b_s
                theta_coop = (1.0 - w_s) * theta_coop + w_s * 0.0
                theta_drain = (1.0 - w_s) * theta_drain + w_s * cfg.spec_early_drain
                theta_niche2_cap = (1.0 - w_s) * theta_niche2_cap + w_s * 1.0
                integrity = (1.0 - w_s) * integrity + w_s * 0.85

        elif scenario == "mixed_sandbox":
            # Place Mother 0, Mother 1, Cancer Bud A, and Pioneer Bud B all >= 12.5 px apart on 48x48 torus
            cy0 = 12.0 + rng.uniform(-1.5, 1.5)
            cx0 = 12.0 + rng.uniform(-1.5, 1.5)
            # Re-center initial mass onto Mother 0 & Mother 1 cleanly
            mass.fill(0.015)
            theta_coop.fill(0.0)
            theta_drain.fill(0.0)
            integrity.fill(0.0)

            b_m0 = make_gaussian_blob(n, cy0, cx0, sigma=2.6, total_mass=15.0)
            w_m0 = b_m0 / np.maximum(mass + b_m0, 1e-12)
            mass += b_m0
            theta_coop = (1.0 - w_m0) * theta_coop + w_m0 * 0.90
            theta_drain = (1.0 - w_m0) * theta_drain + w_m0 * cfg.mother_drain
            integrity = (1.0 - w_m0) * integrity + w_m0 * 0.90

            cy1, cx1 = (cy0 + 24.0) % n, (cx0 + 24.0) % n
            b_m2 = make_gaussian_blob(n, cy1, cx1, sigma=2.6, total_mass=15.0)
            w_m2 = b_m2 / np.maximum(mass + b_m2, 1e-12)
            mass += b_m2
            theta_coop = (1.0 - w_m2) * theta_coop + w_m2 * 0.90
            theta_drain = (1.0 - w_m2) * theta_drain + w_m2 * cfg.mother_drain
            integrity = (1.0 - w_m2) * integrity + w_m2 * 0.90

            # Deviant Bud A (Cancerous) placed 13 px from Mother 0
            b_c = make_gaussian_blob(n, cy0 % n, (cx0 + 13.0) % n, sigma=2.1, total_mass=17.5)
            w_c = b_c / np.maximum(mass + b_c, 1e-12)
            mass += b_c
            theta_coop = (1.0 - w_c) * theta_coop + w_c * 0.0
            theta_drain = (1.0 - w_c) * theta_drain + w_c * cfg.cancer_drain
            theta_niche2_cap = (1.0 - w_c) * theta_niche2_cap + w_c * 0.0
            integrity = (1.0 - w_c) * integrity + w_c * 0.85

            # Deviant Bud B (Constructive Pioneer) placed 13 px from Mother 1
            b_s = make_gaussian_blob(n, cy1 % n, (cx1 - 13.0) % n, sigma=2.1, total_mass=17.5)
            w_s = b_s / np.maximum(mass + b_s, 1e-12)
            mass += b_s
            theta_coop = (1.0 - w_s) * theta_coop + w_s * 0.0
            theta_drain = (1.0 - w_s) * theta_drain + w_s * cfg.spec_early_drain
            theta_niche2_cap = (1.0 - w_s) * theta_niche2_cap + w_s * 1.0
            integrity = (1.0 - w_s) * integrity + w_s * 0.85

    initial_total_mass = float(np.sum(mass))
    max_mass_error = 0.0

    tracker = FormigramTracker(min_overlap_frac=0.18)
    prev_labels = None
    prev_mass = None
    prev_entities: List[Dict[str, Any]] = []

    # Sandbox S1-S3 label-blind tracking (advected conservatively with mass so moving buds keep lease/cutoff state!)
    sandbox_flag = np.zeros((n, n), dtype=np.float64)
    sandbox_timer = np.zeros((n, n), dtype=np.float64)
    cutoff_flag = np.zeros((n, n), dtype=np.float64)
    yy_grid, xx_grid = np.mgrid[0:n, 0:n]

    entity_counts: List[int] = []
    autonomy_series: List[float] = []
    k_net_trace: List[float] = []
    mother_mass_trace: List[float] = []
    snapshot_set = set(snapshot_steps or [])
    captured_snapshots: Dict[int, Dict[str, np.ndarray]] = {}

    for t in range(cfg.n_steps):
        # 1. Apply label-blind governance masks (S1 blast cap / rigid culling / S3 reclamation)
        m1_avail = m1.copy()
        quarantine_mask = sandbox_flag > 0.35
        cutoff_mask = cutoff_flag > 0.35
        if cfg.governance == "bounded_sandbox":
            m1_avail = np.where(quarantine_mask, np.minimum(m1_avail, cfg.sandbox_m1_cap), m1_avail)
            m1_avail = np.where(cutoff_mask, 0.0, m1_avail)
        elif cfg.governance == "rigid_zero_tolerance":
            m1_avail = np.where(cutoff_mask, 0.0, m1_avail)

        # 2. Continuous intracellular catalyst accumulation & cooperative Hill closure (no hard step clock!)
        eff_drain_prev = theta_drain * (1.0 - 0.85 * theta_niche2_active)
        avail_energy = eff_drain_prev * m1_avail + cfg.spec_niche2_uptake * theta_niche2_active * m2
        active_bud = (mass > cfg.mass_thresh) & (theta_coop < 0.35) & (integrity > 0.25) & (avail_energy > 0.015)
        synth_drive = avail_energy / (0.022 + avail_energy)
        cat_noise = 1.0 + rng.normal(0.0, 0.08, size=(n, n))
        d_cat = cfg.dt * (cfg.spec_cat_synth * synth_drive * theta_niche2_cap * cat_noise - 0.012 * theta_cat)
        theta_cat = np.where(active_bud, np.clip(theta_cat + d_cat, 0.0, 1.5), theta_cat * 0.92)
        c_n = np.power(np.maximum(theta_cat, 0.0), cfg.spec_cat_hill_n)
        k_n = cfg.spec_cat_hill_k ** cfg.spec_cat_hill_n
        mat_gate = c_n / (k_n + c_n + 1e-18)
        theta_niche2_active = theta_niche2_cap * mat_gate

        # Once pioneer achieves secondary closure, it shifts off primary M1 drain onto M2 & exports coop
        eff_drain = theta_drain * (1.0 - 0.85 * theta_niche2_active)

        # 3. Local metabolic fluxes (purely physical observables!)

        uptake_m1 = mass * eff_drain * m1_avail
        uptake_m2 = mass * (cfg.spec_niche2_uptake * theta_niche2_active) * m2
        coop_recycle = mass * (cfg.m1_coop_recycle * theta_coop)
        spec_export = mass * (cfg.spec_export_rate * theta_niche2_active)

        # Update substrate pools M1, M2 (reaction + periodic diffusion + finite vascular supply)
        ambient_m1 = 0.0 if isolated_patch is not None else max(
            0.014, cfg.m1_ambient_regen - 21.0 * float(np.mean(uptake_m1))
        )
        m1_next = m1 + cfg.dt * (
            ambient_m1 + coop_recycle + spec_export - uptake_m1 - cfg.m1_decay * m1 + cfg.m1_diff * periodic_laplacian(m1)
        )
        m2_next = m2 + cfg.dt * (
            cfg.m2_ambient_regen - uptake_m2 - cfg.m2_decay * m2 + cfg.m2_diff * periodic_laplacian(m2)
        )
        m1 = np.clip(m1_next, 0.0, 2.5)
        m2 = np.clip(m2_next, 0.0, 2.5)

        # Update organizational closure integrity E_int
        energy_in = cfg.integrity_gain * (eff_drain * m1_avail + 1.35 * cfg.spec_niche2_uptake * theta_niche2_active * m2)
        integrity = np.clip(integrity + cfg.dt * (energy_in - cfg.integrity_decay), 0.0, 1.0)

        # Net local capital balance field K_dot_net(r, t) = export - siphon drain (100% observable!)
        k_dot_field = coop_recycle + spec_export - uptake_m1

        # 3. Lenia potential U = K * A and conservative flow velocity
        # Coherent clustering requires organizational integrity > cohesion_integrity_floor!
        coherent_mass = mass * np.clip((integrity - cfg.cohesion_integrity_floor) / 0.20, 0.0, 1.0)
        u_lenia = np.fft.irfft2(np.fft.rfft2(coherent_mass) * k_fft, s=(n, n))
        grad_uy, grad_ux = periodic_grad(u_lenia)
        grad_my, grad_mx = periodic_grad(m1_avail + 0.8 * theta_niche2_active * m2)
        grad_py, grad_px = periodic_grad(mass ** 2)

        # Turbulent metabolic instability in unclosed high-drain cancer cells drives macro-clone fission
        # Driven physically by local substrate depletion (m1_avail dropping below 0.36), NOT a step clock!
        # S1 sandbox membrane viscosity damps migratory escape while quarantined.
        m1_stress = np.clip((0.36 - m1_avail) / 0.12, 0.0, 1.0)
        instab_amp = 1.65 * (eff_drain > 0.16) * (theta_niche2_active < 0.15) * m1_stress * (integrity > 0.30)
        instab_damp = 1.0 - 0.80 * np.clip(sandbox_flag, 0.0, 1.0)
        instab_noise_y = rng.normal(0.0, 1.0, size=(n, n)) * instab_amp * instab_damp
        instab_noise_x = rng.normal(0.0, 1.0, size=(n, n)) * instab_amp * instab_damp

        vel_y = cfg.flow_cohesion * grad_uy + cfg.flow_chemotaxis * grad_my * instab_damp - cfg.flow_repulsion * grad_py + instab_noise_y
        vel_x = cfg.flow_cohesion * grad_ux + cfg.flow_chemotaxis * grad_mx * instab_damp - cfg.flow_repulsion * grad_px + instab_noise_x

        # When integrity collapses below floor, cohesion shuts off and cluster disperses outward
        low_int = integrity <= cfg.cohesion_integrity_floor
        if np.any(low_int):
            vel_y = np.where(low_int, -1.2 * cfg.flow_repulsion * grad_py, vel_y)
            vel_x = np.where(low_int, -1.2 * cfg.flow_repulsion * grad_px, vel_x)

        # 4. Strictly mass-conserving advection of mass & all phenotype/governance channels
        mass, advected = reintegrate_conserve(
            mass,
            [
                theta_coop,
                theta_drain,
                theta_niche2_cap,
                theta_niche2_active,
                theta_cat,
                integrity,
                sandbox_flag,
                sandbox_timer,
                cutoff_flag,
            ],
            vel_y,
            vel_x,
            cfg.dt,
        )
        (
            theta_coop,
            theta_drain,
            theta_niche2_cap,
            theta_niche2_active,
            theta_cat,
            integrity,
            sandbox_flag,
            sandbox_timer,
            cutoff_flag,
        ) = advected

        mass_err = abs(float(np.sum(mass)) - initial_total_mass)
        if mass_err > max_mass_error:
            max_mass_error = mass_err

        # 5. Field-to-Graph V(t), Formigram tracking & label-blind S1-S3 governance
        if (t % cfg.extract_every) == 0 or t == cfg.n_steps - 1:
            labels, entities = extract_entities(
                mass, integrity, mass_thresh=cfg.mass_thresh, min_cluster_mass=cfg.min_cluster_mass
            )
            tracker.update(labels, mass, t)
            entity_counts.append(len(entities))

            if prev_labels is not None:
                aut = compute_krakauer_autonomy(prev_labels, prev_mass, labels, mass, prev_entities)
                autonomy_series.append(aut)

            # Label-blind governance evaluation purely on observable cluster k_dot_field & mass!
            if cfg.governance in ("rigid_zero_tolerance", "bounded_sandbox") and t >= 4:
                for ent in entities:
                    cmask = ent["mask"]
                    # Observable net capital export of this emergent cluster (NO hidden labels read!)
                    k_ent = float(np.sum(k_dot_field[cmask]))
                    in_quar = float(np.mean(sandbox_flag[cmask])) > 0.35
                    in_cut = float(np.mean(cutoff_flag[cmask])) > 0.35
                    if in_cut:
                        cutoff_flag[cmask] = 1.0
                        continue

                    if cfg.governance == "rigid_zero_tolerance":
                        # Immediate culling whenever observable early net capital < threshold
                        if k_ent < cfg.early_flux_tol:
                            cutoff_flag[cmask] = 1.0
                    elif cfg.governance == "bounded_sandbox":
                        if not in_quar and k_ent < cfg.early_flux_tol:
                            # Enter S1/S2 bounded sandbox lease!
                            sandbox_flag[cmask] = 1.0
                        elif in_quar:
                            elapsed = float(np.max(sandbox_timer[cmask]))
                            if elapsed < cfg.sandbox_lease_steps:
                                # S2: keep lease active across tau_disc
                                sandbox_flag[cmask] = 1.0
                            else:
                                # S3: lease expired -> E1-E3 endogenous graduation or reclamation!
                                if k_ent >= 0.0:
                                    # Graduated: positive net export & autonomous closure -> release!
                                    sandbox_flag[cmask] = 0.0
                                    sandbox_timer[cmask] = 0.0
                                else:
                                    # Reclamation: cut off M1 subsidy
                                    sandbox_flag[cmask] = 0.0
                                    cutoff_flag[cmask] = 1.0
                sandbox_timer = np.where(sandbox_flag > 0.35, sandbox_timer + cfg.extract_every, 0.0)

            prev_labels = labels
            prev_mass = mass.copy()
            prev_entities = entities

        # Track observable metrics for E1-E3 diagnostics
        # (Reporting only; never fed back into governance!)
        deviant_region = (mass > cfg.mass_thresh) & (theta_coop < 0.35)
        mother_region = (mass > cfg.mass_thresh) & (theta_coop >= 0.50)
        k_net_trace.append(float(np.sum(k_dot_field[deviant_region])) if np.any(deviant_region) else 0.0)
        mother_mass_trace.append(float(np.sum(mass[mother_region * (integrity > 0.25)])))

        if t in snapshot_set:
            # Extract genuine evolved deviant-bud fields from the live continuous PDE
            dev_mask = (theta_coop < 0.35) & (mass > 0.02)
            ext_mass = np.where(dev_mask, mass, 0.0) + 0.015
            captured_snapshots[t] = {
                "mass": ext_mass,
                "theta_coop": np.where(dev_mask, theta_coop, 0.0),
                "theta_drain": np.where(dev_mask, theta_drain, 0.0),
                "theta_niche2_cap": np.where(dev_mask, theta_niche2_cap, 0.0),
                "theta_niche2_active": np.where(dev_mask, theta_niche2_active, 0.0),
                "theta_cat": np.where(dev_mask, theta_cat, 0.0),
                "integrity": np.where(dev_mask, integrity, 0.0),
            }

    fg_summary = tracker.summary(cfg.n_steps)
    # Final surviving coherent masses per niche role (post-hoc evaluation only!)
    final_mother_mass = float(np.sum(mass[(mass > cfg.mass_thresh) & (theta_coop >= 0.50) & (integrity > 0.25)]))
    final_cancer_mass = float(
        np.sum(mass[(mass > cfg.mass_thresh) & (theta_coop < 0.35) & (theta_niche2_cap < 0.20) & (integrity > 0.25)])
    )
    final_spec_mass = float(
        np.sum(mass[(mass > cfg.mass_thresh) & (theta_niche2_cap >= 0.50) & (integrity > 0.25)])
    )
    final_coherent_mass = float(np.sum(mass[(mass > cfg.mass_thresh) & (integrity > 0.25)]))

    return {
        "max_mass_conservation_error": max_mass_error,
        "initial_total_mass": initial_total_mass,
        "final_total_mass": float(np.sum(mass)),
        "mean_n_entities": float(np.mean(entity_counts)) if entity_counts else 0.0,
        "final_n_entities": int(entity_counts[-1]) if entity_counts else 0,
        "mean_autonomy": float(np.mean(autonomy_series)) if autonomy_series else 0.0,
        "fusions": fg_summary["fusions"],
        "fissions": fg_summary["fissions"],
        "b0_persistence_rate": fg_summary["b0_persistence_rate"],
        "k_net_trace": k_net_trace,
        "mother_mass_trace": mother_mass_trace,
        "final_mother_mass": final_mother_mass,
        "final_cancer_mass": final_cancer_mass,
        "final_spec_mass": final_spec_mass,
        "final_coherent_mass": final_coherent_mass,
        "mother_survived": 1.0 if final_mother_mass >= 19.0 else 0.0,
        "parasite_contained": 1.0 if (final_cancer_mass < 3.5 and final_mother_mass >= 19.0) else 0.0,
        "speciation_graduated": 1.0 if final_spec_mass >= 5.0 else 0.0,
        "snapshots": captured_snapshots,
    }


def evaluate_isolated_closure_checkpoint(
    bud_type: str,
    incubation_steps: int,
    seed: int = 0,
    extracted_patch: Optional[Dict[str, np.ndarray]] = None,
) -> Tuple[float, float]:
    """Test whether an evolved deviant bud extracted from a live run survives unsubsidized."""
    if extracted_patch is None:
        scen = "malignant_fission" if bud_type == "cancer" else "symbiotic_fusion"
        live_res = run_flow_lenia_simulation(
            FlowLeniaConfig(n_steps=max(2, incubation_steps) + 1, seed=seed),
            scenario=scen,
            snapshot_steps=[incubation_steps],
        )
        extracted_patch = live_res["snapshots"][incubation_steps]

    res = run_flow_lenia_simulation(
        FlowLeniaConfig(n_steps=28, seed=seed),
        scenario="isolated_probe",
        isolated_patch=extracted_patch,
    )
    survived_isolated = 1.0 if res["final_coherent_mass"] >= 5.0 else 0.0
    return survived_isolated, res["final_coherent_mass"]


def run_exp8_suite(n_seeds: int = 8) -> Dict[str, Any]:
    """Run all three Exp 8 sub-experiments and return metrics summary."""
    t0 = time.perf_counter()

    # Sub-exp 8A: BB2 Variable-Ontology Dynamics across 3 regimes
    bb2_regimes: Dict[str, Any] = {}
    for reg in ("mother_only", "malignant_fission", "symbiotic_fusion"):
        runs = [
            run_flow_lenia_simulation(FlowLeniaConfig(n_steps=80, seed=8100 + s), scenario=reg)
            for s in range(n_seeds)
        ]
        bb2_regimes[reg] = {
            "mean_entities": float(np.mean([r["mean_n_entities"] for r in runs])),
            "fusions": float(np.mean([r["fusions"] for r in runs])),
            "fissions": float(np.mean([r["fissions"] for r in runs])),
            "autonomy": float(np.mean([r["mean_autonomy"] for r in runs])),
            "b0_persistence": float(np.mean([r["b0_persistence_rate"] for r in runs])),
            "max_mass_err": float(np.max([r["max_mass_conservation_error"] for r in runs])),
        }

    # Sub-exp 8B: BB1 E1-E3 Trajectory Bifurcation & Genuine Evolved Bud Extraction
    checkpoints = [10, 20, 30, 42, 56, 72]
    knet_cancer = np.zeros((n_seeds, 80))
    knet_spec = np.zeros((n_seeds, 80))
    iso_cancer = np.zeros((n_seeds, len(checkpoints)))
    iso_spec = np.zeros((n_seeds, len(checkpoints)))
    for s in range(n_seeds):
        rc = run_flow_lenia_simulation(
            FlowLeniaConfig(n_steps=80, seed=8200 + s),
            scenario="malignant_fission",
            snapshot_steps=checkpoints,
        )
        rs = run_flow_lenia_simulation(
            FlowLeniaConfig(n_steps=80, seed=8200 + s),
            scenario="symbiotic_fusion",
            snapshot_steps=checkpoints,
        )
        knet_cancer[s] = rc["k_net_trace"]
        knet_spec[s] = rs["k_net_trace"]
        for ic, cp in enumerate(checkpoints):
            sc, _ = evaluate_isolated_closure_checkpoint(
                "cancer", cp, seed=8300 + s, extracted_patch=rc["snapshots"][cp]
            )
            ss, _ = evaluate_isolated_closure_checkpoint(
                "spec", cp, seed=8300 + s, extracted_patch=rs["snapshots"][cp]
            )
            iso_cancer[s, ic] = sc
            iso_spec[s, ic] = ss

    # Empirically detect tau_disc: earliest step where K_net_spec exceeds K_net_cancer + 0.05 & turns positive
    mean_kc = np.mean(knet_cancer, axis=0)
    mean_ks = np.mean(knet_spec, axis=0)
    div_idx = np.where((mean_ks > 0.0) & (mean_ks - mean_kc > 0.05))[0]
    tau_disc_empirical = int(div_idx[0]) if len(div_idx) > 0 else 28

    # Sub-exp 8C: S1-S3 Bounded Speciation Sandbox Ablation (label-blind!)
    ablation: Dict[str, Any] = {}
    for gov in ("unconstrained", "rigid_zero_tolerance", "bounded_sandbox"):
        runs = [
            run_flow_lenia_simulation(
                FlowLeniaConfig(n_steps=80, governance=gov, seed=8400 + s),
                scenario="mixed_sandbox",
            )
            for s in range(n_seeds)
        ]
        m_surv = np.array([r["mother_survived"] for r in runs])
        p_cont = np.array([r["parasite_contained"] for r in runs])
        s_grad = np.array([r["speciation_graduated"] for r in runs])
        ablation[gov] = {
            "mother_survival_mean": float(np.mean(m_surv)),
            "mother_survival_ci95": float(1.96 * np.std(m_surv, ddof=1) / np.sqrt(n_seeds)),
            "parasite_containment_mean": float(np.mean(p_cont)),
            "parasite_containment_ci95": float(1.96 * np.std(p_cont, ddof=1) / np.sqrt(n_seeds)),
            "speciation_graduation_mean": float(np.mean(s_grad)),
            "speciation_graduation_ci95": float(1.96 * np.std(s_grad, ddof=1) / np.sqrt(n_seeds)),
            "final_mother_mass_mean": float(np.mean([r["final_mother_mass"] for r in runs])),
            "final_cancer_mass_mean": float(np.mean([r["final_cancer_mass"] for r in runs])),
            "final_spec_mass_mean": float(np.mean([r["final_spec_mass"] for r in runs])),
            "max_mass_err": float(np.max([r["max_mass_conservation_error"] for r in runs])),
        }

    elapsed = time.perf_counter() - t0
    return {
        "n_seeds": n_seeds,
        "runtime_seconds": float(elapsed),
        "tau_disc_empirical": tau_disc_empirical,
        "exp8a_bb2_vods": bb2_regimes,
        "exp8b_e1e3_bifurcation": {
            "checkpoints": checkpoints,
            "k_net_cancer_mean": mean_kc.tolist(),
            "k_net_cancer_std": np.std(knet_cancer, axis=0).tolist(),
            "k_net_spec_mean": mean_ks.tolist(),
            "k_net_spec_std": np.std(knet_spec, axis=0).tolist(),
            "iso_viability_cancer_mean": np.mean(iso_cancer, axis=0).tolist(),
            "iso_viability_spec_mean": np.mean(iso_spec, axis=0).tolist(),
        },
        "exp8c_sandbox_ablation": ablation,
    }


def plot_fig8_flow_lenia_vods(data: Dict[str, Any], out_png: Path) -> None:
    """Plot 3-panel publication figure fig8_flow_lenia_vods_e1e3.png and .pdf."""
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.titleweight": "bold",
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.facecolor": "white",
            "axes.facecolor": "#fafafa",
        }
    )

    fig, axes = plt.subplots(1, 3, figsize=(16.5, 5.2), constrained_layout=True)

    # Panel (a): BB2 Variable-Ontology Dynamics
    ax = axes[0]
    bb2 = data["exp8a_bb2_vods"]
    regs = ["mother_only", "malignant_fission", "symbiotic_fusion"]
    reg_labels = ["Mother\n$\\Sigma_0$", "Malignant\nFission", "Symbiotic\nFusion"]
    x = np.arange(len(regs))
    w = 0.25
    ax.bar(x - w, [bb2[r]["autonomy"] for r in regs], width=w, color="#0284c7", label="Autonomy $\\mathcal{A}_{\\Delta t}$")
    ax.bar(x, [bb2[r]["b0_persistence"] for r in regs], width=w, color="#16a34a", label="Zigzag $\\mathcal{B}_0$ Persistence")
    ax.bar(x + w, [min(1.0, (bb2[r]["fissions"] + bb2[r]["fusions"]) / 5.0) for r in regs], width=w, color="#ea580c", label="Merge+Split Rate (/5)")
    for i, r in enumerate(regs):
        ax.text(
            i,
            1.02,
            f"$|\\bar{{V}}|={bb2[r]['mean_entities']:.1f}$\nFus:{bb2[r]['fusions']:.1f} Fis:{bb2[r]['fissions']:.1f}",
            ha="center",
            va="bottom",
            fontsize=7.8,
        )
    ax.set_xticks(x)
    ax.set_xticklabels(reg_labels)
    ax.set_ylim(0, 1.46)
    ax.set_ylabel("Normalized Metric")
    ax.set_title("(a) BB2 VODS: Dynamic Entities & Formigrams")
    ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.92, fontsize=7.8)

    # Panel (b): BB1 E1-E3 Trajectory Bifurcation & Early Indistinguishability
    ax = axes[1]
    b1 = data["exp8b_e1e3_bifurcation"]
    t_arr = np.arange(len(b1["k_net_cancer_mean"]))
    tau_d = data["tau_disc_empirical"]
    kc_m = np.array(b1["k_net_cancer_mean"])
    kc_s = np.array(b1["k_net_cancer_std"])
    ks_m = np.array(b1["k_net_spec_mean"])
    ks_s = np.array(b1["k_net_spec_std"])

    ax.axvspan(0, tau_d, color="#fef3c7", alpha=0.55, label=f"Indistinguishable $t < \\tau_{{\\mathrm{{disc}}}}={tau_d}$")
    ax.axhline(0.0, color="#64748b", ls=":", lw=1.1)
    ax.plot(t_arr, kc_m, color="#dc2626", lw=2.2, label="$\\dot{K}_{\\mathrm{net}}$ Cancer ($\\Delta_{\\mathrm{cancer}}$)")
    ax.fill_between(t_arr, kc_m - kc_s, kc_m + kc_s, color="#dc2626", alpha=0.14)
    ax.plot(t_arr, ks_m, color="#059669", lw=2.2, label="$\\dot{K}_{\\mathrm{net}}$ Pioneer ($\\Delta_{\\mathrm{spec}}$)")
    ax.fill_between(t_arr, ks_m - ks_s, ks_m + ks_s, color="#059669", alpha=0.14)
    ax.set_xlabel("Time Step $t$")
    ax.set_ylabel("Net Capital Export $\\dot{K}_{\\mathrm{net}}(t)$")
    ax.set_title("(b) BB1 E1-E3 Bifurcation & Isolated Closure")

    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    cps = np.array(b1["checkpoints"])
    l_iso_c = ax2.plot(cps, b1["iso_viability_cancer_mean"], "o--", color="#991b1b", ms=4.5, lw=1.5, label="Isolated Closure: Cancer")
    l_iso_s = ax2.plot(cps, b1["iso_viability_spec_mean"], "s--", color="#047857", ms=4.5, lw=1.5, label="Isolated Closure: Pioneer")
    ax2.set_ylabel("Isolated Closure Viability")
    ax2.set_ylim(-0.08, 1.15)
    h1, lb1 = ax.get_legend_handles_labels()
    h2, lb2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, lb1 + lb2, loc="upper left", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel (c): S1-S3 Bounded Speciation Sandbox Ablation
    ax = axes[2]
    abl = data["exp8c_sandbox_ablation"]
    govs = ["unconstrained", "rigid_zero_tolerance", "bounded_sandbox"]
    gov_labels = ["Unconstrained\nCoexistence", "Rigid Early\nZero-Tolerance", "Bounded Speciation\nSandbox (S1-S3)"]
    xg = np.arange(len(govs))
    wg = 0.25
    ax.bar(
        xg - wg,
        [abl[g]["mother_survival_mean"] for g in govs],
        yerr=[abl[g]["mother_survival_ci95"] for g in govs],
        width=wg,
        capsize=3,
        color="#2563eb",
        label="Mother $\\Sigma_0$ Survival",
    )
    ax.bar(
        xg,
        [abl[g]["parasite_containment_mean"] for g in govs],
        yerr=[abl[g]["parasite_containment_ci95"] for g in govs],
        width=wg,
        capsize=3,
        color="#f97316",
        label="Parasite Containment",
    )
    ax.bar(
        xg + wg,
        [abl[g]["speciation_graduation_mean"] for g in govs],
        yerr=[abl[g]["speciation_graduation_ci95"] for g in govs],
        width=wg,
        capsize=3,
        color="#16a34a",
        label="Pioneer Graduation",
    )
    ax.set_xticks(xg)
    ax.set_xticklabels(gov_labels)
    ax.set_ylim(0, 1.30)
    ax.set_ylabel("Rate ($\\pm 95\\%$ CI)")
    ax.set_title("(c) S1-S3 Sandbox Ablation (Label-Blind)")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.suptitle(
        f"Exp 8: Continuous-Field Flow-Lenia VODS & Endogenous E1-E3 Speciation Sandbox ($n={data['n_seeds']}$ seeds)",
        fontsize=12.5,
        fontweight="bold",
    )
    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    fig.savefig(out_png.with_suffix(".pdf"), bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    summary = run_exp8_suite(n_seeds=8)
    with open(RESULTS_DIR / "flow_lenia_metrics.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    plot_fig8_flow_lenia_vods(summary, RESULTS_DIR / "fig8_flow_lenia_vods_e1e3.png")
    print(f"Exp 8 complete in {summary['runtime_seconds']:.2f}s | tau_disc={summary['tau_disc_empirical']}")
    print("8A BB2:", json.dumps(summary["exp8a_bb2_vods"], indent=2))
    print("8C Sandbox:", json.dumps(summary["exp8c_sandbox_ablation"], indent=2))


if __name__ == "__main__":
    main()
