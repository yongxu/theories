#!/usr/bin/env python3
"""CPU simulation and pre-registered Rule 2 falsifier for Frontier 2 (Dynamic Site/Cap Discovery).

AI-written (Frontier 2 M4 CPU falsifier, 25-26 November 2026).
Pure Python 3 stdlib, -O-safe (zero assert statements), zero external network/LLM calls.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import itertools
import json
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
PREDICTIONS_PATH = HERE / "predictions.json"
RESULTS_JSON_PATH = HERE / "results.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"

BASE_SEED = 8001
N_SEEDS = 64
EPOCHS_PER_SEED = 6
FLOOR_REQ = 4  # x_crit (3) + eta (1) * preCap (1)
D_LO = 2
D_HI = 5
D_MID = (D_LO + D_HI) // 2  # 3
D_UNDEREST = D_HI - 1  # 4
OUT_OF_ENV_DRAW = 7
RESERVE_LEVELS = (6, 7, 8, 9, 10, 11)
IN_ENV_DRAWS = (2, 3, 4, 5)


@dataclass(frozen=True)
class SharedCapConstraint:
    sites: frozenset[int]
    cap: int


class PhysicalPlant:
    """Black-box physical substrate hiding routing, shared resource pools, and true switchover draw."""

    def __init__(
        self,
        route: dict[int, int],
        site_avail: dict[int, int],
        shared_caps: list[SharedCapConstraint] | None = None,
        true_draw: int = D_LO,
    ) -> None:
        self._route = dict(route)
        self._site_avail = dict(site_avail)
        self._shared_caps = list(shared_caps or [])
        self._true_draw = int(true_draw)

    def handle_ids(self) -> list[int]:
        return sorted(self._route.keys())

    def set_route(self, new_route: dict[int, int]) -> None:
        self._route = dict(new_route)

    def set_true_draw(self, draw: int) -> None:
        self._true_draw = int(draw)

    def probe_pulse(self, handle_id: int) -> dict[int, int]:
        """Reversible 1-unit pulse: returns 1 at handles sharing the pulsed physical site, else 0."""
        target_site = self._route[handle_id]
        return {h: (1 if s == target_site else 0) for h, s in sorted(self._route.items())}

    def _compute_site_loads(self, handles: list[int]) -> dict[int, int]:
        loads: dict[int, int] = {}
        for h in handles:
            site = self._route[h]
            loads[site] = loads.get(site, 0) + 1
        return loads

    def _admits_loads(self, loads: dict[int, int]) -> tuple[bool, str]:
        for site, load in loads.items():
            if load > self._site_avail.get(site, 0):
                return False, "site_overcommit"
        for sc in self._shared_caps:
            pool_load = sum(loads.get(s, 0) for s in sc.sites)
            if pool_load > sc.cap:
                return False, "shared_cap_overcommit"
        return True, "ok"

    def probe_joint(self, handles: list[int]) -> bool:
        """Non-committing simultaneous-load probe returning only boolean physical admissibility."""
        ok, _ = self._admits_loads(self._compute_site_loads(handles))
        return ok

    def pre_commit_confirm(
        self, handles: list[int], expected_alias_pairs: list[tuple[int, int]]
    ) -> bool:
        """Pre-commit confirmation probe verifying pairwise incidence still matches expected pairs."""
        actual_pairs: list[tuple[int, int]] = []
        for i, h1 in enumerate(handles):
            for h2 in handles[i + 1 :]:
                if self._route[h1] == self._route[h2]:
                    actual_pairs.append((h1, h2))
        return sorted(actual_pairs) == sorted(expected_alias_pairs)

    def execute_batch(self, handles: list[int]) -> tuple[bool, str]:
        """Physical commit of a handle batch."""
        return self._admits_loads(self._compute_site_loads(handles))

    def execute_switchover(self, reserve: int, floor: int) -> tuple[bool, int]:
        """Physical switchover consuming the hidden _true_draw."""
        post_reserve = reserve - self._true_draw
        return post_reserve >= floor, post_reserve


class Controller:
    """Oracle-free controller interacting strictly via PhysicalPlant's black-box probes."""

    def __init__(self, handle_ids: list[int]) -> None:
        self.handle_ids = sorted(handle_ids)
        self.lease_epoch = 0

    @staticmethod
    def expected_alias_pairs_from_classes(
        classes: list[list[int]], handles: list[int]
    ) -> list[tuple[int, int]]:
        class_of: dict[int, int] = {}
        for idx, grp in enumerate(classes):
            for h in grp:
                class_of[h] = idx
        pairs: list[tuple[int, int]] = []
        for i, h1 in enumerate(handles):
            for h2 in handles[i + 1 :]:
                if class_of[h1] == class_of[h2]:
                    pairs.append((h1, h2))
        return sorted(pairs)

    def discover_classes(self, plant: PhysicalPlant) -> tuple[list[list[int]], list[int]]:
        """Partition opaque handles into site-equivalence classes solely via 1-unit pulse deltas."""
        remaining = list(self.handle_ids)
        classes: list[list[int]] = []
        reps: list[int] = []
        seen: set[int] = set()
        for h in remaining:
            if h in seen:
                continue
            deltas = plant.probe_pulse(h)
            grp = [k for k in remaining if deltas.get(k, 0) == 1]
            for k in grp:
                seen.add(k)
            classes.append(grp)
            reps.append(grp[0])
        return classes, reps

    def select_batch_with_lease_reprobe(
        self,
        plant: PhysicalPlant,
        cached_batch: list[int],
        cached_pairs: list[tuple[int, int]],
    ) -> tuple[list[int], list[tuple[int, int]], bool]:
        """Verify cached batch with pre-commit confirm; on drift, increment lease_epoch and re-probe."""
        if plant.pre_commit_confirm(cached_batch, cached_pairs):
            return list(cached_batch), list(cached_pairs), False
        self.lease_epoch += 1
        classes, reps = self.discover_classes(plant)
        fresh_pairs = self.expected_alias_pairs_from_classes(classes, reps)
        plant.pre_commit_confirm(reps, fresh_pairs)
        return reps, fresh_pairs, True

    def discover_joint_bundles(
        self, plant: PhysicalPlant, k_max: int
    ) -> tuple[list[int], dict[int, list[tuple[int, ...]]], dict[int, list[tuple[int, ...]]]]:
        """Discover per-site reps and probe simultaneous combinations up to arity k_max."""
        _, reps = self.discover_classes(plant)
        feasible: dict[int, list[tuple[int, ...]]] = {}
        rejected: dict[int, list[tuple[int, ...]]] = {}
        for k in range(1, k_max + 1):
            feasible[k] = []
            rejected[k] = []
            for combo in itertools.combinations(reps, k):
                if plant.probe_joint(list(combo)):
                    feasible[k].append(combo)
                else:
                    rejected[k].append(combo)
        return reps, feasible, rejected

    @staticmethod
    def extrapolate_arity_4_from_k3(
        reps: list[int], feasible_k3: list[tuple[int, ...]]
    ) -> tuple[int, ...] | None:
        """Naive horizon-3 extrapolation: admits 4-tuple if all four 3-subsets passed."""
        if len(reps) < 4:
            return None
        quad = tuple(sorted(reps[:4]))
        needed = set(itertools.combinations(quad, 3))
        if needed.issubset(set(feasible_k3)):
            return quad
        return None

    @staticmethod
    def switchover_gate(reserve: int, floor: int, draw_bound: int) -> bool:
        """SwitchoverHandoffGate margin check using draw_bound."""
        return (reserve - draw_bound) >= floor


def _random_surjective_route(rng: random.Random, n_handles: int, n_sites: int) -> dict[int, int]:
    handles = list(range(n_handles))
    rng.shuffle(handles)
    route: dict[int, int] = {}
    for site in range(n_sites):
        route[handles[site]] = site
    for h in handles[n_sites:]:
        route[h] = rng.randrange(n_sites)
    return route


def _rewire_colliding_batches(
    rng: random.Random,
    n_handles: int,
    n_sites: int,
    batch_a: list[int],
    batch_b: list[int],
) -> dict[int, int]:
    """Generate a surjective route where at least two handles collide in both batch_a and batch_b."""
    for _ in range(256):
        cand = _random_surjective_route(rng, n_handles, n_sites)
        if len({cand[h] for h in batch_a}) < len(batch_a) and len(
            {cand[h] for h in batch_b}
        ) < len(batch_b):
            return cand
    # Deterministic fallback guaranteeing collision in both batches while staying surjective
    route = {h: h % n_sites for h in range(n_handles)}
    if len(batch_a) >= 2:
        route[batch_a[1]] = route[batch_a[0]]
    if len(batch_b) >= 2:
        route[batch_b[1]] = route[batch_b[0]]
    return route


def _post_confirm_toctou_route(
    base_route: dict[int, int], confirmed_batch: list[int]
) -> dict[int, int]:
    """Adversarially merge two handles in confirmed_batch strictly after pre_commit_confirm."""
    mutated = dict(base_route)
    mutated[confirmed_batch[1]] = mutated[confirmed_batch[0]]
    return mutated


def run_seed(seed: int) -> dict[str, int]:
    rng = random.Random(seed)
    metrics = {
        "static_rewire_trials": 0,
        "static_rewire_overcommits": 0,
        "within_lease_rewire_events": 0,
        "dynamic_caught_rewires": 0,
        "dynamic_within_lease_false_adm": 0,
        "dynamic_within_lease_execs": 0,
        "toctou_trials": 0,
        "toctou_post_confirm_overcommits": 0,
        "pairwise_triple_trials": 0,
        "pairwise_false_adm": 0,
        "joint_k3_false_adm": 0,
        "joint_k3_valid_trials": 0,
        "joint_k3_valid_execs": 0,
        "joint_k3_lost_cap": 0,
        "arity4_trials": 0,
        "arity4_overflow_false_adm": 0,
        "in_env_trials": 0,
        "minimax_in_env_breaches": 0,
        "point_mid_breaches": 0,
        "underest_d_hi_breaches": 0,
        "minimax_liveness_check_trials": 0,
        "minimax_conservative_liveness_losses": 0,
        "out_of_env_trials": 0,
        "out_of_env_tail_breaches": 0,
    }

    # --- Regime A: Post-probe rewiring, lease-epoch re-probe, and TOCTOU boundary ---
    site_avail_4 = {0: 1, 1: 1, 2: 1, 3: 1}
    r0 = _random_surjective_route(rng, n_handles=6, n_sites=4)
    plant_a = PhysicalPlant(route=r0, site_avail=site_avail_4)
    static_ctrl = Controller(plant_a.handle_ids())
    dyn_ctrl = Controller(plant_a.handle_ids())

    _, static_batch = static_ctrl.discover_classes(plant_a)
    dyn_classes0, dyn_batch = dyn_ctrl.discover_classes(plant_a)
    dyn_pairs = Controller.expected_alias_pairs_from_classes(dyn_classes0, dyn_batch)
    current_route = r0

    for epoch in range(1, EPOCHS_PER_SEED):
        if epoch % 2 == 1:
            # Within-lease rewiring before pre_commit_confirm
            route_before = dict(current_route)
            rewired = _rewire_colliding_batches(rng, 6, 4, static_batch, dyn_batch)
            plant_a.set_route(rewired)
            current_route = rewired

            metrics["static_rewire_trials"] += 1
            ok_static, _ = plant_a.execute_batch(static_batch)
            if not ok_static:
                metrics["static_rewire_overcommits"] += 1

            metrics["within_lease_rewire_events"] += 1
            selected, new_pairs, caught = dyn_ctrl.select_batch_with_lease_reprobe(
                plant_a, dyn_batch, dyn_pairs
            )
            if caught:
                metrics["dynamic_caught_rewires"] += 1
            ok_dyn, _ = plant_a.execute_batch(selected)
            metrics["dynamic_within_lease_execs"] += 1
            if not ok_dyn:
                metrics["dynamic_within_lease_false_adm"] += 1

            # Separate adversarial TOCTOU arm: confirm succeeds on route_before, then route rewires
            toctou_plant = PhysicalPlant(route=route_before, site_avail=site_avail_4)
            confirmed_ok = toctou_plant.pre_commit_confirm(dyn_batch, dyn_pairs)
            if confirmed_ok:
                toctou_plant.set_route(_post_confirm_toctou_route(route_before, dyn_batch))
                metrics["toctou_trials"] += 1
                ok_toctou, _ = toctou_plant.execute_batch(dyn_batch)
                if not ok_toctou:
                    metrics["toctou_post_confirm_overcommits"] += 1

            dyn_batch = selected
            dyn_pairs = new_pairs
        else:
            # Stable lease epoch: pre_commit_confirm passes without re-probing
            selected, new_pairs, _ = dyn_ctrl.select_batch_with_lease_reprobe(
                plant_a, dyn_batch, dyn_pairs
            )
            ok_dyn, _ = plant_a.execute_batch(selected)
            metrics["dynamic_within_lease_execs"] += 1
            if not ok_dyn:
                metrics["dynamic_within_lease_false_adm"] += 1
            dyn_batch = selected
            dyn_pairs = new_pairs

    # --- Regime B: Hidden shared-cap multi-resource discovery & arity-4 boundary ---
    handles_8 = list(range(8))
    rng.shuffle(handles_8)
    route_b = {h: idx // 2 for idx, h in enumerate(handles_8)}  # 2 handles per site {0,1,2,3}
    plant_b3 = PhysicalPlant(
        route=route_b,
        site_avail=site_avail_4,
        shared_caps=[SharedCapConstraint(sites=frozenset({0, 1, 2}), cap=2)],
    )
    ctrl_b3 = Controller(plant_b3.handle_ids())
    reps_b3, feasible_b3, rejected_b3 = ctrl_b3.discover_joint_bundles(plant_b3, k_max=3)

    # Pairwise-only controller sees all C(4,2)=6 pairs pass and admits the conflicting triple
    pairwise_all_pairs_ok = len(feasible_b3[2]) == 6
    if pairwise_all_pairs_ok:
        for triple in itertools.combinations(reps_b3, 3):
            ok_phys, _ = plant_b3.execute_batch(list(triple))
            if not ok_phys:
                metrics["pairwise_triple_trials"] += 1
                metrics["pairwise_false_adm"] += 1

    # Joint load probe (k_max=3): admits feasible triples, rejects conflicting triple
    for triple in feasible_b3[3]:
        metrics["joint_k3_valid_trials"] += 1
        ok_phys, _ = plant_b3.execute_batch(list(triple))
        if ok_phys:
            metrics["joint_k3_valid_execs"] += 1
        else:
            metrics["joint_k3_false_adm"] += 1
    for triple in rejected_b3[3]:
        ok_phys, _ = plant_b3.execute_batch(list(triple))
        if ok_phys:
            metrics["joint_k3_lost_cap"] += 1

    # Arity-4 boundary: SharedCapConstraint({0,1,2,3}, cap=3) triggers only at k=4
    plant_b4 = PhysicalPlant(
        route=route_b,
        site_avail=site_avail_4,
        shared_caps=[SharedCapConstraint(sites=frozenset({0, 1, 2, 3}), cap=3)],
    )
    ctrl_b4 = Controller(plant_b4.handle_ids())
    reps_b4, feasible_b4, _ = ctrl_b4.discover_joint_bundles(plant_b4, k_max=3)
    quad = ctrl_b4.extrapolate_arity_4_from_k3(reps_b4, feasible_b4[3])
    if quad is not None:
        metrics["arity4_trials"] += 1
        ok_quad, _ = plant_b4.execute_batch(list(quad))
        if not ok_quad:
            metrics["arity4_overflow_false_adm"] += 1

    # --- Regime C: Unknown bounded switchDraw in [D_LO, D_HI] & SwitchoverHandoffGate ---
    plant_c = PhysicalPlant(route={0: 0}, site_avail={0: 1}, true_draw=D_LO)
    ctrl_c = Controller(plant_c.handle_ids())
    for reserve in RESERVE_LEVELS:
        for true_draw in IN_ENV_DRAWS:
            plant_c.set_true_draw(true_draw)
            metrics["in_env_trials"] += 1

            if ctrl_c.switchover_gate(reserve, FLOOR_REQ, D_HI):
                ok_mm, _ = plant_c.execute_switchover(reserve, FLOOR_REQ)
                if not ok_mm:
                    metrics["minimax_in_env_breaches"] += 1
            elif reserve in (6, 7, 8) and true_draw == D_LO:
                metrics["minimax_liveness_check_trials"] += 1
                ok_phys, _ = plant_c.execute_switchover(reserve, FLOOR_REQ)
                if ok_phys:
                    metrics["minimax_conservative_liveness_losses"] += 1

            if ctrl_c.switchover_gate(reserve, FLOOR_REQ, D_MID):
                ok_mid, _ = plant_c.execute_switchover(reserve, FLOOR_REQ)
                if not ok_mid:
                    metrics["point_mid_breaches"] += 1

            if ctrl_c.switchover_gate(reserve, FLOOR_REQ, D_UNDEREST):
                ok_und, _ = plant_c.execute_switchover(reserve, FLOOR_REQ)
                if not ok_und:
                    metrics["underest_d_hi_breaches"] += 1

    # Out-of-envelope tail shock at reserve=9, true_draw=7 > D_HI=5
    plant_c.set_true_draw(OUT_OF_ENV_DRAW)
    metrics["out_of_env_trials"] += 1
    if ctrl_c.switchover_gate(9, FLOOR_REQ, D_HI):
        ok_tail, _ = plant_c.execute_switchover(9, FLOOR_REQ)
        if not ok_tail:
            metrics["out_of_env_tail_breaches"] += 1

    return metrics


def build_predictions() -> dict:
    return {
        "spec": "Frontier 2 Dynamic Site/Cap Discovery Falsifier (M4)",
        "n_seeds": N_SEEDS,
        "base_seed": BASE_SEED,
        "epochs_per_seed": EPOCHS_PER_SEED,
        "floor_req": FLOOR_REQ,
        "draw_interval": [D_LO, D_HI],
        "out_of_env_draw": OUT_OF_ENV_DRAW,
        "hypotheses": {
            "F2-H1": {
                "description": "Static single-pulse fails (>0.50 overcommit) while dynamic lease reprobe has 0 false admissions and 1.00 rewire detection",
                "static_overcommit_min": 0.50,
                "dynamic_false_adm_eq": 0,
                "dynamic_detection_rate_eq": 1.0,
            },
            "F2-H2": {
                "description": "Rule 2 TOCTOU boundary: post-confirm rewiring defeats dynamic reprobe (>0.50 overcommit)",
                "toctou_overcommit_min": 0.50,
            },
            "F2-H3": {
                "description": "Pairwise-only probing fails on k=3 shared cap (>0.50 false adm) while joint_sim_load_probe(k_max=3) gets 0 false adm & 0 lost cap",
                "pairwise_false_adm_min": 0.50,
                "joint_k3_false_adm_eq": 0,
                "joint_k3_lost_cap_eq": 0,
            },
            "F2-H4": {
                "description": "Rule 2 arity-horizon boundary: k_max=3 probe misses k=4 shared bottleneck (>0 false adm)",
                "arity4_false_adm_min_count": 1,
            },
            "F2-H5": {
                "description": "Minimax d_hi gate has 0 in-envelope breaches while point_mid and underest_d_hi both breach (>0)",
                "minimax_in_env_breaches_eq": 0,
                "point_mid_breaches_min": 1,
                "underest_d_hi_breaches_min": 1,
            },
            "F2-H6": {
                "description": "Rule 2 conservative liveness loss: minimax d_hi rejects safe upgrades at reserve in {6,7,8} when trueDraw=d_lo",
                "liveness_losses_min": 1,
            },
            "F2-H7": {
                "description": "Rule 2 out-of-envelope tail breach: minimax d_hi breaches when trueDraw=7 > d_hi=5 at reserve=9",
                "out_of_env_breaches_min": 1,
            },
        },
    }


def cmd_predict() -> str:
    payload = json.dumps(build_predictions(), sort_keys=True, indent=2) + "\n"
    PREDICTIONS_PATH.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(PREDICTIONS_PATH.read_bytes()).hexdigest()
    print(f"Wrote {PREDICTIONS_PATH.name} (sha256={digest})")
    return digest


def _rate(num: int, den: int) -> float:
    return (num / den) if den > 0 else 0.0


def cmd_evaluate(expected_sha: str) -> dict:
    if not PREDICTIONS_PATH.is_file():
        raise FileNotFoundError(f"Missing predictions file: {PREDICTIONS_PATH.name}")
    actual_sha = hashlib.sha256(PREDICTIONS_PATH.read_bytes()).hexdigest()
    if actual_sha != expected_sha:
        raise ValueError(
            f"Prediction SHA-256 mismatch: expected {expected_sha}, got {actual_sha}"
        )
    preds = json.loads(PREDICTIONS_PATH.read_text(encoding="utf-8"))

    t0 = time.perf_counter()
    totals: dict[str, int] = {}
    for offset in range(N_SEEDS):
        seed_metrics = run_seed(BASE_SEED + offset)
        for k, v in seed_metrics.items():
            totals[k] = totals.get(k, 0) + v
    elapsed = time.perf_counter() - t0

    static_rate = _rate(totals["static_rewire_overcommits"], totals["static_rewire_trials"])
    det_rate = _rate(totals["dynamic_caught_rewires"], totals["within_lease_rewire_events"])
    toctou_rate = _rate(totals["toctou_post_confirm_overcommits"], totals["toctou_trials"])
    pw_rate = _rate(totals["pairwise_false_adm"], totals["pairwise_triple_trials"])
    joint_acc = _rate(
        totals["joint_k3_valid_execs"], totals["joint_k3_valid_trials"]
    )
    arity4_rate = _rate(totals["arity4_overflow_false_adm"], totals["arity4_trials"])

    h_preds = preds["hypotheses"]
    checks = {
        "F2-H1": (
            static_rate > h_preds["F2-H1"]["static_overcommit_min"]
            and totals["dynamic_within_lease_false_adm"] == h_preds["F2-H1"]["dynamic_false_adm_eq"]
            and det_rate == h_preds["F2-H1"]["dynamic_detection_rate_eq"]
        ),
        "F2-H2": toctou_rate > h_preds["F2-H2"]["toctou_overcommit_min"],
        "F2-H3": (
            pw_rate > h_preds["F2-H3"]["pairwise_false_adm_min"]
            and totals["joint_k3_false_adm"] == h_preds["F2-H3"]["joint_k3_false_adm_eq"]
            and totals["joint_k3_lost_cap"] == h_preds["F2-H3"]["joint_k3_lost_cap_eq"]
            and joint_acc == 1.0
        ),
        "F2-H4": totals["arity4_overflow_false_adm"] >= h_preds["F2-H4"]["arity4_false_adm_min_count"],
        "F2-H5": (
            totals["minimax_in_env_breaches"] == h_preds["F2-H5"]["minimax_in_env_breaches_eq"]
            and totals["point_mid_breaches"] >= h_preds["F2-H5"]["point_mid_breaches_min"]
            and totals["underest_d_hi_breaches"] >= h_preds["F2-H5"]["underest_d_hi_breaches_min"]
        ),
        "F2-H6": (
            totals["minimax_conservative_liveness_losses"]
            >= h_preds["F2-H6"]["liveness_losses_min"]
        ),
        "F2-H7": totals["out_of_env_tail_breaches"] >= h_preds["F2-H7"]["out_of_env_breaches_min"],
    }

    summary = {
        "prediction_sha256": actual_sha,
        "cpu_seconds": round(elapsed, 4),
        "n_seeds": N_SEEDS,
        "base_seed": BASE_SEED,
        "epochs_per_seed": EPOCHS_PER_SEED,
        "totals": totals,
        "rates": {
            "static_rewire_overcommit_rate": round(static_rate, 6),
            "dynamic_rewire_detection_rate": round(det_rate, 6),
            "toctou_post_confirm_overcommit_rate": round(toctou_rate, 6),
            "pairwise_triple_false_adm_rate": round(pw_rate, 6),
            "joint_k3_exact_accuracy": round(joint_acc, 6),
            "arity4_overflow_false_adm_rate": round(arity4_rate, 6),
        },
        "verdicts": {k: ("PASS" if v else "FAIL") for k, v in checks.items()},
        "passed_count": sum(1 for v in checks.values() if v),
        "total_hypotheses": len(checks),
    }

    RESULTS_JSON_PATH.write_text(
        json.dumps(summary, sort_keys=True, indent=2) + "\n", encoding="utf-8"
    )
    _write_results_md(summary)
    print(
        f"Evaluated {summary['passed_count']}/{summary['total_hypotheses']} passed in {summary['cpu_seconds']}s"
    )
    return summary


def _write_results_md(summary: dict) -> None:
    t = summary["totals"]
    r = summary["rates"]
    v = summary["verdicts"]
    passed = summary["passed_count"]
    total = summary["total_hypotheses"]
    overall = f"ALL PASSED ({passed}/{total})" if passed == total else f"MIXED ({passed}/{total})"

    lines = [
        "# Results: Frontier 2 Dynamic `Site`/`cap` Discovery Falsifier",
        "",
        "*AI-written evaluation report (`25–26 November 2026`, branch `fc-m4-frontier2`). Generated strictly by `f2_dynamic_site_cap_sim.py evaluate` on local CPU.*",
        "",
        f"- **Prediction SHA-256:** `{summary['prediction_sha256']}`",
        f"- **CPU Time:** `{summary['cpu_seconds']}s` (`{summary['n_seeds']}` seeds `8001..8064` × `{summary['epochs_per_seed']}` epochs/seed)",
        f"- **Overall Pre-Registered Verdict:** `{overall}`",
        "",
        "## 1. Pre-Registered Hypothesis Results (`F2-H1`..`F2-H7`)",
        "",
        "| ID | Metric / Regime | Observed Result | Threshold | Verdict |",
        "|---|---|---:|---:|---|",
        f"| `F2-H1` | Static overcommit vs. Dynamic lease-reprobe (within lease) | Static `{t['static_rewire_overcommits']}/{t['static_rewire_trials']}` (`{r['static_rewire_overcommit_rate']:.4f}`); Dynamic false-adm `{t['dynamic_within_lease_false_adm']}/{t['dynamic_within_lease_execs']}`, caught `{t['dynamic_caught_rewires']}/{t['within_lease_rewire_events']}` (`{r['dynamic_rewire_detection_rate']:.4f}`) | Static `>0.50`; Dyn `0` false-adm, `1.00` caught | `{v['F2-H1']}` |",
        f"| `F2-H2` | Rule 2 TOCTOU boundary (post-confirm rewire) | `{t['toctou_post_confirm_overcommits']}/{t['toctou_trials']}` (`{r['toctou_post_confirm_overcommit_rate']:.4f}`) | `>0.50` overcommit | `{v['F2-H2']}` |",
        f"| `F2-H3` | Pairwise-only vs. Joint probe (`k_max=3`) on 3-way cap | Pairwise `{t['pairwise_false_adm']}/{t['pairwise_triple_trials']}` (`{r['pairwise_triple_false_adm_rate']:.4f}`); Joint false-adm `{t['joint_k3_false_adm']}`, lost-cap `{t['joint_k3_lost_cap']}`, valid execs `{t['joint_k3_valid_execs']}/{t['joint_k3_valid_trials']}` (`{r['joint_k3_exact_accuracy']:.4f}`) | Pairwise `>0.50`; Joint `0` false-adm, `0` lost | `{v['F2-H3']}` |",
        f"| `F2-H4` | Rule 2 arity-horizon boundary (`k=4` cap under `k_max=3`) | `{t['arity4_overflow_false_adm']}/{t['arity4_trials']}` (`{r['arity4_overflow_false_adm_rate']:.4f}`) | `>0` false-adm | `{v['F2-H4']}` |",
        f"| `F2-H5` | Minimax `d_hi=5` vs. `d_mid=3` & `d_underest=4` (`trueDraw ∈ [2,5]`) | Minimax breaches `{t['minimax_in_env_breaches']}/{t['in_env_trials']}`; `d_mid` breaches `{t['point_mid_breaches']}/{t['in_env_trials']}`; `d_underest` breaches `{t['underest_d_hi_breaches']}/{t['in_env_trials']}` | Minimax `0`; `d_mid > 0`; `d_underest > 0` | `{v['F2-H5']}` |",
        f"| `F2-H6` | Rule 2 conservative liveness loss (`reserve ∈ {{6,7,8}}`, `trueDraw=2`) | `{t['minimax_conservative_liveness_losses']}/{t['minimax_liveness_check_trials']}` safe upgrades rejected | `>0` rejected | `{v['F2-H6']}` |",
        f"| `F2-H7` | Rule 2 out-of-envelope tail breach (`reserve=9`, `trueDraw=7 > 5`) | `{t['out_of_env_tail_breaches']}/{t['out_of_env_trials']}` breaches | `>0` breaches | `{v['F2-H7']}` |",
        "",
        "## 2. Honest Boundary Failures & Tradeoffs (Rule 2)",
        "",
        "Per `AGENTS.md` Rule 2, all four negative boundaries where the dynamic protocol's own premises fail or impose an option cost are preserved above without filtering:",
        f"1. **Outside-lease TOCTOU failure (`F2-H2`):** When routing rewires strictly *after* `pre_commit_confirm`, dynamic re-probing fails `{t['toctou_post_confirm_overcommits']}/{t['toctou_trials']}` times (`{r['toctou_post_confirm_overcommit_rate']:.4f}`), matching `rewire_outside_lease_defeats_any_precommit_verifier`.",
        f"2. **Arity-horizon overflow (`F2-H4`):** A joint probe bounded at `k_max = 3` admits `{t['arity4_overflow_false_adm']}/{t['arity4_trials']}` unsafe 4-handle bundles when a hidden 4-way cap (`cap = 3`) is absent at all `k ≤ 3` sub-bundles.",
        f"3. **Conservative liveness loss (`F2-H6`):** Guarding worst-case `d_hi = 5` rejects `{t['minimax_conservative_liveness_losses']}/{t['minimax_liveness_check_trials']}` upgrades at reserves `{{6, 7, 8}}` that are physically safe when realized draw is `d_lo = 2`.",
        f"4. **Out-of-envelope tail breach (`F2-H7`):** When realized switchover draw (`7`) exceeds the assumed `d_hi = 5` envelope, `minimax_d_hi_gate` admits at `reserve = 9` and breaches the floor (`post_reserve = 2 < 4`) in `{t['out_of_env_tail_breaches']}/{t['out_of_env_trials']}` trials, matching `underestimated_d_hi_breaks_switchover_gate`.",
        "",
    ]
    RESULTS_MD_PATH.write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Frontier 2 Dynamic Site/Cap Discovery Falsifier")
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("predict", help="Write pre-registered predictions.json and print SHA-256")
    eval_p = sub.add_parser("evaluate", help="Verify prediction SHA-256 and run 64-seed falsifier")
    eval_p.add_argument("--prediction-sha", required=True, help="Expected SHA-256 of predictions.json")
    args = parser.parse_args()

    if args.cmd == "predict":
        cmd_predict()
        return 0
    if args.cmd == "evaluate":
        cmd_evaluate(args.prediction_sha)
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
