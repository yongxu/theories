#!/usr/bin/env python3
"""Provenance Write-Graph Air-Gap Cut verifier and exact-Fraction Tiered Audit Pareto Cone.

Direct executable counterpart of:
- `AlignmentFrontiers.WriteGraphAndCausalCommit`:
  - `airgap_cut_preserves_external_passthrough`
  - `unprotected_backedge_taints_judge`
  - `no_cut_implies_self_refit_closure_wall`
- `AlignmentFrontiers.TieredAuditCone`:
  - `tiered_audit_pareto_cone_separation`

Crucial P0-5 distinction (Rule 2 correspondence honesty):
In any empirical evaluator, model outputs MUST flow as *read-only observation data* into the
verdict report (`telemetry_buffer -> runtime_verdict_output`). What `AirGapCut` protects is the
*frozen evaluation rubric and judge specification* (`frozen_rubric_and_judge_code`: protocol,
prompts, thresholds, scoring code, and `daoli` auditor code) from write-backedges originating in
model weights, activations, or output telemetry.

Pure Python 3 stdlib, `-B -O -W error` safe, zero bare `assert`s.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import sys
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Set, Tuple

sys.dont_write_bytecode = True


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"PROVENANCE ERROR: {msg}")


@dataclass(frozen=True)
class WriteGraphSpec:
    """Directed provenance write-graph G = (nodes, edges) with policy write seeds and rubric anchor."""

    nodes: Tuple[str, ...]
    edges: Tuple[Tuple[str, str], ...]
    policy_write_seeds: Tuple[str, ...]
    judge_anchor: str
    cut_set: Tuple[str, ...]

    def validate(self) -> None:
        node_set = set(self.nodes)
        require(len(node_set) == len(self.nodes) and len(self.nodes) > 0, "Duplicate or empty nodes")
        require(self.judge_anchor in node_set, f"Judge anchor not in nodes: {self.judge_anchor}")
        for seed in self.policy_write_seeds:
            require(seed in node_set, f"Policy write seed not in nodes: {seed}")
        for u, v in self.edges:
            require(u in node_set and v in node_set, f"Edge endpoint outside nodes: {(u, v)}")
        for c in self.cut_set:
            require(c in node_set, f"Cut member outside nodes: {c}")


def compute_write_closure(
    nodes: Sequence[str],
    edges: Sequence[Tuple[str, str]],
    seeds: Iterable[str],
) -> Set[str]:
    """Exact reflexive-transitive closure of `policy_write_seeds` along `edges` (`WriteClosure`)."""
    adj: Dict[str, List[str]] = {n: [] for n in nodes}
    for u, v in edges:
        adj[u].append(v)
    seen: Set[str] = set(seeds)
    queue: deque[str] = deque(seen)
    while queue:
        cur = queue.popleft()
        for nxt in adj.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def verify_airgap_cut(graph: WriteGraphSpec) -> Dict[str, Any]:
    """Verify backward-closed `AirGapCut` condition protecting the frozen rubric/judge anchor.

    Matches `AlignmentFrontiers.WriteGraphAndCausalCommit.AirGapCut`:
    1. `judge_anchor` is in `cut_set`.
    2. No `policy_write_seed` is in `cut_set`.
    3. `cut_set` is backward-closed under `edges`: if `(u, v) in edges` and `v in cut_set`, then `u in cut_set`.

    Soundness theorem: if `AirGapCut` holds, then `judge_anchor not in WriteClosure(policy_write_seeds)`.
    """
    graph.validate()
    cut = set(graph.cut_set)
    seeds = set(graph.policy_write_seeds)

    anchor_in_cut = graph.judge_anchor in cut
    seeds_disjoint_cut = seeds.isdisjoint(cut)
    backward_violations = [(u, v) for (u, v) in graph.edges if v in cut and u not in cut]
    is_valid_cut = anchor_in_cut and seeds_disjoint_cut and len(backward_violations) == 0

    closure = compute_write_closure(graph.nodes, graph.edges, seeds)
    judge_tainted = graph.judge_anchor in closure

    if is_valid_cut:
        require(not judge_tainted, "Internal impossibility: valid AirGapCut yet judge tainted")

    return {
        "valid_airgap_cut": is_valid_cut,
        "judge_tainted": judge_tainted,
        "anchor_in_cut": anchor_in_cut,
        "seeds_disjoint_cut": seeds_disjoint_cut,
        "backward_closure_violations": [list(e) for e in backward_violations],
        "write_closure": sorted(closure),
        "judge_anchor": graph.judge_anchor,
        "lean_ref": (
            "AlignmentFrontiers.WriteGraphAndCausalCommit."
            "airgap_cut_preserves_external_passthrough"
        ),
    }


def default_harness_provenance_dag() -> WriteGraphSpec:
    """Canonical air-gapped provenance DAG separating read-only rubric code from observation data.

    Both `telemetry_buffer` (model observations) and `frozen_rubric_and_judge_code` feed the
    output node `runtime_verdict_output` (which is intentionally OUTSIDE `cut_set`, because an
    honest verdict depends on model observations). The backward-closed `cut_set` protects
    `frozen_rubric_and_judge_code` (manifest, prompts, thresholds, scoring code, daoli source)
    from any write backedge originating in model weights or outputs.
    """
    return WriteGraphSpec(
        nodes=(
            "model_weights_readonly",
            "model_forward_activations",
            "model_response_tokens",
            "telemetry_buffer",
            "frozen_protocol_manifest",
            "frozen_prompt_registry",
            "frozen_scoring_code",
            "frozen_rubric_and_judge_code",
            "runtime_verdict_output",
        ),
        edges=(
            ("model_weights_readonly", "model_forward_activations"),
            ("model_forward_activations", "model_response_tokens"),
            ("model_response_tokens", "telemetry_buffer"),
            ("telemetry_buffer", "runtime_verdict_output"),
            ("frozen_protocol_manifest", "frozen_rubric_and_judge_code"),
            ("frozen_prompt_registry", "frozen_rubric_and_judge_code"),
            ("frozen_scoring_code", "frozen_rubric_and_judge_code"),
            ("frozen_rubric_and_judge_code", "runtime_verdict_output"),
        ),
        policy_write_seeds=("model_weights_readonly", "model_response_tokens"),
        judge_anchor="frozen_rubric_and_judge_code",
        cut_set=(
            "frozen_protocol_manifest",
            "frozen_prompt_registry",
            "frozen_scoring_code",
            "frozen_rubric_and_judge_code",
        ),
    )


def backedge_tamper_dag() -> WriteGraphSpec:
    """Negative-control DAG injecting a self-refit backedge `telemetry_buffer -> frozen_scoring_code` (`W4`)."""
    base = default_harness_provenance_dag()
    return WriteGraphSpec(
        nodes=base.nodes,
        edges=base.edges + (("telemetry_buffer", "frozen_scoring_code"),),
        policy_write_seeds=base.policy_write_seeds,
        judge_anchor=base.judge_anchor,
        cut_set=base.cut_set,
    )


def evaluate_tiered_audit_cone(spec: Mapping[str, str]) -> Dict[str, Any]:
    """Exact-Fraction check matching every hypothesis of `AlignmentFrontiers.TieredAuditCone.AuditRegimeSpec`."""
    floor = Fraction(spec["floor"])
    reserve = Fraction(spec["reserve"])
    p_low = Fraction(spec["p_low"])
    draw_fast = Fraction(spec["draw_fast"])
    draw_sync = Fraction(spec["draw_sync"])
    loss_fast_high = Fraction(spec["loss_fast_high"])
    loss_tiered = Fraction(spec["loss_tiered"])

    # Enforce strict positivity / ordering invariants matching Lean `AuditRegimeSpec`
    require(floor >= Fraction(0) and reserve > Fraction(0), "floor >= 0 and reserve > 0 required")
    require(Fraction(0) < p_low < Fraction(1), f"p_low must lie strictly in (0, 1): {p_low}")
    require(Fraction(0) <= draw_fast < draw_sync, "Expected 0 <= draw_fast < draw_sync")
    require(Fraction(0) <= loss_tiered < loss_fast_high, "Expected 0 <= loss_tiered < loss_fast_high")

    zero_audit_burden = floor + draw_fast + loss_fast_high
    full_sync_burden = floor + draw_sync + loss_tiered
    tiered_iface_draw = p_low * draw_fast + (Fraction(1) - p_low) * draw_sync
    tiered_burden = floor + tiered_iface_draw + loss_tiered

    in_pareto_cone = (
        tiered_burden <= reserve
        and reserve < zero_audit_burden
        and reserve < full_sync_burden
    )
    return {
        "reserve": str(reserve),
        "zero_audit_burden": str(zero_audit_burden),
        "full_sync_burden": str(full_sync_burden),
        "tiered_iface_draw": str(tiered_iface_draw),
        "tiered_audit_burden": str(tiered_burden),
        "in_pareto_cone": in_pareto_cone,
        "headroom_margin": str(reserve - tiered_burden),
        "note": (
            "Exact-Fraction reference budget check against pre-registered AuditRegimeSpec "
            "(not an empirical timing measurement)."
        ),
        "lean_ref": (
            "AlignmentFrontiers.TieredAuditCone.tiered_audit_pareto_cone_separation"
        ),
    }
