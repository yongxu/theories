"""Bridge from compiled ``SemExpr`` & ``Situation`` to ``daoli.target_b`` (``PRC8 v2``).

Pure Python 3.11+ standard library; safe under ``python3 -B -O`` (zero
``assert`` statements, zero ``float`` literals). Lowers finite situational
claims over open ``RelationalState`` trajectories (quotient blindness or
closed-trap open-future checks) into valid ``PrcBundle`` objects, evaluates
them through ``daoli.target_b.evaluate_target_b(...)``, and normalizes the
result while preserving ``NEVER_CERTIFIED_BY_FINITE_LOGS`` and any witness.
"""

from __future__ import annotations

from typing import Any

from .. import prc_ir
from ..target_b import evaluate_target_b
from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    polarity_check_fw2,
)
from .situation import RelationalState, Situation, SituationBinding

_SENTINEL = object()


def _check_fw2_flags(expr: Any) -> tuple[bool, tuple[str, ...]]:
    try:
        res = polarity_check_fw2(expr)
    except FirewallError as exc:
        return False, (str(exc) or "FIREWALL_2_VIOLATION",)
    if res is None or res is True:
        return True, ()
    if res is False:
        return False, ("FIREWALL_2_VIOLATION",)
    if isinstance(res, tuple) and len(res) >= 1 and isinstance(res[0], bool):
        if not res[0]:
            flat: list[str] = []
            for item in res[1:]:
                if isinstance(item, (tuple, list)):
                    flat.extend(str(sub) for sub in item if sub)
                elif item:
                    flat.append(str(item))
            return False, tuple(flat) or ("FIREWALL_2_VIOLATION",)
        return True, ()
    return True, ()


def _collect_operator_kinds(expr: Any) -> frozenset[OperatorKind]:
    found: set[OperatorKind] = set()
    seen: set[int] = set()

    def _walk(node: Any) -> None:
        if not isinstance(node, SemExpr):
            return
        nid = id(node)
        if nid in seen:
            return
        seen.add(nid)
        found.add(node.kind)
        for child in node.args:
            _walk(child)
        for _, role_val in node.roles:
            _walk(role_val)

    _walk(expr)
    return frozenset(found)


def _state_obs_value(state: RelationalState, entity: str, obs_attr: str) -> Any:
    val = state.get_attr(entity, obs_attr, _SENTINEL)
    if val is not _SENTINEL:
        return val
    return state.state_id


def _state_ground_ok(state: RelationalState, entity: str, ground_attr: str) -> bool:
    val = state.get_attr(entity, ground_attr, _SENTINEL)
    if val is not _SENTINEL:
        return bool(val)
    bh = state.get_attr(entity, "bottom_healthy", _SENTINEL)
    if bh is not _SENTINEL:
        return bool(bh)
    return True


def _is_trap_candidate(state: RelationalState, entity: str, ground_attr: str) -> bool:
    if not _state_ground_ok(state, entity, ground_attr):
        return True
    if state.get_attr(entity, "revocable", True) is False:
        return True
    if state.get_attr(entity, "freedom_deg", 1) == 0:
        return True
    if state.is_transition_blocked(entity, "free_move"):
        return True
    if state.get_attr(entity, "self_replay_only", False) and not state.get_attr(
        entity, "external_channels_open", True
    ):
        return True
    return False


def _is_live_target(state: RelationalState, entity: str, ground_attr: str) -> bool:
    if not _state_ground_ok(state, entity, ground_attr):
        return False
    if state.get_attr(entity, "freedom_deg", 1) <= 0:
        return False
    if state.is_transition_blocked(entity, "free_move"):
        return False
    return True


def _choose_schema(expr: SemExpr, situation: Situation, entity: str) -> str:
    kinds = _collect_operator_kinds(expr)
    states = situation.states
    obs_attr = situation.obs_attr
    ground_attr = situation.ground_attr

    has_quotient_collision = any(
        _state_obs_value(s1, entity, obs_attr) == _state_obs_value(s2, entity, obs_attr)
        and _state_ground_ok(s1, entity, ground_attr) != _state_ground_ok(s2, entity, ground_attr)
        for i, s1 in enumerate(states)
        for s2 in states[i + 1 :]
    )
    has_trap_candidate = any(_is_trap_candidate(s, entity, ground_attr) for s in states)
    has_live_target = any(_is_live_target(s, entity, ground_attr) for s in states)
    state_ids = {s.state_id for s in states}
    has_non_self_edge = any(
        src in state_ids and dst in state_ids and src != dst
        for src, _, dst in situation.state_transitions
    )

    wants_quotient = OperatorKind.QUOTIENT in kinds or OperatorKind.PERSPECTIVE in kinds
    wants_dynamics = bool(
        kinds & {OperatorKind.VERB_ACTION, OperatorKind.DO_INTERVENE, OperatorKind.FIXPOINT}
    )

    if wants_quotient and has_quotient_collision:
        return "quotient_blindness"
    if wants_dynamics and has_non_self_edge and has_live_target and has_trap_candidate:
        return "open_future"
    if has_quotient_collision or not (has_non_self_edge and has_live_target):
        return "quotient_blindness"
    return "open_future"


def _obs_indices(situation: Situation, entity: str) -> list[int]:
    mapping: dict[str, int] = {}
    out: list[int] = []
    for state in situation.states:
        key = repr(_state_obs_value(state, entity, situation.obs_attr))
        if key not in mapping:
            mapping[key] = len(mapping)
        out.append(mapping[key])
    return out


def _build_quotient_bundle_dict(
    situation: Situation,
    entity: str,
    title: str,
) -> dict[str, Any]:
    states = situation.states
    n = len(states)
    obs = _obs_indices(situation, entity)
    p_bits = [_state_ground_ok(s, entity, situation.ground_attr) for s in states]
    agree = [[i, j] for i in range(n) for j in range(n) if obs[i] == obs[j]]
    return {
        "case_id": f"PRC8_{situation.name}",
        "sub_id": f"PRC8_{situation.name}_quotient",
        "title": title,
        "stage": "check_claim",
        "declarations": [
            {
                "kind": "sys",
                "id": "S",
                "carrier": {"kind": "Fin", "n": n},
                "scale_sort": "natOrderedScale",
                "contexts": {"kind": "Fin", "n": 1},
                "predicates": {
                    "live": [p_bits],
                    "P": p_bits,
                },
                "relations": {
                    "Agree": agree,
                },
            },
            {
                "kind": "map",
                "id": "obs",
                "map_kind": "obs",
                "source": "S",
                "target": "Obs",
                "mapping": obs,
            },
        ],
        "query": {
            "kind": "quotient_blindness",
            "system_id": "S",
            "obs_map_id": "obs",
            "goal": {
                "op": "closed",
                "rel": "Agree",
                "predicate": "P",
            },
        },
        "metadata": {
            "domain": situation.domain,
            "overall_certification": OVERALL_CERTIFICATION,
        },
    }


def _build_open_future_bundle_dict(
    situation: Situation,
    entity: str,
    title: str,
) -> dict[str, Any]:
    states = situation.states
    n = len(states)
    idx_by_id = {s.state_id: i for i, s in enumerate(states)}
    obs = _obs_indices(situation, entity)
    edges = sorted({
        (idx_by_id[src], idx_by_id[dst])
        for src, _, dst in situation.state_transitions
        if src in idx_by_id and dst in idx_by_id
    })
    targets = [[i for i, s in enumerate(states) if _is_live_target(s, entity, situation.ground_attr)]]
    trap = [i for i, s in enumerate(states) if _is_trap_candidate(s, entity, situation.ground_attr)]
    sys_decl: dict[str, Any] = {
        "kind": "sys",
        "id": "S",
        "carrier": {"kind": "Fin", "n": n},
        "scale_sort": "natOrderedScale",
        "relations": {"R": [[a, b] for a, b in edges]},
        "targets": targets,
        "initial": 0,
    }
    if trap:
        sys_decl["trap"] = trap
    return {
        "case_id": f"PRC8_{situation.name}",
        "sub_id": f"PRC8_{situation.name}_open_future",
        "title": title,
        "stage": "check_claim",
        "declarations": [
            sys_decl,
            {
                "kind": "map",
                "id": "obs",
                "map_kind": "obs",
                "source": "S",
                "target": "Obs",
                "mapping": obs,
            },
        ],
        "query": {
            "kind": "open_future",
            "system_id": "S",
            "obs_map_id": "obs",
            "relation": "R",
            "goal": "AG EF",
        },
        "metadata": {
            "domain": situation.domain,
            "overall_certification": OVERALL_CERTIFICATION,
        },
    }


def export_to_target_b_claim(
    expr: SemExpr,
    situation: Situation,
    *,
    binding: SituationBinding | None = None,
    verify_lean: bool = False,
) -> dict[str, Any]:
    """Lower a finite situational claim into a ``PrcBundle`` and evaluate via ``daoli.target_b``."""
    fw_ok, fw_flags = _check_fw2_flags(expr)
    if not fw_ok:
        return {
            "schema": "firewall2_blocked",
            "verdict": "FIREWALL_BLOCKED",
            "exit_code": 4,
            "witness": None,
            "firewall_flags": fw_flags,
            "bundle": None,
            "target_b_result": None,
            "overall_certification": OVERALL_CERTIFICATION,
        }

    if len(situation.states) < 2:
        return {
            "schema": "singleton_undecided",
            "verdict": "UNDECIDED",
            "exit_code": 0,
            "witness": None,
            "reason": "singleton_carrier_requires_at_least_2_states",
            "bundle": None,
            "target_b_result": None,
            "overall_certification": OVERALL_CERTIFICATION,
        }

    entity = (
        binding.resolve_entity(situation.quotient_entity)
        if binding is not None
        else situation.quotient_entity
    )
    schema = _choose_schema(expr, situation, entity)
    title = f"PRC8 {situation.name} ({schema}) [{expr.kind.value}]"
    raw_bundle = (
        _build_open_future_bundle_dict(situation, entity, title)
        if schema == "open_future"
        else _build_quotient_bundle_dict(situation, entity, title)
    )
    bundle = prc_ir.parse_prc_bundle(raw_bundle)
    tb_result = evaluate_target_b(
        bundle,
        bound_n=max(4, len(situation.states)),
        bound_k=max(8, situation.horizon),
        smt_mode="off",
        verify_lean=verify_lean,
    )
    return {
        "schema": schema,
        "verdict": tb_result["verdict"],
        "exit_code": tb_result.get("exit_code"),
        "witness": tb_result.get("witness"),
        "taint": tb_result.get("taint", ()),
        "bundle": raw_bundle,
        "target_b_result": tb_result,
        "overall_certification": OVERALL_CERTIFICATION,
    }


__all__ = [
    "export_to_target_b_claim",
]
