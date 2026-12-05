"""Bridge from compiled Chinese `SemExpr` & `Situation` to `daoli.target_b` (`PRC8`).

Pure Python 3.11+ standard library, `-B -O`-safe (zero `assert`, zero `float`
literals). Lowers finite situational claims (quotient blindness or closed-trap
open-future checks) into valid `PrcBundle` objects, evaluates them through
`daoli.target_b.evaluate_target_b(...)`, and normalizes the result while
preserving `NEVER_CERTIFIED_BY_FINITE_LOGS` and any finite witness.
"""
from __future__ import annotations

from typing import Any

from .. import prc_ir
from ..target_b import evaluate_target_b
from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    SemExpr,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from .situation import Situation


def _expr_text(expr: Any, *, depth: int = 3) -> str:
    parts: list[str] = []
    for attr in ("label", "surface_text", "surface", "text", "raw", "symbol", "head"):
        val = getattr(expr, attr, None)
        if isinstance(val, str) and val:
            parts.append(val)
    try:
        for k, v in role_dict(expr).items():
            lbl = getattr(v, "label", v)
            parts.append(f"{k}:{lbl}")
    except Exception:
        pass
    try:
        for k, v in meta_dict(expr).items():
            parts.append(f"{k}:{v}")
    except Exception:
        pass
    op = getattr(expr, "kind", None) or getattr(expr, "op", None)
    if op is not None:
        parts.append(op.name if hasattr(op, "name") else str(op))
    if depth > 0:
        for arg in getattr(expr, "args", ()) or ():
            sub = _expr_text(arg, depth=depth - 1)
            if sub:
                parts.append(sub)
    return " ".join(parts)


def _check_fw2_flags(expr: Any) -> tuple[bool, tuple[str, ...]]:
    try:
        res = polarity_check_fw2(expr)
    except FirewallError as exc:
        return False, (str(exc) or "FIREWALL_2_VIOLATION",)
    if res is None or res is True:
        return True, ()
    if res is False:
        return False, ("FIREWALL_2_VIOLATION",)
    if hasattr(res, "ok") and not getattr(res, "ok"):
        return False, (str(getattr(res, "reason", "FIREWALL_2_VIOLATION")),)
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
    if isinstance(res, (list, tuple, set, frozenset)) and len(res) > 0:
        return False, tuple(str(x) for x in res)
    return True, ()


def _choose_schema(expr: Any, situation: Situation) -> str:
    text = _expr_text(expr)
    states = situation.states
    has_quotient_collision = any(
        s1.obs_signature == s2.obs_signature and s1.bottom_healthy != s2.bottom_healthy
        for i, s1 in enumerate(states)
        for s2 in states[i + 1 :]
    )
    has_trap_candidate = any(
        not s.bottom_healthy or (s.self_replay_only and not s.external_channels_open) or s.freedom_deg == 0
        for s in states
    )
    has_live_target = any(s.bottom_healthy and s.freedom_deg > 0 for s in states)
    state_idx = {s.state_id: i for i, s in enumerate(states)}
    has_non_self_edge = any(
        src in state_idx and dst in state_idx and src != dst
        for src, _, dst in situation.transitions
    )

    wants_open_future = any(
        tok in text
        for tok in ("退路", "锁", "断", "绝", "自盲", "闭", "trap", "open_future", "枯", "竭")
    )
    wants_quotient = any(
        tok in text
        for tok in ("以小概全", "指", "表", "quotient", "PERSPECTIVE", "概全", "同盲", "KPI")
    )

    if wants_open_future and has_non_self_edge and has_live_target and has_trap_candidate:
        return "open_future"
    if wants_quotient or has_quotient_collision or not (has_non_self_edge and has_live_target):
        return "quotient_blindness"
    return "open_future"


def _obs_indices(situation: Situation) -> list[int]:
    mapping: dict[str, int] = {}
    out: list[int] = []
    for state in situation.states:
        if state.obs_signature not in mapping:
            mapping[state.obs_signature] = len(mapping)
        out.append(mapping[state.obs_signature])
    return out


def _build_quotient_bundle_dict(situation: Situation, title: str) -> dict[str, Any]:
    states = situation.states
    n = len(states)
    obs = _obs_indices(situation)
    p_bits = [bool(s.bottom_healthy) for s in states]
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


def _build_open_future_bundle_dict(situation: Situation, title: str) -> dict[str, Any]:
    states = situation.states
    n = len(states)
    idx_by_id = {s.state_id: i for i, s in enumerate(states)}
    obs = _obs_indices(situation)
    edges = sorted({
        (idx_by_id[src], idx_by_id[dst])
        for src, _, dst in situation.transitions
        if src in idx_by_id and dst in idx_by_id
    })
    targets = [[i for i, s in enumerate(states) if s.bottom_healthy and s.freedom_deg > 0]]
    trap = [
        i for i, s in enumerate(states)
        if not s.bottom_healthy or (s.self_replay_only and not s.external_channels_open) or s.freedom_deg == 0
    ]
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
    verify_lean: bool = False,
) -> dict[str, Any]:
    """Lower a finite situational claim into a `PrcBundle` and evaluate via `daoli.target_b`."""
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

    schema = _choose_schema(expr, situation)
    title = _expr_text(expr)[:120] or f"PRC8 {situation.name} ({schema})"
    raw_bundle = (
        _build_open_future_bundle_dict(situation, title)
        if schema == "open_future"
        else _build_quotient_bundle_dict(situation, title)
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
