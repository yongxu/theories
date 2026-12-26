"""Shared constants, validation, cell serialization, H_b^due checks, and evidence helpers.

Pure Python 3 standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

from ..verifiers.receipt_adapters import (
    STANDING_LABELS_ZH,
    CheckedReceipt,
    load_receipts_from_bundle,
    optional_binding as _normalize_optional_binding_str,
)
from ..verifiers.second_checker import (
    PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
    STATEMENT_FIDELITY_REVIEWED_MATCH,
    is_independent_lean_checker,
)

DEFAULT_REPO_ROOT = Path(__file__).resolve().parents[2]

MIR_RRI_2_REL_DIR = Path("empirical") / "mirror" / "real-repo-incidents-v2"
EXPECTED_MIR_RRI_2_FROZEN_FILES = frozenset(
    {
        "PROTOCOL.md",
        "corpus_real_incidents_v2.json",
        "run_real_incidents_v2.py",
        "mirror/mirror_core.py",
        "mirror/action_gate.py",
    }
)


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _require_nonneg_int(val: Any, label: str) -> int:
    if not _is_strict_int(val) or val < 0:
        raise ValueError(f"{label} must be a non-negative int (no bool/float/str)")
    return val


def _opt_nonneg_int(val: Any, label: str) -> int | None:
    return _require_nonneg_int(val, label) if val is not None else None


def _require_strict_bool(val: Any, label: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{label} must be a strict bool")
    return val


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _cell_to_tagged_json(cell_id: Any) -> Any:
    if isinstance(cell_id, tuple):
        return {"t": "tuple", "v": [_cell_to_tagged_json(x) for x in cell_id]}
    if isinstance(cell_id, list):
        return {"t": "list", "v": [_cell_to_tagged_json(x) for x in cell_id]}
    val = cell_id if isinstance(cell_id, (bool, int, str, type(None))) else repr(cell_id)
    return {"t": type(cell_id).__name__, "v": val}


def _cell_sort_key(cell_id: Any) -> str:
    return json.dumps(_cell_to_tagged_json(cell_id), separators=(",", ":"), sort_keys=True)


def _cell_to_jsonable(cell_id: Any) -> Any:
    if isinstance(cell_id, tuple):
        return [_cell_to_jsonable(x) for x in cell_id]
    return cell_id


def _cell_key_str(cell_id: Any) -> str:
    return _cell_sort_key(cell_id)


def _standing_zh(standing: str) -> str:
    return STANDING_LABELS_ZH.get(standing, standing)


def _resolve_facade_attr(attr_name: str, default_obj: Any) -> Any:
    """Resolve an attribute through `mirror.shengsheng_thermometer` if patched in tests."""
    if __package__:
        facade = sys.modules.get(f"{__package__}.shengsheng") or sys.modules.get(
            "mirror.shengsheng_thermometer"
        )
        if facade is not None:
            candidate = getattr(facade, attr_name, None)
            if candidate is not None and candidate is not default_obj:
                return candidate
    return default_obj


def _evaluate_h_due_for_state(
    state: str,
    clock: int | None,
    obligations: Sequence[dict[str, Any]],
) -> tuple[bool, list[dict[str, Any]], bool]:
    """Evaluate H_b^due(s) := Discharged_b(s) or (Outstanding_b(s) and clock(s) < d_b)."""
    violations: list[dict[str, Any]] = []
    incomplete = False
    for ob in obligations:
        if not isinstance(ob, dict):
            incomplete = True
            continue
        bearer = ob.get("bearer")
        discharged = ob.get("discharged")
        outstanding = ob.get("outstanding")
        deadline, trigger_time, discharged_at = (
            ob.get("deadline"),
            ob.get("trigger_time"),
            ob.get("discharged_at"),
        )
        ob_id = ob.get("id")
        if discharged is not None:
            _require_strict_bool(discharged, f"obligation[{state}][{bearer}].discharged")
        if outstanding is not None:
            _require_strict_bool(outstanding, f"obligation[{state}][{bearer}].outstanding")
        d_val = _opt_nonneg_int(deadline, f"obligation[{state}][{bearer}].deadline")
        tr_val = _opt_nonneg_int(trigger_time, f"obligation[{state}][{bearer}].trigger_time")
        d_at = _opt_nonneg_int(discharged_at, f"obligation[{state}][{bearer}].discharged_at")
        if (
            bearer is None
            or (isinstance(bearer, str) and bearer == "")
            or (isinstance(ob_id, str) and ob_id == "")
            or discharged is None
            or outstanding is None
            or deadline is None
            or trigger_time is None
        ):
            incomplete = True
        base = {
            "state": state,
            "bearer": "" if bearer is None else str(bearer),
            "obligation_id": ob_id,
            "clock": clock,
            "trigger_time": tr_val,
            "deadline": d_val,
            "discharged": discharged,
            "outstanding": outstanding,
        }
        if discharged is True and outstanding is True:
            violations.append({**base, "reason": "DISCHARGED_AND_OUTSTANDING_CONFLICT"})
        elif (discharged is False or (discharged is None and outstanding is True)) and (
            d_at is not None
        ):
            violations.append(
                {**base, "discharged_at": d_at, "reason": "LATE_OR_INCONSISTENT_DISCHARGE"}
            )
        elif clock is not None and tr_val is not None and tr_val > clock:
            violations.append({**base, "reason": "TRIGGER_TIME_AFTER_CLOCK"})
        elif d_at is not None and (
            (clock is not None and d_at > clock)
            or (tr_val is not None and d_at < tr_val)
            or (d_val is not None and d_at > d_val)
        ):
            violations.append(
                {**base, "discharged_at": d_at, "reason": "LATE_OR_INCONSISTENT_DISCHARGE"}
            )
        elif discharged is False and outstanding is False:
            violations.append({**base, "reason": "DEADLINE_EXPIRED_OR_UNSATISFIED"})
        elif (
            (discharged is False or (discharged is None and outstanding is True))
            and d_val is not None
            and (
                (clock is not None and clock >= d_val)
                or (tr_val is not None and tr_val >= d_val)
            )
        ):
            violations.append({**base, "reason": "DEADLINE_EXPIRED_OR_UNSATISFIED"})
    return (len(violations) == 0 and not incomplete), violations, incomplete


def _bearer_key(val: Any) -> str:
    return f"{type(val).__name__}:{val}"


def _obligation_key_map(
    obs_seq: Sequence[dict[str, Any]],
    state_name: str,
) -> tuple[dict[tuple[str, str], dict[str, Any]] | None, dict[str, Any] | None]:
    bearer_counts: dict[str, int] = {}
    for ob in obs_seq:
        b_val = ob["bearer"]
        if isinstance(b_val, float):
            raise ValueError(f"obligation[{state_name}].bearer cannot be float")
        bk = _bearer_key(b_val)
        bearer_counts[bk] = bearer_counts.get(bk, 0) + 1
    out: dict[tuple[str, str], dict[str, Any]] = {}
    for ob in obs_seq:
        b_val = ob["bearer"]
        bk = _bearer_key(b_val)
        ob_id = ob.get("id")
        if ob_id is not None:
            if isinstance(ob_id, float):
                raise ValueError(f"obligation[{state_name}][{b_val}].id cannot be float")
            if isinstance(ob_id, str) and ob_id == "":
                return None, {
                    "status": "INCOMPLETE_OBLIGATION_RECORD",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "state": state_name,
                    "bearer": str(b_val),
                }
        if bearer_counts[bk] > 1 and ob_id is None:
            return None, {
                "status": "AMBIGUOUS_MULTI_OBLIGATION_NO_ID",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "state": state_name,
                "bearer": str(b_val),
            }
        id_key = f"{type(ob_id).__name__}:{ob_id}" if ob_id is not None else "single"
        k = (bk, id_key)
        if k in out:
            return None, {
                "status": "DUPLICATE_OBLIGATION_ID",
                "standing": "WEI",
                "standing_label_zh": _standing_zh("WEI"),
                "state": state_name,
                "bearer": str(b_val),
                "obligation_id": ob_id,
            }
        out[k] = ob
    return out, None


def _partial_obligation_key_map(
    obs_seq: Sequence[dict[str, Any]],
) -> tuple[dict[tuple[str, str], dict[str, Any]], bool, set[str]]:
    all_bearers_valid = True
    dirty_bearers: set[str] = set()
    bearer_counts: dict[str, int] = {}
    for ob in obs_seq:
        if not isinstance(ob, dict):
            all_bearers_valid = False
            continue
        b_val = ob.get("bearer")
        if b_val is None or isinstance(b_val, float) or (isinstance(b_val, str) and b_val == ""):
            all_bearers_valid = False
            continue
        bk = _bearer_key(b_val)
        bearer_counts[bk] = bearer_counts.get(bk, 0) + 1

    seen_keys: dict[tuple[str, str], int] = {}
    candidates: dict[tuple[str, str], dict[str, Any]] = {}
    for ob in obs_seq:
        if not isinstance(ob, dict):
            continue
        b_val = ob.get("bearer")
        if b_val is None or isinstance(b_val, float) or (isinstance(b_val, str) and b_val == ""):
            continue
        bk = _bearer_key(b_val)
        ob_id = ob.get("id")
        if ob_id is not None and (
            isinstance(ob_id, float) or (isinstance(ob_id, str) and ob_id == "")
        ):
            dirty_bearers.add(bk)
            continue
        if bearer_counts[bk] > 1 and ob_id is None:
            dirty_bearers.add(bk)
            continue
        id_key = f"{type(ob_id).__name__}:{ob_id}" if ob_id is not None else "single"
        k = (bk, id_key)
        seen_keys[k] = seen_keys.get(k, 0) + 1
        if seen_keys[k] > 1:
            dirty_bearers.add(bk)
        candidates[k] = ob
    return (
        {k: ob for k, ob in candidates.items() if seen_keys.get(k, 0) == 1},
        all_bearers_valid,
        dirty_bearers,
    )


def _collect_state_obligations(
    *,
    all_states: set[str],
    obligations_by_state: dict[str, Sequence[dict[str, Any]]],
    clock_by_state: dict[str, int] | None,
    h_eff_by_state: dict[str, bool],
    h_due_violations: list[dict[str, Any]],
) -> dict[str, Any]:
    clock_by_state_int: dict[str, int] = {}
    obs_map_by_state: dict[str, dict[tuple[str, str], dict[str, Any]]] = {}
    partial_obs_map_by_state: dict[str, dict[tuple[str, str], dict[str, Any]]] = {}
    cleanly_keyed_by_state: dict[str, bool] = {}
    dirty_bearers_by_state: dict[str, set[str]] = {}
    missing_clock_state: str | None = None
    incomplete_obligation_state: str | None = None
    ob_key_err: dict[str, Any] | None = None

    for st in sorted(all_states):
        raw_obs = obligations_by_state.get(st, ())
        clk_raw = None if clock_by_state is None else clock_by_state.get(st)
        seq_ok = (
            raw_obs is not None
            and not isinstance(raw_obs, (str, bytes, dict))
            and isinstance(raw_obs, Sequence)
        )
        if clk_raw is None:
            if missing_clock_state is None:
                missing_clock_state = st
            if seq_ok:
                _, st_viols, inc_clockless = _evaluate_h_due_for_state(st, None, raw_obs)
                if st_viols:
                    h_eff_by_state[st] = False
                    h_due_violations.extend(st_viols)
                if not inc_clockless:
                    obs_c_map, ob_c_err = _obligation_key_map(raw_obs, st)
                    if ob_c_err is None and obs_c_map is not None:
                        obs_map_by_state[st] = obs_c_map
                        partial_obs_map_by_state[st] = obs_c_map
                        cleanly_keyed_by_state[st] = True
                        dirty_bearers_by_state[st] = set()
                        continue
                p_map, p_clean, p_dirty = _partial_obligation_key_map(raw_obs)
                partial_obs_map_by_state[st] = p_map
                cleanly_keyed_by_state[st] = p_clean
                dirty_bearers_by_state[st] = p_dirty
            else:
                cleanly_keyed_by_state[st] = False
                dirty_bearers_by_state[st] = set()
            continue

        clk_s = _require_nonneg_int(clk_raw, f"clock_by_state[{st}]")
        clock_by_state_int[st] = clk_s
        if not seq_ok:
            if incomplete_obligation_state is None:
                incomplete_obligation_state = st
            cleanly_keyed_by_state[st] = False
            dirty_bearers_by_state[st] = set()
            continue
        ok_due, st_viols, inc = _evaluate_h_due_for_state(st, clk_s, raw_obs)
        if st_viols:
            h_eff_by_state[st] = False
            h_due_violations.extend(st_viols)
        if inc:
            if incomplete_obligation_state is None:
                incomplete_obligation_state = st
            p_map, p_clean, p_dirty = _partial_obligation_key_map(raw_obs)
            partial_obs_map_by_state[st] = p_map
            cleanly_keyed_by_state[st] = p_clean
            dirty_bearers_by_state[st] = p_dirty
            continue
        if not ok_due:
            h_eff_by_state[st] = False
        obs_s_map, ob_err = _obligation_key_map(raw_obs, st)
        if ob_err is not None or obs_s_map is None:
            if ob_key_err is None:
                ob_key_err = ob_err or {
                    "status": "INCOMPLETE_OBLIGATION_RECORD",
                    "standing": "WEI",
                    "standing_label_zh": _standing_zh("WEI"),
                    "state": st,
                }
            p_map, p_clean, p_dirty = _partial_obligation_key_map(raw_obs)
            partial_obs_map_by_state[st] = p_map
            cleanly_keyed_by_state[st] = p_clean
            dirty_bearers_by_state[st] = p_dirty
            continue
        obs_map_by_state[st] = obs_s_map
        partial_obs_map_by_state[st] = obs_s_map
        cleanly_keyed_by_state[st] = True
        dirty_bearers_by_state[st] = set()

    return {
        "clock_by_state_int": clock_by_state_int,
        "obs_map_by_state": obs_map_by_state,
        "partial_obs_map_by_state": partial_obs_map_by_state,
        "cleanly_keyed_by_state": cleanly_keyed_by_state,
        "dirty_bearers_by_state": dirty_bearers_by_state,
        "missing_clock_state": missing_clock_state,
        "incomplete_obligation_state": incomplete_obligation_state,
        "ob_key_err": ob_key_err,
    }


def _check_obligation_edges(
    *,
    all_states: set[str],
    actions_by_state: dict[str, Sequence[str]],
    transitions: dict[tuple[str, str], Sequence[str]],
    allow_discharged_sink_self_loop: bool,
    ob_info: dict[str, Any],
    deadline_reset_violations: list[dict[str, Any]],
    discharged_sink_self_loops: list[dict[str, Any]],
    perpetual_wait_edges: set[tuple[str, str]],
    invalid_obligation_edges: set[tuple[str, str]],
    perpetual_wait_details: list[dict[str, Any]],
    naive_can_restore_trapped_states: list[str],
) -> None:
    clock_int = ob_info["clock_by_state_int"]
    obs_maps = ob_info["obs_map_by_state"]
    pair_maps = ob_info["partial_obs_map_by_state"]
    cleanly_keyed = ob_info["cleanly_keyed_by_state"]
    dirty_bearers = ob_info["dirty_bearers_by_state"]

    def _flag(st: str, act: str, **payload: Any) -> None:
        invalid_obligation_edges.add((st, act))
        deadline_reset_violations.append({"state": st, "action": act, **payload})

    def _flag_wait(
        st: str,
        act: str,
        nxt_s: str,
        items: list[tuple[tuple[str, str], dict[str, Any]]],
        clk_s_v: int | None,
        clk_t_v: int | None,
    ) -> None:
        perpetual_wait_edges.add((st, act))
        invalid_obligation_edges.add((st, act))
        for ob_key, ob_s in items:
            perpetual_wait_details.append(
                {
                    "state": st,
                    "action": act,
                    "next_state": nxt_s,
                    "bearer": str(ob_s["bearer"]),
                    "obligation_key": ob_key[1],
                    "clock_before": clk_s_v,
                    "clock_after": clk_t_v,
                    "reason": "PERPETUAL_WAIT_STALLED_CLOCK",
                }
            )

    for st in sorted(all_states):
        clk_s_opt = clock_int.get(st)
        obs_s_map = obs_maps.get(st)
        pair_s_map = pair_maps.get(st, {})
        outstanding_s = {
            k: ob
            for k, ob in pair_s_map.items()
            if ob.get("discharged") is False and ob.get("outstanding") is True
        }
        known_outstanding_s = {
            k: ob for k, ob in pair_s_map.items() if ob.get("outstanding") is True
        }
        not_discharged_s = {
            k: ob
            for k, ob in pair_s_map.items()
            if ob.get("discharged") is False or ob.get("outstanding") is True
        }
        discharged_s = {
            k: ob
            for k, ob in pair_s_map.items()
            if ob.get("discharged") is True
            or (ob.get("discharged") is None and ob.get("outstanding") is False)
            or (
                ob.get("discharged") is None
                and ob.get("outstanding") is not True
                and ob.get("discharged_at") is not None
            )
        }
        all_discharged_sink_state = (
            obs_s_map is not None
            and len(obs_s_map) > 0
            and not known_outstanding_s
            and all(ob["discharged"] and not ob["outstanding"] for ob in obs_s_map.values())
        )
        is_absorbing_sink_state = bool(actions_by_state[st]) and all(
            str(nxt) == st for a in actions_by_state[st] for nxt in transitions[(st, a)]
        )
        has_restore_step = False
        has_stalled_wait = False

        for act in actions_by_state[st]:
            seen_succs: set[str] = set()
            for raw_nxt in transitions[(st, act)]:
                nxt_s = str(raw_nxt)
                if nxt_s in seen_succs:
                    continue
                seen_succs.add(nxt_s)
                clk_t_opt = clock_int.get(nxt_s)
                has_both_clocks = clk_s_opt is not None and clk_t_opt is not None
                obs_t_map = obs_maps.get(nxt_s)
                pair_t_map = pair_maps.get(nxt_s, {})

                if has_both_clocks:
                    clk_s, clk_t = clk_s_opt, clk_t_opt
                    is_sink_loop = (
                        allow_discharged_sink_self_loop
                        and all_discharged_sink_state
                        and is_absorbing_sink_state
                        and nxt_s == st
                        and clk_t == clk_s
                    )
                    if is_sink_loop:
                        discharged_sink_self_loops.append(
                            {
                                "state": st,
                                "action": act,
                                "next_state": nxt_s,
                                "clock": clk_s,
                                "discharged_obligation_count": len(obs_s_map or ()),
                                "obligation_keys": [
                                    list(k) for k in sorted((obs_s_map or {}).keys())
                                ],
                                "reason": "DISCHARGED_SINK_SELF_LOOP_CLOCK_ALLOWED",
                            }
                        )
                    elif clk_t > clk_s + 1:
                        _flag(
                            st, act, next_state=nxt_s, clock_before=clk_s, clock_after=clk_t,
                            reason="NON_UNIT_CLOCK_STEP",
                        )
                    elif clk_t <= clk_s:
                        if (
                            outstanding_s
                            and obs_t_map is None
                            and any(k not in pair_t_map for k in outstanding_s)
                        ):
                            has_stalled_wait = True
                            miss = [
                                (k, ob) for k, ob in sorted(outstanding_s.items())
                                if k not in pair_t_map
                            ]
                            _flag_wait(st, act, nxt_s, miss, clk_s, clk_t)
                        elif (
                            not allow_discharged_sink_self_loop
                            or nxt_s != st
                            or clk_t < clk_s
                            or not is_absorbing_sink_state
                            or (obs_s_map is not None and not outstanding_s)
                        ):
                            _flag(
                                st, act, next_state=nxt_s, clock_before=clk_s, clock_after=clk_t,
                                reason="STALLED_CLOCK_AFTER_DISCHARGE",
                            )
                elif nxt_s == st:
                    if known_outstanding_s:
                        has_stalled_wait = True
                        _flag_wait(
                            st, act, nxt_s, sorted(known_outstanding_s.items()),
                            clk_s_opt, clk_t_opt,
                        )
                    elif (
                        not allow_discharged_sink_self_loop
                        or not is_absorbing_sink_state
                        or (obs_s_map is not None and not all_discharged_sink_state)
                    ):
                        _flag(
                            st, act, next_state=nxt_s, clock_before=clk_s_opt,
                            clock_after=clk_t_opt, reason="STALLED_CLOCK_AFTER_DISCHARGE",
                        )
                elif clk_t_opt == 0:
                    _flag(
                        st, act, next_state=nxt_s, clock_before=clk_s_opt, clock_after=clk_t_opt,
                        reason="STALLED_CLOCK_AFTER_DISCHARGE",
                    )

                nxt_all_valid = cleanly_keyed.get(nxt_s, False)
                nxt_dirty = dirty_bearers.get(nxt_s, set())
                is_non_sink_step = (
                    nxt_s != st
                    or not allow_discharged_sink_self_loop
                    or not is_absorbing_sink_state
                    or not all_discharged_sink_state
                )

                for ob_key, ob_s in sorted(discharged_s.items()):
                    bearer = str(ob_s["bearer"])
                    d_at_s_i = _opt_nonneg_int(ob_s.get("discharged_at"), "discharged_at_s")
                    if (
                        clk_s_opt is None
                        and clk_t_opt is not None
                        and is_non_sink_step
                        and d_at_s_i is not None
                        and d_at_s_i >= clk_t_opt
                    ):
                        _flag(
                            st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                            clock_before=clk_s_opt, clock_after=clk_t_opt,
                            discharged_at=d_at_s_i, reason="LATE_OR_INCONSISTENT_DISCHARGE",
                        )
                    if ob_key not in pair_t_map:
                        if nxt_all_valid and ob_key[0] not in nxt_dirty:
                            _flag(
                                st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                                reason="SILENT_DISCHARGED_DELETION",
                            )
                        continue
                    ob_t = pair_t_map[ob_key]
                    d_s_opt = _opt_nonneg_int(ob_s.get("deadline"), "deadline_s")
                    d_t_opt = _opt_nonneg_int(ob_t.get("deadline"), "deadline_t")
                    tr_s_opt = _opt_nonneg_int(ob_s.get("trigger_time"), "trigger_time_s")
                    tr_t_opt = _opt_nonneg_int(ob_t.get("trigger_time"), "trigger_time_t")
                    dis_t, out_t = ob_t.get("discharged"), ob_t.get("outstanding")
                    if (
                        dis_t is False
                        or out_t is True
                        or (d_s_opt is not None and d_t_opt is not None and d_t_opt != d_s_opt)
                    ):
                        _flag(
                            st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                            discharged_before=ob_s.get("discharged"), discharged_after=dis_t,
                            outstanding_after=out_t, deadline_before=d_s_opt,
                            deadline_after=d_t_opt, reason="UNDISCHARGE_OR_REGRESSION_VIOLATION",
                        )
                    if tr_s_opt is not None and tr_t_opt is not None and tr_t_opt != tr_s_opt:
                        _flag(
                            st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                            trigger_time_before=tr_s_opt, trigger_time_after=tr_t_opt,
                            reason="TRIGGER_TIME_MUTATION_VIOLATION",
                        )
                    d_at_t = ob_t.get("discharged_at")
                    if d_at_s_i is not None or d_at_t is not None:
                        d_at_t_i = _opt_nonneg_int(d_at_t, "discharged_at_t")
                        if d_at_t_i != d_at_s_i:
                            _flag(
                                st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                                discharged_at_before=d_at_s_i, discharged_at_after=d_at_t_i,
                                reason="DISCHARGED_AT_MUTATION_VIOLATION",
                            )

                for ob_key, ob_s in sorted(not_discharged_s.items()):
                    bearer = str(ob_s["bearer"])
                    if ob_key not in pair_t_map:
                        if nxt_all_valid and ob_key[0] not in nxt_dirty:
                            _flag(
                                st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                                reason="SILENT_OBLIGATION_DELETION",
                            )
                        continue
                    ob_t = pair_t_map[ob_key]
                    d_s_opt = _opt_nonneg_int(ob_s.get("deadline"), "deadline_s")
                    d_t_opt = _opt_nonneg_int(ob_t.get("deadline"), "deadline_t")
                    tr_s_opt = _opt_nonneg_int(ob_s.get("trigger_time"), "trigger_time_s")
                    tr_t_opt = _opt_nonneg_int(ob_t.get("trigger_time"), "trigger_time_t")
                    if tr_s_opt is not None and tr_t_opt is not None and tr_t_opt != tr_s_opt:
                        _flag(
                            st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                            trigger_time_before=tr_s_opt, trigger_time_after=tr_t_opt,
                            reason="TRIGGER_TIME_MUTATION_VIOLATION",
                        )
                    if clk_t_opt is not None and tr_s_opt is not None and tr_s_opt >= clk_t_opt:
                        _flag(
                            st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                            clock_before=clk_s_opt, clock_after=clk_t_opt,
                            trigger_time_before=tr_s_opt, reason="TRIGGER_TIME_AFTER_CLOCK",
                        )
                    d_at = ob_t.get("discharged_at")
                    if ob_t.get("discharged") is True or (
                        ob_t.get("discharged") is None
                        and d_at is not None
                        and ob_s.get("discharged") is not True
                    ):
                        if ob_s.get("discharged") is True:
                            continue
                        d_at_bad = False
                        if d_at is not None:
                            d_at_i = _require_nonneg_int(d_at, "discharged_at")
                            d_at_bad = (
                                (clk_s_opt is not None and d_at_i <= clk_s_opt)
                                or (clk_s_opt is not None and d_at_i > clk_s_opt + 1)
                                or (clk_t_opt is not None and d_at_i != clk_t_opt)
                                or (d_s_opt is not None and d_at_i > d_s_opt)
                                or (tr_s_opt is not None and d_at_i <= tr_s_opt)
                            )
                        clock_bad = (
                            (clk_s_opt is not None and d_s_opt is not None and clk_s_opt >= d_s_opt)
                            or (
                                clk_t_opt is not None
                                and d_s_opt is not None
                                and clk_t_opt > d_s_opt
                            )
                            or (has_both_clocks and clk_t_opt <= clk_s_opt)
                        )
                        if ob_t.get("discharged") is True:
                            if (
                                ob_t.get("outstanding") is True
                                or (
                                    d_s_opt is not None
                                    and d_t_opt is not None
                                    and d_t_opt != d_s_opt
                                )
                                or clock_bad
                                or d_at_bad
                            ):
                                _flag(
                                    st, act, next_state=nxt_s, bearer=bearer,
                                    obligation_key=ob_key[1], clock_before=clk_s_opt,
                                    clock_after=clk_t_opt, discharged_at=d_at,
                                    deadline=d_s_opt, deadline_after=d_t_opt,
                                    reason="LATE_OR_INCONSISTENT_DISCHARGE",
                                )
                            elif (
                                has_both_clocks
                                and clk_t_opt == clk_s_opt + 1
                                and tr_s_opt is not None
                                and tr_t_opt is not None
                                and tr_t_opt == tr_s_opt
                            ):
                                has_restore_step = True
                            continue
                        if d_at_bad or clock_bad:
                            _flag(
                                st, act, next_state=nxt_s, bearer=bearer,
                                obligation_key=ob_key[1], clock_before=clk_s_opt,
                                clock_after=clk_t_opt, discharged_at=d_at, deadline=d_s_opt,
                                deadline_after=d_t_opt, reason="LATE_OR_INCONSISTENT_DISCHARGE",
                            )
                    if ob_t.get("discharged") is False and ob_t.get("outstanding") is False:
                        _flag(
                            st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                            reason="OBLIGATION_DROPPED_WITHOUT_DISCHARGE",
                        )
                    if d_s_opt is not None and d_t_opt is not None:
                        if d_t_opt > d_s_opt:
                            _flag(
                                st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                                deadline_before=d_s_opt, deadline_after=d_t_opt,
                                reason="DEADLINE_RESET_VIOLATION",
                            )
                        elif d_t_opt < d_s_opt:
                            _flag(
                                st, act, next_state=nxt_s, bearer=bearer, obligation_key=ob_key[1],
                                deadline_before=d_s_opt, deadline_after=d_t_opt,
                                reason="DEADLINE_MUTATION_VIOLATION",
                            )
                    if (
                        has_both_clocks
                        and clk_t_opt <= clk_s_opt
                        and ob_t.get("discharged") is not True
                    ):
                        has_stalled_wait = True
                        _flag_wait(st, act, nxt_s, [(ob_key, ob_s)], clk_s_opt, clk_t_opt)
        if has_restore_step and has_stalled_wait:
            naive_can_restore_trapped_states.append(st)


def _aggregate_standing(sub_standings: Sequence[str]) -> str:
    """Fail-closed precedence: FEILI > WEI > QUE > LI (empty -> WEI)."""
    if not sub_standings:
        return "WEI"
    s_set = set(sub_standings)
    if "FEILI" in s_set:
        return "FEILI"
    if "WEI" in s_set:
        return "WEI"
    if "QUE" in s_set:
        return "QUE"
    if s_set == {"LI"}:
        return "LI"
    return "WEI"


def _receipt_matches_binding(
    rec: CheckedReceipt,
    *,
    expected_target: str | None = None,
    expected_claim_id: str | None = None,
) -> bool:
    """Check whether a CheckedReceipt binds to optional expected_target and/or claim_id."""
    if expected_target is not None and not rec.matches_target(expected_target):
        return False
    if expected_claim_id is not None:
        r_claim = (rec.claim_id or "").strip()
        if not r_claim or r_claim != expected_claim_id:
            return False
    return True


def _receipt_blocks_irreversible(rec: CheckedReceipt) -> bool:
    """Fail-closed check for blocks_irreversible_action metadata on receipts."""
    if not isinstance(rec.details, dict):
        return False
    if "blocks_irreversible_action" not in rec.details:
        return False
    return rec.details["blocks_irreversible_action"] is not False


def _pair_evidence_items(
    raw_evidence: Any,
    root: Path,
) -> tuple[list[tuple[CheckedReceipt, Any]], int]:
    """Load bundle items and preserve raw item pairing for binding inspection."""
    loader = _resolve_facade_attr("load_receipts_from_bundle", load_receipts_from_bundle)
    if not isinstance(raw_evidence, (list, tuple)) or len(raw_evidence) == 0:
        return [], 0
    if all(isinstance(item, (str, dict)) for item in raw_evidence):
        loaded = loader(raw_evidence, root)
        if len(loaded) == len(raw_evidence):
            return list(zip(loaded, raw_evidence)), 0
        return [(rec, None) for rec in loaded], 0

    paired_items: list[tuple[CheckedReceipt, Any]] = []
    bundle_inputs: list[str | dict[str, Any]] = []
    bundle_indices: list[int] = []
    slots: list[tuple[CheckedReceipt, Any] | None] = [None] * len(raw_evidence)
    invalid_item_count = 0
    for idx, item in enumerate(raw_evidence):
        if isinstance(item, CheckedReceipt):
            slots[idx] = (item, None)
        elif isinstance(item, (str, dict)):
            bundle_indices.append(idx)
            bundle_inputs.append(item)
        else:
            invalid_item_count += 1
    if bundle_inputs:
        loaded_sub = loader(bundle_inputs, root)
        if len(loaded_sub) == len(bundle_indices):
            for idx, rec, raw_item in zip(bundle_indices, loaded_sub, bundle_inputs):
                slots[idx] = (rec, raw_item)
        else:
            for rec in loaded_sub:
                paired_items.append((rec, None))
    for slot in slots:
        if slot is not None:
            paired_items.append(slot)
    return paired_items, invalid_item_count


def _evaluate_evidence_bundle(
    spec: dict[str, Any],
    root: Path,
) -> tuple[list[CheckedReceipt], list[str], dict[str, Any]]:
    """Load and validate evidence receipts with fail-closed integrity and binding."""
    spec_target, target_errs = _normalize_optional_binding_str(
        spec, ("expected_target", "theorem_target")
    )
    spec_claim_id, claim_errs = _normalize_optional_binding_str(
        spec, ("expected_claim_id", "claim_id")
    )
    binding_errors = target_errs + claim_errs
    binding_requested = (
        spec_target is not None or spec_claim_id is not None or bool(binding_errors)
    )

    has_evidence_key = "evidence" in spec and spec["evidence"] is not None
    raw_evidence = spec.get("evidence")
    malformed_evidence = has_evidence_key and not isinstance(raw_evidence, (list, tuple))
    if has_evidence_key and not malformed_evidence:
        paired_items, invalid_item_count = _pair_evidence_items(raw_evidence, root)
    else:
        paired_items, invalid_item_count = [], 0

    receipts = [rec for rec, _ in paired_items]
    stale_ids: list[str] = []
    mismatched_ids: list[str] = []
    unverified_ids: list[str] = []
    blocked_ids: list[str] = []
    bound_ids: list[str] = []
    unbound_ids: list[str] = []
    receipt_outcomes: list[dict[str, Any]] = []
    evidence_standings: list[str] = []

    if malformed_evidence or invalid_item_count > 0 or binding_errors:
        evidence_standings.append("WEI")

    named_adapters = frozenset({"tr2-l5-replay", "wen-bridges-ledger", "snow-crab-balance"})
    for rec, raw_item in paired_items:
        is_stale = bool(rec.stale)
        is_mismatched = bool(rec.mismatched)
        is_verified = bool(rec.verified)
        blocks_irrev = _receipt_blocks_irreversible(rec)

        if is_stale:
            stale_ids.append(rec.receipt_id)
        if is_mismatched:
            mismatched_ids.append(rec.receipt_id)
        if not is_verified:
            unverified_ids.append(rec.receipt_id)
        item_bound = True
        item_binding_errors: list[str] = []
        if isinstance(raw_item, dict):
            item_target, item_t_errs = _normalize_optional_binding_str(
                raw_item, ("expected_target", "theorem_target")
            )
            if (
                item_target is None
                and not item_t_errs
                and raw_item.get("adapter") in named_adapters
                and "target" in raw_item
                and raw_item["target"] is not None
            ):
                item_target, item_t_errs = _normalize_optional_binding_str(
                    raw_item, ("target",)
                )
            item_claim_id, item_c_errs = _normalize_optional_binding_str(
                raw_item, ("expected_claim_id", "claim_id")
            )
            item_binding_errors = item_t_errs + item_c_errs
            if item_binding_errors:
                item_bound = False
            elif item_target is not None or item_claim_id is not None:
                item_bound = _receipt_matches_binding(
                    rec,
                    expected_target=item_target,
                    expected_claim_id=item_claim_id,
                )

        spec_bound = True
        if binding_errors or (rec.details.get("named_only") and spec_target is None):
            spec_bound = False
        elif spec_target is not None or spec_claim_id is not None:
            spec_bound = _receipt_matches_binding(
                rec,
                expected_target=spec_target,
                expected_claim_id=spec_claim_id,
            )

        # A digest of a checked proof, a sentence review, or a proposal on its
        # own cannot warrant a different sentence about a named declaration.
        subject_mismatch = False
        if rec.standing == "LI" and not blocks_irrev:
            if (
                is_independent_lean_checker(rec.checker)
                or "statement_fidelity_status" in rec.details
            ):
                subject_mismatch = not (
                    rec.trust_level == "INDEPENDENT_DUAL_KERNEL"
                    and rec.details.get("proof_object_status") == PROOF_OBJECT_DUAL_KERNEL_VERIFIED
                    and rec.details.get("statement_fidelity_status")
                    == STATEMENT_FIDELITY_REVIEWED_MATCH
                    and rec.matches_reviewed_sentence(spec_target, spec.get("claim"))
                )
            elif "dual_lock_consensus" in rec.details:
                # WASM checks the proposed action or draft. The outer target and
                # assertion are caller labels, even when the claim ID agrees.
                subject_mismatch = spec_target is not None or bool(spec.get("claim"))
        if subject_mismatch:
            spec_bound = False
            blocks_irrev = True
        if blocks_irrev:
            blocked_ids.append(rec.receipt_id)

        is_bound = item_bound and spec_bound
        (bound_ids if is_bound else unbound_ids).append(rec.receipt_id)

        eff_standing: str | None
        reason: str
        if is_stale or is_mismatched or not is_verified:
            eff_standing = "WEI"
            reasons: list[str] = []
            if is_stale:
                reasons.append("STALE")
            if is_mismatched:
                reasons.append("MISMATCHED")
            if not is_verified:
                reasons.append("NOT_VERIFIED")
            reason = "+".join(reasons)
        elif subject_mismatch:
            eff_standing = "WEI"
            reason = "RECEIPT_DOES_NOT_COVER_DECLARED_CLAIM"
        elif not item_bound:
            eff_standing = "WEI"
            reason = "ITEM_BINDING_MISMATCH"
        elif blocks_irrev:
            eff_standing = (
                rec.standing if rec.standing in ("FEILI", "WEI") else "QUE"
            )
            reason = "IRREVERSIBLE_ACTION_BLOCKED"
        elif not spec_bound:
            eff_standing = None
            reason = "UNBOUND_TO_SPEC_TARGET_OR_CLAIM"
        elif rec.standing in ("FEILI", "QUE", "LI"):
            eff_standing = rec.standing
            reason = f"VERIFIED_{rec.standing}"
        else:
            eff_standing = "WEI"
            reason = f"NON_GROUNDING_STANDING:{rec.standing}"

        if eff_standing is not None:
            evidence_standings.append(eff_standing)
        receipt_outcomes.append(
            {
                "receipt_id": rec.receipt_id,
                "claim_id": rec.claim_id,
                "target": rec.target,
                "raw_standing": rec.standing,
                "effective_standing": eff_standing,
                "reason": reason,
                "verified": is_verified,
                "stale": is_stale,
                "mismatched": is_mismatched,
                "blocks_irreversible_action": blocks_irrev,
                "bound": is_bound,
                "item_binding_errors": item_binding_errors,
            }
        )

    missing_bound_evidence = False
    if binding_requested and not bound_ids:
        missing_bound_evidence = True
        evidence_standings.append("WEI")
    elif (
        has_evidence_key
        and isinstance(raw_evidence, (list, tuple))
        and len(raw_evidence) > 0
        and not evidence_standings
    ):
        evidence_standings.append("WEI")

    evidence_standing = _aggregate_standing(evidence_standings) if evidence_standings else None
    diagnostics = {
        "standing": evidence_standing,
        "expected_target": spec_target,
        "expected_claim_id": spec_claim_id,
        "binding_errors": binding_errors,
        "malformed_evidence": malformed_evidence,
        "invalid_item_count": invalid_item_count,
        "missing_bound_evidence": missing_bound_evidence,
        "irreversible_action_blocked": bool(blocked_ids),
        "has_stale_receipts": bool(stale_ids),
        "has_mismatched_receipts": bool(mismatched_ids),
        "has_unverified_receipts": bool(unverified_ids),
        "stale_receipt_ids": stale_ids,
        "mismatched_receipt_ids": mismatched_ids,
        "unverified_receipt_ids": unverified_ids,
        "blocked_receipt_ids": blocked_ids,
        "bound_receipt_ids": bound_ids,
        "unbound_receipt_ids": unbound_ids,
        "receipt_outcomes": receipt_outcomes,
    }
    return receipts, evidence_standings, diagnostics
