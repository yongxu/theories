"""Replay finite processes and refute premises through a declared observation map."""

from __future__ import annotations

import re
from collections.abc import Mapping
from dataclasses import replace
from itertools import product
from pathlib import Path
from typing import Any

from . import prc_ir as ir
from . import target_b as b
from .prc_ir import PrcBundle, RunMonitorDecl
from .target_b import (
    _ARCH_NAMESPACE,
    ARCH_PROOF_MAP,
    _UNSET,
    _check_bundle_certification_tamper,
    _declared_premises,
    _find_forged_certification,
    _mapping_keys,
    _monitor,
    _observations,
    _observe,
    _rule_fields,
    _rule_names,
    _token,
    evaluate_target_c_monitor,
)
from .trajectory_audit import ANTI_GREEN_LIGHT_CERTIFICATION


def _result(verdict: str, **fields: Any) -> dict[str, Any]:
    return {"verdict": verdict, "exit_code": ir.verdict_exit_code(verdict), **fields}


def _step(before, action, after, allowed, start, end, draw, supply, bound, scale_sort="natOrderedScale"):
    return dict(state_before=before, action=action, state_after=after if allowed else before,
                allowed=allowed, storage_before=start, storage_after=end if allowed else start,
                draw=draw if allowed else 0, supply=supply if allowed else 0, bound_R=bound,
                bound_exceeded=allowed and bound is not None and not b._scale_le(end, bound, scale_sort))


def _requested_steps(run, query):
    if run and run.trajectory:
        for before, after in zip(run.trajectory, run.trajectory[1:]):
            yield before["state"], before.get("action"), after["state"]
    elif "before" in query and "after" in query:
        yield query["before"], query.get("action"), query["after"]
    elif isinstance(query.get("trace"), list):
        for before, action, after in query["trace"]:
            yield before, action, after


def _pair_trace(pair, bundle, run, limit):
    sort = pair.scale_sort
    bound = b._number(pair.bound_R, sort)
    weights = [b._number(w, sort) for w in (pair.weights or (1, 1))]
    guard = pair.allowed.get("guard", "all")
    if guard not in {"all", "none", "neutral", "draw_le_supply"}:
        raise ValueError(f"Unknown pair guard {guard!r}")
    rows = pair.allowed.get("steps", ())
    systems, row_actions = zip(*(b._component(bundle.by_id[name].raw, rows, j, sort)
                                 for j, name in enumerate((pair.left_sys, pair.right_sys))))
    dims = [system["n"] for system in systems]
    if dims == [1, 1]:
        raise ir.PrcCompileError(ir.TAMPER_SINGLETON, "Singleton pair carrier")
    edges = [set(map(tuple, system["step"])) for system in systems]

    def quantities(before, action):
        values = []
        for key in ("draw", "supply"):
            values.append([d[key][u][d["out"][s][u]] for d, s, u in zip(systems, before, action)])
        return values

    def total(vals):
        return sum(w * v for w, v in zip(weights, vals))

    def storage(state):
        return total(d["storage"][s] for d, s in zip(systems, state))

    # Allowed depends on source and input. The component relations supply all
    # successors, including successors absent from the rows naming Allowed.
    admitted = set()
    for i, row in enumerate(rows):
        before, after = (b._vector(row[key], dims, key) for key in ("before", "after"))
        action = [actions[i] for actions in row_actions]
        if any(move not in edge for move, edge in zip(zip(before, action, after), edges)):
            raise ValueError("Joint step outside component relation")
        draw, supply = quantities(before, action)
        for key, values in (("draw", draw), ("supply", supply)):
            if key in row and [b._number(x, sort) for x in row[key]] != values:
                raise ValueError(f"Inconsistent joint {key}")
        if ir.require_bool(row, "allowed", True) and guard != "none":
            if guard == "all" or b._scale_le(total(draw), total(supply), sort):
                admitted.add((tuple(before), tuple(action)))

    requests = _requested_steps(run, bundle.query)
    if not (run and run.trajectory) and not any(k in bundle.query for k in ("before", "trace")) and rows:
        def walk():
            state = bundle.query.get("initial", rows[0]["before"])
            for _ in range(limit if limit is not None else 1):
                choices = [(tuple(actions[i] for actions in row_actions), row["after"])
                           for i, row in enumerate(rows) if row["before"] == state]
                if not choices:
                    break
                action, target = next((v for v in choices if (tuple(state), v[0]) in admitted), choices[0])
                yield state, action, target
                state = target
        requests = walk()
    trace = []
    for before, action, after in requests:
        if limit is not None and len(trace) >= limit:
            break
        before, after = b._vector(before, dims, "before"), b._vector(after, dims, "after")
        if trace and before != trace[-1]["state_after"]:
            raise ValueError("Discontinuous trajectory")
        choices = [sorted(u for s, u, t in edge if s == x and t == y)
                   for edge, x, y in zip(edges, before, after)]
        if action is None:
            moves = list(product(*choices))
            if not moves:
                raise ValueError("No component step between the requested states")
            action = list(next((u for u in moves if (tuple(before), u) in admitted), moves[0]))
        else:
            action = b._vector(action, [d["n_inputs"] for d in systems], "action")
            if any(u not in options for u, options in zip(action, choices)):
                raise ValueError("Requested action outside component relation")
        allowed = (tuple(before), tuple(action)) in admitted
        draw, supply = quantities(before, action)
        row = _step(before, action, after, allowed, storage(before), storage(after),
                    total(draw), total(supply), bound, sort)
        trace.append(row)
        if not allowed or row["bound_exceeded"]:
            break
    return trace


def _graph_trace(problem, bundle, run, limit):
    n, initial, _, adj, _ = b._graph(problem)
    storage = problem.get("storage")
    sort = problem.get("scale_sort", "natOrderedScale")
    bound = None if problem.get("bound_R") is None else b._number(problem["bound_R"], sort)
    if storage is None and bound is not None:
        raise ValueError("A storage bound requires a storage table")
    if storage is not None:
        if len(storage) != n:
            raise ValueError("Incomplete storage table")
        storage = [b._number(x, sort) for x in storage]
    guard = problem.get("allowed", True)
    labels = problem.get("action_labels", ())

    def action_index(value):
        if isinstance(value, str) and value in labels:
            return labels.index(value)
        return ir.to_exact_int(value, "action")

    if isinstance(guard, dict):
        name = guard.get("guard", "all")
        if name not in {"none", "all"}:
            raise ValueError("Unknown process guard")
        if name == "none":
            guard = False
        elif "steps" in guard:
            guard = {(b._index(r["before"], n), action_index(r["action"]))
                     for r in guard["steps"] if ir.require_bool(r, "allowed", True)}
        else:
            guard = True
    if not isinstance(guard, (bool, set)):
        raise ValueError("Expected a Boolean or a process guard")

    def allowed(state, action):
        return guard if isinstance(guard, bool) else (state, action) in guard

    requests = _requested_steps(run, bundle.query)
    if not (run and run.trajectory) and not any(k in bundle.query for k in ("before", "trace")):
        def walk():
            state = initial
            for _ in range(limit if limit is not None else 1):
                if not adj[state]:
                    break
                action, target = next((move for move in adj[state] if allowed(state, move[0])), adj[state][0])
                yield state, action, target
                state = target
        requests = walk()

    trace = []
    for before, action, after in requests:
        if limit is not None and len(trace) >= limit:
            break
        before, after = b._index(before, n), b._index(after, n)
        if trace and trace[-1]["state_after"] != before:
            raise ValueError("Discontinuous trajectory")
        actions = [a for a, t in adj[before] if t == after]
        if action is None and actions:
            action = next((a for a in actions if allowed(before, a)), actions[0])
        action = action_index(action)
        if action not in actions:
            raise ValueError("Requested action outside step relation")
        row = _step(before, action, after, allowed(before, action), storage[before] if storage else None,
                    storage[after] if storage else None, None, None, bound, sort)
        if "obs" in problem:
            row["obs_before"] = _observe(problem["obs"], before)
            row["obs_after"] = _observe(problem["obs"], row["state_after"])
        trace.append(row)
        if not row["allowed"] or row["bound_exceeded"]:
            break
    return trace


def execute_run_step_semantics(bundle: PrcBundle, *, steps: int | None = None) -> dict[str, Any]:
    """Replay the specified action trajectory using Target B's finite component tables."""
    try:
        forged = _check_bundle_certification_tamper(bundle)
        if forged is not _UNSET:
            result = _result(
                ir.TAMPER_FORGED_CERTIFICATION,
                reason=f"Forged overall_certification {forged!r}; must be {ANTI_GREEN_LIGHT_CERTIFICATION!r}",
            )
            return {**result, "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION}
        checked = ir.compile_check_bundle(bundle)
        if not checked.ok:
            result = checked.to_dict()
        else:
            if steps is not None:
                steps = ir.to_exact_int(steps, "steps")
                if steps < 0:
                    raise ValueError("steps must be nonnegative")
            run = b._decl(bundle, RunMonitorDecl, "run_id", "monitor_id")
            if run:
                query = dict(bundle.query)
                for key in ("pair_id", "system_id", "obs_map_id"):
                    selected = getattr(run, key)
                    if selected:
                        if key in query and query[key] != selected:
                            raise ValueError(f"Conflicting {key} for run {run.id!r}")
                        query[key] = selected
                bundle = replace(bundle, query=query)
            pair = None
            if "pair_id" in bundle.query or "system_id" not in bundle.query:
                pair = b._decl(bundle, ir.PairDecl, "pair_id")
            if pair:
                trace = _pair_trace(pair, bundle, run, steps)
            else:
                problem = b._problem(bundle)
                if problem["schema"] in {"competingclocks", "clocks"} or "clocks" in problem:
                    _, (detect, switch, *deadlines) = b._clock_values(problem)
                    row = _step(0, "detect_and_switch", detect + switch, True, 0, detect + switch,
                                None, None, min(deadlines))
                    row.update(bound_exceeded=detect + switch >= min(deadlines), bound_strict=True)
                    trace = [] if steps == 0 else [row]
                else:
                    trace = _graph_trace(problem, bundle, run, steps)
            last = trace[-1] if trace else {"bound_exceeded": False}
            verdict = ir.VERDICT_OBSTRUCTED if last["bound_exceeded"] else ir.VERDICT_WITNESS_FOUND
            trajectory = []
            if trace:
                trajectory.append({"state": trace[0]["state_before"]})
                for row in trace:
                    if row["allowed"]:
                        trajectory[-1]["action"] = row["action"]
                        trajectory.append({"state": row["state_after"]})
            elif run and run.trajectory:
                trajectory.append({"state": run.trajectory[0]["state"]})
            result = _result(verdict, trace=trace, trajectory=trajectory,
                             steps_executed=sum(row["allowed"] for row in trace), **last)
    except (ir.PrcCompileError, b._Reject) as exc:
        result = _result(exc.code if isinstance(exc, ir.PrcCompileError) else exc.verdict, reason=str(exc))
    except (ValueError, KeyError, TypeError, IndexError) as exc:
        result = _result("INVALID_INPUT", reason=str(exc))
    return {**result, "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION}
