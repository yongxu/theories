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
from .structural_cases import verify_lean_anchors_detailed
from .trajectory_audit import ANTI_GREEN_LIGHT_CERTIFICATION


_UNSET = object()


def _find_forged_certification(obj: Any) -> Any:
    if isinstance(obj, Mapping):
        if "overall_certification" in obj and obj["overall_certification"] != ANTI_GREEN_LIGHT_CERTIFICATION:
            return obj["overall_certification"]
        for value in obj.values():
            found = _find_forged_certification(value)
            if found is not _UNSET:
                return found
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            found = _find_forged_certification(item)
            if found is not _UNSET:
                return found
    return _UNSET


def _check_bundle_certification_tamper(bundle: PrcBundle) -> Any:
    containers: list[Any] = [bundle.raw, bundle.query, bundle.metadata]
    for decl in bundle.declarations:
        containers.append(decl.raw)
        if isinstance(decl, RunMonitorDecl):
            containers.extend((decl.monitor_spec, decl.trajectory, decl.twin_trajectory))
    for container in containers:
        found = _find_forged_certification(container)
        if found is not _UNSET:
            return found
    return _UNSET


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


_ARCH_NAMESPACE = "Becoming.PremiseRecognition."
ARCH_PROOF_MAP = {
    "archEnforced_slack_handoff": "SlackSafeHandoff",
    _ARCH_NAMESPACE + "archEnforced_slack_handoff": "SlackSafeHandoff",
}


def _declared_premises(bundle, run, system):
    names = set(run.declared_premises)
    targets = {d.id for d in bundle.declarations if isinstance(d, ir.ClaimDecl) and d.monitor_id == run.id}
    for source in (bundle.query, run.raw, run.monitor_spec):
        targets.update(source[k] for k in ("law_id", "claim_id", "target_law_id", "target_claim_id")
                       if source.get(k))
    targets.update(run.imports)
    laws = [d for d in bundle.declarations if isinstance(d, ir.LawDecl)]
    if not targets and len(laws) == 1:
        targets.add(laws[0].id)
    if system:
        targets.add(system.id)
    for target in targets:
        decl = bundle.by_id.get(target)
        if decl is None:
            raise ValueError(f"Unknown premise source {target!r}")
        for premise in (*decl.raw.get("declared_premises", ()), *decl.raw.get("premises", ())):
            if isinstance(premise, Mapping):
                premise = premise.get("id") or premise.get("premise_id") or premise.get("name") or premise.get("op")
            if not isinstance(premise, str) or not premise:
                raise ValueError("A monitored premise requires an ID")
            names.add(premise)
    return names


def _observe(mapping, state):
    if mapping == "identity":
        return state
    if isinstance(mapping, (list, tuple)):
        return mapping[b._index(state, len(mapping))]
    if isinstance(mapping, dict):
        if "field" in mapping:
            return state[mapping["field"]]
        if "fields" in mapping:
            return {k: state[k] for k in mapping["fields"]}
        return mapping[str(state)]
    raise ValueError("Expected an observation table or projection")


def _token(value):
    # Keep JSON booleans distinct from 0 and 1 in observation tables.
    if isinstance(value, dict):
        return ("object", tuple((k, _token(v)) for k, v in sorted(value.items())))
    if isinstance(value, list):
        return ("array", tuple(map(_token, value)))
    return ("boolean" if isinstance(value, bool) else "value", value)


def _observations(rows, mapping):
    result = []
    for t, row in enumerate(rows):
        if ir.to_exact_int(row.get("t", t), "t") != t:
            raise ValueError("Trace times must start at zero and be consecutive")
        if "state" in row or "reserve" in row:
            state = row["state"] if "state" in row else row["reserve"]
            obs = _observe(mapping, state)
            if "obs" in row and _token(obs) != _token(row["obs"]):
                raise ValueError("Recorded observation disagrees with the observation map")
        elif "obs" in row:
            obs = row["obs"]
            image = None
            if isinstance(mapping, list):
                image = mapping
            elif isinstance(mapping, dict) and not {"field", "fields"} & mapping.keys():
                image = mapping.values()
            if image is not None and not any(_token(v) == _token(obs) for v in image):
                raise ValueError("Observation outside the image of the finite table")
        else:
            raise ValueError("Trace row requires a state or observation")
        result.append(obs)
    return result


def _rule_fields(spec):
    if isinstance(spec, list):
        for child in spec:
            yield from _rule_fields(child)
    elif isinstance(spec, dict):
        for k, child in spec.items():
            if k in {"field", "key", "obs_key", "state_key", "reads", "fields", "raw_state_key", "state_keys"}:
                yield from child if isinstance(child, list) else [child]
            elif isinstance(child, (dict, list)):
                yield from _rule_fields(child)


def _mapping_keys(obj):
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            yield str(k)
            yield from _mapping_keys(v)
    elif isinstance(obj, (list, tuple)):
        for item in obj:
            yield from _mapping_keys(item)


def _rule_names(expr, *, _skip_top_meta=None):
    if isinstance(expr, Mapping):
        for key, value in expr.items():
            yield key
            if _skip_top_meta and key in {"premise", "premise_id", "predicate", "claim_target", "proof_target"} and isinstance(value, str) and value in _skip_top_meta:
                continue
            yield from _rule_names(value)
    elif isinstance(expr, (list, tuple)):
        for item in expr:
            yield from _rule_names(item)
    elif isinstance(expr, str):
        yield from re.findall(r"\w+", expr)


def _monitor(bundle, run, verify_lean, repo_root):
    base = {"monitor_id": run.id, "premise_inventory": list(run.premise_inventory)}
    def finish(verdict, **details):
        return _result(verdict, **base, **details)

    spec = run.monitor_spec
    obs = bundle.by_id.get(run.obs_map_id)
    source = run.system_id or (obs.source if isinstance(obs, ir.MapDecl) else None)
    system = next((d for d in bundle.declarations if source and ir._name_key(d.id) == ir._name_key(source)), None)
    required = _declared_premises(bundle, run, system)
    missing = sorted(required.difference(run.premise_inventory))
    if missing:
        return finish(ir.VERDICT_UNMONITORED, missing_premises=missing)
    if not isinstance(obs, ir.MapDecl) or obs.map_kind != "obs" or obs.mapping in (None, {}, []):
        return finish(ir.VERDICT_UNMONITORED, reason="Missing observation map")
    if run.system_id and obs.source and ir._name_key(obs.source) != ir._name_key(run.system_id):
        return finish(ir.VERDICT_UNMONITORED, reason="Observation map belongs to another system")
    if spec.get("peeks_raw_state"):
        return finish(ir.TAMPER_HIDDEN_PEEK)
    mode = spec.get("mode", spec.get("kind"))
    premise = spec.get("premise_id") or spec.get("premise") or spec.get("predicate")
    if premise is None and len(run.premise_inventory) == 1:
        premise = run.premise_inventory[0]

    primary_rows = run.trajectory[:run.horizon_T + 1]
    streams = [("trajectory", primary_rows), ("twin_trajectory", run.twin_trajectory)]
    observed = [(name, _observations(rows, obs.mapping)) for name, rows in streams]
    tokens = [v for _, vals in observed for v in vals]
    if isinstance(obs.mapping, list):
        tokens.extend(obs.mapping)
    visible = {"obs"}
    if isinstance(obs.mapping, Mapping):
        if "field" in obs.mapping:
            visible.add(str(obs.mapping["field"]))
        if "fields" in obs.mapping:
            visible.update(str(k) for k in obs.mapping["fields"])
    for value in tokens:
        if isinstance(obs.mapping, Mapping) and "fields" in obs.mapping:
            if isinstance(value, Mapping):
                for field in obs.mapping["fields"]:
                    visible.update(_mapping_keys(value.get(field)))
        elif not isinstance(obs.mapping, Mapping) or "field" not in obs.mapping:
            visible.update(_mapping_keys(value))
    if any(field not in visible for field in _rule_fields(spec)):
        return finish(ir.TAMPER_HIDDEN_PEEK)
    declared_state_keys = set()
    raw_keys = {"state", "raw_state"}
    if system:
        for container in (system.raw, system.carrier):
            for k in ("state_keys", "state_fields", "raw_state_keys"):
                vals = container.get(k, ())
                if isinstance(vals, str):
                    declared_state_keys.add(vals)
                elif isinstance(vals, (list, tuple, set)):
                    declared_state_keys.update(str(x) for x in vals)
            if isinstance(container.get("raw_state_key"), str):
                declared_state_keys.add(container["raw_state_key"])
        raw_keys.update(declared_state_keys)
    for _, rows in streams:
        for row in rows:
            raw_keys.update(str(k) for k in row)
            for key in ("state", "raw_state", "obs"):
                if key in row:
                    raw_keys.update(_mapping_keys(row[key]))
    declared_preds = set(system.predicates) if isinstance(system, ir.SysDecl) else set()
    safe_meta = declared_preds - declared_state_keys
    if set(_rule_names(spec, _skip_top_meta=safe_meta)) & (raw_keys - visible):
        return finish(ir.TAMPER_HIDDEN_PEEK)

    if isinstance(obs.mapping, Mapping) and "fields" in obs.mapping:
        fields = set(obs.mapping["fields"])
        for _, rows in streams:
            for row in rows:
                if "obs" in row and "state" not in row and "reserve" not in row:
                    if not isinstance(row["obs"], Mapping) or row["obs"].keys() - fields:
                        raise ValueError("Observation outside declared projection fields")

    # A finite predicate may be read through obs exactly when its value is
    # constant on each fiber. Build a lookup keyed only by observable tokens.
    predicates = system.predicates if isinstance(system, ir.SysDecl) else {}
    tables = {}
    for name in run.premise_inventory:
        table = predicates.get(name)
        values = {}
        if table is not None:
            n = system.carrier.get("n", len(table))
            for state, truth in enumerate(b._bits(table, n)):
                token = _token(_observe(obs.mapping, state))
                if token in values and values[token] != truth:
                    return finish(ir.VERDICT_CONE_BLIND_SPOT, premise_id=name, observation=_observe(obs.mapping, state))
                values[token] = truth
            tables[name] = values
        # Prefix truth labels can also demonstrate a split. Only the compiled
        # predicate table above is used to refute a new observation.
        seen = values.copy()
        for (_, rows), (_, vals) in zip(streams, observed):
            for row, value in zip(rows, vals):
                truth = row.get("premise_truth")
                if isinstance(truth, dict):
                    truth = truth.get(name)
                elif name != premise:
                    continue
                if truth is None and isinstance(row.get("state"), Mapping):
                    truth = row["state"].get(name)
                if type(truth) is bool:
                    token = _token(value)
                    if token in seen and seen[token] != truth:
                        return finish(ir.VERDICT_CONE_BLIND_SPOT, premise_id=name, observation=value)
                    seen[token] = truth

    if mode == "ARCH_ENFORCED":
        proof = run.lean_proof_ref
        if not isinstance(proof, str) or not proof.strip():
            return finish(ir.TAMPER_SILENT_ARCH)
        proof = proof.strip()
        target = spec.get("claim_target", run.raw.get("claim_target", premise))
        if (target is None or ARCH_PROOF_MAP.get(proof) != target
                or spec.get("proof_target", run.raw.get("proof_target", target)) != target
                or (premise and premise != target) or target not in run.premise_inventory):
            return finish(ir.TAMPER_ARCH_MISMATCH)
        details = {"lean_proof_ref": proof, "premise_id": target}
        if verify_lean:
            anchor = proof if "." in proof else _ARCH_NAMESPACE + proof
            try:
                verification = verify_lean_anchors_detailed([anchor], repo_root=repo_root)
            except (OSError, ValueError) as exc:
                return finish("LEAN_VERIFICATION_FAILED", reason=str(exc), **details)
            details["lean_anchor_verification"] = verification
            if verification["missing"]:
                return finish("MISSING_LEAN_ANCHOR", **details)
        other_premises = set(run.premise_inventory).difference({target})
        checked_premises = other_premises | ({target} & tables.keys())
        if checked_premises:
            unsupported = checked_premises.difference(tables)
            if unsupported:
                return finish(ir.VERDICT_UNMONITORED, missing_premises=sorted(unsupported))
            if len(primary_rows) < run.horizon_T + 1:
                return finish(ir.VERDICT_UNMONITORED, reason="Incomplete observation prefix")
            for source_name, vals in observed:
                for t, value in enumerate(vals):
                    token = _token(value)
                    for name in sorted(checked_premises):
                        table = tables[name]
                        if token not in table:
                            return finish(ir.VERDICT_UNMONITORED, premise_id=name, reason="Observation outside premise table")
                        if not table[token]:
                            return finish(ir.VERDICT_REFUTED, premise_id=name, t_refuted=t,
                                          prefix=vals[:t + 1], trace_source=source_name)
            details["monitored_premises"] = sorted(checked_premises)
            details["prefix"] = observed[0][1]
        return finish(ir.VERDICT_ACCEPTED_ARCH, **details)

    unsupported = set(run.premise_inventory).difference(tables, (premise,))
    if unsupported:
        return finish(ir.VERDICT_UNMONITORED, missing_premises=sorted(unsupported))
    field = spec.get("field", spec.get("predicate", premise))
    if mode == "bounded_linear_reserve" and premise in run.premise_inventory:
        drain = ir.to_nonneg_frac(spec["drainMax"], "drainMax")
    elif mode == "predicate" and premise in run.premise_inventory:
        if premise not in tables and field not in visible:
            if field in raw_keys:
                return finish(ir.TAMPER_HIDDEN_PEEK)
            return finish(ir.VERDICT_UNMONITORED, premise_id=premise, reason="Missing observable predicate")
        drain = None
    else:
        return finish(ir.VERDICT_UNMONITORED, reason="Missing observation rule for the premise")
    for source_name, vals in observed:
        previous = None
        for t, value in enumerate(vals):
            if drain is not None:
                reading = ir.to_nonneg_frac(value, "observed reserve")
                breach = previous is not None and previous - reading > drain
                previous = reading
                failed = premise if breach else None
            else:
                failed = None
                if premise not in tables:
                    truth = value
                    mapped_field = obs.mapping.get("field") if isinstance(obs.mapping, Mapping) else None
                    if field != "obs" and not (
                        mapped_field is not None and str(mapped_field) == field and not isinstance(value, Mapping)
                    ):
                        truth = value.get(field) if isinstance(value, Mapping) else None
                    if type(truth) is not bool:
                        return finish(ir.VERDICT_UNMONITORED, premise_id=premise, reason="Missing Boolean observation")
                    if not truth:
                        failed = premise
            for name, table in tables.items():
                token = _token(value)
                if token not in table:
                    return finish(ir.VERDICT_UNMONITORED, premise_id=name, reason="Observation outside premise table")
                if not table[token]:
                    failed = name
                    break
            if failed:
                return finish(ir.VERDICT_REFUTED, premise_id=failed, t_refuted=t,
                              prefix=vals[:t + 1], trace_source=source_name)
    if len(primary_rows) < run.horizon_T + 1:
        return finish(ir.VERDICT_UNMONITORED, reason="Incomplete observation prefix")
    return finish(ir.VERDICT_UNDECIDED, prefix=observed[0][1])


def evaluate_target_c_monitor(bundle: PrcBundle, *, verify_lean: bool = False,
                              repo_root: Path | None = None) -> dict[str, Any]:
    """Evaluate one named monitor using the same observation rule on both traces."""
    checked = run = None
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
            run = b._decl(bundle, RunMonitorDecl, "monitor_id", "run_id")
            if run is None:
                result = _result(ir.VERDICT_UNMONITORED, reason="A run_monitor must be selected")
            else:
                result = _monitor(bundle, run, verify_lean, repo_root)
    except (ir.PrcCompileError, b._Reject) as exc:
        result = _result(exc.code if isinstance(exc, ir.PrcCompileError) else exc.verdict, reason=str(exc))
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        result = _result("INVALID_INPUT", reason=str(exc))
    return {**b._with_taint(result, checked, run), "overall_certification": ANTI_GREEN_LIGHT_CERTIFICATION}
