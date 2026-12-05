"""Live situational judgment engine over compiled Chinese `SemExpr` (`PRC8`).

Pure Python 3.11+ standard library, `-B -O`-safe (zero `assert`, zero `float`
literals). Evaluates compiled Chinese semantic expressions directly against
arbitrary `Situation` / `SituationBinding` worlds, returning `HOLD_WITHIN_WINDOW`,
`REFUTED` (with explicit witness), `UNDECIDED` (with missing premises), or
`FIREWALL_BLOCKED` — always tagged `NEVER_CERTIFIED_BY_FINITE_LOGS`.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum
from fractions import Fraction
from typing import Any

from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    Taint,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from .embodied_verbs import EMBODIED_VERBS, get_verb_spec
from .situation import Situation, SituationBinding, WorldState, apply_embodied_verb


class VerdictKind(str, Enum):
    """Four-valued finite-window situational judgment verdict."""

    HOLD_WITHIN_WINDOW = "HOLD_WITHIN_WINDOW"
    REFUTED = "REFUTED"
    UNDECIDED = "UNDECIDED"
    FIREWALL_BLOCKED = "FIREWALL_BLOCKED"


@dataclass(frozen=True, slots=True)
class SituationalJudgment:
    """Result of evaluating a Chinese semantic expression against a situation."""

    verdict: VerdictKind
    reasons: tuple[str, ...]
    witness: dict[str, Any] | None = None
    missing_premises: tuple[str, ...] = ()
    firewall_flags: tuple[str, ...] = ()
    expr_kind: str = ""
    overall_certification: str = OVERALL_CERTIFICATION


def _unwrap_compiled_expr(text_or_expr: str | Any, *, context_school: str | None) -> Any:
    if isinstance(text_or_expr, str):
        from .parser import compile_chinese_sentence

        compiled = compile_chinese_sentence(text_or_expr, context_school=context_school)
        if getattr(compiled, "ok", True) is False:
            diags = getattr(compiled, "diagnostics", ()) or ()
            for d in diags:
                code = getattr(d, "code", "")
                msg = getattr(d, "message", "")
                if str(code).startswith(("E-FW2", "E-READ", "E-EMPTY")):
                    raise FirewallError(str(code), str(msg))
            if diags:
                d0 = diags[0]
                raise FirewallError(str(getattr(d0, "code", "E-COMPILE")), str(getattr(d0, "message", "Compile error")))
            raise FirewallError("E-COMPILE", "Compilation failed")
        if hasattr(compiled, "expr"):
            return compiled.expr
        return compiled
    if hasattr(text_or_expr, "expr") and not hasattr(text_or_expr, "op") and not hasattr(text_or_expr, "kind"):
        return text_or_expr.expr
    return text_or_expr


def _collect_unmapped(expr: Any) -> tuple[str, ...]:
    """Recursively collect all `UNMAPPED_YET` glyph labels in `expr`."""
    found: list[str] = []

    def _walk(node: Any) -> None:
        if node is None:
            return
        op = _op_name(node)
        if op == "UNMAPPED_YET" or "UNMAPPED_YET" in _taint_names(node):
            md = _safe_meta(node)
            rd = _safe_roles(node)
            sym = str(md.get("glyph") or md.get("unmapped") or rd.get("symbol") or getattr(node, "label", "") or "unknown")
            if sym not in found:
                found.append(sym)
        for ch in _children(node):
            _walk(ch)
        for rv in _safe_roles(node).values():
            if hasattr(rv, "kind") or hasattr(rv, "op"):
                _walk(rv)

    _walk(expr)
    return tuple(found)


def _contains_op(expr: Any, target_op: str) -> bool:
    if _op_name(expr) == target_op:
        return True
    for ch in _children(expr):
        if _contains_op(ch, target_op):
            return True
    return False


def _op_name(expr: Any) -> str:
    op = getattr(expr, "op", None)
    if op is None:
        op = getattr(expr, "kind", None)
    if op is None:
        return "UNKNOWN"
    return op.name if hasattr(op, "name") else str(op)


def _children(expr: Any) -> tuple[Any, ...]:
    ch = getattr(expr, "children", None)
    if ch is None:
        ch = getattr(expr, "args", ())
    return tuple(ch) if ch else ()


def _taint_names(expr: Any) -> frozenset[str]:
    taint = getattr(expr, "taint", None)
    if taint is None:
        return frozenset()
    if hasattr(taint, "stratum"):
        names = [taint.stratum.name]
        if getattr(taint, "offers", None):
            names.append("S3_OFFER")
        return frozenset(names)
    return frozenset(t.name if hasattr(t, "name") else str(t) for t in taint)


def _stratum_name(expr: Any) -> str:
    taint = getattr(expr, "taint", None)
    if taint is not None and hasattr(taint, "stratum"):
        st = taint.stratum
        return st.name if hasattr(st, "name") else str(st)
    st = getattr(expr, "stratum", None)
    if st is None:
        return ""
    return st.name if hasattr(st, "name") else str(st)


def _node_label(val: Any) -> str:
    if val is None:
        return ""
    if isinstance(val, str):
        return val
    lbl = getattr(val, "label", None)
    if isinstance(lbl, str):
        return lbl
    return str(val)


def _safe_roles(expr: Any) -> dict[str, Any]:
    try:
        res = role_dict(expr)
        return dict(res) if isinstance(res, dict) else {}
    except Exception:
        raw = getattr(expr, "roles", ()) or ()
        return dict(raw) if isinstance(raw, (tuple, list)) else {}


def _safe_meta(expr: Any) -> dict[str, Any]:
    try:
        res = meta_dict(expr)
        return dict(res) if isinstance(res, dict) else {}
    except Exception:
        raw = getattr(expr, "meta", ()) or ()
        return dict(raw) if isinstance(raw, (tuple, list)) else {}


def _collect_text(expr: Any, *, depth: int = 3) -> str:
    parts: list[str] = []
    for attr in ("label", "surface_text", "surface", "text", "raw", "symbol", "head", "lemma"):
        val = getattr(expr, attr, None)
        if isinstance(val, str) and val:
            parts.append(val)
    for k, v in _safe_roles(expr).items():
        parts.append(str(k))
        lbl = _node_label(v)
        if lbl:
            parts.append(lbl)
    for k, v in _safe_meta(expr).items():
        if isinstance(v, str):
            parts.append(v)
        elif isinstance(v, (tuple, list)):
            parts.extend(str(item) for item in v)
    if depth > 0:
        for ch in _children(expr):
            sub = _collect_text(ch, depth=depth - 1)
            if sub:
                parts.append(sub)
    return " ".join(parts)


def _check_fw2(expr: Any) -> tuple[bool, tuple[str, ...]]:
    """Invoke `polarity_check_fw2` and normalize exception or value returns."""
    try:
        res = polarity_check_fw2(expr)
    except FirewallError as exc:
        return False, (str(exc) or "FIREWALL_2_VIOLATION",)
    if res is None or res is True:
        return True, ()
    if res is False:
        return False, ("FIREWALL_2_VIOLATION",)
    if hasattr(res, "ok") and not getattr(res, "ok"):
        flags = getattr(res, "flags", None) or getattr(res, "reasons", None)
        if isinstance(flags, (tuple, list)) and flags:
            return False, tuple(str(f) for f in flags)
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
    if isinstance(res, str) and res:
        return False, (res,)
    return True, ()


def _window_states(situation: Situation) -> tuple[WorldState, ...]:
    limit = max(1, situation.horizon)
    return situation.states[:limit]


def _find_quotient_blindness(states: tuple[WorldState, ...]) -> dict[str, Any] | None:
    for i, s1 in enumerate(states):
        for s2 in states[i + 1 :]:
            if s1.obs_signature == s2.obs_signature and s1.bottom_healthy != s2.bottom_healthy:
                return {
                    "kind": "quotient_blindness",
                    "s1": s1.state_id,
                    "s2": s2.state_id,
                    "obs_signature": s1.obs_signature,
                    "s1_bottom_healthy": s1.bottom_healthy,
                    "s2_bottom_healthy": s2.bottom_healthy,
                }
    return None


def _find_self_sealing(states: tuple[WorldState, ...]) -> dict[str, Any] | None:
    for state in states:
        if state.self_replay_only and not state.external_channels_open:
            return {
                "kind": "self_sealing_replay",
                "state_id": state.state_id,
                "self_replay_only": state.self_replay_only,
                "external_channels_open": state.external_channels_open,
                "obs_signature": state.obs_signature,
                "bottom_healthy": state.bottom_healthy,
            }
    return None


def _find_depletion(states: tuple[WorldState, ...]) -> dict[str, Any] | None:
    for state in states:
        if state.reserve < state.floor:
            return {
                "kind": "reserve_below_floor",
                "state_id": state.state_id,
                "reserve": str(state.reserve),
                "floor": str(state.floor),
                "inflow": str(state.inflow),
                "freedom_deg": state.freedom_deg,
            }
        if state.inflow <= Fraction(0, 1) and (not state.external_channels_open or not state.revocable):
            return {
                "kind": "coupled_inflow_exhausted",
                "state_id": state.state_id,
                "reserve": str(state.reserve),
                "floor": str(state.floor),
                "inflow": str(state.inflow),
                "external_channels_open": state.external_channels_open,
                "revocable": state.revocable,
            }
        if state.freedom_deg == 0:
            return {
                "kind": "freedom_collapsed",
                "state_id": state.state_id,
                "freedom_deg": 0,
                "revocable": state.revocable,
            }
        if not state.bottom_healthy:
            return {
                "kind": "bottom_unhealthy",
                "state_id": state.state_id,
                "obs_signature": state.obs_signature,
                "bottom_healthy": False,
            }
    return None


def _find_non_revocable(states: tuple[WorldState, ...]) -> dict[str, Any] | None:
    for state in states:
        if not state.revocable:
            return {
                "kind": "non_revocable",
                "state_id": state.state_id,
                "handles_held": sorted(state.handles_held),
                "freedom_deg": state.freedom_deg,
            }
    return None


def _matches_slot(candidate: str, filter_val: str | None, resolved_val: str | None) -> bool:
    if not filter_val:
        return True
    for term in (filter_val, resolved_val):
        if term and (term in candidate or candidate in term):
            return True
    return False


def _find_perspective_mismatch(
    states: tuple[WorldState, ...],
    *,
    viewer_filter: str | None = None,
    target_filter: str | None = None,
    binding: SituationBinding | None = None,
) -> tuple[dict[str, Any] | None, int]:
    resolved_viewer = binding.resolve_slot(viewer_filter) if (binding and viewer_filter) else None
    resolved_target = binding.resolve_slot(target_filter) if (binding and target_filter) else None
    checked_count = 0
    for state in states:
        for viewer, target, perceived_ok in state.perspectives:
            if not _matches_slot(viewer, viewer_filter, resolved_viewer):
                continue
            if not _matches_slot(target, target_filter, resolved_target):
                continue
            checked_count += 1
            if perceived_ok != state.bottom_healthy:
                return (
                    {
                        "kind": "perspective_divergence",
                        "state_id": state.state_id,
                        "viewer": viewer,
                        "target": target,
                        "perceived_ok": perceived_ok,
                        "actual_bottom_healthy": state.bottom_healthy,
                        "obs_signature": state.obs_signature,
                    },
                    checked_count,
                )
    return None, checked_count


def _find_role_failure(
    states: tuple[WorldState, ...],
    *,
    role_filter: str | None = None,
) -> tuple[dict[str, Any] | None, int]:
    checked_count = 0
    for state in states:
        for role_name, fulfilled in state.role_fulfillments:
            if role_filter and role_filter != role_name and role_filter not in role_name:
                continue
            checked_count += 1
            if not fulfilled:
                return (
                    {
                        "kind": "role_unfulfilled",
                        "state_id": state.state_id,
                        "role": role_name,
                        "fulfilled": False,
                        "bottom_healthy": state.bottom_healthy,
                    },
                    checked_count,
                )
    return None, checked_count


def _extract_verbs(expr: Any, text: str) -> list[tuple[str, str]]:
    """Extract ordered positive (verb_glyph, target_hint) pairs, skipping `NOT`-negated subtrees."""
    if _op_name(expr) == "NOT":
        return []
    roles = _safe_roles(expr)
    meta = _safe_meta(expr)
    extracted: list[tuple[str, str]] = []

    verb = meta.get("verb") or _node_label(roles.get("verb") or roles.get("action"))
    target = _node_label(roles.get("target") or roles.get("object") or roles.get("patient"))
    if isinstance(verb, str) and verb in EMBODIED_VERBS:
        extracted.append((verb, target))
    elif isinstance(getattr(expr, "label", None), str) and expr.label in EMBODIED_VERBS:
        extracted.append((expr.label, target))

    for child in _children(expr):
        child_op = _op_name(child)
        if child_op == "NOT":
            continue
        if child_op in ("VERB_ACTION", "OBSERVE", "DO_INTERVENE", "AND", "PRED"):
            extracted.extend(_extract_verbs(child, _collect_text(child, depth=1)))

    if not extracted and not _contains_op(expr, "NOT"):
        for idx, ch in enumerate(text):
            if ch in EMBODIED_VERBS:
                hint = target
                tail = text[idx + 1 : idx + 5]
                for cand in ("退路", "外源", "源", "果", "表", "底"):
                    if cand in tail:
                        hint = cand
                        break
                extracted.append((ch, hint))
    return extracted


def _simulate_verbs_on_state(
    initial: WorldState,
    verbs: list[tuple[str, str]],
    binding: SituationBinding,
) -> tuple[WorldState, list[dict[str, Any]]]:
    cur = initial
    trace: list[dict[str, Any]] = []
    for verb, target_hint in verbs:
        tgt = target_hint or binding.active_target
        nxt = apply_embodied_verb(cur, verb, binding.active_agent, tgt)
        trace.append({
            "verb": verb,
            "target": tgt,
            "freedom_before": cur.freedom_deg,
            "freedom_after": nxt.freedom_deg,
            "inflow_before": str(cur.inflow),
            "inflow_after": str(nxt.inflow),
            "revocable_after": nxt.revocable,
            "external_open_after": nxt.external_channels_open,
        })
        cur = nxt
    return cur, trace


def _required_observables(text: str, roles: dict[str, Any], meta: dict[str, Any]) -> tuple[str, ...]:
    compact = text.replace(" ", "")
    req: list[str] = []
    if any(tok in text or tok in compact for tok in ("表", "以小概全", "概全", "surface", "kpi", "指标", "旧绩")):
        req.append("surface")
    if any(tok in text or tok in compact for tok in ("底", "实", "本", "根", "bottom", "healthy", "以小概全", "概全", "表里", "表同底同")):
        req.append("bottom")
    if any(tok in text or tok in compact for tok in ("外察", "外源", "不外察", "external")):
        req.append("external")
    if any(tok in text or tok in compact for tok in ("源", "储", "枯", "竭", "盈", "reserve", "inflow", "floor")):
        req.append("reserve")
        req.append("inflow")
    if any(tok in text or tok in compact for tok in ("自校", "自盲", "旧绩", "self_replay")):
        req.append("self")
    explicit = roles.get("observables") or meta.get("observables")
    if isinstance(explicit, (tuple, list)):
        for item in explicit:
            req.append(str(item))
    dedup: list[str] = []
    for item in req:
        if item not in dedup:
            dedup.append(item)
    return tuple(dedup)


def _missing_observables_for(
    required: tuple[str, ...],
    situation: Situation,
    binding: SituationBinding,
) -> tuple[str, ...]:
    missing: list[str] = []
    for obs in required:
        if not binding.has_observable(obs, situation):
            missing.append(obs)
    return tuple(missing)


def _check_consequent_on_state(
    consequent: Any,
    sim_state: WorldState,
    initial_state: WorldState,
    situation: Situation,
    binding: SituationBinding,
) -> tuple[bool, str, dict[str, Any] | None]:
    text = _collect_text(consequent)
    compact = text.replace(" ", "")
    roles = _safe_roles(consequent)
    meta = _safe_meta(consequent)

    if any(tok in text or tok in compact for tok in ("可撤", "revocable", "留退路", "可退")):
        ok = sim_state.revocable and sim_state.freedom_deg > 0
        return ok, ("simulated_state_revocable" if ok else "simulated_state_locked"), {
            "revocable": sim_state.revocable,
            "freedom_deg": sim_state.freedom_deg,
            "handles_held": sorted(sim_state.handles_held),
        }

    if any(tok in text or tok in compact for tok in ("愈盈", "不竭", "永续", "constant_growth", "surplus")):
        ok = (
            sim_state.inflow > Fraction(0, 1)
            and sim_state.inflow >= initial_state.inflow
            and sim_state.freedom_deg >= initial_state.freedom_deg
            and sim_state.external_channels_open
        )
        return ok, ("inflow_and_freedom_preserved" if ok else "depletion_refutes_surplus"), {
            "inflow_before": str(initial_state.inflow),
            "inflow_after": str(sim_state.inflow),
            "freedom_before": initial_state.freedom_deg,
            "freedom_after": sim_state.freedom_deg,
            "external_channels_open": sim_state.external_channels_open,
        }

    if any(tok in text or tok in compact for tok in ("必竭", "愈抓愈枯", "愈枯", "枯", "竭", "自盲", "锁死", "collapse", "deplete")):
        depleting = (
            sim_state.inflow <= Fraction(0, 1)
            or sim_state.freedom_deg < initial_state.freedom_deg
            or not sim_state.revocable
            or not sim_state.external_channels_open
            or sim_state.reserve < sim_state.floor
        )
        return depleting, ("causal_depletion_confirmed" if depleting else "no_depletion_observed"), {
            "inflow_after": str(sim_state.inflow),
            "freedom_before": initial_state.freedom_deg,
            "freedom_after": sim_state.freedom_deg,
            "revocable_after": sim_state.revocable,
            "external_channels_open_after": sim_state.external_channels_open,
        }

    if any(tok in text or tok in compact for tok in ("不足为据", "不为足据", "不可据", "不足")):
        surf_res = _eval_surface_only_pattern(situation, binding, "IMPLIES_SURFACE_ONLY")
        if surf_res.verdict == VerdictKind.UNDECIDED:
            return False, "surface_only_bottom_missing", surf_res.witness
        if surf_res.verdict == VerdictKind.REFUTED:
            return True, "surface_only_inadequacy_confirmed", surf_res.witness
        return False, "bottom_healthy_surface_consistent", surf_res.witness

    # General fallback: evaluate consequent inside a simulated single-state situation
    sim_sit = replace(situation, states=(sim_state,), transitions=())
    res = _eval_node(consequent, sim_sit, binding)
    if res.verdict == VerdictKind.HOLD_WITHIN_WINDOW:
        return True, "consequent_holds_on_simulated_state", res.witness
    return False, f"consequent_verdict:{res.verdict.value}", res.witness


def _eval_surface_only_pattern(
    situation: Situation,
    binding: SituationBinding,
    op_name: str,
) -> SituationalJudgment:
    states = _window_states(situation)
    if not binding.has_observable("surface", situation):
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("surface_observable_missing",),
            missing_premises=("missing_observable:surface",),
            expr_kind=op_name,
        )
    if not binding.has_observable("bottom", situation):
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("surface_present_but_bottom_observable_missing",),
            missing_premises=("missing_observable:bottom",),
            witness={"surface_signatures": [s.obs_signature for s in states]},
            expr_kind=op_name,
        )
    qb = _find_quotient_blindness(states)
    if qb is not None:
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=("surface_only_adequacy_refuted_by_quotient_blindness",),
            witness=qb,
            expr_kind=op_name,
        )
    dep = _find_depletion(states)
    if dep is not None and not states[0].bottom_healthy or any(not s.bottom_healthy for s in states):
        bad = next(s for s in states if not s.bottom_healthy)
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=("surface_only_adequacy_refuted_by_unhealthy_bottom",),
            witness={
                "kind": "surface_masks_bottom_failure",
                "state_id": bad.state_id,
                "obs_signature": bad.obs_signature,
                "bottom_healthy": bad.bottom_healthy,
            },
            expr_kind=op_name,
        )
    return SituationalJudgment(
        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
        reasons=("surface_and_bottom_consistent_within_window",),
        expr_kind=op_name,
    )


def _eval_atom_or_clause(
    expr: Any,
    situation: Situation,
    binding: SituationBinding,
) -> SituationalJudgment:
    op_name = _op_name(expr)
    taints = _taint_names(expr)
    roles = _safe_roles(expr)
    meta = _safe_meta(expr)
    text = _collect_text(expr)
    states = _window_states(situation)

    if op_name == "UNMAPPED_YET" or "UNMAPPED_YET" in taints:
        sym = str(roles.get("symbol") or roles.get("token") or meta.get("unmapped") or text or "unknown_symbol")
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("unmapped_yet_symbol_preserved_rule2",),
            missing_premises=(f"unmapped_yet:{sym}",),
            expr_kind=op_name,
        )

    # Surface-only observation (`仅指其表而不察其底`)
    if (
        meta.get("pattern") == "surface_only"
        or ("指" in text and "表" in text and ("不察" in text or "底" in text))
        or "surface_only" in text
    ):
        return _eval_surface_only_pattern(situation, binding, op_name)

    req_obs = _required_observables(text, roles, meta)
    missing_obs = _missing_observables_for(req_obs, situation, binding)
    if missing_obs:
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("required_observable_missing",),
            missing_premises=tuple(f"missing_observable:{o}" for o in missing_obs),
            expr_kind=op_name,
        )

    # Quotient blindness / over-generalization (`以小概全`, `表同底同`)
    compact = text.replace(" ", "")
    if (
        meta.get("pattern") == "quotient_blindness"
        or any(tok in text or tok in compact for tok in ("以小概全", "概全", "表同底同", "quotient", "同盲", "表里如一"))
    ):
        if not binding.has_observable("bottom", situation):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("bottom_observable_missing_for_quotient_check",),
                missing_premises=("missing_observable:bottom",),
                expr_kind=op_name,
            )
        qb = _find_quotient_blindness(states)
        if qb is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("quotient_blindness_witness_found",),
                witness=qb,
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("no_quotient_blindness_within_window",),
            expr_kind=op_name,
        )

    # Causative / embodied intervention sequence inside a single clause (e.g., `强抓其果而断其源，愈抓愈枯`)
    verbs = _extract_verbs(expr, text)
    if verbs and any(tok in text for tok in ("愈", "必竭", "愈枯", "愈盈", "枯", "竭")):
        s0 = situation.initial_state()
        sim_state, trace = _simulate_verbs_on_state(s0, verbs, binding)
        ok, reason, w_detail = _check_consequent_on_state(expr, sim_state, s0, situation, binding)
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
            reasons=(reason,),
            witness={"simulation_trace": trace, **(w_detail or {})},
            expr_kind=op_name,
        )

    # Self-sealing / external channel checks
    if any(tok in text for tok in ("自校", "自盲", "外察", "self_sealing", "external_channels")):
        ss = _find_self_sealing(states)
        if any(tok in text for tok in ("不自盲", "外察", "外通", "非自校")):
            if ss is not None:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("self_sealing_stale_replay_detected",),
                    witness=ss,
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                reasons=("external_channels_open_no_self_sealing",),
                expr_kind=op_name,
            )
        if ss is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("self_sealing_pathology_active",),
                witness=ss,
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("no_self_sealing_within_window",),
            expr_kind=op_name,
        )

    # Revocability / fallback path checks (`可撤`, `留退路`)
    if any(tok in text for tok in ("可撤", "退路", "revocable", "留路")):
        nr = _find_non_revocable(states)
        if nr is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("non_revocable_state_witness",),
                witness=nr,
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("all_states_revocable_within_window",),
            expr_kind=op_name,
        )

    # Reserve / inflow / depletion checks
    if any(tok in text for tok in ("不竭", "源足", "持续", "健康", "底稳", "viable", "sustainable", "healthy")):
        dep = _find_depletion(states)
        if dep is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("viability_or_reserve_refuted",),
                witness=dep,
                expr_kind=op_name,
            )
        ss = _find_self_sealing(states)
        if ss is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("self_sealing_refutes_sustainability",),
                witness=ss,
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("viable_within_window",),
            expr_kind=op_name,
        )

    # Direct single-verb intervention evaluation
    if verbs:
        s0 = situation.initial_state()
        sim_state, trace = _simulate_verbs_on_state(s0, verbs, binding)
        viable = sim_state.is_viable()
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if viable else VerdictKind.REFUTED,
            reasons=("embodied_verb_remains_viable" if viable else "embodied_verb_causes_loss_of_viability",),
            witness={"simulation_trace": trace, "state_after": sim_state.state_id},
            expr_kind=op_name,
        )

    # Generic fallback over situation health + quotient check
    qb = _find_quotient_blindness(states) if binding.has_observable("bottom", situation) else None
    if qb is not None:
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=("quotient_blindness_detected",),
            witness=qb,
            expr_kind=op_name,
        )
    dep = _find_depletion(states)
    if dep is not None:
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=("situational_depletion_or_collapse",),
            witness=dep,
            expr_kind=op_name,
        )
    return SituationalJudgment(
        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
        reasons=("states_consistent_within_window",),
        expr_kind=op_name,
    )


def _eval_node(
    expr: Any,
    situation: Situation,
    binding: SituationBinding,
) -> SituationalJudgment:
    op_name = _op_name(expr)
    children = _children(expr)
    roles = _safe_roles(expr)
    meta = _safe_meta(expr)
    text = _collect_text(expr)
    states = _window_states(situation)

    if op_name == "UNMAPPED_YET" or "UNMAPPED_YET" in _taint_names(expr):
        return _eval_atom_or_clause(expr, situation, binding)

    if op_name == "FW2_OFFER":
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("normative_s3_offer_not_decided_by_finite_dynamics",),
            missing_premises=("normative_s3_independent_of_dynamics",),
            expr_kind=op_name,
        )

    if op_name == "META_QUOTE":
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("isolated_reading_u_not_empirical_claim",),
            missing_premises=("isolated_reading_u",),
            expr_kind=op_name,
        )

    if op_name == "QUOTIENT":
        if not binding.has_observable("surface", situation):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("surface_observable_missing_for_quotient_check",),
                missing_premises=("missing_observable:surface",),
                expr_kind=op_name,
            )
        if not binding.has_observable("bottom", situation):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("bottom_observable_missing_for_quotient_check",),
                missing_premises=("missing_observable:bottom",),
                expr_kind=op_name,
            )
        qb = _find_quotient_blindness(states)
        if qb is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("quotient_blindness_witness_found",),
                witness=qb,
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("quotient_exact_within_window",),
            expr_kind=op_name,
        )

    if op_name == "DO_INTERVENE":
        effect_node = roles.get("effect") or (children[2] if len(children) >= 3 else None)
        verbs = _extract_verbs(expr, text)
        if verbs and effect_node is not None:
            s0 = situation.initial_state()
            sim_state, trace = _simulate_verbs_on_state(s0, verbs, binding)
            ok, reason, detail = _check_consequent_on_state(effect_node, sim_state, s0, situation, binding)
            return SituationalJudgment(
                verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
                reasons=(reason,),
                witness={"simulation_trace": trace, **(detail or {})},
                expr_kind=op_name,
            )
        return _eval_atom_or_clause(expr, situation, binding)

    if op_name == "PERSPECTIVE":
        if not binding.has_observable("bottom", situation):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("bottom_observable_missing_for_perspective_check",),
                missing_premises=("missing_observable:bottom",),
                expr_kind=op_name,
            )
        viewer = _node_label(roles.get("viewer") or roles.get("agent")) or meta.get("viewer")
        target = _node_label(roles.get("target") or roles.get("object")) or meta.get("target")
        mismatch, count = _find_perspective_mismatch(
            states,
            viewer_filter=str(viewer) if viewer else None,
            target_filter=str(target) if target else None,
            binding=binding,
        )
        if mismatch is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("perspective_diverges_from_bottom_ground_truth",),
                witness=mismatch,
                expr_kind=op_name,
            )
        if count == 0:
            qb = _find_quotient_blindness(states)
            if qb is not None:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("perspective_grounded_in_quotient_blind_surface",),
                    witness=qb,
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("no_matching_perspective_record_in_situation",),
                missing_premises=("perspective_observation",),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("perspectives_aligned_with_ground_truth_within_window",),
            expr_kind=op_name,
        )

    if op_name == "UNFOLD":
        role_target = _node_label(
            roles.get("role_norm") or roles.get("role") or roles.get("noun") or roles.get("subject") or roles.get("target")
        )
        if not role_target:
            for ch_cand in ("君", "臣", "父", "子", "民", "护轨", "外察", "守底"):
                if ch_cand in text:
                    role_target = ch_cand
                    break
        failure, count = _find_role_failure(
            states,
            role_filter=str(role_target) if role_target else None,
        )
        if failure is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("role_fulfillment_failed_in_situation",),
                witness=failure,
                expr_kind=op_name,
            )
        if count == 0:
            missing_name = str(role_target) if role_target else "unspecified_role"
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("role_fulfillment_not_observed",),
                missing_premises=(f"role_fulfillment:{missing_name}",),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("role_fulfillments_satisfied_within_window",),
            expr_kind=op_name,
        )

    if op_name == "AND":
        if not children:
            return _eval_atom_or_clause(expr, situation, binding)
        child_results = [_eval_node(ch, situation, binding) for ch in children]
        for res in child_results:
            if res.verdict == VerdictKind.FIREWALL_BLOCKED:
                return res
        refuted = [res for res in child_results if res.verdict == VerdictKind.REFUTED]
        if refuted:
            reasons = tuple(r for res in refuted for r in res.reasons)
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=reasons,
                witness=refuted[0].witness,
                expr_kind=op_name,
            )
        undecided = [res for res in child_results if res.verdict == VerdictKind.UNDECIDED]
        if undecided:
            missing = tuple(m for res in undecided for m in res.missing_premises)
            reasons = tuple(r for res in undecided for r in res.reasons)
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=reasons,
                missing_premises=missing,
                expr_kind=op_name,
            )
        reasons = tuple(r for res in child_results for r in res.reasons)
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=reasons or ("all_conjuncts_hold_within_window",),
            expr_kind=op_name,
        )

    if op_name == "OR":
        if not children:
            return _eval_atom_or_clause(expr, situation, binding)
        child_results = [_eval_node(ch, situation, binding) for ch in children]
        for res in child_results:
            if res.verdict == VerdictKind.FIREWALL_BLOCKED:
                return res
        for res in child_results:
            if res.verdict == VerdictKind.HOLD_WITHIN_WINDOW:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=res.reasons,
                    witness=res.witness,
                    expr_kind=op_name,
                )
        undecided = [res for res in child_results if res.verdict == VerdictKind.UNDECIDED]
        if undecided:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=tuple(r for res in undecided for r in res.reasons),
                missing_premises=tuple(m for res in undecided for m in res.missing_premises),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=tuple(r for res in child_results for r in res.reasons),
            witness=child_results[0].witness if child_results else None,
            expr_kind=op_name,
        )

    if op_name == "NOT":
        if not children:
            return _eval_atom_or_clause(expr, situation, binding)
        sub = _eval_node(children[0], situation, binding)
        if sub.verdict in (VerdictKind.FIREWALL_BLOCKED, VerdictKind.UNDECIDED):
            return replace(sub, expr_kind=op_name)
        if sub.verdict == VerdictKind.HOLD_WITHIN_WINDOW:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("negated_claim_holds_so_negation_refuted", *sub.reasons),
                witness=sub.witness,
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("negation_holds_because_inner_claim_refuted", *sub.reasons),
            witness=sub.witness,
            expr_kind=op_name,
        )

    if op_name == "IMPLIES":
        if len(children) < 2:
            return _eval_atom_or_clause(expr, situation, binding)
        ante, cons = children[0], children[1]
        ante_text = _collect_text(ante)
        ante_verbs = _extract_verbs(ante, ante_text)
        if ante_verbs:
            s0 = situation.initial_state()
            sim_state, trace = _simulate_verbs_on_state(s0, ante_verbs, binding)
            ok, reason, detail = _check_consequent_on_state(cons, sim_state, s0, situation, binding)
            if reason == "surface_only_bottom_missing":
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=(reason,),
                    missing_premises=("missing_observable:bottom",),
                    witness={"simulation_trace": trace, **(detail or {})},
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
                reasons=(reason,),
                witness={"simulation_trace": trace, **(detail or {})},
                expr_kind=op_name,
            )

        ante_res = _eval_node(ante, situation, binding)
        if ante_res.verdict == VerdictKind.FIREWALL_BLOCKED:
            return ante_res
        if ante_res.verdict == VerdictKind.REFUTED:
            return SituationalJudgment(
                verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                reasons=("implication_vacuously_holds_antecedent_refuted", *ante_res.reasons),
                witness=ante_res.witness,
                expr_kind=op_name,
            )
        cons_res = _eval_node(cons, situation, binding)
        if cons_res.verdict == VerdictKind.FIREWALL_BLOCKED:
            return cons_res
        if ante_res.verdict == VerdictKind.UNDECIDED:
            if cons_res.verdict == VerdictKind.HOLD_WITHIN_WINDOW:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=cons_res.reasons,
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("antecedent_undecided", *ante_res.reasons),
                missing_premises=ante_res.missing_premises + cons_res.missing_premises,
                expr_kind=op_name,
            )
        return replace(cons_res, expr_kind=op_name)

    if op_name == "QUANT":
        if not children:
            return _eval_atom_or_clause(expr, situation, binding)
        q_kind = str(roles.get("quantifier") or meta.get("quantifier") or "").lower()
        is_exists = q_kind in {"exists", "exist", "有", "或"} or ("exists" in text and "forall" not in text)
        is_neg_univ = q_kind in {"none", "no", "无", "莫"} or any(tok in text for tok in ("无一", "皆非"))
        body = children[0]

        per_state: list[SituationalJudgment] = []
        for state in states:
            single_sit = replace(situation, states=(state,), transitions=())
            res = _eval_node(body, single_sit, binding)
            if res.verdict == VerdictKind.FIREWALL_BLOCKED:
                return res
            per_state.append(res)

        if is_exists:
            for state, res in zip(states, per_state):
                if res.verdict == VerdictKind.HOLD_WITHIN_WINDOW:
                    return SituationalJudgment(
                        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                        reasons=("existential_witness_in_state", *res.reasons),
                        witness={"state_id": state.state_id, **(res.witness or {})},
                        expr_kind=op_name,
                    )
            undec = [res for res in per_state if res.verdict == VerdictKind.UNDECIDED]
            if undec:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=undec[0].reasons,
                    missing_premises=tuple(m for r in undec for m in r.missing_premises),
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("no_state_satisfies_existential",),
                witness={"checked_states": [s.state_id for s in states]},
                expr_kind=op_name,
            )

        # Universal or negated-universal
        for state, res in zip(states, per_state):
            failing = (res.verdict == VerdictKind.HOLD_WITHIN_WINDOW) if is_neg_univ else (res.verdict == VerdictKind.REFUTED)
            if failing:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("universal_counterexample_state", *res.reasons),
                    witness={"state_id": state.state_id, **(res.witness or {})},
                    expr_kind=op_name,
                )
        undec = [res for res in per_state if res.verdict == VerdictKind.UNDECIDED]
        if undec:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=undec[0].reasons,
                missing_premises=tuple(m for r in undec for m in r.missing_premises),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("universal_holds_across_all_window_states",),
            expr_kind=op_name,
        )

    if op_name in ("DEF_EQ", "IFF"):
        if len(children) < 2:
            return _eval_atom_or_clause(expr, situation, binding)
        left, right = children[0], children[1]
        for state in states:
            single_sit = replace(situation, states=(state,), transitions=())
            l_res = _eval_node(left, single_sit, binding)
            r_res = _eval_node(right, single_sit, binding)
            if l_res.verdict == VerdictKind.FIREWALL_BLOCKED:
                return l_res
            if r_res.verdict == VerdictKind.FIREWALL_BLOCKED:
                return r_res
            if l_res.verdict == VerdictKind.UNDECIDED or r_res.verdict == VerdictKind.UNDECIDED:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=("def_eq_undecided_in_state",),
                    missing_premises=l_res.missing_premises + r_res.missing_premises,
                    expr_kind=op_name,
                )
            if l_res.verdict != r_res.verdict:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("def_eq_separated_by_state",),
                    witness={
                        "kind": "def_eq_mismatch",
                        "state_id": state.state_id,
                        "left_verdict": l_res.verdict.value,
                        "right_verdict": r_res.verdict.value,
                    },
                    expr_kind=op_name,
                )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("def_eq_agrees_within_window",),
            expr_kind=op_name,
        )

    if op_name == "FIXPOINT":
        if not children:
            return _eval_atom_or_clause(expr, situation, binding)
        fp_kind = str(meta.get("fixpoint_kind") or meta.get("redup_mode") or "greatest").lower()
        body = children[0]
        per_state = [
            _eval_node(body, replace(situation, states=(state,), transitions=()), binding)
            for state in states
        ]
        for res in per_state:
            if res.verdict == VerdictKind.FIREWALL_BLOCKED:
                return res
        if fp_kind in ("least", "lfp"):
            for state, res in zip(states, per_state):
                if res.verdict == VerdictKind.HOLD_WITHIN_WINDOW:
                    return SituationalJudgment(
                        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                        reasons=("least_fixpoint_witness_reached", *res.reasons),
                        witness={"state_id": state.state_id, **(res.witness or {})},
                        expr_kind=op_name,
                    )
            undec = [r for r in per_state if r.verdict == VerdictKind.UNDECIDED]
            if undec:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=undec[0].reasons,
                    missing_premises=tuple(m for r in undec for m in r.missing_premises),
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("least_fixpoint_unreachable_in_window",),
                witness={"checked_states": [s.state_id for s in states]},
                expr_kind=op_name,
            )
        for state, res in zip(states, per_state):
            if res.verdict == VerdictKind.REFUTED:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("greatest_fixpoint_invariant_refuted", *res.reasons),
                    witness={"state_id": state.state_id, **(res.witness or {})},
                    expr_kind=op_name,
                )
        undec = [r for r in per_state if r.verdict == VerdictKind.UNDECIDED]
        if undec:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=undec[0].reasons,
                missing_premises=tuple(m for r in undec for m in r.missing_premises),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("greatest_fixpoint_invariant_holds_within_window",),
            expr_kind=op_name,
        )

    if op_name == "FW1_WINDOW":
        if meta.get("claims_eternal") or meta.get("eternal") or roles.get("eternal"):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("fw1_finite_logs_cannot_certify_eternal",),
                missing_premises=("infinite_horizon_unverifiable_from_finite_logs",),
                expr_kind=op_name,
            )
        if not children:
            return _eval_atom_or_clause(expr, situation, binding)
        windowed_sit = replace(situation, states=states)
        inner = _eval_node(children[0], windowed_sit, binding)
        return replace(
            inner,
            reasons=("fw1_bounded_window_checked", *inner.reasons),
            expr_kind=op_name,
        )

    return _eval_atom_or_clause(expr, situation, binding)


def judge_sentence_in_situation(
    text_or_expr: str | SemExpr,
    situation: Situation,
    binding: SituationBinding,
    *,
    context_school: str | None = None,
) -> SituationalJudgment:
    """Compile (if str) and evaluate a Chinese sentence in a concrete `Situation`."""
    try:
        expr = _unwrap_compiled_expr(text_or_expr, context_school=context_school)
    except FirewallError as exc:
        return SituationalJudgment(
            verdict=VerdictKind.FIREWALL_BLOCKED,
            reasons=(str(exc) or "FIREWALL_BLOCKED_AT_COMPILE",),
            firewall_flags=(str(exc) or "FIREWALL_BLOCKED",),
            expr_kind="COMPILE",
            overall_certification=OVERALL_CERTIFICATION,
        )

    op_name = _op_name(expr)
    fw_ok, fw_flags = _check_fw2(expr)
    if not fw_ok:
        return SituationalJudgment(
            verdict=VerdictKind.FIREWALL_BLOCKED,
            reasons=("firewall_2_dynamics_cannot_entail_normative",),
            firewall_flags=fw_flags,
            expr_kind=op_name,
            overall_certification=OVERALL_CERTIFICATION,
        )

    unmapped = _collect_unmapped(expr)
    if unmapped:
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("unmapped_yet_symbol_preserved_rule2",),
            missing_premises=tuple(f"unmapped_yet:{g}" for g in unmapped),
            expr_kind=op_name,
            overall_certification=OVERALL_CERTIFICATION,
        )

    result = _eval_node(expr, situation, binding)
    return replace(result, overall_certification=OVERALL_CERTIFICATION)


def compare_verb_interventions(
    situation: Situation,
    binding: SituationBinding,
    verbs: tuple[str, ...] = ("指", "拿", "抓", "放"),
) -> dict[str, Any]:
    """Compare embodied verb interventions on `situation`'s initial state."""
    s0 = situation.initial_state()
    interventions: dict[str, Any] = {}
    for verb in verbs:
        spec = get_verb_spec(verb)
        s1 = apply_embodied_verb(s0, verb, binding.active_agent, binding.active_target)
        axis_name = spec.axis.name if hasattr(spec.axis, "name") else str(spec.axis)
        interventions[verb] = {
            "axis": axis_name,
            "freedom_before": s0.freedom_deg,
            "freedom_after": s1.freedom_deg,
            "freedom_delta": s1.freedom_deg - s0.freedom_deg,
            "inflow_before": s0.inflow,
            "inflow_after": s1.inflow,
            "inflow_delta": s1.inflow - s0.inflow,
            "reserve_before": s0.reserve,
            "reserve_after": s1.reserve,
            "reserve_delta": s1.reserve - s0.reserve,
            "handles_before": tuple(sorted(s0.handles_held)),
            "handles_after": tuple(sorted(s1.handles_held)),
            "handles_added": tuple(sorted(s1.handles_held - s0.handles_held)),
            "handles_removed": tuple(sorted(s0.handles_held - s1.handles_held)),
            "revocable_before": s0.revocable,
            "revocable_after": s1.revocable,
            "external_channels_open_before": s0.external_channels_open,
            "external_channels_open_after": s1.external_channels_open,
            "viable_before": s0.is_viable(),
            "viable_after": s1.is_viable(),
        }
    return {
        "situation": situation.name,
        "domain": situation.domain,
        "initial_state": s0.state_id,
        "interventions": interventions,
        "overall_certification": OVERALL_CERTIFICATION,
    }


def ablate_sentence_premises(
    text_or_expr: str | SemExpr,
    situation: Situation,
    binding: SituationBinding,
    *,
    context_school: str | None = None,
) -> dict[str, Any]:
    """Drop top-level conjuncts and observables one at a time to classify essential vs redundant premises."""
    expr = _unwrap_compiled_expr(text_or_expr, context_school=context_school)
    baseline = judge_sentence_in_situation(expr, situation, binding, context_school=context_school)

    conjunct_ablations: list[dict[str, Any]] = []
    observable_ablations: list[dict[str, Any]] = []
    essential: list[str] = []
    redundant: list[str] = []

    children = _children(expr)
    if _op_name(expr) == "AND" and len(children) >= 2:
        for idx, dropped in enumerate(children):
            remaining = tuple(c for j, c in enumerate(children) if j != idx)
            ablated_expr = (
                remaining[0]
                if len(remaining) == 1
                else (
                    replace(expr, args=remaining)
                    if hasattr(expr, "args")
                    else replace(expr, children=remaining)
                )
            )
            sub_res = judge_sentence_in_situation(ablated_expr, situation, binding, context_school=context_school)
            is_ess = sub_res.verdict != baseline.verdict
            label = f"conjunct[{idx}]:{_op_name(dropped)}"
            if is_ess:
                essential.append(label)
            else:
                redundant.append(label)
            conjunct_ablations.append({
                "premise": label,
                "baseline_verdict": baseline.verdict.value,
                "ablated_verdict": sub_res.verdict.value,
                "classification": "essential" if is_ess else "redundant",
            })

    for obs in sorted(binding.available_observables):
        reduced_binding = replace(
            binding,
            available_observables=binding.available_observables - {obs},
        )
        sub_res = judge_sentence_in_situation(expr, situation, reduced_binding, context_school=context_school)
        is_ess = sub_res.verdict != baseline.verdict
        label = f"observable:{obs}"
        if is_ess:
            essential.append(label)
        else:
            redundant.append(label)
        observable_ablations.append({
            "observable": obs,
            "baseline_verdict": baseline.verdict.value,
            "ablated_verdict": sub_res.verdict.value,
            "classification": "essential" if is_ess else "redundant",
        })

    return {
        "situation": situation.name,
        "baseline_verdict": baseline.verdict.value,
        "baseline_reasons": baseline.reasons,
        "conjunct_ablations": conjunct_ablations,
        "observable_ablations": observable_ablations,
        "essential_premises": tuple(essential),
        "redundant_premises": tuple(redundant),
        "overall_certification": OVERALL_CERTIFICATION,
    }
