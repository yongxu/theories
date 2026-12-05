"""Zero-cheat compositional situational judgment engine over ``SemExpr`` (``PRC8 v2``).

Pure Python 3.11+ standard library; safe under ``python3 -B -O`` (zero
``assert`` statements, zero ``float`` literals).

Hard Zero-Cheat Invariant:
  - Never reconstructs or inspects surface text via string traversal.
  - Contains zero CJK characters in executable code; all symbol-to-state
    groundings come exclusively from ``SituationBinding`` (the Tarski
    interpretation map ``I``) and ``VerbRegistry``.
  - Evaluates compiled ``SemExpr`` trees strictly from ``OperatorKind`` AST
    structure, ``VerbSchema`` effects/preconditions, and ``RelationalState``
    graphs, returning ``HOLD_WITHIN_WINDOW``, ``REFUTED``, ``UNDECIDED``, or
    ``FIREWALL_BLOCKED`` tagged ``NEVER_CERTIFIED_BY_FINITE_LOGS``.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from enum import Enum
from typing import Any

from .algebra import (
    OVERALL_CERTIFICATION,
    FirewallError,
    OperatorKind,
    SemExpr,
    Stratum,
    meta_dict,
    polarity_check_fw2,
    role_dict,
)
from .lexicon import LEXICON, LexEntry
from .situation import (
    DEFAULT_COMPARE_VERBS,
    PredicateSpec,
    RelationalState,
    Situation,
    SituationBinding,
    apply_state_rules,
    apply_verb,
    build_role_env,
    check_preconditions,
    compare_values,
)
from .verb_schemas import (
    AddEdge,
    AllowTransitions,
    RemoveEdge,
    RestrictTransitions,
    SetAttr,
    SetView,
    VerbRegistry,
    VerbSchema,
    compile_verb_definition,
    default_verb_registry,
    get_verb_schema,
)

_SENTINEL = object()


class VerdictKind(str, Enum):
    """Four-valued finite-window situational judgment verdict."""

    HOLD_WITHIN_WINDOW = "HOLD_WITHIN_WINDOW"
    REFUTED = "REFUTED"
    UNDECIDED = "UNDECIDED"
    FIREWALL_BLOCKED = "FIREWALL_BLOCKED"


@dataclass(frozen=True, slots=True)
class SituationalJudgment:
    """Result of evaluating a semantic expression against a relational situation."""

    verdict: VerdictKind
    reasons: tuple[str, ...]
    witness: dict[str, Any] | None = None
    missing_premises: tuple[str, ...] = ()
    firewall_flags: tuple[str, ...] = ()
    expr_kind: str = ""
    overall_certification: str = OVERALL_CERTIFICATION


def _derive_binding_lexicon(
    binding: SituationBinding | None,
    *,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> dict[str, LexEntry] | None:
    """Build a temporary supplemental ``LexEntry`` map from ``binding`` without mutating ``LEXICON``."""
    derived: dict[str, LexEntry] = {}

    def _add(
        key: str,
        category: str,
        fiber: str,
        erlangen: str,
        sense: dict[str, Any],
    ) -> None:
        if not key or key in derived:
            return
        existing = LEXICON.get(key)
        if existing is not None and existing.category != "UNMAPPED_YET":
            return
        derived[key] = LexEntry(
            glyph=key,
            category=category,
            fiber=fiber,
            erlangen=erlangen,
            stratum=Stratum.S1,
            senses=(sense,),
        )

    if binding is not None:
        for dir_key, _delta in binding.direction_deltas:
            _add(
                dir_key,
                "CARRIER",
                "DirectionCarrier",
                "G1_PROJ",
                {"sense": "direction", "gloss": dir_key, "direction": dir_key},
            )
        for ent_key, _dst in binding.entity_map:
            _add(
                ent_key,
                "CARRIER",
                "DomainCarrier",
                "G0_LOGIC",
                {"sense": "bound_entity", "gloss": ent_key},
            )
        for pred_key, spec in binding.pred_map:
            if spec.kind == "quotient":
                _add(
                    pred_key,
                    "QUOTIENT",
                    "QuotientPred",
                    "G2_INV",
                    {"sense": "bound_quotient", "gloss": pred_key},
                )
            else:
                _add(
                    pred_key,
                    "PRED",
                    "PropertyAdj",
                    "G2_INV",
                    {"sense": "bound_pred", "gloss": pred_key},
                )
        for attr_key, _dst in binding.attr_map:
            _add(
                attr_key,
                "CARRIER",
                "DomainCarrier",
                "G1_PROJ",
                {"sense": "bound_attr", "gloss": attr_key},
            )
        for edge_key, _dst in binding.edge_map:
            _add(
                edge_key,
                "CARRIER",
                "DomainCarrier",
                "G1_PROJ",
                {"sense": "bound_edge", "gloss": edge_key},
            )

    if custom_lexicon:
        derived.update(custom_lexicon)

    return derived or None


def derive_binding_lexicon(
    binding: SituationBinding | None,
    *,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> dict[str, LexEntry] | None:
    """Public form of the binding-derived supplemental lexicon used by ``judge_sentence_in_situation``.

    Callers that compile a sentence separately from judging it (CLI, bridges)
    use this so both passes see the same glyph-to-entry map; ``LEXICON`` is
    never mutated and glyphs absent from ``binding`` stay ``UNMAPPED_YET``.
    """
    return _derive_binding_lexicon(binding, custom_lexicon=custom_lexicon)


def _unwrap_compiled_expr(
    text_or_expr: str | Any,
    *,
    context_school: str | None = None,
    registry: VerbRegistry | None = None,
    binding: SituationBinding | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> SemExpr:
    if isinstance(text_or_expr, str):
        from .parser import compile_chinese_sentence

        effective_lexicon = _derive_binding_lexicon(
            binding,
            custom_lexicon=custom_lexicon,
        )
        compiled = compile_chinese_sentence(
            text_or_expr,
            context_school=context_school,
            custom_lexicon=effective_lexicon,
            registry=registry,
        )
        if getattr(compiled, "ok", True) is False:
            diags = getattr(compiled, "diagnostics", ()) or ()
            for diag in diags:
                code = str(getattr(diag, "code", ""))
                msg = str(getattr(diag, "message", ""))
                if code.startswith(("E-FW2", "E-READ", "E-EMPTY")):
                    raise FirewallError(code, msg)
            if diags:
                first = diags[0]
                raise FirewallError(
                    str(getattr(first, "code", "E-COMPILE")),
                    str(getattr(first, "message", "Compilation failed")),
                )
            raise FirewallError("E-COMPILE", "Compilation failed")
        if getattr(compiled, "expr", None) is not None:
            return compiled.expr
        raise FirewallError("E-COMPILE", "Compilation produced no expression")
    if hasattr(text_or_expr, "expr") and not hasattr(text_or_expr, "kind"):
        inner = getattr(text_or_expr, "expr")
        if inner is not None:
            return inner
    return text_or_expr


def define_verb_from_chinese(
    text: str,
    registry: VerbRegistry | None = None,
    *,
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> tuple[VerbSchema, VerbRegistry]:
    """Compile a Chinese definitional (``DEF_EQ``) sentence into a ``VerbSchema``."""
    expr = _unwrap_compiled_expr(
        text,
        context_school=context_school,
        registry=registry,
        custom_lexicon=custom_lexicon,
    )
    ok_fw, flags = _check_fw2(expr)
    if not ok_fw:
        raise FirewallError("E-FW2-SMUGGLE", "; ".join(flags))
    return compile_verb_definition(expr, registry=registry)


def _check_fw2(expr: Any) -> tuple[bool, tuple[str, ...]]:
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


def _collect_unmapped(expr: SemExpr) -> tuple[str, ...]:
    """Collect all nested ``UNMAPPED_YET`` labels per Rule 2."""
    found: list[str] = []
    seen_ids: set[int] = set()

    def _walk(node: Any) -> None:
        if not isinstance(node, SemExpr):
            return
        nid = id(node)
        if nid in seen_ids:
            return
        seen_ids.add(nid)
        if node.kind is OperatorKind.UNMAPPED_YET:
            md = meta_dict(node)
            sym = str(md.get("glyph") or md.get("unmapped") or node.label or "unknown")
            if sym not in found:
                found.append(sym)
        for child in node.args:
            _walk(child)
        for _, role_val in node.roles:
            _walk(role_val)

    _walk(expr)
    return tuple(found)


def _window_states(situation: Situation) -> tuple[RelationalState, ...]:
    limit = max(1, situation.horizon)
    return situation.states[:limit]


def _resolve_entity_from_node(node: SemExpr, binding: SituationBinding) -> str:
    """Resolve an AST nominal/role node onto a state entity ID via ``binding``."""
    mapped = dict(binding.entity_map)
    if node.label in mapped:
        return mapped[node.label]
    if node.kind in (OperatorKind.RESTRICT, OperatorKind.REL):
        rd = role_dict(node)
        head = rd.get("head")
        if isinstance(head, SemExpr):
            return _resolve_entity_from_node(head, binding)
    if node.kind is OperatorKind.REIFY:
        rd = role_dict(node)
        body = rd.get("body")
        if isinstance(body, SemExpr):
            return _resolve_entity_from_node(body, binding)
    return binding.resolve_entity(node.label)


def _extract_direction_from_node(node: SemExpr, binding: SituationBinding) -> str | None:
    """Extract a directional label present in ``binding.direction_deltas`` from ``node``."""
    dir_keys = dict(binding.direction_deltas)
    if not dir_keys:
        return None
    if node.label in dir_keys:
        return node.label
    rd = role_dict(node)
    for role_key in ("direction", "means", "domain", "context", "modifier", "agent"):
        child = rd.get(role_key)
        if isinstance(child, SemExpr):
            found = _extract_direction_from_node(child, binding)
            if found is not None:
                return found
    for arg in node.args:
        if isinstance(arg, SemExpr):
            found = _extract_direction_from_node(arg, binding)
            if found is not None:
                return found
    return None


def _missing_obs_for_node(
    node: SemExpr,
    situation: Situation,
    binding: SituationBinding,
) -> tuple[str, ...]:
    """Determine missing observables for ``node`` purely from ``binding`` and ``meta``."""
    req: list[str] = []

    def _add(obs_name: str) -> None:
        if obs_name not in req:
            req.append(obs_name)

    for obs in binding.required_observables_for(node.label):
        _add(obs)

    md = meta_dict(node)
    explicit = md.get("observables")
    if isinstance(explicit, (tuple, list)):
        for item in explicit:
            _add(str(item))

    rd = role_dict(node)
    for role_key in ("target", "observed", "subject", "body", "head", "agent", "recipient", "prop"):
        child = rd.get(role_key)
        if isinstance(child, SemExpr):
            for obs in binding.required_observables_for(child.label):
                _add(obs)
            ent_lbl = _resolve_entity_from_node(child, binding)
            for obs in binding.required_observables_for(ent_lbl):
                _add(obs)

    if node.kind in (
        OperatorKind.PRED,
        OperatorKind.CARRIER,
        OperatorKind.REL,
        OperatorKind.RESTRICT,
        OperatorKind.OBSERVE,
        OperatorKind.VERB_ACTION,
        OperatorKind.DO_INTERVENE,
    ):
        for arg in node.args:
            if isinstance(arg, SemExpr) and arg.kind in (OperatorKind.CARRIER, OperatorKind.REL, OperatorKind.RESTRICT):
                for obs in binding.required_observables_for(arg.label):
                    _add(obs)
                ent_lbl = _resolve_entity_from_node(arg, binding)
                for obs in binding.required_observables_for(ent_lbl):
                    _add(obs)

    return tuple(obs for obs in req if not binding.has_observable(obs, situation))


def _find_quotient_blindness(
    states: tuple[RelationalState, ...],
    entity: str,
    obs_attr: str,
    ground_attr: str,
) -> dict[str, Any] | None:
    for i, s1 in enumerate(states):
        obs1 = s1.get_attr(entity, obs_attr, _SENTINEL)
        gnd1 = s1.get_attr(entity, ground_attr, _SENTINEL)
        if obs1 is _SENTINEL or gnd1 is _SENTINEL:
            continue
        for s2 in states[i + 1 :]:
            obs2 = s2.get_attr(entity, obs_attr, _SENTINEL)
            gnd2 = s2.get_attr(entity, ground_attr, _SENTINEL)
            if obs2 is _SENTINEL or gnd2 is _SENTINEL:
                continue
            if obs1 == obs2 and gnd1 != gnd2:
                return {
                    "kind": "quotient_blindness",
                    "entity": entity,
                    "s1": s1.state_id,
                    "s2": s2.state_id,
                    "obs_attr": obs_attr,
                    "obs_value": obs1,
                    "ground_attr": ground_attr,
                    "s1_ground": gnd1,
                    "s2_ground": gnd2,
                }
    return None


def _eval_pred_spec_on_state(
    spec: PredicateSpec,
    state: RelationalState,
    situation: Situation,
    binding: SituationBinding,
    *,
    subject_override: str | None = None,
    expr_kind: str = "PRED",
) -> SituationalJudgment:
    for obs in spec.required_obs:
        if not binding.has_observable(obs, situation):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("required_observable_missing",),
                missing_premises=(f"missing_observable:{obs}",),
                expr_kind=expr_kind,
            )

    raw_subj = spec.subject or binding.active_target
    if subject_override:
        cand_subj = binding.resolve_entity(subject_override)
        if not spec.subject or state.has_entity(cand_subj):
            raw_subj = subject_override
    subj = binding.resolve_entity(raw_subj)

    if spec.kind == "attr":
        attr_key = binding.resolve_attr(spec.key_or_rel)
        if not state.has_attr(subj, attr_key):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("attribute_not_observed_in_state",),
                missing_premises=(f"missing_attr:{subj}.{attr_key}",),
                expr_kind=expr_kind,
            )
        actual = state.get_attr(subj, attr_key)
        ok = compare_values(actual, spec.target_or_value, spec.op)
        if ok:
            return SituationalJudgment(
                verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                reasons=("attr_predicate_satisfied",),
                witness={
                    "state_id": state.state_id,
                    "entity": subj,
                    "attr": attr_key,
                    "value": actual,
                },
                expr_kind=expr_kind,
            )
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=("attr_predicate_refuted",),
            witness={
                "kind": "attr_mismatch",
                "state_id": state.state_id,
                "entity": subj,
                "attr": attr_key,
                "actual": actual,
                "expected": spec.target_or_value,
                "op": spec.op,
            },
            expr_kind=expr_kind,
        )

    if spec.kind == "edge":
        rel = binding.resolve_edge(spec.key_or_rel)
        dst = binding.resolve_entity(str(spec.target_or_value))
        present = state.has_edge(rel, subj, dst)
        ok = (not present) if spec.op == "!=" else present
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
            reasons=(("edge_predicate_satisfied" if ok else "edge_predicate_refuted"),),
            witness={
                "kind": "edge_check",
                "state_id": state.state_id,
                "rel": rel,
                "src": subj,
                "dst": dst,
                "present": present,
            },
            expr_kind=expr_kind,
        )

    if spec.kind == "entity":
        present = state.has_entity(subj)
        ok = (not present) if spec.op == "!=" else present
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
            reasons=(("entity_predicate_satisfied" if ok else "entity_predicate_refuted"),),
            witness={
                "kind": "entity_check",
                "state_id": state.state_id,
                "entity": subj,
                "present": present,
            },
            expr_kind=expr_kind,
        )

    if spec.kind == "view":
        viewer = subj
        if isinstance(spec.target_or_value, tuple) and len(spec.target_or_value) == 2:
            target_ent = binding.resolve_entity(str(spec.target_or_value[0]))
            expected = spec.target_or_value[1]
        else:
            target_ent = binding.resolve_entity(binding.active_target)
            expected = spec.target_or_value
        key = binding.resolve_attr(spec.key_or_rel)
        if not state.has_view(viewer, target_ent, key):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("view_not_observed_in_state",),
                missing_premises=(f"missing_view:{viewer}->{target_ent}.{key}",),
                expr_kind=expr_kind,
            )
        actual_view = state.get_view(viewer, target_ent, key)
        ok = compare_values(actual_view, expected, spec.op)
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
            reasons=(("view_predicate_satisfied" if ok else "view_predicate_refuted"),),
            witness={
                "kind": "view_check",
                "state_id": state.state_id,
                "viewer": viewer,
                "target": target_ent,
                "key": key,
                "actual": actual_view,
                "expected": expected,
            },
            expr_kind=expr_kind,
        )

    if spec.kind == "view_eq_ground":
        viewer = subj
        target_ent = binding.resolve_entity(
            str(spec.target_or_value) if isinstance(spec.target_or_value, str) else binding.active_target
        )
        key = binding.resolve_attr(spec.key_or_rel or situation.ground_attr)
        if not state.has_view(viewer, target_ent, key) or not state.has_attr(target_ent, key):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("view_or_ground_missing",),
                missing_premises=(f"missing_view_eq_ground:{viewer}->{target_ent}.{key}",),
                expr_kind=expr_kind,
            )
        vw_val = state.get_view(viewer, target_ent, key)
        gnd_val = state.get_attr(target_ent, key)
        ok = (vw_val != gnd_val) if spec.op == "!=" else (vw_val == gnd_val)
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
            reasons=(("view_matches_ground" if ok else "view_diverges_from_ground"),),
            witness={
                "kind": "view_eq_ground",
                "state_id": state.state_id,
                "viewer": viewer,
                "target": target_ent,
                "key": key,
                "view_value": vw_val,
                "ground_value": gnd_val,
            },
            expr_kind=expr_kind,
        )

    if spec.kind == "callable":
        if spec.check_fn is None:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("callable_predicate_missing_fn",),
                missing_premises=(f"callable_missing:{spec.key_or_rel or raw_subj}",),
                expr_kind=expr_kind,
            )
        res = spec.check_fn(state, situation, binding)
        if res is None:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("callable_predicate_undecided",),
                missing_premises=(f"callable_undecided:{spec.key_or_rel or raw_subj}",),
                expr_kind=expr_kind,
            )
        ok = bool(res)
        if spec.op == "!=":
            ok = not ok
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
            reasons=(("callable_predicate_satisfied" if ok else "callable_predicate_refuted"),),
            witness={"kind": "callable_check", "state_id": state.state_id, "key": spec.key_or_rel},
            expr_kind=expr_kind,
        )

    return SituationalJudgment(
        verdict=VerdictKind.UNDECIDED,
        reasons=("unsupported_predicate_kind",),
        missing_premises=(f"unsupported_pred_kind:{spec.kind}",),
        expr_kind=expr_kind,
    )


def _eval_pred_spec_over_window(
    spec: PredicateSpec,
    situation: Situation,
    binding: SituationBinding,
    *,
    subject_override: str | None = None,
    expr_kind: str = "PRED",
) -> SituationalJudgment:
    for obs in spec.required_obs:
        if not binding.has_observable(obs, situation):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("required_observable_missing",),
                missing_premises=(f"missing_observable:{obs}",),
                expr_kind=expr_kind,
            )

    states = _window_states(situation)
    if spec.kind == "quotient":
        ent = binding.resolve_entity(spec.subject or situation.quotient_entity)
        obs_attr = spec.key_or_rel or situation.obs_attr
        gnd_attr = (
            str(spec.target_or_value)
            if isinstance(spec.target_or_value, str) and spec.target_or_value
            else situation.ground_attr
        )
        qb = _find_quotient_blindness(states, ent, obs_attr, gnd_attr)
        if spec.op == "!=":
            if qb is not None:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=("quotient_blindness_confirmed",),
                    witness=qb,
                    expr_kind=expr_kind,
                )
            for state in states:
                if state.has_attr(ent, gnd_attr) and not bool(state.get_attr(ent, gnd_attr)):
                    return SituationalJudgment(
                        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                        reasons=("ground_failure_confirmed_against_surface",),
                        witness={"kind": "ground_failure", "state_id": state.state_id, "entity": ent},
                        expr_kind=expr_kind,
                    )
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("no_quotient_inadequacy_within_window",),
                expr_kind=expr_kind,
            )

        if qb is not None:
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("quotient_blindness_witness_found",),
                witness=qb,
                expr_kind=expr_kind,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("no_quotient_blindness_within_window",),
            expr_kind=expr_kind,
        )

    undecided: list[SituationalJudgment] = []
    last_hold: SituationalJudgment | None = None
    for state in states:
        res = _eval_pred_spec_on_state(
            spec,
            state,
            situation,
            binding,
            subject_override=subject_override,
            expr_kind=expr_kind,
        )
        if res.verdict is VerdictKind.REFUTED:
            return res
        if res.verdict is VerdictKind.UNDECIDED:
            undecided.append(res)
        else:
            last_hold = res

    if undecided:
        return undecided[0]
    if last_hold is not None:
        return last_hold
    return SituationalJudgment(
        verdict=VerdictKind.UNDECIDED,
        reasons=("empty_state_window",),
        missing_premises=("empty_state_window",),
        expr_kind=expr_kind,
    )


def _extract_verb_role_overrides(
    node: SemExpr,
    binding: SituationBinding,
    schema: VerbSchema | None,
    *,
    extra_dir: str | None = None,
) -> dict[str, str]:
    rd = role_dict(node)
    overrides: dict[str, str] = {}
    for role_name in ("agent", "target", "recipient", "owner", "prop", "observer"):
        child = rd.get(role_name)
        if isinstance(child, SemExpr):
            overrides[role_name] = _resolve_entity_from_node(child, binding)

    if "observed" in rd and "target" not in overrides and isinstance(rd["observed"], SemExpr):
        overrides["target"] = _resolve_entity_from_node(rd["observed"], binding)
    if "observer" in rd and "agent" not in overrides and isinstance(rd["observer"], SemExpr):
        overrides["agent"] = _resolve_entity_from_node(rd["observer"], binding)

    dir_lbl = _extract_direction_from_node(node, binding) or extra_dir
    if dir_lbl is not None:
        overrides["direction"] = dir_lbl

    if schema is not None:
        if "recipient" in schema.roles and "recipient" not in overrides and "target" in overrides:
            overrides["recipient"] = overrides["target"]
    return overrides


def _extract_action_plan(
    node: SemExpr,
    binding: SituationBinding,
    registry: VerbRegistry,
    *,
    extra_dir: str | None = None,
) -> list[tuple[str, str, dict[str, str]]]:
    """Extract ordered ``("EXEC" | "OMIT_TICK", verb_name, overrides)`` from ``node``."""
    dir_map = dict(binding.direction_deltas)

    if node.kind is OperatorKind.AND:
        local_dir = extra_dir
        for arg in node.args:
            if arg.label in dir_map:
                local_dir = arg.label
        plan: list[tuple[str, str, dict[str, str]]] = []
        for arg in node.args:
            plan.extend(_extract_action_plan(arg, binding, registry, extra_dir=local_dir))
        return plan

    if node.kind is OperatorKind.RESTRICT:
        rd = role_dict(node)
        mod = rd.get("modifier")
        head = rd.get("head")
        local_dir = extra_dir
        if isinstance(mod, SemExpr) and mod.label in dir_map:
            local_dir = mod.label
        if isinstance(head, SemExpr):
            return _extract_action_plan(head, binding, registry, extra_dir=local_dir)
        plan = []
        for arg in node.args:
            if arg is not mod:
                plan.extend(_extract_action_plan(arg, binding, registry, extra_dir=local_dir))
        return plan

    if node.kind is OperatorKind.NOT:
        rd = role_dict(node)
        inner = rd.get("inner") or (node.args[0] if node.args else None)
        if not isinstance(inner, SemExpr):
            return []
        inner_plan = _extract_action_plan(inner, binding, registry, extra_dir=extra_dir)
        return [("OMIT_TICK", verb_name, overrides) for _, verb_name, overrides in inner_plan]

    if node.kind in (OperatorKind.VERB_ACTION, OperatorKind.OBSERVE, OperatorKind.DO_INTERVENE):
        md = meta_dict(node)
        rd = role_dict(node)
        verb_name = str(md.get("verb") or node.label)
        if verb_name.startswith("causative:"):
            verb_name = verb_name.split(":", 1)[1]
        schema = get_verb_schema(verb_name, registry)
        if node.kind is OperatorKind.DO_INTERVENE and schema is None:
            eff = rd.get("effect") or (node.args[2] if len(node.args) >= 3 else None)
            if isinstance(eff, SemExpr) and eff is not node:
                return _extract_action_plan(eff, binding, registry, extra_dir=extra_dir)
        if schema is not None:
            overrides = _extract_verb_role_overrides(node, binding, schema, extra_dir=extra_dir)
            return [("EXEC", verb_name, overrides)]
        return []

    return []


def _eval_verb_effects_on_state(
    verb_name: str,
    overrides: dict[str, str],
    state: RelationalState,
    situation: Situation,
    binding: SituationBinding,
    registry: VerbRegistry,
    *,
    expr_kind: str,
) -> SituationalJudgment:
    """Check whether a verb's grounded predicate or deterministic post-effects hold on ``state``."""
    spec = binding.get_pred(verb_name)
    if spec is not None:
        subj_override = overrides.get("target")
        return _eval_pred_spec_on_state(
            spec,
            state,
            situation,
            binding,
            subject_override=subj_override,
            expr_kind=expr_kind,
        )

    schema = get_verb_schema(verb_name, registry)
    if schema is None:
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("unregistered_verb_schema",),
            missing_premises=(f"unregistered_verb:{verb_name}",),
            expr_kind=expr_kind,
        )

    role_env = build_role_env(binding, overrides)
    checked = 0
    for op in schema.effects:
        if isinstance(op, SetAttr):
            ent = binding.resolve_entity(role_env.get(op.entity[1:], op.entity) if op.entity.startswith("$") else op.entity)
            if state.has_attr(ent, op.key):
                checked += 1
                actual = state.get_attr(ent, op.key)
                if actual != op.value:
                    return SituationalJudgment(
                        verdict=VerdictKind.REFUTED,
                        reasons=("verb_effect_attr_not_active",),
                        witness={
                            "kind": "verb_state_mismatch",
                            "state_id": state.state_id,
                            "verb": verb_name,
                            "entity": ent,
                            "attr": op.key,
                            "actual": actual,
                            "expected": op.value,
                        },
                        expr_kind=expr_kind,
                    )
        elif isinstance(op, AddEdge):
            src = binding.resolve_entity(role_env.get(op.src[1:], op.src) if op.src.startswith("$") else op.src)
            dst = binding.resolve_entity(role_env.get(op.dst[1:], op.dst) if op.dst.startswith("$") else op.dst)
            checked += 1
            if not state.has_edge(op.rel, src, dst):
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("verb_effect_edge_absent",),
                    witness={
                        "kind": "verb_edge_absent",
                        "state_id": state.state_id,
                        "verb": verb_name,
                        "edge": (op.rel, src, dst),
                    },
                    expr_kind=expr_kind,
                )
        elif isinstance(op, RemoveEdge):
            src = binding.resolve_entity(role_env.get(op.src[1:], op.src) if op.src.startswith("$") else op.src)
            dst = binding.resolve_entity(role_env.get(op.dst[1:], op.dst) if op.dst.startswith("$") else op.dst)
            checked += 1
            if state.has_edge(op.rel, src, dst):
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("verb_effect_edge_still_present",),
                    witness={
                        "kind": "verb_edge_present",
                        "state_id": state.state_id,
                        "verb": verb_name,
                        "edge": (op.rel, src, dst),
                    },
                    expr_kind=expr_kind,
                )
        elif isinstance(op, SetView):
            vw = binding.resolve_entity(role_env.get(op.viewer[1:], op.viewer) if op.viewer.startswith("$") else op.viewer)
            tgt = binding.resolve_entity(role_env.get(op.target[1:], op.target) if op.target.startswith("$") else op.target)
            if state.has_view(vw, tgt, op.key):
                checked += 1
                actual = state.get_view(vw, tgt, op.key)
                if actual != op.value:
                    return SituationalJudgment(
                        verdict=VerdictKind.REFUTED,
                        reasons=("verb_effect_view_mismatch",),
                        witness={
                            "kind": "verb_view_mismatch",
                            "state_id": state.state_id,
                            "verb": verb_name,
                            "viewer": vw,
                            "target": tgt,
                            "key": op.key,
                            "actual": actual,
                            "expected": op.value,
                        },
                        expr_kind=expr_kind,
                    )
        elif isinstance(op, RestrictTransitions):
            ent = binding.resolve_entity(role_env.get(op.entity[1:], op.entity) if op.entity.startswith("$") else op.entity)
            checked += 1
            for act in op.blocked_actions:
                if not state.is_transition_blocked(ent, act):
                    return SituationalJudgment(
                        verdict=VerdictKind.REFUTED,
                        reasons=("verb_effect_transition_not_blocked",),
                        witness={
                            "kind": "transition_unblocked",
                            "state_id": state.state_id,
                            "verb": verb_name,
                            "entity": ent,
                            "action": act,
                        },
                        expr_kind=expr_kind,
                    )
        elif isinstance(op, AllowTransitions):
            ent = binding.resolve_entity(role_env.get(op.entity[1:], op.entity) if op.entity.startswith("$") else op.entity)
            checked += 1
            for act in op.allowed_actions:
                if state.is_transition_blocked(ent, act):
                    return SituationalJudgment(
                        verdict=VerdictKind.REFUTED,
                        reasons=("verb_effect_transition_blocked",),
                        witness={
                            "kind": "transition_blocked",
                            "state_id": state.state_id,
                            "verb": verb_name,
                            "entity": ent,
                            "action": act,
                        },
                        expr_kind=expr_kind,
                    )

    if checked > 0:
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("verb_effects_present_in_state",),
            witness={"state_id": state.state_id, "verb": verb_name},
            expr_kind=expr_kind,
        )
    return SituationalJudgment(
        verdict=VerdictKind.UNDECIDED,
        reasons=("verb_effects_not_directly_observable",),
        missing_premises=(f"verb_state_grounding:{verb_name}",),
        expr_kind=expr_kind,
    )


def _eval_and_list(
    items: tuple[SemExpr, ...],
    situation: Situation,
    binding: SituationBinding,
    registry: VerbRegistry,
    *,
    expr_kind: str,
) -> SituationalJudgment:
    # Sequential action chain if every item is an action/intervention verb
    if items and all(
        item.kind in (OperatorKind.VERB_ACTION, OperatorKind.DO_INTERVENE, OperatorKind.OBSERVE)
        for item in items
    ):
        cur = situation.initial_state()
        trace: list[dict[str, Any]] = []
        for item in items:
            missing_obs = _missing_obs_for_node(item, situation, binding)
            if missing_obs:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=("required_observable_missing",),
                    missing_premises=tuple(f"missing_observable:{o}" for o in missing_obs),
                    expr_kind=expr_kind,
                )
            if item.kind is OperatorKind.OBSERVE:
                continue
            plan = _extract_action_plan(item, binding, registry)
            for kind, verb_name, overrides in plan:
                if kind == "EXEC":
                    schema = get_verb_schema(verb_name, registry)
                    if schema is None:
                        return SituationalJudgment(
                            verdict=VerdictKind.UNDECIDED,
                            reasons=("unregistered_verb_schema",),
                            missing_premises=(f"unregistered_verb:{verb_name}",),
                            expr_kind=expr_kind,
                        )
                    role_env = build_role_env(binding, overrides)
                    ok_pre, pre_fails = check_preconditions(cur, schema.preconditions, role_env)
                    if not ok_pre:
                        return SituationalJudgment(
                            verdict=VerdictKind.REFUTED,
                            reasons=pre_fails,
                            witness={"kind": "precondition_failed", "verb": verb_name, "state_id": cur.state_id},
                            expr_kind=expr_kind,
                        )
                    nxt = apply_verb(
                        cur,
                        verb_name,
                        binding,
                        role_overrides=overrides,
                        registry=registry,
                        rules=situation.dynamics_rules,
                    )
                    trace.append({"verb": verb_name, "state_before": cur.state_id, "state_after": nxt.state_id})
                    cur = nxt
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("sequential_actions_satisfied_within_window",),
            witness={"simulation_trace": trace},
            expr_kind=expr_kind,
        )

    results = [_eval_node(ch, situation, binding, registry) for ch in items]
    for res in results:
        if res.verdict is VerdictKind.FIREWALL_BLOCKED:
            return res
    refuted = [res for res in results if res.verdict is VerdictKind.REFUTED]
    if refuted:
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=tuple(r for res in refuted for r in res.reasons),
            witness=refuted[0].witness,
            expr_kind=expr_kind,
        )
    undecided = [res for res in results if res.verdict is VerdictKind.UNDECIDED]
    if undecided:
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=tuple(r for res in undecided for r in res.reasons),
            missing_premises=tuple(dict.fromkeys(m for res in undecided for m in res.missing_premises)),
            expr_kind=expr_kind,
        )
    return SituationalJudgment(
        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
        reasons=tuple(r for res in results for r in res.reasons) or ("all_conjuncts_hold_within_window",),
        expr_kind=expr_kind,
    )


def _is_quotient_expr(expr: Any, binding: SituationBinding) -> bool:
    """Return True when ``expr`` inspects cross-state quotient equivalence."""
    if not isinstance(expr, SemExpr):
        return False
    if expr.kind is OperatorKind.QUOTIENT:
        return True
    if expr.kind in (OperatorKind.PRED, OperatorKind.VERB_ACTION, OperatorKind.DO_INTERVENE):
        meta = dict(expr.meta)
        verb_name = str(meta.get("verb") or expr.label)
        if verb_name.startswith("causative:"):
            verb_name = verb_name.split(":", 1)[1]
        spec = binding.get_pred(verb_name) or binding.get_pred(expr.label)
        if spec is not None and spec.kind == "quotient":
            return True
    for arg in expr.args:
        if _is_quotient_expr(arg, binding):
            return True
    for _role_key, val in expr.roles:
        if _is_quotient_expr(val, binding):
            return True
    return False


def _simulate_plan_and_eval(
    plan: list[tuple[str, str, dict[str, str]]],
    consequent: SemExpr,
    situation: Situation,
    binding: SituationBinding,
    registry: VerbRegistry,
    *,
    expr_kind: str,
) -> SituationalJudgment:
    cur = situation.initial_state()
    trace: list[dict[str, Any]] = []
    for step_kind, verb_name, overrides in plan:
        if step_kind == "EXEC":
            schema = get_verb_schema(verb_name, registry)
            if schema is None:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=("unregistered_verb_schema",),
                    missing_premises=(f"unregistered_verb:{verb_name}",),
                    expr_kind=expr_kind,
                )
            role_env = build_role_env(binding, overrides)
            ok_pre, pre_fails = check_preconditions(cur, schema.preconditions, role_env)
            if not ok_pre:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=("implication_vacuous_antecedent_precondition_unmet", *pre_fails),
                    witness={"kind": "precondition_unmet", "verb": verb_name, "state_id": cur.state_id},
                    expr_kind=expr_kind,
                )
            nxt = apply_verb(
                cur,
                verb_name,
                binding,
                role_overrides=overrides,
                registry=registry,
                rules=situation.dynamics_rules,
            )
            trace.append({"step": "EXEC", "verb": verb_name, "overrides": overrides, "state_id": nxt.state_id})
            cur = nxt
        else:
            cur_tick = cur.get_attr("system", "tick", 0)
            ticked = cur.with_attr("system", "tick", cur_tick + 1)
            nxt = apply_state_rules(ticked, situation.dynamics_rules)
            trace.append({"step": "OMIT_TICK", "omitted_verb": verb_name, "tick": cur_tick + 1})
            cur = nxt

    sim_states = (cur, *situation.states[1:]) if _is_quotient_expr(consequent, binding) else (cur,)
    sim_sit = replace(situation, states=sim_states, state_transitions=())
    cons_res = _eval_node(consequent, sim_sit, binding, registry)
    merged_witness = {"simulation_trace": trace, **(cons_res.witness or {})}
    return replace(cons_res, witness=merged_witness, expr_kind=expr_kind)


def _eval_node(
    expr: SemExpr,
    situation: Situation,
    binding: SituationBinding,
    registry: VerbRegistry,
) -> SituationalJudgment:
    op = expr.kind
    op_name = op.value
    roles = role_dict(expr)
    meta = meta_dict(expr)
    states = _window_states(situation)

    if op is OperatorKind.UNMAPPED_YET:
        sym = str(meta.get("glyph") or meta.get("unmapped") or expr.label or "unknown")
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("unmapped_yet_symbol_preserved_rule2",),
            missing_premises=(f"unmapped_yet:{sym}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.FW2_OFFER:
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("normative_s3_offer_not_decided_by_finite_dynamics",),
            missing_premises=("normative_s3_independent_of_dynamics",),
            expr_kind=op_name,
        )

    if op is OperatorKind.META_QUOTE:
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("isolated_reading_u_not_empirical_claim",),
            missing_premises=("isolated_reading_u",),
            expr_kind=op_name,
        )

    if op is OperatorKind.FW1_WINDOW:
        if meta.get("claims_eternal") or meta.get("eternal") or roles.get("eternal"):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("fw1_finite_logs_cannot_certify_eternal",),
                missing_premises=("infinite_horizon_unverifiable_from_finite_logs",),
                expr_kind=op_name,
            )
        if not expr.args:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("fw1_window_empty",),
                missing_premises=("fw1_empty_window",),
                expr_kind=op_name,
            )
        windowed = replace(situation, states=states)
        inner = (
            _eval_node(expr.args[0], windowed, binding, registry)
            if len(expr.args) == 1
            else _eval_and_list(expr.args, windowed, binding, registry, expr_kind=op_name)
        )
        return replace(
            inner,
            reasons=("fw1_bounded_window_checked", *inner.reasons),
            expr_kind=op_name,
        )

    if op is OperatorKind.QUOTIENT:
        spec = binding.get_pred(expr.label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)
        for req_obs in ("surface", "bottom"):
            if not binding.has_observable(req_obs, situation):
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=("required_observable_missing",),
                    missing_premises=(f"missing_observable:{req_obs}",),
                    expr_kind=op_name,
                )
        ent = binding.resolve_entity(situation.quotient_entity)
        qb = _find_quotient_blindness(states, ent, situation.obs_attr, situation.ground_attr)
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

    # Check declared missing observables for this node before grounded dispatch
    missing_obs = _missing_obs_for_node(expr, situation, binding)
    if missing_obs and op not in (
        OperatorKind.AND,
        OperatorKind.OR,
        OperatorKind.NOT,
        OperatorKind.IMPLIES,
        OperatorKind.IFF,
        OperatorKind.DEF_EQ,
        OperatorKind.QUANT,
        OperatorKind.FIXPOINT,
    ):
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("required_observable_missing",),
            missing_premises=tuple(f"missing_observable:{obs}" for obs in missing_obs),
            expr_kind=op_name,
        )

    if op is OperatorKind.OBSERVE:
        target_node = roles.get("observed") or roles.get("target") or (expr.args[0] if expr.args else None)
        if isinstance(target_node, SemExpr):
            target_missing = _missing_obs_for_node(target_node, situation, binding)
            if target_missing:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=("required_observable_missing",),
                    missing_premises=tuple(f"missing_observable:{obs}" for obs in target_missing),
                    expr_kind=op_name,
                )
        spec = binding.get_pred(expr.label)
        if spec is not None:
            subj_ov = _resolve_entity_from_node(target_node, binding) if isinstance(target_node, SemExpr) else None
            return _eval_pred_spec_over_window(spec, situation, binding, subject_override=subj_ov, expr_kind=op_name)
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("observation_available_within_window",),
            witness={"observer": binding.active_agent, "target": _resolve_entity_from_node(target_node, binding) if isinstance(target_node, SemExpr) else binding.active_target},
            expr_kind=op_name,
        )

    if op in (OperatorKind.VERB_ACTION, OperatorKind.DO_INTERVENE):
        verb_name = str(meta.get("verb") or expr.label)
        if verb_name.startswith("causative:"):
            verb_name = verb_name.split(":", 1)[1]
        schema = get_verb_schema(verb_name, registry)

        if op is OperatorKind.DO_INTERVENE and schema is None:
            eff = roles.get("effect") or (expr.args[2] if len(expr.args) >= 3 else None)
            if isinstance(eff, SemExpr) and eff is not expr:
                res = _eval_node(eff, situation, binding, registry)
                return replace(res, expr_kind=op_name)

        overrides = _extract_verb_role_overrides(expr, binding, schema)
        target_node = roles.get("target")
        tgt_label = target_node.label if isinstance(target_node, SemExpr) else ""
        modal = str(meta.get("modal", ""))
        compound_spec = (
            (binding.get_pred(f"{modal}{verb_name}") if modal else None)
            or (binding.get_pred(f"{verb_name}{tgt_label}") if tgt_label else None)
        )
        if compound_spec is not None:
            return _eval_pred_spec_over_window(
                compound_spec,
                situation,
                binding,
                expr_kind=op_name,
            )
        spec = binding.get_pred(verb_name) or binding.get_pred(expr.label)
        if spec is None and schema is None:
            raw_agent = roles.get("agent")
            if isinstance(raw_agent, SemExpr) and raw_agent.label:
                spec = binding.get_pred(f"{raw_agent.label}{verb_name}")
        if spec is not None:
            return _eval_pred_spec_over_window(
                spec,
                situation,
                binding,
                subject_override=overrides.get("target"),
                expr_kind=op_name,
            )

        if isinstance(target_node, SemExpr):
            target_spec = binding.get_pred(target_node.label)
            if target_spec is not None and schema is None:
                return _eval_pred_spec_over_window(target_spec, situation, binding, expr_kind=op_name)

        if schema is not None:
            # Check state effects against window states (supports NOT(verb) state predicates)
            per_state = [
                _eval_verb_effects_on_state(verb_name, overrides, st, situation, binding, registry, expr_kind=op_name)
                for st in states
            ]
            for r in per_state:
                if r.verdict is VerdictKind.REFUTED:
                    return r
            for r in per_state:
                if r.verdict is VerdictKind.UNDECIDED:
                    return r
            return per_state[0]

        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("ungrounded_verb_action",),
            missing_premises=(f"ungrounded_verb:{verb_name}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.PERSPECTIVE:
        if "bottom" in situation.missing_observations or (
            "bottom" not in binding.available_observables and binding.required_observables_for(expr.label)
        ):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("bottom_observable_missing_for_perspective_check",),
                missing_premises=("missing_observable:bottom",),
                expr_kind=op_name,
            )
        spec = binding.get_pred(expr.label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)

        viewer_node = roles.get("agent") or roles.get("viewer")
        target_node = roles.get("target")
        view_node = roles.get("view")
        viewer = _resolve_entity_from_node(viewer_node, binding) if isinstance(viewer_node, SemExpr) else binding.active_agent
        if isinstance(target_node, SemExpr):
            target = (
                binding.resolve_entity(binding.active_prop)
                if binding.active_prop and not states[0].has_entity(binding.resolve_entity(target_node.label))
                else _resolve_entity_from_node(target_node, binding)
            )
        else:
            target = binding.resolve_entity(binding.active_prop or binding.active_target)
        # Inner negated view (the view slot itself is NOT(P), possibly nested):
        # unwrap every NOT layer, toggling polarity, down to the viewed predicate.
        actual_view_node = view_node
        negate_view = False
        while isinstance(actual_view_node, SemExpr) and actual_view_node.kind is OperatorKind.NOT:
            negate_view = not negate_view
            actual_view_node = (
                role_dict(actual_view_node).get("inner")
                or (actual_view_node.args[0] if actual_view_node.args else None)
            )
        attr_key = binding.resolve_attr(actual_view_node.label) if isinstance(actual_view_node, SemExpr) else situation.ground_attr

        if meta.get("separates_view_from_ground"):
            view_label = actual_view_node.label if isinstance(actual_view_node, SemExpr) else ""
            view_spec = binding.get_pred(view_label) if view_label else None
            inner_expected = view_spec.target_or_value if view_spec is not None else True
            expected_view = inner_expected
            # Boolean views invert exactly; non-boolean views keep the positive
            # value and flip the comparison instead.
            flip_compare = False
            if negate_view:
                if isinstance(inner_expected, bool):
                    expected_view = not bool(inner_expected)
                else:
                    flip_compare = True
            checked_putative = 0
            for st in states:
                for (vw, tgt, k), vw_val in st.views:
                    if viewer_node is not None and vw != viewer:
                        continue
                    if target_node is not None and tgt != target and k != attr_key:
                        continue
                    checked_putative += 1
                    if (vw_val != expected_view) != flip_compare:
                        return SituationalJudgment(
                            verdict=VerdictKind.REFUTED,
                            reasons=("putative_view_mismatch_within_window",),
                            witness={
                                "kind": "putative_view_mismatch",
                                "state_id": st.state_id,
                                "viewer": vw,
                                "target": tgt,
                                "attr": k,
                                "actual": vw_val,
                                "expected": expected_view,
                                "view_negated": negate_view,
                            },
                            expr_kind=op_name,
                        )
            if checked_putative > 0:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=("putative_view_confirmed_within_window",),
                    witness={
                        "viewer": viewer,
                        "target": target,
                        "attr": attr_key,
                        "expected": expected_view,
                        "view_negated": negate_view,
                    },
                    expr_kind=op_name,
                )

        checked = 0
        for st in states:
            for (vw, tgt, k), vw_val in st.views:
                if viewer_node is not None and vw != viewer:
                    continue
                if target_node is not None and tgt != target and k != attr_key:
                    continue
                if st.has_attr(tgt, k):
                    checked += 1
                    gnd_val = st.get_attr(tgt, k)
                    if vw_val != gnd_val:
                        return SituationalJudgment(
                            verdict=VerdictKind.REFUTED,
                            reasons=("perspective_diverges_from_ground_truth",),
                            witness={
                                "kind": "perspective_divergence",
                                "state_id": st.state_id,
                                "viewer": vw,
                                "target": tgt,
                                "attr": k,
                                "view_value": vw_val,
                                "ground_value": gnd_val,
                            },
                            expr_kind=op_name,
                        )
        if checked > 0:
            return SituationalJudgment(
                verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                reasons=("perspectives_aligned_with_ground_within_window",),
                expr_kind=op_name,
            )
        qb = _find_quotient_blindness(
            states,
            binding.resolve_entity(situation.quotient_entity),
            situation.obs_attr,
            situation.ground_attr,
        )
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

    if op is OperatorKind.UNFOLD:
        role_node = roles.get("role_norm") or roles.get("role") or roles.get("noun") or roles.get("subject")
        role_label = role_node.label if isinstance(role_node, SemExpr) else expr.label
        role_def = binding.get_role_def(role_label)
        if isinstance(role_def, PredicateSpec):
            subj_node = roles.get("subject")
            subj_ov = _resolve_entity_from_node(subj_node, binding) if isinstance(subj_node, SemExpr) else None
            return _eval_pred_spec_over_window(role_def, situation, binding, subject_override=subj_ov, expr_kind=op_name)
        if isinstance(role_def, SemExpr):
            res = _eval_node(role_def, situation, binding, registry)
            return replace(res, expr_kind=op_name)
        spec = binding.get_pred(role_label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("role_fulfillment_not_observed",),
            missing_premises=(f"role_fulfillment:{role_label}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.PRED:
        spec = binding.get_pred(expr.label)
        if spec is not None:
            subj_ov = (
                _resolve_entity_from_node(expr.args[0], binding)
                if len(expr.args) == 1 and isinstance(expr.args[0], SemExpr)
                else None
            )
            return _eval_pred_spec_over_window(spec, situation, binding, subject_override=subj_ov, expr_kind=op_name)

        if meta.get("expanded_from") == "dist_cross" and "predicate" in roles and "subject" in roles:
            pred_node = roles["predicate"]
            subj_node = roles["subject"]
            pred_spec = binding.get_pred(pred_node.label)
            if pred_spec is not None:
                return _eval_pred_spec_over_window(
                    pred_spec,
                    situation,
                    binding,
                    subject_override=_resolve_entity_from_node(subj_node, binding),
                    expr_kind=op_name,
                )

        attr_key = binding.resolve_attr(expr.label)
        cand_subj = (
            _resolve_entity_from_node(expr.args[0], binding)
            if expr.args and isinstance(expr.args[0], SemExpr)
            else binding.resolve_entity(binding.active_target)
        )
        if any(st.has_attr(cand_subj, attr_key) for st in states):
            inferred = PredicateSpec("attr", subject=cand_subj, key_or_rel=attr_key, target_or_value=True)
            return _eval_pred_spec_over_window(inferred, situation, binding, expr_kind=op_name)

        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("ungrounded_predicate_label",),
            missing_premises=(f"ungrounded_predicate:{expr.label}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.REL:
        spec = binding.get_pred(expr.label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)

        src_node = roles.get("owner") or roles.get("source") or roles.get("src") or (expr.args[0] if len(expr.args) >= 1 else None)
        dst_node = roles.get("head") or roles.get("target") or roles.get("dst") or (expr.args[1] if len(expr.args) >= 2 else None)
        edge_map = dict(binding.edge_map)
        if expr.label in edge_map and isinstance(src_node, SemExpr) and isinstance(dst_node, SemExpr):
            rel_name = edge_map[expr.label]
            src_ent = _resolve_entity_from_node(src_node, binding)
            dst_ent = _resolve_entity_from_node(dst_node, binding)
            rel_spec = PredicateSpec("edge", subject=src_ent, key_or_rel=rel_name, target_or_value=dst_ent)
            return _eval_pred_spec_over_window(rel_spec, situation, binding, expr_kind=op_name)

        head_node = roles.get("head")
        if isinstance(head_node, SemExpr):
            res = _eval_node(head_node, situation, binding, registry)
            return replace(res, expr_kind=op_name)

        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("ungrounded_relation_label",),
            missing_premises=(f"ungrounded_relation:{expr.label}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.CARRIER:
        spec = binding.get_pred(expr.label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)
        ent = binding.resolve_entity(expr.label)
        if all(st.has_entity(ent) for st in states):
            return SituationalJudgment(
                verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                reasons=("carrier_entity_present_within_window",),
                witness={"entity": ent},
                expr_kind=op_name,
            )
        if expr.label in dict(binding.attr_map):
            attr_key = binding.resolve_attr(expr.label)
            tgt = binding.resolve_entity(binding.active_target)
            if any(st.has_attr(tgt, attr_key) for st in states):
                inferred = PredicateSpec("attr", subject=tgt, key_or_rel=attr_key, target_or_value=True)
                return _eval_pred_spec_over_window(inferred, situation, binding, expr_kind=op_name)
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("ungrounded_carrier_label",),
            missing_premises=(f"ungrounded_carrier:{expr.label}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.RESTRICT:
        spec = binding.get_pred(expr.label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)
        head = roles.get("head") or roles.get("body") or (expr.args[0] if expr.args else None)
        mod = roles.get("modifier")
        if isinstance(head, SemExpr):
            if head.kind is OperatorKind.PRED and not head.args and isinstance(mod, SemExpr):
                head_spec = binding.get_pred(head.label)
                mod_ent = _resolve_entity_from_node(mod, binding)
                if head_spec is not None and (not head_spec.subject or mod.label in dict(binding.entity_map)):
                    return _eval_pred_spec_over_window(
                        head_spec,
                        situation,
                        binding,
                        subject_override=mod_ent,
                        expr_kind=op_name,
                    )
                if head_spec is None and (
                    head.label in dict(binding.attr_map)
                    or any(st.has_attr(mod_ent, binding.resolve_attr(head.label)) for st in states)
                ):
                    inferred = PredicateSpec(
                        "attr",
                        subject=mod_ent,
                        key_or_rel=binding.resolve_attr(head.label),
                        target_or_value=True,
                    )
                    return _eval_pred_spec_over_window(inferred, situation, binding, expr_kind=op_name)
            res = _eval_node(head, situation, binding, registry)
            return replace(res, expr_kind=op_name)
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("empty_restrict_node",),
            missing_premises=(f"ungrounded_restrict:{expr.label}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.REIFY:
        spec = binding.get_pred(expr.label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)
        body = roles.get("body") or (expr.args[0] if expr.args else None)
        if isinstance(body, SemExpr):
            res = _eval_node(body, situation, binding, registry)
            return replace(res, expr_kind=op_name)
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("empty_reify_node",),
            missing_premises=(f"ungrounded_reify:{expr.label}",),
            expr_kind=op_name,
        )

    if op in (OperatorKind.PRODUCT, OperatorKind.MEET):
        spec = binding.get_pred(expr.label)
        if spec is not None:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)
        if expr.args:
            return _eval_and_list(expr.args, situation, binding, registry, expr_kind=op_name)
        return SituationalJudgment(
            verdict=VerdictKind.UNDECIDED,
            reasons=("empty_product_node",),
            missing_premises=(f"ungrounded:{expr.label}",),
            expr_kind=op_name,
        )

    if op is OperatorKind.AND:
        spec = binding.get_pred(expr.label)
        if spec is not None and not expr.args:
            return _eval_pred_spec_over_window(spec, situation, binding, expr_kind=op_name)
        if not expr.args:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("empty_conjunction",),
                missing_premises=("empty_and",),
                expr_kind=op_name,
            )
        return _eval_and_list(expr.args, situation, binding, registry, expr_kind=op_name)

    if op is OperatorKind.OR:
        if not expr.args:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("empty_disjunction",),
                missing_premises=("empty_or",),
                expr_kind=op_name,
            )
        child_results = [_eval_node(ch, situation, binding, registry) for ch in expr.args]
        for res in child_results:
            if res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return res
        for res in child_results:
            if res.verdict is VerdictKind.HOLD_WITHIN_WINDOW:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=res.reasons,
                    witness=res.witness,
                    expr_kind=op_name,
                )
        undecided = [res for res in child_results if res.verdict is VerdictKind.UNDECIDED]
        if undecided:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=tuple(r for res in undecided for r in res.reasons),
                missing_premises=tuple(dict.fromkeys(m for res in undecided for m in res.missing_premises)),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.REFUTED,
            reasons=tuple(r for res in child_results for r in res.reasons),
            witness=child_results[0].witness,
            expr_kind=op_name,
        )

    if op is OperatorKind.NOT:
        inner = roles.get("inner") or (expr.args[0] if expr.args else None)
        if not isinstance(inner, SemExpr):
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("empty_negation",),
                missing_premises=("empty_not",),
                expr_kind=op_name,
            )
        sub = _eval_node(inner, situation, binding, registry)
        if sub.verdict in (VerdictKind.FIREWALL_BLOCKED, VerdictKind.UNDECIDED):
            return replace(sub, expr_kind=op_name)
        if sub.verdict is VerdictKind.HOLD_WITHIN_WINDOW:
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

    if op is OperatorKind.IMPLIES:
        if len(expr.args) < 2:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("incomplete_implication",),
                missing_premises=("incomplete_implies",),
                expr_kind=op_name,
            )
        ante, cons = expr.args[0], expr.args[1]
        plan = _extract_action_plan(ante, binding, registry)
        if any(step[0] == "EXEC" for step in plan):
            return _simulate_plan_and_eval(plan, cons, situation, binding, registry, expr_kind=op_name)

        if _is_quotient_expr(ante, binding):
            ante_res = _eval_node(ante, situation, binding, registry)
            if ante_res.verdict in (VerdictKind.FIREWALL_BLOCKED, VerdictKind.UNDECIDED):
                return ante_res
            if ante_res.verdict is VerdictKind.REFUTED:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=("implication_quotient_vacuous_within_window",),
                    expr_kind=op_name,
                )
            tail_sit = replace(situation, states=(states[-1],), state_transitions=())
            cons_res = _eval_node(cons, tail_sit, binding, registry)
            if cons_res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return cons_res
            if cons_res.verdict is VerdictKind.REFUTED:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("implication_counterexample_state", *cons_res.reasons),
                    witness={"state_id": states[-1].state_id, **(cons_res.witness or {})},
                    expr_kind=op_name,
                )
            if cons_res.verdict is VerdictKind.HOLD_WITHIN_WINDOW:
                return SituationalJudgment(
                    verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                    reasons=("implication_holds_across_window", *cons_res.reasons),
                    witness=cons_res.witness or ante_res.witness,
                    expr_kind=op_name,
                )
            return cons_res

        undecided_list: list[SituationalJudgment] = []
        for state in states:
            single = replace(situation, states=(state,), state_transitions=())
            ante_res = _eval_node(ante, single, binding, registry)
            if ante_res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return ante_res
            if ante_res.verdict is VerdictKind.REFUTED:
                continue
            cons_res = _eval_node(cons, single, binding, registry)
            if cons_res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return cons_res
            if ante_res.verdict is VerdictKind.HOLD_WITHIN_WINDOW and cons_res.verdict is VerdictKind.REFUTED:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("implication_counterexample_state", *cons_res.reasons),
                    witness={"state_id": state.state_id, **(cons_res.witness or {})},
                    expr_kind=op_name,
                )
            if cons_res.verdict is VerdictKind.HOLD_WITHIN_WINDOW:
                continue
            undecided_list.append(
                SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=ante_res.reasons + cons_res.reasons,
                    missing_premises=tuple(
                        dict.fromkeys(ante_res.missing_premises + cons_res.missing_premises)
                    ),
                    expr_kind=op_name,
                )
            )
        if undecided_list:
            return undecided_list[0]
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("implication_holds_across_window",),
            expr_kind=op_name,
        )

    if op is OperatorKind.QUANT:
        if not expr.args:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("empty_quantifier",),
                missing_premises=("empty_quant",),
                expr_kind=op_name,
            )
        q_meta = str(meta.get("quantifier") or "").lower()
        is_exists = expr.label == "exists" or q_meta in ("exists", "exist")
        is_neg_univ = q_meta in ("none", "no")
        body = expr.args[0]

        per_state: list[SituationalJudgment] = []
        for state in states:
            single = replace(situation, states=(state,), state_transitions=())
            res = _eval_node(body, single, binding, registry)
            if res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return res
            per_state.append(res)

        if is_exists:
            for state, res in zip(states, per_state):
                if res.verdict is VerdictKind.HOLD_WITHIN_WINDOW:
                    return SituationalJudgment(
                        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                        reasons=("existential_witness_in_state", *res.reasons),
                        witness={"state_id": state.state_id, **(res.witness or {})},
                        expr_kind=op_name,
                    )
            undec = [r for r in per_state if r.verdict is VerdictKind.UNDECIDED]
            if undec:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=undec[0].reasons,
                    missing_premises=tuple(dict.fromkeys(m for r in undec for m in r.missing_premises)),
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("no_state_satisfies_existential",),
                witness={"checked_states": [s.state_id for s in states]},
                expr_kind=op_name,
            )

        for state, res in zip(states, per_state):
            failing = (res.verdict is VerdictKind.HOLD_WITHIN_WINDOW) if is_neg_univ else (res.verdict is VerdictKind.REFUTED)
            if failing:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("universal_counterexample_state", *res.reasons),
                    witness={"state_id": state.state_id, **(res.witness or {})},
                    expr_kind=op_name,
                )
        undec = [r for r in per_state if r.verdict is VerdictKind.UNDECIDED]
        if undec:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=undec[0].reasons,
                missing_premises=tuple(dict.fromkeys(m for r in undec for m in r.missing_premises)),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("universal_holds_across_all_window_states",),
            expr_kind=op_name,
        )

    if op in (OperatorKind.DEF_EQ, OperatorKind.IFF):
        if len(expr.args) < 2:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("incomplete_equivalence",),
                missing_premises=("incomplete_eq",),
                expr_kind=op_name,
            )
        left, right = expr.args[0], expr.args[1]
        for state in states:
            single = replace(situation, states=(state,), state_transitions=())
            l_res = _eval_node(left, single, binding, registry)
            r_res = _eval_node(right, single, binding, registry)
            if l_res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return l_res
            if r_res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return r_res
            if l_res.verdict is VerdictKind.UNDECIDED or r_res.verdict is VerdictKind.UNDECIDED:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=("def_eq_undecided_in_state",),
                    missing_premises=tuple(dict.fromkeys(l_res.missing_premises + r_res.missing_premises)),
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

    if op is OperatorKind.FIXPOINT:
        if not expr.args:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("empty_fixpoint",),
                missing_premises=("empty_fixpoint",),
                expr_kind=op_name,
            )
        if meta.get("escalation") and len(expr.args) >= 2:
            ante, cons = expr.args[0], expr.args[1]
            plan = _extract_action_plan(ante, binding, registry)
            if any(step[0] == "EXEC" for step in plan):
                return _simulate_plan_and_eval(plan, cons, situation, binding, registry, expr_kind=op_name)
            imp = SemExpr(OperatorKind.IMPLIES, "escalation", args=(ante, cons), taint=expr.taint)
            res = _eval_node(imp, situation, binding, registry)
            return replace(res, expr_kind=op_name)

        fp_kind = str(meta.get("fixpoint_kind") or meta.get("redup_mode") or "greatest").lower()
        body = expr.args[0]
        per_state = [
            _eval_node(body, replace(situation, states=(state,), state_transitions=()), binding, registry)
            for state in states
        ]
        for res in per_state:
            if res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return res
        if fp_kind in ("least", "lfp"):
            for state, res in zip(states, per_state):
                if res.verdict is VerdictKind.HOLD_WITHIN_WINDOW:
                    return SituationalJudgment(
                        verdict=VerdictKind.HOLD_WITHIN_WINDOW,
                        reasons=("least_fixpoint_witness_reached", *res.reasons),
                        witness={"state_id": state.state_id, **(res.witness or {})},
                        expr_kind=op_name,
                    )
            undec = [r for r in per_state if r.verdict is VerdictKind.UNDECIDED]
            if undec:
                return SituationalJudgment(
                    verdict=VerdictKind.UNDECIDED,
                    reasons=undec[0].reasons,
                    missing_premises=tuple(dict.fromkeys(m for r in undec for m in r.missing_premises)),
                    expr_kind=op_name,
                )
            return SituationalJudgment(
                verdict=VerdictKind.REFUTED,
                reasons=("least_fixpoint_unreachable_in_window",),
                witness={"checked_states": [s.state_id for s in states]},
                expr_kind=op_name,
            )
        for state, res in zip(states, per_state):
            if res.verdict is VerdictKind.REFUTED:
                return SituationalJudgment(
                    verdict=VerdictKind.REFUTED,
                    reasons=("greatest_fixpoint_invariant_refuted", *res.reasons),
                    witness={"state_id": state.state_id, **(res.witness or {})},
                    expr_kind=op_name,
                )
        undec = [r for r in per_state if r.verdict is VerdictKind.UNDECIDED]
        if undec:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=undec[0].reasons,
                missing_premises=tuple(dict.fromkeys(m for r in undec for m in r.missing_premises)),
                expr_kind=op_name,
            )
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW,
            reasons=("greatest_fixpoint_invariant_holds_within_window",),
            expr_kind=op_name,
        )

    if op is OperatorKind.COMPARE:
        if len(expr.args) < 2:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("incomplete_comparison",),
                missing_premises=("incomplete_compare",),
                expr_kind=op_name,
            )
        lhs_res = _eval_node(expr.args[0], situation, binding, registry)
        rhs_res = _eval_node(expr.args[1], situation, binding, registry)
        for res in (lhs_res, rhs_res):
            if res.verdict is VerdictKind.FIREWALL_BLOCKED:
                return res
        if lhs_res.verdict is VerdictKind.UNDECIDED or rhs_res.verdict is VerdictKind.UNDECIDED:
            return SituationalJudgment(
                verdict=VerdictKind.UNDECIDED,
                reasons=("comparison_undecided",),
                missing_premises=tuple(dict.fromkeys(lhs_res.missing_premises + rhs_res.missing_premises)),
                expr_kind=op_name,
            )
        cmp_op = str(meta.get("op") or ">")
        l_num = 1 if lhs_res.verdict is VerdictKind.HOLD_WITHIN_WINDOW else 0
        r_num = 1 if rhs_res.verdict is VerdictKind.HOLD_WITHIN_WINDOW else 0
        ok = compare_values(l_num, r_num, cmp_op)
        return SituationalJudgment(
            verdict=VerdictKind.HOLD_WITHIN_WINDOW if ok else VerdictKind.REFUTED,
            reasons=("comparison_satisfied" if ok else "comparison_refuted"),
            witness={"op": cmp_op, "lhs": lhs_res.verdict.value, "rhs": rhs_res.verdict.value},
            expr_kind=op_name,
        )

    return SituationalJudgment(
        verdict=VerdictKind.UNDECIDED,
        reasons=("unhandled_operator_kind",),
        missing_premises=(f"unhandled_op:{op_name}",),
        expr_kind=op_name,
    )


def judge_sentence_in_situation(
    text_or_expr: str | SemExpr,
    situation: Situation,
    binding: SituationBinding,
    *,
    registry: VerbRegistry | None = None,
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> SituationalJudgment:
    """Compile (if str) and evaluate a ``SemExpr`` strictly structurally in ``situation``."""
    reg = registry if registry is not None else default_verb_registry()
    try:
        expr = _unwrap_compiled_expr(
            text_or_expr,
            context_school=context_school,
            registry=reg,
            binding=binding,
            custom_lexicon=custom_lexicon,
        )
    except FirewallError as exc:
        return SituationalJudgment(
            verdict=VerdictKind.FIREWALL_BLOCKED,
            reasons=(str(exc) or "FIREWALL_BLOCKED_AT_COMPILE",),
            firewall_flags=(str(exc) or "FIREWALL_BLOCKED",),
            expr_kind="COMPILE",
            overall_certification=OVERALL_CERTIFICATION,
        )

    op_name = expr.kind.value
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

    result = _eval_node(expr, situation, binding, reg)
    return replace(result, overall_certification=OVERALL_CERTIFICATION)


def _diff_relational_states(s0: RelationalState, s1: RelationalState) -> dict[str, Any]:
    """Compute structural graph diff between ``s0`` and ``s1``."""
    a0 = dict(s0.attrs)
    a1 = dict(s1.attrs)
    attrs_changed: dict[str, dict[str, Any]] = {}
    for key in sorted(set(a0) | set(a1)):
        v0 = a0.get(key, _SENTINEL)
        v1 = a1.get(key, _SENTINEL)
        if v0 != v1:
            attrs_changed[f"{key[0]}.{key[1]}"] = {
                "before": None if v0 is _SENTINEL else v0,
                "after": None if v1 is _SENTINEL else v1,
            }

    vw0 = dict(s0.views)
    vw1 = dict(s1.views)
    views_changed: dict[str, dict[str, Any]] = {}
    for key in sorted(set(vw0) | set(vw1)):
        v0 = vw0.get(key, _SENTINEL)
        v1 = vw1.get(key, _SENTINEL)
        if v0 != v1:
            views_changed[f"{key[0]}->{key[1]}.{key[2]}"] = {
                "before": None if v0 is _SENTINEL else v0,
                "after": None if v1 is _SENTINEL else v1,
            }

    return {
        "entities_added": tuple(sorted(s1.entities - s0.entities)),
        "entities_removed": tuple(sorted(s0.entities - s1.entities)),
        "attrs_changed": attrs_changed,
        "edges_added": tuple(sorted(s1.edges - s0.edges)),
        "edges_removed": tuple(sorted(s0.edges - s1.edges)),
        "views_changed": views_changed,
        "transitions_changed": {
            "added": tuple(sorted(s1.transitions - s0.transitions)),
            "removed": tuple(sorted(s0.transitions - s1.transitions)),
        },
    }


def compare_verb_interventions(
    situation: Situation,
    binding: SituationBinding,
    verbs: tuple[str, ...] | None = None,
    *,
    registry: VerbRegistry | None = None,
) -> dict[str, Any]:
    """Compare structural graph diffs produced by verb schemas on ``situation.initial_state()``."""
    reg = registry if registry is not None else default_verb_registry()
    verb_list = verbs if verbs is not None else DEFAULT_COMPARE_VERBS
    s0 = situation.initial_state()
    interventions: dict[str, Any] = {}

    for verb in verb_list:
        schema = get_verb_schema(verb, reg)
        if schema is None:
            interventions[verb] = {"status": "unmapped_yet"}
            continue
        s1 = apply_verb(
            s0,
            verb,
            binding,
            registry=reg,
            rules=situation.dynamics_rules,
        )
        diff = _diff_relational_states(s0, s1)
        interventions[verb] = {
            "roles": schema.roles,
            "source": schema.source,
            **diff,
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
    registry: VerbRegistry | None = None,
    context_school: str | None = None,
    custom_lexicon: dict[str, LexEntry] | None = None,
) -> dict[str, Any]:
    """Drop top-level conjuncts and observables one at a time to classify essential vs redundant premises."""
    reg = registry if registry is not None else default_verb_registry()
    expr = _unwrap_compiled_expr(
        text_or_expr,
        context_school=context_school,
        registry=reg,
        binding=binding,
        custom_lexicon=custom_lexicon,
    )
    baseline = judge_sentence_in_situation(
        expr,
        situation,
        binding,
        registry=reg,
        context_school=context_school,
    )

    conjunct_ablations: list[dict[str, Any]] = []
    observable_ablations: list[dict[str, Any]] = []
    essential: list[str] = []
    redundant: list[str] = []

    if expr.kind is OperatorKind.AND and len(expr.args) >= 2:
        for idx, dropped in enumerate(expr.args):
            remaining = tuple(c for j, c in enumerate(expr.args) if j != idx)
            ablated_expr = remaining[0] if len(remaining) == 1 else replace(expr, args=remaining)
            sub_res = judge_sentence_in_situation(
                ablated_expr,
                situation,
                binding,
                registry=reg,
                context_school=context_school,
            )
            is_ess = sub_res.verdict != baseline.verdict
            label = f"conjunct[{idx}]:{dropped.kind.value}"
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
        sub_res = judge_sentence_in_situation(
            expr,
            situation,
            reduced_binding,
            registry=reg,
            context_school=context_school,
        )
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


__all__ = [
    "SituationalJudgment",
    "VerdictKind",
    "ablate_sentence_premises",
    "compare_verb_interventions",
    "define_verb_from_chinese",
    "derive_binding_lexicon",
    "judge_sentence_in_situation",
]
