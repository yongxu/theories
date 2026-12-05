"""Command-line handlers and exact JSON spec loader for ``daoli.semantic_compiler``.

Implements the 3 unified Chinese semantic compiler subcommands registered into
``daoli.daoli_cli`` (accessible via ``python3 -B tools/daoli.py ...``):
  - ``zh-compile``
  - ``zh-judge``
  - ``zh-target-b``

Pure Python 3.11+ stdlib only; safe under ``python3 -B -O`` (zero ``assert``
statements, zero ``float`` literals; uses ``json.loads(..., parse_float=Fraction)``).
"""

from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Mapping, Sequence
from dataclasses import asdict, is_dataclass
from enum import Enum
from fractions import Fraction
from pathlib import Path
from typing import Any

from .. import prc_ir
from .algebra import OVERALL_CERTIFICATION, FirewallError, OperatorKind, SemExpr
from .bridge_cgg import ENVIRONMENT_STATUSES, differential_check_cgg_wasm
from .bridge_target_b import export_to_target_b_claim
from .bridge_zh_grammar import compare_zh_grammar_and_semantic_compiler
from .evaluator import (
    SituationalJudgment,
    VerdictKind,
    ablate_sentence_premises,
    compare_verb_interventions,
    define_verb_from_chinese,
    derive_binding_lexicon,
    judge_sentence_in_situation,
)
from .parser import ParseResult, compile_chinese_sentence
from .situation import (
    PredicateSpec,
    RelationalState,
    Situation,
    SituationBinding,
    build_five_domain_situations,
)
from .verb_schemas import VerbRegistry, VerbSchema, default_verb_registry

SCHOOL_CHOICES: tuple[str, ...] = (
    "daoist",
    "mohist",
    "cgg",
    "legalist",
    "zuozhuan",
    "neutral",
)


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _json_safe(obj: Any) -> Any:
    """Convert Fractions, Enums, sets, tuples, and dataclasses into JSON-safe values."""
    if isinstance(obj, Fraction):
        return int(obj.numerator) if obj.denominator == 1 else f"{obj.numerator}/{obj.denominator}"
    if isinstance(obj, Enum):
        return obj.value
    if isinstance(obj, SemExpr):
        return obj.to_dict()
    if is_dataclass(obj) and not isinstance(obj, type):
        return _json_safe(asdict(obj))
    if isinstance(obj, Mapping):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_json_safe(x) for x in obj]
    if isinstance(obj, (set, frozenset)):
        return sorted((_json_safe(x) for x in obj), key=repr)
    return obj


def _normalize_school(school: str | None) -> str | None:
    if school is None:
        return None
    cleaned = school.strip().lower()
    if not cleaned or cleaned == "neutral":
        return None
    if cleaned == "mohist":
        return "mozi"
    return cleaned


def _read_sentence_or_file(target: str) -> tuple[str, str]:
    """Read UTF-8 Chinese source from a file path if existing, else treat as inline text."""
    candidate = Path(target)
    try:
        if candidate.is_file():
            return candidate.read_text(encoding="utf-8").strip(), str(candidate)
    except OSError:
        return target, "<inline>"
    if target.endswith((".txt", ".zh", ".wen", ".md")) and not candidate.exists():
        raise FileNotFoundError(f"Input file not found: {target}")
    return target, "<inline>"


def _to_exact_number(val: Any, field_name: str) -> int | Fraction:
    """Convert JSON int, Fraction, or rational string to exact ``int | Fraction``."""
    if isinstance(val, bool) or isinstance(val, float):
        raise ValueError(f"Field {field_name!r} requires exact int/Fraction, got {type(val).__name__}")
    if isinstance(val, int):
        return val
    if isinstance(val, Fraction):
        return int(val.numerator) if val.denominator == 1 else val
    if isinstance(val, str):
        parsed = Fraction(val.strip())
        return int(parsed.numerator) if parsed.denominator == 1 else parsed
    if isinstance(val, Mapping) and "num" in val and "den" in val:
        parsed = Fraction(int(val["num"]), int(val["den"]))
        return int(parsed.numerator) if parsed.denominator == 1 else parsed
    raise ValueError(f"Field {field_name!r} cannot convert {val!r} to exact rational")


def _coerce_value(val: Any) -> Any:
    if isinstance(val, float):
        raise ValueError("Float values are forbidden; use exact int, Fraction, or decimal JSON")
    if isinstance(val, Fraction):
        return int(val.numerator) if val.denominator == 1 else val
    if isinstance(val, Mapping) and set(val.keys()) == {"num", "den"}:
        frac = Fraction(int(val["num"]), int(val["den"]))
        return int(frac.numerator) if frac.denominator == 1 else frac
    if isinstance(val, list):
        return tuple(_coerce_value(item) for item in val)
    return val


def _parse_attrs(raw_attrs: Any) -> tuple[tuple[tuple[str, str], Any], ...]:
    if not raw_attrs:
        return ()
    out: list[tuple[tuple[str, str], Any]] = []
    if isinstance(raw_attrs, Mapping):
        for k, v in raw_attrs.items():
            if isinstance(v, Mapping) and set(v.keys()) != {"num", "den"}:
                for attr_k, attr_v in v.items():
                    out.append(((str(k), str(attr_k)), _coerce_value(attr_v)))
            elif isinstance(k, str) and "." in k:
                ent, _, attr_k = k.partition(".")
                out.append(((ent, attr_k), _coerce_value(v)))
            else:
                raise ValueError(f"Invalid attrs mapping entry for key {k!r}")
        return tuple(out)
    if isinstance(raw_attrs, Sequence) and not isinstance(raw_attrs, (str, bytes)):
        for item in raw_attrs:
            if (
                isinstance(item, Sequence)
                and not isinstance(item, (str, bytes))
                and len(item) == 2
                and isinstance(item[0], Sequence)
                and len(item[0]) == 2
            ):
                out.append(((str(item[0][0]), str(item[0][1])), _coerce_value(item[1])))
            elif isinstance(item, Sequence) and not isinstance(item, (str, bytes)) and len(item) == 3:
                out.append(((str(item[0]), str(item[1])), _coerce_value(item[2])))
            else:
                raise ValueError(f"Invalid attrs item {item!r}")
        return tuple(out)
    raise ValueError("RelationalState.attrs must be a mapping or list")


def _parse_views(raw_views: Any) -> tuple[tuple[tuple[str, str, str], Any], ...]:
    if not raw_views:
        return ()
    out: list[tuple[tuple[str, str, str], Any]] = []
    if isinstance(raw_views, Mapping):
        for viewer, targets in raw_views.items():
            if not isinstance(targets, Mapping):
                raise ValueError(f"Invalid views entry for viewer {viewer!r}")
            for target, keys in targets.items():
                if not isinstance(keys, Mapping):
                    raise ValueError(f"Invalid views entry for target {target!r}")
                for key, val in keys.items():
                    out.append(((str(viewer), str(target), str(key)), _coerce_value(val)))
        return tuple(out)
    if isinstance(raw_views, Sequence) and not isinstance(raw_views, (str, bytes)):
        for item in raw_views:
            if (
                isinstance(item, Sequence)
                and not isinstance(item, (str, bytes))
                and len(item) == 2
                and isinstance(item[0], Sequence)
                and len(item[0]) == 3
            ):
                out.append(
                    ((str(item[0][0]), str(item[0][1]), str(item[0][2])), _coerce_value(item[1]))
                )
            elif isinstance(item, Sequence) and not isinstance(item, (str, bytes)) and len(item) == 4:
                out.append(((str(item[0]), str(item[1]), str(item[2])), _coerce_value(item[3])))
            else:
                raise ValueError(f"Invalid views item {item!r}")
        return tuple(out)
    raise ValueError("RelationalState.views must be a mapping or list")


def _parse_triples(raw: Any, field_name: str) -> frozenset[tuple[str, str, str]]:
    if not raw:
        return frozenset()
    out: set[tuple[str, str, str]] = set()
    for item in raw:
        if not isinstance(item, Sequence) or isinstance(item, (str, bytes)) or len(item) != 3:
            raise ValueError(f"{field_name} entries must be 3-tuples, got {item!r}")
        out.add((str(item[0]), str(item[1]), str(item[2])))
    return frozenset(out)


def _parse_relational_state(raw: Mapping[str, Any], index: int) -> RelationalState:
    state_id = str(raw.get("state_id") or raw.get("id") or f"s{index}")
    attrs = _parse_attrs(raw.get("attrs"))
    edges = _parse_triples(raw.get("edges"), "edges")
    views = _parse_views(raw.get("views"))
    transitions = _parse_triples(raw.get("transitions"), "transitions")

    if "entities" in raw and raw["entities"] is not None:
        entities = frozenset(str(e) for e in raw["entities"])
    else:
        inferred: set[str] = set()
        for (ent, _), _ in attrs:
            inferred.add(ent)
        for _, src, dst in edges:
            inferred.update((src, dst))
        for (vw, tgt, _), _ in views:
            inferred.update((vw, tgt))
        for ent, _, _ in transitions:
            inferred.add(ent)
        entities = frozenset(inferred)

    return RelationalState(
        state_id=state_id,
        entities=entities,
        attrs=attrs,
        edges=edges,
        views=views,
        transitions=transitions,
    )


def _parse_str_pairs(raw: Any) -> tuple[tuple[str, str], ...]:
    if not raw:
        return ()
    if isinstance(raw, Mapping):
        return tuple((str(k), str(v)) for k, v in raw.items())
    if isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        return tuple((str(pair[0]), str(pair[1])) for pair in raw)
    raise ValueError("Expected mapping or list of 2-element pairs")


def _parse_pred_map(raw: Any) -> tuple[tuple[str, PredicateSpec], ...]:
    if not raw:
        return ()
    items: list[tuple[Any, Any]]
    if isinstance(raw, Mapping):
        items = list(raw.items())
    elif isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        items = [(entry[0], entry[1]) for entry in raw]
    else:
        raise ValueError("binding.pred_map must be a mapping or list of [label, spec]")

    out: list[tuple[str, PredicateSpec]] = []
    for label, spec_raw in items:
        if not isinstance(spec_raw, Mapping):
            raise ValueError(f"PredicateSpec for {label!r} must be an object")
        req_obs = tuple(str(x) for x in spec_raw.get("required_obs", ()))
        spec = PredicateSpec(
            kind=str(spec_raw["kind"]),
            subject=str(spec_raw.get("subject", "")),
            key_or_rel=str(spec_raw.get("key_or_rel", "")),
            target_or_value=_coerce_value(spec_raw.get("target_or_value", True)),
            op=str(spec_raw.get("op", "==")),
            required_obs=req_obs,
        )
        out.append((str(label), spec))
    return tuple(out)


def _parse_direction_deltas(raw: Any) -> tuple[tuple[str, int | Fraction], ...]:
    if not raw:
        return ()
    items: list[tuple[Any, Any]]
    if isinstance(raw, Mapping):
        items = list(raw.items())
    elif isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        items = [(entry[0], entry[1]) for entry in raw]
    else:
        raise ValueError("binding.direction_deltas must be a mapping or list")
    return tuple((str(k), _to_exact_number(v, f"direction_deltas[{k!r}]")) for k, v in items)


def _parse_observable_reqs(raw: Any) -> tuple[tuple[str, tuple[str, ...]], ...]:
    if not raw:
        return ()
    items: list[tuple[Any, Any]]
    if isinstance(raw, Mapping):
        items = list(raw.items())
    elif isinstance(raw, Sequence) and not isinstance(raw, (str, bytes)):
        items = [(entry[0], entry[1]) for entry in raw]
    else:
        raise ValueError("binding.observable_reqs must be a mapping or list")
    return tuple((str(k), tuple(str(x) for x in v)) for k, v in items)


def parse_situation_spec_dict(data: Mapping[str, Any]) -> tuple[Situation, SituationBinding, tuple[str, ...]]:
    """Construct exact ``(Situation, SituationBinding, definitions)`` from parsed JSON."""
    sit_raw = data.get("situation", data)
    if not isinstance(sit_raw, Mapping):
        raise ValueError("Spec 'situation' must be a JSON object")

    raw_states = sit_raw.get("states")
    if not isinstance(raw_states, Sequence) or isinstance(raw_states, (str, bytes)) or not raw_states:
        raise ValueError("Situation spec requires a non-empty 'states' list")

    states = tuple(_parse_relational_state(st, idx) for idx, st in enumerate(raw_states))
    raw_st_trans = sit_raw.get("state_transitions", ())
    state_transitions = tuple(
        (str(t[0]), str(t[1]), str(t[2])) for t in raw_st_trans
    )

    name = str(sit_raw.get("name", "custom_situation"))
    domain = str(sit_raw.get("domain", "custom"))
    horizon = int(sit_raw.get("horizon", 16))
    missing_obs = tuple(str(x) for x in sit_raw.get("missing_observations", ()))
    obs_attr = str(sit_raw.get("obs_attr", "obs_sig"))
    ground_attr = str(sit_raw.get("ground_attr", "ground_ok"))
    quotient_entity = str(sit_raw.get("quotient_entity", "system"))

    situation = Situation(
        name=name,
        domain=domain,
        states=states,
        state_transitions=state_transitions,
        dynamics_rules=(),
        horizon=horizon,
        missing_observations=missing_obs,
        obs_attr=obs_attr,
        ground_attr=ground_attr,
        quotient_entity=quotient_entity,
    )

    bind_raw = data.get("binding", {})
    if not isinstance(bind_raw, Mapping):
        raise ValueError("Spec 'binding' must be a JSON object")

    avail_raw = bind_raw.get("available_observables")
    avail_obs = (
        frozenset(str(x) for x in avail_raw)
        if avail_raw is not None
        else SituationBinding(domain=domain).available_observables
    )

    binding = SituationBinding(
        domain=str(bind_raw.get("domain", domain)),
        entity_map=_parse_str_pairs(bind_raw.get("entity_map")),
        attr_map=_parse_str_pairs(bind_raw.get("attr_map")),
        edge_map=_parse_str_pairs(bind_raw.get("edge_map")),
        pred_map=_parse_pred_map(bind_raw.get("pred_map")),
        role_defs=_parse_str_pairs(bind_raw.get("role_defs")),
        direction_deltas=_parse_direction_deltas(bind_raw.get("direction_deltas")),
        observable_reqs=_parse_observable_reqs(bind_raw.get("observable_reqs")),
        active_agent=str(bind_raw.get("active_agent", "agent")),
        active_target=str(bind_raw.get("active_target", "target")),
        active_recipient=str(bind_raw.get("active_recipient", "recipient")),
        active_owner=str(bind_raw.get("active_owner", "owner")),
        active_prop=str(bind_raw.get("active_prop", "prop")),
        available_observables=avail_obs,
    )

    raw_defs = data.get("definitions", data.get("define", ()))
    if isinstance(raw_defs, str):
        defs_tuple: tuple[str, ...] = (raw_defs,) if raw_defs.strip() else ()
    elif isinstance(raw_defs, Sequence):
        defs_tuple = tuple(str(d) for d in raw_defs if str(d).strip())
    else:
        raise ValueError("Spec 'definitions' must be a string or list of strings")

    return situation, binding, defs_tuple


def load_situation_spec_json(spec_path: str | Path) -> tuple[Situation, SituationBinding, tuple[str, ...]]:
    """Load a custom JSON ``Situation`` + ``SituationBinding`` using ``parse_float=Fraction``."""
    raw_text = Path(spec_path).read_text(encoding="utf-8")
    parsed = json.loads(raw_text, parse_float=Fraction, parse_constant=_reject_nonfinite)
    if not isinstance(parsed, Mapping):
        raise ValueError(f"Spec {spec_path} must be a JSON object")
    return parse_situation_spec_dict(parsed)


def _resolve_situation_and_binding(
    situation_name: str | None,
    spec_path: str | None,
) -> tuple[Situation, SituationBinding, tuple[str, ...]]:
    if situation_name is not None:
        builtins = build_five_domain_situations()
        if situation_name not in builtins:
            avail = ", ".join(sorted(builtins))
            raise ValueError(f"Unknown built-in situation {situation_name!r}. Available: {avail}")
        sit, bind = builtins[situation_name]
        return sit, bind, ()
    if spec_path is not None:
        return load_situation_spec_json(spec_path)
    raise ValueError("Either --situation or --spec is required")


def _apply_definitions(
    definitions: Sequence[str],
    *,
    registry: VerbRegistry | None = None,
    context_school: str | None = None,
) -> tuple[VerbRegistry, list[VerbSchema]]:
    reg = registry if registry is not None else default_verb_registry()
    defined: list[VerbSchema] = []
    for raw_def in definitions:
        text = raw_def.strip()
        if not text:
            continue
        schema, reg = define_verb_from_chinese(
            text,
            registry=reg,
            context_school=context_school,
        )
        defined.append(schema)
    return reg, defined


def _collect_rule2_diagnostics(expr: SemExpr | None, extra_glyphs: Sequence[str] = ()) -> list[dict[str, str]]:
    glyphs: list[str] = []
    if expr is not None:
        seen: set[int] = set()

        def walk(node: SemExpr) -> None:
            nid = id(node)
            if nid in seen:
                return
            seen.add(nid)
            if node.kind is OperatorKind.UNMAPPED_YET and node.label not in glyphs:
                glyphs.append(node.label)
            for child in node.args:
                walk(child)
            for _, rval in node.roles:
                walk(rval)

        walk(expr)
    for g in extra_glyphs:
        if g not in glyphs:
            glyphs.append(g)
    return [
        {"glyph": g, "status": "依然未知", "rule2": "unmapped_yet_zero_hits_still_unknown"}
        for g in glyphs
    ]


def _compile_exit_code(res: ParseResult) -> int:
    if res.ok:
        return 0
    codes = {d.code for d in res.diagnostics}
    if any(c.startswith(("E-FW2", "E-READ")) for c in codes):
        return 4
    if "E-EMPTY" in codes:
        return 2
    return 4


def _judgment_exit_code(verdict: VerdictKind) -> int:
    if verdict is VerdictKind.REFUTED:
        return 3
    if verdict is VerdictKind.FIREWALL_BLOCKED:
        return 4
    return 0


def _target_b_exit_code(res: Mapping[str, Any]) -> int:
    raw_code = res.get("exit_code")
    if isinstance(raw_code, int) and not isinstance(raw_code, bool):
        return raw_code
    verdict = str(res.get("verdict", ""))
    if verdict == "FIREWALL_BLOCKED":
        return 4
    return prc_ir.verdict_exit_code(verdict)


def _format_compile_text(payload: Mapping[str, Any]) -> str:
    lines = [
        f"ok: {payload['ok']}",
        f"input: {payload['source']} ({payload['input_kind']})",
        f"stratum: {payload.get('stratum')}",
        f"clause_structure: {payload.get('clause_structure')}",
        f"natural_zh: {payload.get('natural_zh')}",
        f"overall_certification: {payload['overall_certification']}",
    ]
    if payload.get("lean_anchors"):
        lines.append(f"lean_anchors: {', '.join(payload['lean_anchors'])}")
    if payload.get("defined_verbs"):
        names = [v["name"] for v in payload["defined_verbs"]]
        lines.append(f"defined_verbs: {', '.join(names)}")
    if payload.get("rule2_diagnostics"):
        unm = [d["glyph"] for d in payload["rule2_diagnostics"]]
        lines.append(f"rule2_unmapped_yet: {', '.join(unm)} (依然未知)")
    if payload.get("diagnostics"):
        lines.append("diagnostics:")
        for d in payload["diagnostics"]:
            lines.append(f"  - [{d['code']}] {d['message']}")
    if "zh_grammar_comparison" in payload:
        cmp_data = payload["zh_grammar_comparison"]
        align = cmp_data.get("alignment", {})
        lines.append(f"zh_grammar_fw2_agreed: {align.get('fw2_agreed')}")
        if align.get("discrepancies"):
            lines.append(f"zh_grammar_discrepancies: {', '.join(align['discrepancies'])}")
    if "kernel_verification" in payload:
        kv = payload["kernel_verification"]
        lines.append(
            f"kernel_verification: {kv.get('status')} "
            f"(ok={kv.get('ok')}, kernel_verified={kv.get('kernel_verified')}, "
            f"python_agree={kv.get('python_agree')})"
        )
        if kv.get("error_codes"):
            lines.append(f"kernel_error_codes: {', '.join(str(c) for c in kv['error_codes'])}")
        if kv.get("differential_mismatches"):
            lines.append(
                f"kernel_differential_mismatches: {', '.join(kv['differential_mismatches'])}"
            )
    return "\n".join(lines)


def _run_kernel_verification(expr: SemExpr | None) -> tuple[dict[str, Any], int]:
    """Run ``daoli-cgg`` WASM Op 12 plus the Python differential; return (report, exit_code).

    Exit code: ``0`` when the kernel/FW2/Rule 2 report is ``ok`` and Python and Rust
    agree; ``4`` when the report is ``ok == False`` or the two referees disagree;
    ``2`` when the WASM or Node is unavailable (an environment failure, not a verdict).
    """
    if expr is None:
        return (
            {
                "ok": False,
                "status": "NO_EXPR",
                "kernel_verified": False,
                "error": {"code": "E-CGG-NO-EXPR", "message": "No compiled expression to verify"},
                "error_codes": ["E-CGG-NO-EXPR"],
                "overall_certification": OVERALL_CERTIFICATION,
            },
            4,
        )
    diff = differential_check_cgg_wasm(expr)
    report: dict[str, Any] = dict(diff["wasm_result"])
    report["python_agree"] = diff["agree"]
    report["differential_mismatches"] = diff["mismatches"]
    report["python_verdict"] = diff["python_verdict"]
    status = str(report.get("status", ""))
    if status in ENVIRONMENT_STATUSES:
        return report, 2
    if report.get("ok") is False or not diff["agree"]:
        return report, 4
    return report, 0


def _format_judge_text(payload: Mapping[str, Any]) -> str:
    j = payload["judgment"]
    lines = [
        f"verdict: {j['verdict']}",
        f"situation: {payload['situation']} ({payload['domain']})",
        f"expr_kind: {j.get('expr_kind')}",
        f"reasons: {', '.join(j.get('reasons', ())) or '(none)'}",
        f"overall_certification: {payload['overall_certification']}",
    ]
    if j.get("missing_premises"):
        lines.append(f"missing_premises: {', '.join(j['missing_premises'])}")
    if j.get("firewall_flags"):
        lines.append(f"firewall_flags: {', '.join(j['firewall_flags'])}")
    if j.get("witness") is not None:
        lines.append(f"witness: {json.dumps(_json_safe(j['witness']), ensure_ascii=False)}")
    if payload.get("rule2_diagnostics"):
        unm = [d["glyph"] for d in payload["rule2_diagnostics"]]
        lines.append(f"rule2_unmapped_yet: {', '.join(unm)} (依然未知)")
    if "ablation" in payload:
        ab = payload["ablation"]
        lines.append(f"ablation_essential: {', '.join(ab.get('essential_premises', ())) or '(none)'}")
        lines.append(f"ablation_redundant: {', '.join(ab.get('redundant_premises', ())) or '(none)'}")
    if "verb_comparison" in payload:
        vc = payload["verb_comparison"]
        lines.append(f"verb_comparison: {', '.join(sorted(vc.get('interventions', ())))}")
    return "\n".join(lines)


def _format_target_b_text(payload: Mapping[str, Any]) -> str:
    lines = [
        f"verdict: {payload.get('verdict')}",
        f"schema: {payload.get('schema')}",
        f"situation: {payload.get('situation')}",
        f"exit_code: {payload.get('exit_code')}",
        f"overall_certification: {payload['overall_certification']}",
    ]
    if payload.get("firewall_flags"):
        lines.append(f"firewall_flags: {', '.join(payload['firewall_flags'])}")
    if payload.get("witness") is not None:
        lines.append(f"witness: {json.dumps(_json_safe(payload['witness']), ensure_ascii=False)}")
    if payload.get("rule2_diagnostics"):
        unm = [d["glyph"] for d in payload["rule2_diagnostics"]]
        lines.append(f"rule2_unmapped_yet: {', '.join(unm)} (依然未知)")
    return "\n".join(lines)


def _emit_error(message: str, *, as_json: bool, verdict: str = "INVALID_INPUT", exit_code: int = 2) -> int:
    if as_json:
        print(
            json.dumps(
                {
                    "ok": False,
                    "verdict": verdict,
                    "exit_code": exit_code,
                    "error": message,
                    "overall_certification": OVERALL_CERTIFICATION,
                },
                indent=2,
                ensure_ascii=False,
            )
        )
    else:
        print(message, file=sys.stderr)
    return exit_code


def handle_zh_compile(args: argparse.Namespace) -> int:
    """Execute ``zh-compile`` subcommand and return exit code."""
    try:
        text, src_kind = _read_sentence_or_file(args.target)
    except (OSError, FileNotFoundError) as exc:
        return _emit_error(str(exc), as_json=args.as_json, exit_code=2)

    eff_school = _normalize_school(args.school)
    try:
        reg, defined = _apply_definitions(args.define or (), context_school=eff_school)
    except FirewallError as exc:
        return _emit_error(str(exc), as_json=args.as_json, verdict="FIREWALL_BLOCKED", exit_code=4)
    except ValueError as exc:
        return _emit_error(f"Invalid --define specification: {exc}", as_json=args.as_json, exit_code=2)

    res = compile_chinese_sentence(text, context_school=eff_school, registry=reg)
    rule2_diags = _collect_rule2_diagnostics(res.expr, res.unmapped_glyphs)
    exit_code = _compile_exit_code(res)

    payload: dict[str, Any] = {
        "ok": res.ok,
        "verdict": "FIREWALL_BLOCKED" if exit_code == 4 and any(
            d.code.startswith(("E-FW2", "E-READ")) for d in res.diagnostics
        ) else ("COMPILED_OK" if res.ok else "COMPILE_ERROR"),
        "exit_code": exit_code,
        "source": text,
        "input_kind": src_kind,
        "school": args.school or "neutral",
        "natural_zh": res.natural_zh,
        "clause_structure": res.clause_structure,
        "stratum": res.expr.taint.stratum.value if res.expr is not None else None,
        "lean_anchors": list(res.expr.lean_anchors) if res.expr is not None else [],
        "expr": res.expr.to_dict() if res.expr is not None else None,
        "unmapped_glyphs": list(res.unmapped_glyphs),
        "rule2_diagnostics": rule2_diags,
        "ambiguities": list(res.ambiguities),
        "diagnostics": [
            {"code": d.code, "message": d.message, "span": list(d.span)}
            for d in res.diagnostics
        ],
        "defined_verbs": [
            {"name": s.name, "roles": list(s.roles), "source": s.source}
            for s in defined
        ],
        "overall_certification": OVERALL_CERTIFICATION,
    }

    if args.compare_zh_grammar:
        payload["zh_grammar_comparison"] = compare_zh_grammar_and_semantic_compiler(
            text,
            context_school=eff_school,
            registry=reg,
        )

    if getattr(args, "verify_kernel", False):
        kv_report, kv_exit = _run_kernel_verification(res.expr)
        payload["kernel_verification"] = kv_report
        if exit_code == 0 and kv_exit != 0:
            exit_code = kv_exit
            payload["exit_code"] = exit_code
            if kv_exit == 4:
                payload["verdict"] = "KERNEL_VERIFICATION_FAILED"

    safe_payload = _json_safe(payload)
    if args.as_json:
        print(json.dumps(safe_payload, indent=2, ensure_ascii=False))
    else:
        print(_format_compile_text(safe_payload))
    return exit_code


def handle_zh_judge(args: argparse.Namespace) -> int:
    """Execute ``zh-judge`` subcommand and return exit code."""
    try:
        text, src_kind = _read_sentence_or_file(args.target)
        sit, bind, spec_defs = _resolve_situation_and_binding(args.situation, args.spec)
    except (OSError, FileNotFoundError, json.JSONDecodeError, ValueError, TypeError) as exc:
        return _emit_error(str(exc), as_json=args.as_json, exit_code=2)

    eff_school = _normalize_school(args.school)
    all_defs = [*spec_defs, *(args.define or ())]
    try:
        reg, defined = _apply_definitions(all_defs, context_school=eff_school)
    except FirewallError as exc:
        return _emit_error(str(exc), as_json=args.as_json, verdict="FIREWALL_BLOCKED", exit_code=4)
    except ValueError as exc:
        return _emit_error(f"Invalid --define specification: {exc}", as_json=args.as_json, exit_code=2)

    compiled = compile_chinese_sentence(
        text,
        context_school=eff_school,
        custom_lexicon=derive_binding_lexicon(bind),
        registry=reg,
    )
    judgment: SituationalJudgment = judge_sentence_in_situation(
        text,
        sit,
        bind,
        registry=reg,
        context_school=eff_school,
    )
    exit_code = _judgment_exit_code(judgment.verdict)
    rule2_diags = _collect_rule2_diagnostics(compiled.expr, compiled.unmapped_glyphs)

    payload: dict[str, Any] = {
        "source": text,
        "input_kind": src_kind,
        "situation": sit.name,
        "domain": sit.domain,
        "school": args.school or "neutral",
        "exit_code": exit_code,
        "judgment": asdict(judgment),
        "unmapped_glyphs": list(compiled.unmapped_glyphs),
        "rule2_diagnostics": rule2_diags,
        "defined_verbs": [
            {"name": s.name, "roles": list(s.roles), "source": s.source}
            for s in defined
        ],
        "overall_certification": OVERALL_CERTIFICATION,
    }

    if args.ablate:
        try:
            payload["ablation"] = ablate_sentence_premises(
                text,
                sit,
                bind,
                registry=reg,
                context_school=eff_school,
            )
        except FirewallError as exc:
            payload["ablation"] = {
                "error": str(exc),
                "verdict": VerdictKind.FIREWALL_BLOCKED.value,
                "overall_certification": OVERALL_CERTIFICATION,
            }

    if args.compare_verbs is not None:
        verbs_flat: list[str] = []
        for item in args.compare_verbs:
            for part in item.split(","):
                cleaned = part.strip()
                if cleaned:
                    verbs_flat.append(cleaned)
        verbs_arg = tuple(verbs_flat) if verbs_flat else None
        payload["verb_comparison"] = compare_verb_interventions(
            sit,
            bind,
            verbs=verbs_arg,
            registry=reg,
        )

    safe_payload = _json_safe(payload)
    if args.as_json:
        print(json.dumps(safe_payload, indent=2, ensure_ascii=False))
    else:
        print(_format_judge_text(safe_payload))
    return exit_code


def handle_zh_target_b(args: argparse.Namespace) -> int:
    """Execute ``zh-target-b`` subcommand and return exit code."""
    try:
        text, src_kind = _read_sentence_or_file(args.target)
        sit, bind, spec_defs = _resolve_situation_and_binding(args.situation, args.spec)
    except (OSError, FileNotFoundError, json.JSONDecodeError, ValueError, TypeError) as exc:
        return _emit_error(str(exc), as_json=args.as_json, exit_code=2)

    all_defs = [*spec_defs, *(args.define or ())]
    try:
        reg, defined = _apply_definitions(all_defs)
    except FirewallError as exc:
        return _emit_error(str(exc), as_json=args.as_json, verdict="FIREWALL_BLOCKED", exit_code=4)
    except ValueError as exc:
        return _emit_error(f"Invalid --define specification: {exc}", as_json=args.as_json, exit_code=2)

    compiled = compile_chinese_sentence(
        text,
        custom_lexicon=derive_binding_lexicon(bind),
        registry=reg,
    )
    rule2_diags = _collect_rule2_diagnostics(compiled.expr, compiled.unmapped_glyphs)

    if compiled.expr is None:
        codes = {d.code for d in compiled.diagnostics}
        if any(c.startswith(("E-FW2", "E-READ")) for c in codes):
            payload = {
                "schema": "firewall2_blocked",
                "verdict": "FIREWALL_BLOCKED",
                "exit_code": 4,
                "source": text,
                "input_kind": src_kind,
                "situation": sit.name,
                "witness": None,
                "firewall_flags": [f"[{d.code}] {d.message}" for d in compiled.diagnostics],
                "unmapped_glyphs": list(compiled.unmapped_glyphs),
                "rule2_diagnostics": rule2_diags,
                "overall_certification": OVERALL_CERTIFICATION,
            }
            safe_payload = _json_safe(payload)
            if args.as_json:
                print(json.dumps(safe_payload, indent=2, ensure_ascii=False))
            else:
                print(_format_target_b_text(safe_payload))
            return 4
        msg = "; ".join(f"[{d.code}] {d.message}" for d in compiled.diagnostics) or "Compilation failed"
        return _emit_error(msg, as_json=args.as_json, exit_code=2)

    tb_res = export_to_target_b_claim(
        compiled.expr,
        sit,
        binding=bind,
        verify_lean=bool(args.verify_lean),
    )
    exit_code = _target_b_exit_code(tb_res)
    payload = {
        "source": text,
        "input_kind": src_kind,
        "situation": sit.name,
        "domain": sit.domain,
        "defined_verbs": [
            {"name": s.name, "roles": list(s.roles), "source": s.source}
            for s in defined
        ],
        "unmapped_glyphs": list(compiled.unmapped_glyphs),
        "rule2_diagnostics": rule2_diags,
        **tb_res,
        "exit_code": exit_code,
    }
    safe_payload = _json_safe(payload)
    if args.as_json:
        print(json.dumps(safe_payload, indent=2, ensure_ascii=False))
    else:
        print(_format_target_b_text(safe_payload))
    return exit_code


def add_zh_compiler_commands(sub: argparse._SubParsersAction) -> None:
    """Register ``zh-compile``, ``zh-judge``, and ``zh-target-b`` onto ``sub``."""
    p_comp = sub.add_parser(
        "zh-compile",
        help="Compile a Chinese sentence (or file) into stratified SemExpr AST.",
    )
    p_comp.add_argument("target", help="Chinese sentence or path to UTF-8 text file.")
    p_comp.add_argument(
        "--school",
        choices=SCHOOL_CHOICES,
        default=None,
        help="Disambiguation school context.",
    )
    p_comp.add_argument(
        "--define",
        action="append",
        default=[],
        help="Live Chinese verb definition (X者，Y也) to register before compiling.",
    )
    p_comp.add_argument(
        "--compare-zh-grammar",
        action="store_true",
        help="Compare semantic_compiler output with daoli.zh_grammar temporal & Rule 2 checks.",
    )
    p_comp.add_argument(
        "--verify-kernel",
        action="store_true",
        dest="verify_kernel",
        help=(
            "Send the SemExpr's cgg-wall3-v1 wire through daoli-cgg WASM Op 12 "
            "(Rust FW2 re-check, Rule 2, daoli-kernel DCERT) and diff it against Python."
        ),
    )
    p_comp.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_judge = sub.add_parser(
        "zh-judge",
        help="Evaluate a Chinese sentence against a built-in or JSON relational situation.",
    )
    p_judge.add_argument("target", help="Chinese sentence or path to UTF-8 text file.")
    src_grp_j = p_judge.add_mutually_exclusive_group(required=True)
    src_grp_j.add_argument(
        "--situation",
        help="Built-in situation name (e.g. physical_cup_edge, ai_healthy, ai_self_sealing).",
    )
    src_grp_j.add_argument(
        "--spec",
        help="Path to custom JSON RelationalState + SituationBinding spec.",
    )
    p_judge.add_argument(
        "--define",
        action="append",
        default=[],
        help="Live Chinese verb definition (X者，Y也) to register before judging.",
    )
    p_judge.add_argument(
        "--ablate",
        action="store_true",
        help="Run premise ablation over conjuncts and observables.",
    )
    p_judge.add_argument(
        "--compare-verbs",
        nargs="*",
        default=None,
        help="Compare structural graph diffs of verbs on initial state (empty for defaults).",
    )
    p_judge.add_argument(
        "--school",
        choices=SCHOOL_CHOICES,
        default=None,
        help="Disambiguation school context.",
    )
    p_judge.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")

    p_tb = sub.add_parser(
        "zh-target-b",
        help="Lower a Chinese situational claim into PRC8 v2 Target B and verify.",
    )
    p_tb.add_argument("target", help="Chinese sentence or path to UTF-8 text file.")
    src_grp_tb = p_tb.add_mutually_exclusive_group(required=True)
    src_grp_tb.add_argument(
        "--situation",
        help="Built-in situation name (e.g. ai_healthy, ai_self_sealing).",
    )
    src_grp_tb.add_argument(
        "--spec",
        help="Path to custom JSON RelationalState + SituationBinding spec.",
    )
    p_tb.add_argument(
        "--define",
        action="append",
        default=[],
        help="Live Chinese verb definition (X者，Y也) to register before lowering.",
    )
    p_tb.add_argument(
        "--verify-lean",
        action="store_true",
        help="Run Lean witness verification inside daoli.target_b.",
    )
    p_tb.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")


def run_zh_compiler_command(args: argparse.Namespace) -> int:
    """Dispatch ``zh-compile``, ``zh-judge``, or ``zh-target-b`` namespace."""
    if args.command == "zh-compile":
        return handle_zh_compile(args)
    if args.command == "zh-judge":
        return handle_zh_judge(args)
    if args.command == "zh-target-b":
        return handle_zh_target_b(args)
    return 2


def build_zh_cli_parser() -> argparse.ArgumentParser:
    """Build standalone parser for ``python3 -B -m daoli.semantic_compiler.cli``."""
    parser = argparse.ArgumentParser(
        prog="daoli-zh",
        description="Chinese semantic compiler & live situational judgment CLI.",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    add_zh_compiler_commands(sub)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """Standalone CLI entry point for ``daoli.semantic_compiler.cli``."""
    parser = build_zh_cli_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    return run_zh_compiler_command(args)


__all__ = [
    "SCHOOL_CHOICES",
    "add_zh_compiler_commands",
    "build_zh_cli_parser",
    "handle_zh_compile",
    "handle_zh_judge",
    "handle_zh_target_b",
    "load_situation_spec_json",
    "main",
    "parse_situation_spec_dict",
    "run_zh_compiler_command",
]

if __name__ == "__main__":
    raise SystemExit(main())
