"""Target A Compiler: compiles Typed PRC IR obligations to CompilerTarget Lean 4.

Pure Python 3.11+ standard library (`-O`-safe, zero `assert` statements, exact `Fraction`).
Routes obligations across three Lean 4 target libraries:
  - `CompilerTarget` (`[S1/0ax]`, strict `[]` axioms)
  - `CompilerTarget.Way` (`«见道».«跨种同道收敛»`, strict `[]` axioms)
  - `CompilerTarget.Periphery` (`[S1/Std3]`, axioms subset of `{propext, Classical.choice, Quot.sound}`)
plus optional `DaoliDSL` (`use_dsl=True`) for surface macro elaboration.
"""

from __future__ import annotations

import copy
import hashlib
import hmac
import itertools
import json
import os
import re
import subprocess
import tempfile
import threading
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Collection, Mapping, Sequence

from . import lean_witness
from . import prc_ir as ir
from . import prc_surface as surf
from .prc_ir import (
    CORE_LIBRARY,
    DSL_LIBRARY,
    PERIPHERY_LIBRARY,
    STANDARD_AXIOMS,
    WAY_LIBRARY,
    ClaimDecl,
    LawDecl,
    MapDecl,
    OfferDecl,
    PairDecl,
    PrcBundle,
    RunMonitorDecl,
    SysDecl,
)
from .prc_surface import (
    BinderSpec,
    KNOWN_THEOREM_SPECS,
    TheoremSpec,
    load_manifest_theorem_specs,
)
from . import target_b

DEFAULT_IMPORT_MANIFEST_PATH = Path(__file__).resolve().parent / "prc_import_manifest.json"
DEFAULT_LEAN_TIMEOUT_SECONDS = 360
DEFAULT_PERIPHERY_LEAN_TIMEOUT_SECONDS = 900

_FORBIDDEN_TARGET_A_CORE = ir._FORBIDDEN_TARGET_A_CORE
_FORBIDDEN_TARGET_A_PERIPHERY = ir._FORBIDDEN_TARGET_A_PERIPHERY
_FORBIDDEN_TARGET_A_SYNTAX = ir._FORBIDDEN_TARGET_A_SYNTAX

_ALLOWED_CORE_IMPORTS: frozenset[str] = frozenset(
    {CORE_LIBRARY, WAY_LIBRARY, DSL_LIBRARY}
)
_ALLOWED_PERIPHERY_IMPORTS: frozenset[str] = _ALLOWED_CORE_IMPORTS | frozenset(
    {PERIPHERY_LIBRARY}
)
_IMPORT_ORDER: tuple[str, ...] = (
    CORE_LIBRARY,
    WAY_LIBRARY,
    PERIPHERY_LIBRARY,
    DSL_LIBRARY,
)
_LEAN_PROP_ATOM_RE = ir._LEAN_PROP_ATOM_RE
_LEAN_RESERVED_ATOMS = ir._LEAN_RESERVED_ATOMS
_is_valid_lean_atom = ir._is_valid_lean_atom
_validate_repo_module = ir._validate_repo_module
_norm_key = ir._norm_key
_OPERATOR_ALIASES = ir._OPERATOR_ALIASES
_TYPE_TOKEN_RE = ir._TYPE_TOKEN_RE
_type_key = ir._type_key
_safe_ident = ir._safe_ident
_same_ir = ir.same_ir
_wrap_commitments = ir._wrap_commitments
_collect_prop_atoms = ir._collect_prop_atoms
_elaborate_prop_aliases = ir._elaborate_prop_aliases
_emit_prop_ast_lean = ir._emit_prop_ast_lean

_THEOREM_SPEC_LIST = surf._THEOREM_SPEC_LIST
_ALIAS_INDEX = surf._ALIAS_INDEX
_manifest_entry_aliases = surf._manifest_entry_aliases
_find_builtin_spec_for_entry = surf._find_builtin_spec_for_entry
_required_telescope_binder = surf._required_telescope_binder
_render_manifest_signature = surf._render_manifest_signature
_manifest_entry_to_theorem_spec = surf._manifest_entry_to_theorem_spec
_load_manifest_entries = surf._load_manifest_entries
_selected_context = surf._selected_context
_check_theorem_stratum = surf._check_theorem_stratum
_QUOTIENT_BINDER_NAMES = surf._QUOTIENT_BINDER_NAMES
_STRUCTURED_PREMISES = surf._STRUCTURED_PREMISES
_match_premise_binder = surf._match_premise_binder
_theorem_signature_and_proof = surf._theorem_signature_and_proof
_entry_from_dict = surf._entry_from_dict
_template_ir = surf._template_ir
_manifest_conclusion_matches = surf._manifest_conclusion_matches


def _strip_lean_comments(source: str) -> str:
    return lean_witness.strip_lean_comments(source)


def _extract_lean_imports(
    stripped_source: str, allowed_imports: frozenset[str],
) -> tuple[list[str], str | None]:
    found, error = lean_witness.extract_lean_imports(stripped_source, allowed_imports)
    ordered = [m for m in _IMPORT_ORDER if m in found]
    return ordered + [m for m in found if m not in ordered], error


def _find_target_decl(bundle: PrcBundle) -> LawDecl | ClaimDecl | PairDecl | None:
    selectors = ir.validate_bundle_selectors(bundle)
    if "pair_id" in selectors and not selectors.keys() & {"law_id", "claim_id", "target_claim_id"}:
        return selectors["pair_id"]
    obligation = ir.select_obligation_decl(bundle)
    if obligation is not None:
        return obligation
    pairs = [d for d in bundle.declarations if isinstance(d, PairDecl)]
    if len(pairs) > 1:
        raise ValueError("Ambiguous pair target: provide an explicit selector")
    return next(iter(pairs), None)


def resolve_theorem_target(
    bundle: PrcBundle,
    decl: LawDecl | ClaimDecl | PairDecl | None = None,
    *,
    manifest: Any = None,
) -> dict[str, Any]:
    """Resolve the Target A theorem specification, target Lean library, and axiom profile."""
    if decl is None:
        decl = _find_target_decl(bundle)
    specs, alias_index = load_manifest_theorem_specs(manifest=manifest, bundle=bundle)

    candidates: list[str] = []
    q = bundle.query
    for key in ("theorem", "law", "kind", "schema", "query_kind"):
        if key in q and q[key] is not None:
            candidates.append(str(q[key]))
    if decl is not None:
        candidates.append(decl.id)
        if isinstance(decl, (LawDecl, ClaimDecl)):
            conc = decl.conclusion
            if isinstance(conc, Mapping) and "op" in conc:
                candidates.append(str(conc["op"]))
        if isinstance(decl, PairDecl):
            candidates.append("coupled_pair_scale")
    if isinstance(bundle.raw.get("core_law"), str):
        candidates.append(bundle.raw["core_law"])

    registered = {s.manifest_entry["id"]: s for s in specs.values() if s.manifest_entry}
    entry_id = q.get("manifest_entry_id")
    meta = bundle.metadata.get("manifest_entry")
    if entry_id is None and "theorem" in q and meta and q["theorem"] in (
            meta.get("decl"), meta.get("en_decl"), meta.get("upstream_decl")):
        entry_id = meta["id"]
    matched = None
    if entry_id is not None:
        if meta is not None and entry_id != meta["id"]:
            raise ValueError("Manifest entry selector conflicts with metadata.manifest_entry")
        if not isinstance(entry_id, str) or entry_id not in registered:
            raise ValueError(f"Unknown manifest entry: {entry_id!r}")
        matched = registered[entry_id]
        entry = matched.manifest_entry
        if "theorem" in q and _norm_key(q["theorem"]) not in (
            matched.aliases | {_norm_key(entry[k]) for k in ("decl", "en_decl", "upstream_decl") if entry.get(k)}
        ):
            raise ValueError("Theorem conflicts with the selected manifest entry")
    elif "theorem" in q:
        name = q["theorem"]
        if not isinstance(name, str) or not name:
            raise ValueError("query.theorem requires a nonempty name")
        matched = registered.get(name) or alias_index.get(_norm_key(name))
        if matched is None:
            matches = [s for s in registered.values() if name in {
                s.manifest_entry.get(k) for k in ("decl", "en_decl", "upstream_decl")}]
            if len(matches) > 1:
                raise ValueError("Ambiguous proof term: select a manifest_entry_id")
            matched = matches[0] if matches else None
    else:
        matched = next((alias_index[_norm_key(c)] for c in candidates
                        if _norm_key(c) in alias_index), None)

    # Fall back to Periphery detection if any SysDecl/LawDecl marks S1/Std3 or realPeriphery
    if matched is None:
        system = _selected_context(bundle, SysDecl, "system_id")
        is_periphery = (system is not None and (
            system.is_continuous_periphery or system.scale_sort == "realPeriphery"
        )) or (isinstance(decl, (LawDecl, ClaimDecl)) and decl.stratum == "S1/Std3")
        if is_periphery:
            return {
                "spec": None,
                "target_lib": PERIPHERY_LIBRARY,
                "allowed_axioms": STANDARD_AXIOMS,
                "resolved_theorem": str(q.get("theorem", "")),
            }
        return {
            "spec": None,
            "target_lib": CORE_LIBRARY,
            "allowed_axioms": frozenset(),
            "resolved_theorem": str(q.get("theorem", "")),
        }

    if isinstance(decl, (LawDecl, ClaimDecl)):
        _check_theorem_stratum(decl.stratum, matched)
    return {
        "spec": matched,
        "target_lib": matched.target_lib,
        "allowed_axioms": matched.allowed_axioms,
        "resolved_theorem": matched.lean_thm,
    }


def _conclusion_matches_spec(bundle: PrcBundle, law: LawDecl | ClaimDecl | PairDecl, spec: TheoremSpec) -> bool:
    if isinstance(law, PairDecl):
        conc = law.raw.get("conclusion")
        if conc is None or conc == {}:
            return not spec.is_dynamic_manifest and spec.builtin_spec_id == "coupled_pair_scale"
    else:
        if law.raw.get("expr") is not None:
            return False
        conc = law.conclusion
    if not isinstance(conc, Mapping):
        return False
    entry = spec.manifest_entry or {}
    if _manifest_conclusion_matches(conc, entry):
        return True
    # Legacy IR uses theorem/schema opcodes as explicit shorthand references.
    op = str(conc.get("op", ""))
    if set(conc) == {"op"} and _norm_key(op) in spec.aliases | {_norm_key(spec.spec_id)}:
        return True
    if spec.is_dynamic_manifest:
        return False
    if spec.builtin_spec_id == "competing_clocks_iff":
        if op == "iff" and set(conc) == {"op", "left", "right"}:
            left, right = conc.get("left", {}), conc.get("right", {})
            return (isinstance(left, Mapping) and isinstance(right, Mapping)
                    and set(left) == {"op", "clocks"} and set(right) == {"op", "clocks"}
                    and left["op"] == "exists_escape" and right["op"] == "window_open"
                    and isinstance(left["clocks"], str) and _same_ir(left["clocks"], right["clocks"])
                    and ("system_id" not in bundle.query or left["clocks"] == bundle.query["system_id"]))
        return False
    if spec.builtin_spec_id == "diagonal_incomplete":
        return conc == {"op": "forall_stage_unsaid_gap"}
    if spec.builtin_spec_id == "cross_species_way":
        return conc in ({"op": "SeeingTheWayBundle"}, {"op": "TenConjunctionWay"})
    if spec.builtin_spec_id == "dv_gap_eq_kl":
        return conc == {"op": "eq", "left": "riskSensitiveValue S π ℓ θ - dvObjective S π ℓ θ q",
                        "right": "(1 / θ) * divergence S q (tiltedLaw S π ℓ θ)"}
    return False


_is_prop_ast = ir.is_prop_ast


def _query_law(bundle: PrcBundle) -> LawDecl:
    premises = bundle.query.get("premises", [])
    conclusion = bundle.query.get("conclusion", {})
    if isinstance(conclusion, bool):
        conclusion = {"op": "bool", "value": conclusion}
    if (not isinstance(conclusion, Mapping) or not isinstance(premises, (list, tuple))
            or any(not isinstance(p, Mapping) for p in premises)):
        raise ValueError("Query premises and conclusion require IR proposition nodes")
    return ir._parse_decl({"id": "query", "kind": "law", "premises": premises,
                           "conclusion": conclusion})


class _QueryOverride(ValueError):
    """A compiler obligation override, reported with the static rejection exit code."""


def _validate_query_obligation(bundle: PrcBundle, decl: LawDecl | ClaimDecl | PairDecl | None) -> None:
    sources = ir.query_selector_sources(bundle)
    envs = ([decl.raw["env"]] if decl is not None and "env" in decl.raw else [])
    envs.extend(source["env"] for source in sources if "env" in source)
    if envs and (not isinstance(envs[0], Mapping) or any(not _same_ir(envs[0], env) for env in envs[1:])):
        raise _QueryOverride("Conflicting query environments")
    if decl is None:
        return
    for source in sources:
        for key in ("premises", "conclusion", "expr"):
            if key not in source:
                continue
            authored = getattr(decl, key, decl.raw.get(key))
            if not _same_ir(authored, source[key], proposition=key in {"premises", "conclusion"}):
                detail = f"query.{key} conflicts with the authored declaration"
                if source is bundle.query and key in ("premises", "conclusion"):
                    raise ValueError(detail)
                raise _QueryOverride(detail)


def localize_missing_premises(
    bundle: PrcBundle,
    law: LawDecl | ClaimDecl | PairDecl | None = None,
    *,
    manifest: Any = None,
) -> dict[str, Any]:
    """Check submitted premises against the ordered dependent theorem telescope."""
    law = law or _find_target_decl(bundle)
    _validate_query_obligation(bundle, law)
    resolved = resolve_theorem_target(bundle, law, manifest=manifest)
    return _localize_obligation(bundle, law, resolved)


def _localize_obligation(bundle: PrcBundle, law: LawDecl | ClaimDecl | PairDecl | None,
                         resolved: Mapping[str, Any]) -> dict[str, Any]:
    spec: TheoremSpec | None = resolved["spec"]
    if spec is None:
        return {
            "theorem": resolved["resolved_theorem"] or (law.id if law else ""),
            "target_lib": resolved["target_lib"],
            "missing_premises": [], "satisfied_binders": [],
            "complete": "theorem" not in bundle.query,
        }

    law = law or _query_law(bundle)
    premises = law.premises if isinstance(law, (LawDecl, ClaimDecl)) else law.raw.get("premises", ())
    missing: list[dict[str, Any]] = []
    used: set[str] = set()

    def record(name: str, role: str, expected: str, location: str) -> None:
        missing.append({"theorem": spec.lean_thm, "missing_binder": name, "role": role,
                        "expected_type": expected, "ir_location": location})

    params = getattr(law, "params", {})
    telescope = {row["name"]: row["type"] for row in (spec.manifest_entry or {}).get("telescope", ())}
    # Shorthand lowering installs the registered telescope itself as params.
    shadowed = set(law.aliases) | {name for name, _, _ in law.let_aliases}
    shadowed.update(ir._decl_bindings(law))
    shadowed.update(vo["id"] for vo in law.raw.get("val_obj_decls", ()) if isinstance(vo.get("id"), str))
    if params != telescope:
        shadowed.update(params)
    for index, premise in enumerate(premises):
        match = _match_premise_binder(premise, spec, used, shadowed)
        if match is None:
            record("premise_mismatch", "premise_mismatch", "Registered theorem premise",
                   f"{law.id}.premises[{index}]")
        else:
            used.add(match)
    if isinstance(law, (LawDecl, ClaimDecl, PairDecl)) and not _conclusion_matches_spec(bundle, law, spec):
        record("conclusion_mismatch", "conclusion_mismatch",
               (spec.manifest_entry or {}).get("conclusion_template", spec.spec_id), law.id)

    builtin = None if spec.is_dynamic_manifest else spec.builtin_spec_id
    location = law.id
    if builtin == "coupled_pair_scale":
        pair = law if isinstance(law, PairDecl) else _selected_context(bundle, PairDecl, "pair_id")
        if pair is not None:
            location = pair.id
            if pair.interchange_proof:
                used.add("hI")
            if pair.right_cancellative_proof:
                used.add("hRC")
            if pair.allowed.get("guard") in {"draw_le_supply", "neutral"}:
                used.add("hCyclicNeutral")
    elif builtin == "competing_clocks_iff":
        conc_op = _norm_key(getattr(law, "conclusion", {}).get("op", ""))
        if conc_op != "iff" and "existsescape" in {conc_op, _norm_key(bundle.query.get("goal"))}:
            sys_decl = _selected_context(bundle, SysDecl, "system_id", carrier="CompetingClocks")
            clocks = sys_decl.raw.get("clocks", ()) if sys_decl else ()
            vals = [ir.to_nonneg_frac(v, "clock") for v in clocks]
            if len(vals) != 5 or vals[0] + vals[1] >= min(vals[2:]):
                record("hWindow", "window_open", "几[C]", law.id)
    elif builtin == "residual_passthrough":
        params = getattr(law, "params", {})
        if not params:
            system = _selected_context(bundle, SysDecl, "system_id")
            if system:
                params = system.raw.get("params") or system.bindings
        if params and not any(arrow in str(params.get("target", "")) for arrow in ("→", "->")):
            record("target", "parameter", "Nat → ℝ", law.id)
    satisfied = []
    for binder in spec.binders:
        if binder.binder in used:
            satisfied.append(binder.binder)
        else:
            record(binder.binder, binder.role, binder.expected_type, location)

    return {
        "theorem": spec.lean_thm,
        "en_theorem": spec.en_thm,
        "target_lib": spec.target_lib,
        "missing_premises": missing,
        "satisfied_binders": satisfied,
        "complete": not missing,
    }


def _prove_prop_ast_lean(node: Mapping[str, Any]) -> str:
    op = str(node["op"])
    if op == "bool" and node["value"]:
        return "True.intro"
    if op == "not" and not ir.eval_prop_expr(node["arg"]):
        return f"(fun h => {_prove_false_ast_lean(node['arg'], 'h')})"
    if op == "and":
        return f"⟨{_prove_prop_ast_lean(node['left'])}, {_prove_prop_ast_lean(node['right'])}⟩"
    if op == "or":
        if ir.eval_prop_expr(node["left"]):
            return f"Or.inl ({_prove_prop_ast_lean(node['left'])})"
        return f"Or.inr ({_prove_prop_ast_lean(node['right'])})"
    if op == "imp":
        if not ir.eval_prop_expr(node["left"]):
            return f"fun h => False.elim ({_prove_false_ast_lean(node['left'], 'h')})"
        return f"fun _ => {_prove_prop_ast_lean(node['right'])}"
    if op == "iff":
        lhs_val = ir.eval_prop_expr(node["left"])
        rhs_val = ir.eval_prop_expr(node["right"])
        if lhs_val and rhs_val:
            return f"⟨fun _ => {_prove_prop_ast_lean(node['right'])}, fun _ => {_prove_prop_ast_lean(node['left'])}⟩"
        if not lhs_val and not rhs_val:
            return (
                f"⟨fun h => False.elim ({_prove_false_ast_lean(node['left'], 'h')}), "
                f"fun h => False.elim ({_prove_false_ast_lean(node['right'], 'h')})⟩"
            )
    if op == "pre_imp":
        prems = node["premises"]
        for i, prem in enumerate(prems):
            if not ir.eval_prop_expr(prem):
                names = [f"h{j}" if j == i else "_" for j in range(len(prems))]
                return f"fun {' '.join(names)} => False.elim ({_prove_false_ast_lean(prem, f'h{i}')})"
        names = ["_" for _ in prems]
        body = _prove_prop_ast_lean(node["conclusion"])
        return f"fun {' '.join(names)} => {body}" if names else body
    raise ValueError(f"Cannot build zero-axiom term proof for prop AST {node!r}")


def _prove_false_ast_lean(node: Mapping[str, Any], var: str) -> str:
    op = str(node["op"])
    if op == "bool" and not node["value"]:
        return var
    if op == "not" and ir.eval_prop_expr(node["arg"]):
        return f"({var} ({_prove_prop_ast_lean(node['arg'])}))"
    if op == "and":
        if not ir.eval_prop_expr(node["left"]):
            return _prove_false_ast_lean(node["left"], f"({var}).1")
        return _prove_false_ast_lean(node["right"], f"({var}).2")
    if op == "or":
        return (
            f"(Or.elim ({var}) "
            f"(fun hL => {_prove_false_ast_lean(node['left'], 'hL')}) "
            f"(fun hR => {_prove_false_ast_lean(node['right'], 'hR')}))"
        )
    if op == "imp":
        if ir.eval_prop_expr(node["left"]) and not ir.eval_prop_expr(node["right"]):
            return _prove_false_ast_lean(
                node["right"], f"({var} ({_prove_prop_ast_lean(node['left'])}))"
            )
    if op == "pre_imp":
        prems = node["premises"]
        if all(ir.eval_prop_expr(p) for p in prems) and not ir.eval_prop_expr(node["conclusion"]):
            applied = var
            for prem in prems:
                applied = f"({applied} ({_prove_prop_ast_lean(prem)}))"
            return _prove_false_ast_lean(node["conclusion"], applied)
    if op == "iff":
        if ir.eval_prop_expr(node["left"]) and not ir.eval_prop_expr(node["right"]):
            return _prove_false_ast_lean(
                node["right"], f"(({var}).mp ({_prove_prop_ast_lean(node['left'])}))"
            )
        if not ir.eval_prop_expr(node["left"]) and ir.eval_prop_expr(node["right"]):
            return _prove_false_ast_lean(
                node["left"], f"(({var}).mpr ({_prove_prop_ast_lean(node['right'])}))"
            )
    raise ValueError(f"Cannot build zero-axiom falsity term for prop AST {node!r}")


def _subst_prop_atoms(node: Mapping[str, Any], env: Mapping[str, bool]) -> dict[str, Any]:
    op = str(node["op"])
    if op == "bool":
        return {"op": "bool", "value": bool(node["value"])}
    if op == "atom":
        return {"op": "bool", "value": bool(env[str(node["name"])])}
    if op == "not":
        return {"op": "not", "arg": _subst_prop_atoms(node["arg"], env)}
    if op in {"and", "or", "imp", "iff"}:
        return {
            "op": op,
            "left": _subst_prop_atoms(node["left"], env),
            "right": _subst_prop_atoms(node["right"], env),
        }
    if op == "pre_imp":
        return {
            "op": "pre_imp",
            "premises": [_subst_prop_atoms(p, env) for p in node["premises"]],
            "conclusion": _subst_prop_atoms(node["conclusion"], env),
        }
    raise ValueError(f"Unsupported prop AST node {op!r}")


def _to_g4ip_formula(node: Mapping[str, Any]) -> tuple[Any, ...]:
    op = str(node["op"])
    if op == "bool":
        return ("T",) if node["value"] else ("F",)
    if op == "atom":
        return ("A", str(node["name"]))
    if op == "not":
        return ("IMP", _to_g4ip_formula(node["arg"]), ("F",))
    if op == "and":
        return ("AND", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "or":
        return ("OR", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "imp":
        return ("IMP", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "iff":
        return ("IFF", _to_g4ip_formula(node["left"]), _to_g4ip_formula(node["right"]))
    if op == "pre_imp":
        res = _to_g4ip_formula(node["conclusion"])
        for prem in reversed(node["premises"]):
            res = ("IMP", _to_g4ip_formula(prem), res)
        return res
    raise ValueError(f"Unsupported prop AST node {op!r}")


def _g4ip_solve(
    ctx: tuple[tuple[str, tuple[Any, ...]], ...],
    goal: tuple[Any, ...],
    counter: list[int],
) -> str | None:
    def _fresh() -> str:
        idx = counter[0]
        counter[0] += 1
        return f"_h{idx}"

    def _bind(binder: str, body: str) -> str:
        return binder if re.search(rf"\b{re.escape(binder)}\b", body) else "_"

    # 1. Right invertible rules
    if goal == ("T",):
        return "True.intro"
    if goal[0] == "AND":
        pa = _g4ip_solve(ctx, goal[1], counter)
        if pa is None:
            return None
        pb = _g4ip_solve(ctx, goal[2], counter)
        if pb is None:
            return None
        return f"⟨{pa}, {pb}⟩"
    if goal[0] == "IFF":
        h1, h2 = _fresh(), _fresh()
        p1 = _g4ip_solve((*ctx, (h1, goal[1])), goal[2], counter)
        if p1 is None:
            return None
        p2 = _g4ip_solve((*ctx, (h2, goal[2])), goal[1], counter)
        if p2 is None:
            return None
        return f"⟨(fun {_bind(h1, p1)} => {p1}), (fun {_bind(h2, p2)} => {p2})⟩"
    if goal[0] == "IMP":
        h = _fresh()
        body = _g4ip_solve((*ctx, (h, goal[1])), goal[2], counter)
        if body is None:
            return None
        return f"(fun {_bind(h, body)} => {body})"

    # 2. Left invertible rules
    for idx, (term, form) in enumerate(ctx):
        rest = ctx[:idx] + ctx[idx + 1 :]
        if form == ("F",):
            return f"(False.elim {term})"
        if form == ("T",):
            return _g4ip_solve(rest, goal, counter)
        if form[0] == "AND":
            return _g4ip_solve(
                (*rest, (f"{term}.1", form[1]), (f"{term}.2", form[2])),
                goal,
                counter,
            )
        if form[0] == "IFF":
            return _g4ip_solve(
                (
                    *rest,
                    (f"{term}.mp", ("IMP", form[1], form[2])),
                    (f"{term}.mpr", ("IMP", form[2], form[1])),
                ),
                goal,
                counter,
            )
        if form[0] == "OR":
            hl, hr = _fresh(), _fresh()
            pl = _g4ip_solve((*rest, (hl, form[1])), goal, counter)
            if pl is None:
                return None
            pr = _g4ip_solve((*rest, (hr, form[2])), goal, counter)
            if pr is None:
                return None
            return f"(Or.elim {term} (fun {_bind(hl, pl)} => {pl}) (fun {_bind(hr, pr)} => {pr}))"
        if form[0] == "IMP":
            ante, cons = form[1], form[2]
            if ante == ("T",):
                return _g4ip_solve((*rest, (f"({term} True.intro)", cons)), goal, counter)
            if ante == ("F",):
                return _g4ip_solve(rest, goal, counter)
            if ante[0] == "AND":
                hc, hd = _fresh(), _fresh()
                new_term = f"(fun {hc} {hd} => {term} ⟨{hc}, {hd}⟩)"
                return _g4ip_solve(
                    (*rest, (new_term, ("IMP", ante[1], ("IMP", ante[2], cons)))),
                    goal,
                    counter,
                )
            if ante[0] == "IFF":
                hcd, hdc = _fresh(), _fresh()
                new_term = f"(fun {hcd} {hdc} => {term} ⟨{hcd}, {hdc}⟩)"
                return _g4ip_solve(
                    (
                        *rest,
                        (
                            new_term,
                            ("IMP", ("IMP", ante[1], ante[2]), ("IMP", ("IMP", ante[2], ante[1]), cons)),
                        ),
                    ),
                    goal,
                    counter,
                )
            if ante[0] == "OR":
                hc, hd = _fresh(), _fresh()
                tl = f"(fun {hc} => {term} (Or.inl {hc}))"
                tr = f"(fun {hd} => {term} (Or.inr {hd}))"
                return _g4ip_solve(
                    (*rest, (tl, ("IMP", ante[1], cons)), (tr, ("IMP", ante[2], cons))),
                    goal,
                    counter,
                )
            if ante[0] == "A":
                for aterm, aform in rest:
                    if aform == ante:
                        return _g4ip_solve((*rest, (f"({term} {aterm})", cons)), goal, counter)

    # 3. Identity
    if goal[0] == "A":
        for term, form in ctx:
            if form == goal:
                return term

    # 4. Non-invertible choices
    if goal[0] == "OR":
        pl = _g4ip_solve(ctx, goal[1], counter)
        if pl is not None:
            return f"(Or.inl {pl})"
        pr = _g4ip_solve(ctx, goal[2], counter)
        if pr is not None:
            return f"(Or.inr {pr})"

    for idx, (term, form) in enumerate(ctx):
        if form[0] == "IMP" and form[1][0] == "IMP":
            c, d = form[1][1], form[1][2]
            b = form[2]
            rest = ctx[:idx] + ctx[idx + 1 :]
            hd = _fresh()
            db_term = f"(fun {hd} => {term} (fun _ => {hd}))"
            pcd = _g4ip_solve((*rest, (db_term, ("IMP", d, b))), ("IMP", c, d), counter)
            if pcd is not None:
                res = _g4ip_solve((*rest, (f"({term} {pcd})", b)), goal, counter)
                if res is not None:
                    return res

    return None


def _prove_intuitionistic_prop_lean(node: Mapping[str, Any]) -> str | None:
    return _g4ip_solve((), _to_g4ip_formula(node), [0])


def _build_core_scale_source(
    bundle: PrcBundle,
    v_set: Sequence[str],
    use_dsl: bool,
    *,
    allow_refutation: bool = False,
    comparisons=None,
) -> dict[str, Any]:
    sys_decl = _selected_context(bundle, SysDecl, "system_id")
    if sys_decl is None:
        raise ValueError("Scale obligation requires a SysDecl")
    imports = ["import CompilerTarget"]
    if use_dsl:
        imports.append("import DaoliDSL")
    opens = ["open scoped Daoli.Target", "open Becoming.Kernel.DissipativeOpen"]
    if use_dsl:
        opens.append("open scoped Daoli.DSL")

    items: list[dict[str, Any]] = []
    for op in sys_decl.ops if comparisons is None else comparisons:
        cmp = target_b._SCALE_CMP_MAP.get(op.get("op"))
        if not cmp:
            continue
        sort = ir.resolve_node_scale(op) or sys_decl.scale_sort
        if sort not in {"natOrderedScale", "natEqScale"}:
            raise ValueError(f"Unsupported Core scale sort {sort!r}")
        left, right = (int(target_b._eval_scale_term(op[k], sort, (sort,), sort)) for k in ("left", "right"))
        if min(left, right) < 0:
            raise ValueError("Nat scale operands must be non-negative")
        if cmp in {"ge", "gt"}:
            left, right = right, left
            cmp = "le" if cmp == "ge" else "lt"
        holds = target_b._scale_cmp_eval(left, right, cmp, sort)
        if cmp == "eq" or sort == "natEqScale" and cmp == "le":
            clause = f"({left} = {right})" if cmp == "eq" else f"({left} ≤[natEqScale] {right})"
            proof = "rfl" if holds else f"(fun h => {lean_witness._nat_neq_proof(left, right)})"
        elif cmp == "lt" and sort == "natEqScale":
            clause = f"({left} ≤[natEqScale] {right} ∧ ¬ ({right} ≤[natEqScale] {left}))"
            proof = "(fun h => h.2 h.1.symm)"
        else:
            clause = f"({left} < {right})" if cmp == "lt" else f"({left} ≤[natOrderedScale] {right})"
            lower = left + int(cmp == "lt")
            if holds:
                if lower == 0:
                    proof = f"Nat.zero_le {right}"
                elif right - lower > 64:
                    proof = f"(nat_le_of_ble (a := {lower}) (b := {right}) rfl)"
                else:
                    proof = f"(Nat.le_refl {lower})"
                    for _ in range(right - lower):
                        proof = f"(Nat.le_succ_of_le {proof})"
            elif right > 64:
                proof = f"(fun h => nat_lt_contradiction h (nat_le_of_ble (a := {right}+1) (b := {lower}) rfl))"
            else:
                term = "h"
                for _ in range(right):
                    term = f"(Nat.le_of_succ_le_succ {term})"
                proof = f"(fun h => Nat.not_succ_le_zero {lower - right - 1} {term})"
        if any(helper in proof for helper in ("nat_le_of_ble", "nat_lt_contradiction")) and lean_witness._ARITH not in opens:
            opens.append(lean_witness._ARITH)
        items.append({"clause": clause, "holds": holds, "pos": proof if holds else None,
                      "neg": None if holds else proof})
    if not items:
        raise ValueError("No verifiable scale operations found")

    all_hold = all(item["holds"] for item in items)
    conj_sig = " ∧ ".join(item["clause"] for item in items)
    if all_hold:
        proof_parts = [str(item["pos"]) for item in items]
        inner_sig = conj_sig
        inner_proof = "⟨" + ", ".join(proof_parts) + "⟩" if len(proof_parts) > 1 else proof_parts[0]
        sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
        src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
        return {"all_hold": True, "refuted": False, "lean_source": src, "expected_signature": sig}

    if allow_refutation:
        bad_idx = next(i for i, item in enumerate(items) if not item["holds"])
        bad_neg = str(items[bad_idx]["neg"])
        if len(items) == 1:
            inner_neg_sig = f"¬ {items[0]['clause']}"
            inner_neg_proof = bad_neg
        else:
            inner_neg_sig = f"¬ ({conj_sig})"
            proj = "h"
            for _ in range(bad_idx):
                proj = f"{proj}.2"
            if bad_idx < len(items) - 1:
                proj = f"{proj}.1"
            inner_neg_proof = f"(fun h => {bad_neg} {proj})"
        sig, proof = _wrap_commitments(v_set, inner_neg_sig, inner_neg_proof)
        src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
        return {"all_hold": False, "refuted": True, "lean_source": src, "expected_signature": sig}

    return {
        "all_hold": False,
        "refuted": False,
        "lean_source": "",
        "expected_signature": conj_sig,
    }


def _emit_core_scale_source(bundle: PrcBundle, v_set: Sequence[str], use_dsl: bool) -> tuple[str, str]:
    built = _build_core_scale_source(bundle, v_set, use_dsl, allow_refutation=True)
    return str(built["lean_source"]), str(built["expected_signature"])


def _emit_theorem_obligation_lean(
    bundle: PrcBundle,
    spec: TheoremSpec,
    decl: LawDecl | ClaimDecl | PairDecl | None,
    v_set: Sequence[str],
    use_dsl: bool,
) -> tuple[str, str]:
    if isinstance(decl, (LawDecl, ClaimDecl, PairDecl)) and not _conclusion_matches_spec(bundle, decl, spec):
        raise ValueError("Cannot emit library theorem for an incompatible obligation")
    imports = [f"import {spec.target_lib}"]
    if use_dsl and spec.target_lib == CORE_LIBRARY:
        imports.append(f"import {DSL_LIBRARY}")
    opens: list[str] = []
    if spec.target_lib == CORE_LIBRARY:
        opens.append("open scoped Daoli.Target")
    elif spec.target_lib == WAY_LIBRARY:
        opens.append("open scoped Daoli.Target.Way")
    elif spec.target_lib == PERIPHERY_LIBRARY:
        opens.append("open scoped Daoli.Target.Periphery")
    if use_dsl and spec.target_lib == CORE_LIBRARY:
        opens.append("open scoped Daoli.DSL")

    if spec.is_dynamic_manifest and spec.module:
        module = _validate_repo_module(spec.module)
        if f"import {module}" not in imports:
            imports.append(f"import {module}")
    inner_sig, inner_proof = _theorem_signature_and_proof(spec, bundle)
    sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
    src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
    return src, sig


_DISALLOWED_DYNAMIC_PREFIXES: tuple[str, ...] = ("Lean", "Mathlib", "Init", "Std", "IO", "System")

_TARGET_A_CACHE_LOCK = threading.Lock()
_TARGET_A_CACHE: dict[str, dict[str, Any]] = {}
_TARGET_A_CACHE_MAX = 2048


def _target_a_cache_key(
    binary: str,
    lean_path: str,
    thm_name: str,
    expected_signature: str | None,
    allowed_axioms: frozenset[str],
    extra_allowed_imports: frozenset[str],
    lean_source: str,
) -> str:
    binary_resolved, binary_mtime_ns, binary_size = lean_witness._binary_fingerprint(binary)
    olean_fp = lean_witness._olean_fingerprint(lean_path)
    payload = json.dumps(
        [
            "target_a_v1",
            binary_resolved,
            binary_mtime_ns,
            binary_size,
            lean_path,
            olean_fp,
            thm_name,
            expected_signature,
            sorted(allowed_axioms),
            sorted(extra_allowed_imports),
            lean_source,
        ],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _is_valid_target_a_cached_report(report: Any) -> bool:
    if not isinstance(report, dict):
        return False
    required = {
        "verified",
        "verdict",
        "exit_code",
        "axioms",
        "allowed_axioms",
        "checked_signature",
        "expected_signature",
        "error",
    }
    if not required.issubset(report.keys()):
        return False
    return (
        isinstance(report["verified"], bool)
        and isinstance(report["verdict"], str)
        and type(report["exit_code"]) is int
        and isinstance(report["axioms"], list)
        and all(isinstance(x, str) for x in report["axioms"])
        and isinstance(report["allowed_axioms"], list)
        and all(isinstance(x, str) for x in report["allowed_axioms"])
        and isinstance(report["checked_signature"], str)
        and isinstance(report["expected_signature"], str)
        and (report["error"] is None or isinstance(report["error"], str))
    )


def _lookup_target_a_cache(cache_key: str, disk_path: Path) -> dict[str, Any] | None:
    with _TARGET_A_CACHE_LOCK:
        hit = _TARGET_A_CACHE.get(cache_key)
        if hit is not None:
            return copy.deepcopy(hit)
    if disk_path.is_file():
        auth_key = lean_witness._cache_hmac_key(disk_path.parent, create=False)
        try:
            payload = json.loads(disk_path.read_text(encoding="utf-8"))
        except (OSError, ValueError, TypeError):
            payload = None
        if (
            auth_key is not None
            and isinstance(payload, dict)
            and payload.get("key") == cache_key
            and isinstance(payload.get("mac"), str)
            and _is_valid_target_a_cached_report(payload.get("report"))
            and hmac.compare_digest(
                payload["mac"],
                lean_witness._cache_entry_mac(auth_key, cache_key, payload["report"]),
            )
        ):
            cached = copy.deepcopy(payload["report"])
            with _TARGET_A_CACHE_LOCK:
                if len(_TARGET_A_CACHE) >= _TARGET_A_CACHE_MAX and cache_key not in _TARGET_A_CACHE:
                    _TARGET_A_CACHE.pop(next(iter(_TARGET_A_CACHE)))
                _TARGET_A_CACHE[cache_key] = copy.deepcopy(cached)
            return cached
    return None


def _store_target_a_cache(cache_key: str, disk_path: Path, report: dict[str, Any]) -> None:
    snapshot = copy.deepcopy(report)
    with _TARGET_A_CACHE_LOCK:
        if len(_TARGET_A_CACHE) >= _TARGET_A_CACHE_MAX and cache_key not in _TARGET_A_CACHE:
            _TARGET_A_CACHE.pop(next(iter(_TARGET_A_CACHE)))
        _TARGET_A_CACHE[cache_key] = snapshot
    tmp_path = disk_path.with_name(f".{cache_key}.{os.getpid()}.{threading.get_ident()}.tmp")
    try:
        disk_path.parent.mkdir(parents=True, exist_ok=True)
        auth_key = lean_witness._cache_hmac_key(disk_path.parent, create=True)
        if auth_key is None:
            return
        mac = lean_witness._cache_entry_mac(auth_key, cache_key, snapshot)
        tmp_path.write_text(
            json.dumps(
                {"key": cache_key, "report": snapshot, "mac": mac},
                ensure_ascii=False,
                separators=(",", ":"),
                sort_keys=True,
            ),
            encoding="utf-8",
        )
        os.replace(tmp_path, disk_path)
    except OSError:
        try:
            if tmp_path.exists():
                tmp_path.unlink()
        except OSError:
            pass


def verify_target_a_lean(
    lean_source: str,
    *,
    thm_name: str = "compiled_thm",
    expected_signature: str | None = None,
    allowed_axioms: frozenset[str] = frozenset(),
    extra_allowed_imports: frozenset[str] = frozenset(),
    timeout_seconds: int | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Verify Target A Lean source with two-module `.olean` oracle isolation and axiom check."""
    report: dict[str, Any] = {
        "verified": False,
        "verdict": "LEAN_VERIFICATION_FAILED",
        "exit_code": 1,
        "axioms": [],
        "allowed_axioms": sorted(allowed_axioms),
        "checked_signature": "",
        "expected_signature": expected_signature if isinstance(expected_signature, str) else "",
        "error": None,
    }

    def _fail(message: str, verdict: str = "LEAN_VERIFICATION_FAILED") -> dict[str, Any]:
        report.update(
            error=message,
            verdict=verdict,
            exit_code=ir.verdict_exit_code(verdict),
        )
        return report

    if not isinstance(lean_source, str):
        return _fail("Lean source must be a string")
    if expected_signature is not None and not isinstance(expected_signature, str):
        return _fail("Invalid expected type", "TYPE_ORACLE_MISMATCH")
    if not isinstance(thm_name, str) or not lean_witness._NAME.fullmatch(thm_name):
        return _fail("Invalid Lean theorem name")

    stripped_source = _strip_lean_comments(lean_source)
    forbidden_re = (
        _FORBIDDEN_TARGET_A_PERIPHERY
        if allowed_axioms
        else _FORBIDDEN_TARGET_A_CORE
    )
    forbidden = forbidden_re.search(stripped_source)
    if forbidden:
        return _fail(f"Forbidden Lean token: {forbidden.group()}")
    syntax_bad = _FORBIDDEN_TARGET_A_SYNTAX.search(stripped_source)
    if syntax_bad:
        return _fail(f"Forbidden Lean syntax/shadowing token: {syntax_bad.group()}")

    try:
        safe_extra = frozenset(_validate_repo_module(m) for m in extra_allowed_imports)
    except ValueError as exc:
        return _fail(str(exc))
    allowed_imports = ((_ALLOWED_PERIPHERY_IMPORTS if allowed_axioms else _ALLOWED_CORE_IMPORTS)
                       | safe_extra)
    candidate_imports, import_err = _extract_lean_imports(lean_source, allowed_imports)
    if import_err:
        return _fail(import_err)

    base_timeout = (
        DEFAULT_PERIPHERY_LEAN_TIMEOUT_SECONDS
        if (allowed_axioms or PERIPHERY_LIBRARY in candidate_imports)
        else DEFAULT_LEAN_TIMEOUT_SECONDS
    )
    if timeout_seconds is not None:
        effective_timeout = max(1, int(timeout_seconds))
    else:
        env_to = os.environ.get("PRC_LEAN_TIMEOUT", "").strip()
        effective_timeout = (
            max(base_timeout, int(env_to))
            if env_to.isdigit()
            else base_timeout
        )

    expected = " ".join((expected_signature or "").split())
    if expected.startswith(thm_name + " : "):
        expected = expected[len(thm_name) + 3 :]
    if expected_signature is not None and (
        not expected
        or forbidden_re.search(expected)
        or _FORBIDDEN_TARGET_A_SYNTAX.search(expected)
        or re.search(r"#|/-|--", expected)
    ):
        return _fail("Invalid expected type", "TYPE_ORACLE_MISMATCH")

    oracle_imports = [f"import {mod}" for mod in candidate_imports]
    oracle_imports.append("import Candidate")
    oracle_opens: list[str] = []
    if any(
        mod in candidate_imports
        for mod in (CORE_LIBRARY, WAY_LIBRARY, PERIPHERY_LIBRARY)
    ):
        oracle_opens.append("open scoped Daoli.Target")
        oracle_opens.append("open Becoming.Kernel.DissipativeOpen")
    if WAY_LIBRARY in candidate_imports:
        oracle_opens.append("open scoped Daoli.Target.Way")
    if PERIPHERY_LIBRARY in candidate_imports:
        oracle_opens.append("open scoped Daoli.Target.Periphery")
    if DSL_LIBRARY in candidate_imports:
        oracle_opens.append("open scoped Daoli.DSL")

    oracle_lines = [*oracle_imports, *oracle_opens, ""]
    check_line = len(oracle_lines) + 1
    oracle_lines.append(f"#check @{thm_name}")
    oracle_lines.append(f"#print axioms {thm_name}")
    oracle = "PrcTargetAExpectedType"
    if expected_signature is not None:
        while oracle == thm_name or oracle in lean_source or oracle in expected:
            oracle += "_"
        oracle_lines.append(f"theorem {oracle} : ({expected}) := @{thm_name}")
        oracle_lines.append(f"#check @{oracle}")
    oracle_src = "\n".join(oracle_lines) + "\n"

    cache_enabled = os.environ.get("DAOLI_LEAN_WITNESS_NO_CACHE") != "1"
    cache_key: str | None = None
    disk_path: Path | None = None

    def _finish(result: dict[str, Any]) -> dict[str, Any]:
        if cache_enabled and cache_key is not None and disk_path is not None:
            _store_target_a_cache(cache_key, disk_path, result)
        return result

    try:
        root = (
            Path(repo_root).resolve()
            if repo_root is not None
            else Path(__file__).resolve().parents[1]
        )
        binary, path = lean_witness._toolchain(root)
        if cache_enabled:
            cache_key = _target_a_cache_key(
                binary,
                path,
                thm_name,
                expected_signature,
                allowed_axioms,
                safe_extra,
                lean_source,
            )
            disk_path = root / "tmp" / ".cache" / "prc-target-a" / f"{cache_key}.json"
            cached = _lookup_target_a_cache(cache_key, disk_path)
            if cached is not None:
                return cached
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            cand_file = td_path / "Candidate.lean"
            cand_olean = td_path / "Candidate.olean"
            cand_file.write_text(lean_source, encoding="utf-8")
            env = {**lean_witness.os.environ, "LEAN_PATH": f"{td_path}:{path}"}
            jobs = lean_witness._lean_jobs()
            with lean_witness._lean_slot_context(root):
                run1 = subprocess.run(
                    [
                        binary,
                        "-j",
                        jobs,
                        "-DwarningAsError=true",
                        "--json",
                        "-R",
                        str(td_path),
                        "-o",
                        str(cand_olean),
                        cand_file.name,
                    ],
                    cwd=td,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=effective_timeout,
                )
            try:
                cand_msgs = [json.loads(line) for line in run1.stdout.splitlines() if line.strip()]
                cand_errors = [m for m in cand_msgs if m["severity"] in {"error", "warning"}]
            except (ValueError, KeyError, TypeError):
                return _fail(run1.stderr or run1.stdout or "Unreadable candidate compiler output")
            if cand_errors or run1.returncode or run1.stderr.strip() or not cand_olean.is_file():
                detail = "\n".join(f"Line {m['pos']['line']}: {m['data']}" for m in cand_errors)
                return _finish(_fail(detail or run1.stderr or f"Lean exited with {run1.returncode}"))

            oracle_file = td_path / "OracleCheck.lean"
            oracle_file.write_text(oracle_src, encoding="utf-8")
            with lean_witness._lean_slot_context(root):
                run = subprocess.run(
                    [binary, "-j", jobs, "-DwarningAsError=true", "--json", oracle_file.name],
                    cwd=td,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=effective_timeout,
                )
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        return _fail(str(exc))

    try:
        messages = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
        infos = {m["pos"]["line"]: m["data"] for m in messages if m["severity"] == "information"}
        errors = [m for m in messages if m["severity"] in {"error", "warning"}]
    except (ValueError, KeyError, TypeError):
        return _fail(run.stderr or run.stdout or "Unreadable compiler output")

    actual = infos.get(check_line, "")
    actual_match = re.match(rf"^@?(?:_root_\.)?{re.escape(thm_name)}(?:\.\{{[^}}]*\}})?\s*:", actual)
    if actual_match:
        report["checked_signature"] = " ".join(actual[actual_match.end() :].split())
    receipt = infos.get(check_line + 1, "")
    leak = re.fullmatch(
        re.escape(f"'{thm_name}' depends on axioms: ") + r"\[([^\]]*)\]",
        receipt,
    )
    if leak:
        report["axioms"] = [x.strip() for x in leak[1].split(",") if x.strip()]

    if errors or run.returncode or run.stderr.strip():
        verdict = "LEAN_VERIFICATION_FAILED"
        if (
            errors
            and expected_signature is not None
            and all(m["pos"]["line"] > check_line + 1 for m in errors)
        ):
            verdict = "TYPE_ORACLE_MISMATCH"
        detail = "\n".join(f"Line {m['pos']['line']}: {m['data']}" for m in errors)
        return _finish(_fail(detail or run.stderr or f"Lean exited with {run.returncode}", verdict))

    if leak:
        disallowed = set(report["axioms"]) - set(allowed_axioms)
        if disallowed:
            return _finish(
                _fail(
                    f"Disallowed axioms {sorted(disallowed)} in {receipt}",
                    "AXIOM_LEAK_DETECTED",
                )
            )
    elif receipt != f"'{thm_name}' does not depend on any axioms":
        return _finish(_fail("Missing named compiler axiom receipt"))

    if not report["checked_signature"]:
        return _finish(_fail("Missing named compiler signature receipt"))

    if expected_signature is not None:
        wanted = infos.get(check_line + 3, "")
        oracle_match = re.match(rf"^@?(?:_root_\.)?{re.escape(oracle)}(?:\.\{{[^}}]*\}})?\s*:", wanted)
        if not oracle_match or report["checked_signature"] != " ".join(
            wanted[oracle_match.end() :].split()
        ):
            return _finish(_fail("Checked type differs from the expected type", "TYPE_ORACLE_MISMATCH"))

    report.update(verified=True, verdict=ir.VERDICT_PROVED, exit_code=0)
    return _finish(report)


def _bundle_v_set(bundle: PrcBundle, checked: ir.CompileCheckResult) -> tuple[str, ...]:
    target = _find_target_decl(bundle)
    if target is not None:
        return tuple(checked.v_set_map.get(target.id, ()))
    for key in ("monitor_id", "run_id", "system_id"):
        if key in bundle.query:
            return tuple(checked.v_set_map.get(bundle.query[key], ()))
    combined: set[str] = set()
    for d in bundle.declarations:
        if isinstance(d, (ClaimDecl, RunMonitorDecl)):
            combined.update(checked.v_set_map.get(d.id, ()))
    return tuple(sorted(combined))


def _maybe_write_lean(emit_lean_path: Path | None, source: str) -> None:
    if emit_lean_path is not None:
        Path(emit_lean_path).write_text(source, encoding="utf-8")


def _refutation_bundle(bundle: PrcBundle) -> PrcBundle:
    if bundle.stage in {"refute", "check_claim"}:
        return bundle
    query = dict(bundle.query)
    if query.get("kind") == bundle.stage:
        query["kind"] = "refute"
    return replace(bundle, stage="refute", query=query, raw={**bundle.raw, "stage": "refute", "query": query})


def compile_target_a(
    bundle: PrcBundle,
    *,
    verify_lean: bool = True,
    allow_refutation_fallback: bool = True,
    bound_n: int = 4,
    bound_k: int = 8,
    smt_mode: str = "off",
    use_dsl: bool = False,
    emit_lean_path: Path | None = None,
    manifest: Any = None,
    timeout_seconds: int | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Compile a Typed PRC IR bundle targeting `CompilerTarget*` (Target A)."""
    try:
        ir.validate_bundle_selectors(bundle)
        checked = ir.compile_check_bundle(bundle)
        if bundle.stage == "reading_lock":
            if not checked.ok:
                return checked.to_dict()
            bounds = {"bound_n": bound_n, "bound_k": bound_k} if "sub_ids" in bundle.query else {}
            return target_b._reading(bundle, verify_lean, repo_root, smt_mode=smt_mode, **bounds)
        target_decl = _find_target_decl(bundle)
        _validate_query_obligation(bundle, target_decl)
        resolved = resolve_theorem_target(bundle, target_decl, manifest=manifest)
        spec: TheoremSpec | None = resolved["spec"]
        system = _selected_context(bundle, SysDecl, "system_id")
        if target_decl is None or isinstance(target_decl, (LawDecl, ClaimDecl)):
            target_b._check_goal_overlays(bundle, target_decl, system)
        if target_decl is None and (spec is not None or "theorem" in bundle.query):
            _query_law(bundle)
    except _QueryOverride as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 4, "detail": str(exc)}
    except ir.PrcCompileError as exc:
        return {
            "verdict": exc.code,
            "exit_code": ir.verdict_exit_code(exc.code),
            **exc.to_dict(),
        }

    except (ValueError, TypeError, KeyError) as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}

    # Schema check for [S3] offers
    if bundle.stage == "schema_check" and checked.ok:
        return checked.to_dict()

    # Firewall 2 static block vs explicit ParamIndep counter-parameter certificate
    has_param_indep_cert = isinstance(target_decl, LawDecl) and target_decl.param_indep_cert is not None
    is_param_indep_query = target_b._key(bundle.query.get("kind", bundle.query.get("schema", ""))) in {
        "paramindep",
        "modalparamindep",
    }

    if not checked.ok:
        if (
            checked.verdict == ir.COMPILE_ERR_SMUGGLE
            and bundle.stage in {"refute", "check_claim"}
            and isinstance(target_decl, LawDecl)
            and (has_param_indep_cert or is_param_indep_query)
        ):
            diagnostic_law = replace(target_decl, target_stratum=None)
            diagnostic_bundle = replace(
                bundle,
                declarations=tuple(
                    diagnostic_law if d is target_decl else d for d in bundle.declarations
                ),
                by_id={**bundle.by_id, target_decl.id: diagnostic_law},
            )
            remaining = ir.compile_check_bundle(diagnostic_bundle)
            if not remaining.ok:
                return remaining.to_dict()
            res = target_b.evaluate_target_b(
                diagnostic_bundle,
                bound_n=bound_n,
                bound_k=bound_k,
                smt_mode=smt_mode,
                verify_lean=verify_lean,
                repo_root=repo_root,
            )
            if res.get("lean_source"):
                _maybe_write_lean(emit_lean_path, res["lean_source"])
            return res
        out = checked.to_dict()
        if checked.verdict == ir.COMPILE_ERR_SMUGGLE:
            out["firewall2_note"] = "Mechanism/empirical dynamics cannot entail Stratum 3 norms (`独不推义`)."
        return out

    if bundle.stage == "compiler_typecheck" and (
        is_param_indep_query
        or has_param_indep_cert
    ):
        return {
            "verdict": ir.COMPILE_ERR_SMUGGLE,
            "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_SMUGGLE),
            "firewall2_note": "ParamIndep blocks [S1]/[S2] -> [S3] entailment (`独不推义`).",
        }

    if bundle.stage == "compiler_typecheck":
        return checked.to_dict()

    # Explicit ParamIndep certificate request (e.g., G05.b_cert)
    if (is_param_indep_query or has_param_indep_cert) and bundle.stage in {"refute", "check_claim", "compile"}:
        ref_bundle = _refutation_bundle(bundle)
        res = target_b.evaluate_target_b(
            ref_bundle,
            bound_n=bound_n,
            bound_k=bound_k,
            smt_mode=smt_mode,
            verify_lean=verify_lean,
            repo_root=repo_root,
        )
        if res.get("lean_source"):
            _maybe_write_lean(emit_lean_path, res["lean_source"])
        return {**res, "target_lib": CORE_LIBRARY}

    v_set = _bundle_v_set(bundle, checked)
    taint_info = {"V_set": list(v_set), "v_set_map": {k: list(v) for k, v in checked.v_set_map.items()}}

    # Authored ASTs are the obligation; query text may only repeat that same AST.
    authored_ast: Mapping[str, Any] | None = None
    ast: Mapping[str, Any] | None = None
    try:
        if isinstance(target_decl, (LawDecl, ClaimDecl)):
            authored_ast = ir.authored_prop_ast(target_decl)
        prop_queries = [src["prop_expr"] for src in ir.query_selector_sources(bundle) if "prop_expr" in src]
        if prop_queries:
            bound = ir.declaration_bound_names(target_decl)
            parsed = ir.parse_prop_expr(prop_queries[0], bound=bound)
            if any(ir.parse_prop_expr(q, bound=bound) != parsed for q in prop_queries[1:]):
                raise ValueError("Conflicting query propositions")
            if isinstance(target_decl, (LawDecl, ClaimDecl)):
                if authored_ast is None or not _same_ir(parsed, authored_ast):
                    raise ValueError("query.prop_expr conflicts with the authored declaration")
            elif target_decl is not None or any(isinstance(d, (LawDecl, ClaimDecl)) for d in bundle.declarations):
                raise ValueError("query.prop_expr cannot override a declaration target")
            else:
                ast = parsed
        if authored_ast is not None:
            expanded = target_b._expand_law_aliases(authored_ast, target_b._law_alias_bindings(target_decl), target_decl.params)
            if not target_b._is_scale_node(expanded):
                ast = authored_ast
        if ast is not None:
            ast, atoms = _elaborate_prop_aliases(
                ast, (target_decl.let_aliases or target_decl.aliases) if isinstance(target_decl, (LawDecl, ClaimDecl)) else {},
                target_decl.params if isinstance(target_decl, (LawDecl, ClaimDecl)) else {},
                bundle.declarations,
            )
    except (ValueError, TypeError, KeyError, ir.PrcCompileError) as exc:
        return {"verdict": ir.COMPILE_ERR_PRECEDENCE, "exit_code": 4,
                "target_lib": CORE_LIBRARY, "detail": str(exc), "taint": taint_info}

    if ast is not None:
        imports = ["import CompilerTarget"] + (["import DaoliDSL"] if use_dsl else [])
        opens = ["open scoped Daoli.Target"] + (["open scoped Daoli.DSL"] if use_dsl else [])
        if not atoms:
            holds = ir.eval_prop_expr(ast)
            if not holds:
                inner_sig = f"¬ ({_emit_prop_ast_lean(ast)})"
                inner_proof = f"fun h => {_prove_false_ast_lean(ast, 'h')}"
                sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
                src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
                _maybe_write_lean(emit_lean_path, src)
                if not verify_lean:
                    return {
                        "verdict": ir.VERDICT_REFUTED,
                        "exit_code": 3,
                        "target_lib": CORE_LIBRARY,
                        "prop_expr": ir.format_prop_expr(ast),
                        "lean_source": src,
                        "expected_signature": sig,
                        "taint": taint_info,
                    }
                ver = verify_target_a_lean(
                    src,
                    expected_signature=sig,
                    allowed_axioms=frozenset(),
                    repo_root=repo_root,
                )
                verdict = ir.VERDICT_REFUTED if ver["verified"] else ver["verdict"]
                exit_code = 3 if ver["verified"] else ver["exit_code"]
                return {
                    "verdict": verdict,
                    "exit_code": exit_code,
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "lean_source": src,
                    "expected_signature": sig,
                    "lean_verification": ver,
                    "taint": taint_info,
                }
            inner_sig = _emit_prop_ast_lean(ast)
            inner_proof = _prove_prop_ast_lean(ast)
            # For PR1 `前[False] ⊩ (True ↔ False)`, preserve surface notation directly
            if (
                ast["op"] == "pre_imp"
                and len(ast["premises"]) == 1
                and ast["premises"][0] == {"op": "bool", "value": False}
                and ast["conclusion"] == {"op": "iff", "left": {"op": "bool", "value": True}, "right": {"op": "bool", "value": False}}
            ):
                inner_sig = "前[False] ⊩ (True ↔ False)"
                inner_proof = "fun hFalse => ⟨fun _ => hFalse, fun h => False.elim h⟩"
        else:
            if len(atoms) > 12:
                return {
                    "verdict": ir.VERDICT_UNDECIDED_BOUNDED,
                    "exit_code": 0,
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "reason": "too_many_symbolic_atoms",
                    "taint": taint_info,
                }
            counterexample: dict[str, bool] | None = None
            for bits in itertools.product((False, True), repeat=len(atoms)):
                env = dict(zip(atoms, bits))
                if not ir.eval_prop_expr(ast, env):
                    counterexample = env
                    break
            quant = " ".join(f"({a} : Prop)" for a in atoms)
            inner_prop = _emit_prop_ast_lean(ast)
            if counterexample is not None:
                subst_ast = _subst_prop_atoms(ast, counterexample)
                inst_args = " ".join("True" if counterexample[a] else "False" for a in atoms)
                inner_sig = f"¬ (∀ {quant}, {inner_prop})"
                inner_proof = f"fun h => {_prove_false_ast_lean(subst_ast, f'(h {inst_args})')}"
                sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
                src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
                _maybe_write_lean(emit_lean_path, src)
                if not verify_lean:
                    return {
                        "verdict": ir.VERDICT_REFUTED,
                        "exit_code": 3,
                        "target_lib": CORE_LIBRARY,
                        "prop_expr": ir.format_prop_expr(ast),
                        "counterexample": counterexample,
                        "lean_source": src,
                        "expected_signature": sig,
                        "taint": taint_info,
                    }
                ver = verify_target_a_lean(
                    src,
                    expected_signature=sig,
                    allowed_axioms=frozenset(),
                    repo_root=repo_root,
                )
                verdict = ir.VERDICT_REFUTED if ver["verified"] else ver["verdict"]
                exit_code = 3 if ver["verified"] else ver["exit_code"]
                return {
                    "verdict": verdict,
                    "exit_code": exit_code,
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "counterexample": counterexample,
                    "lean_source": src,
                    "expected_signature": sig,
                    "lean_verification": ver,
                    "taint": taint_info,
                }
            body_proof = _prove_intuitionistic_prop_lean(ast)
            if body_proof is None:
                return {
                    "verdict": ir.COMPILE_ERR_MISSING_PREMISE,
                    "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_MISSING_PREMISE),
                    "target_lib": CORE_LIBRARY,
                    "prop_expr": ir.format_prop_expr(ast),
                    "missing_premises": [
                        {
                            "theorem": "CoreProp",
                            "missing_binder": "Classical.em",
                            "role": "classical_axiom",
                            "expected_type": f"∀ {quant}, {inner_prop}",
                            "ir_location": "query.prop_expr",
                        }
                    ],
                    "taint": taint_info,
                }
            inner_sig = f"∀ {quant}, {inner_prop}"
            inner_proof = f"fun {' '.join('_' for _ in atoms)} => {body_proof}"
        sig, proof = _wrap_commitments(v_set, inner_sig, inner_proof)
        src = "\n".join([*imports, *opens, "", f"theorem compiled_thm : {sig} := {proof}", ""])
        _maybe_write_lean(emit_lean_path, src)
        if not verify_lean:
            return {
                "verdict": ir.VERDICT_OBLIGATION_EMITTED,
                "exit_code": 0,
                "target_lib": CORE_LIBRARY,
                "lean_source": src,
                "expected_signature": sig,
                "taint": taint_info,
            }
        ver = verify_target_a_lean(
            src,
            expected_signature=sig,
            allowed_axioms=frozenset(),
            repo_root=repo_root,
        )
        return {
            "verdict": ver["verdict"],
            "exit_code": ver["exit_code"],
            "target_lib": CORE_LIBRARY,
            "lean_source": src,
            "expected_signature": sig,
            "lean_verification": ver,
            "taint": taint_info,
        }

    # Direct PR3 OrderedScale comparison check on SysDecl ops
    if isinstance(target_decl, (LawDecl, ClaimDecl)) and target_b._has_periphery_obligation(
            {"premises": target_decl.premises, "conclusion": target_decl.conclusion, "expr": target_decl.raw.get("expr")}):
        return {"verdict": ir.VERDICT_UNBOUNDED_DELEGATE, "exit_code": ir.verdict_exit_code(ir.VERDICT_UNBOUNDED_DELEGATE),
                "target_lib": PERIPHERY_LIBRARY, "taint": taint_info}
    if (system and target_decl is None and spec is None and "theorem" not in bundle.query
            and (system.scale_sort == "realPeriphery" or target_b._is_scale_problem(system.raw))):
        # Only the direct Nat comparison fragment has a Core proof generator.
        # Preserve the complete obligation when using the bounded evaluator.
        try:
            problem = target_b._problem(bundle)
            comparisons = []
            targets = () if problem["_system_delegates"] else target_b._scale_targets(problem)
            for node in targets:
                while isinstance(node, Mapping) and "expr" in node and "op" not in node:
                    node = node["expr"]
                comparisons.append(ir.parse_authored_expr(node, bound=problem["_bound"]))
            direct = (not problem.get("premises") and all(
                isinstance(op, Mapping) and op.get("op") in target_b._SCALE_CMP_MAP and
                (ir.resolve_node_scale(op) or system.scale_sort) in {"natOrderedScale", "natEqScale"}
                for op in comparisons))
        except (KeyError, TypeError, ValueError) as exc:
            return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}
        if not direct or problem["_system_delegates"] or target_b._has_periphery_obligation(problem):
            evaluation = bundle if bundle.stage == "witness" else _refutation_bundle(bundle)
            result = target_b.evaluate_target_b(evaluation, bound_n=bound_n, bound_k=bound_k,
                                                verify_lean=verify_lean, smt_mode=smt_mode, repo_root=repo_root)
            if result.get("lean_source"):
                _maybe_write_lean(emit_lean_path, result["lean_source"])
            return {"taint": taint_info, **result}

        allow_scale_refute = bundle.stage == "refute" or (
            allow_refutation_fallback and bundle.stage != "witness"
        )
        try:
            built = _build_core_scale_source(bundle, v_set, use_dsl, allow_refutation=allow_scale_refute,
                                             comparisons=comparisons)
        except (KeyError, TypeError, ValueError) as exc:
            return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}
        src = str(built["lean_source"])
        sig = str(built["expected_signature"])
        if not built["all_hold"]:
            if not built["refuted"]:
                if bundle.stage == "witness":
                    return {
                        "verdict": ir.VERDICT_UNDECIDED_BOUNDED,
                        "exit_code": 0,
                        "target_lib": CORE_LIBRARY,
                        "expected_signature": sig,
                        "taint": taint_info,
                    }
                return {
                    "verdict": ir.COMPILE_ERR_MISSING_PREMISE,
                    "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_MISSING_PREMISE),
                    "target_lib": CORE_LIBRARY,
                    "expected_signature": sig,
                    "missing_premises": [
                        {
                            "theorem": "CoreScale",
                            "missing_binder": "scale_inequality",
                            "role": "scale_check",
                            "expected_type": sig,
                            "ir_location": "query.system_id",
                        }
                    ],
                    "taint": taint_info,
                }
            _maybe_write_lean(emit_lean_path, src)
            if not verify_lean:
                return {
                    "verdict": ir.VERDICT_REFUTED,
                    "exit_code": 3,
                    "target_lib": CORE_LIBRARY,
                    "lean_source": src,
                    "expected_signature": sig,
                    "taint": taint_info,
                }
            ver = verify_target_a_lean(
                src,
                expected_signature=sig,
                allowed_axioms=frozenset(),
                repo_root=repo_root,
            )
            verdict = ir.VERDICT_REFUTED if ver["verified"] else ver["verdict"]
            exit_code = 3 if ver["verified"] else ver["exit_code"]
            return {
                "verdict": verdict,
                "exit_code": exit_code,
                "target_lib": CORE_LIBRARY,
                "lean_source": src,
                "expected_signature": sig,
                "lean_verification": ver,
                "taint": taint_info,
            }
        _maybe_write_lean(emit_lean_path, src)
        if not verify_lean:
            return {
                "verdict": ir.VERDICT_OBLIGATION_EMITTED,
                "exit_code": 0,
                "target_lib": CORE_LIBRARY,
                "lean_source": src,
                "expected_signature": sig,
                "taint": taint_info,
            }
        ver = verify_target_a_lean(
            src,
            expected_signature=sig,
            allowed_axioms=frozenset(),
            repo_root=repo_root,
        )
        return {
            "verdict": ver["verdict"],
            "exit_code": ver["exit_code"],
            "target_lib": CORE_LIBRARY,
            "lean_source": src,
            "expected_signature": sig,
            "lean_verification": ver,
            "taint": taint_info,
        }

    target_lib: str = resolved["target_lib"]
    allowed_axioms: frozenset[str] = resolved["allowed_axioms"]
    try:
        localization = _localize_obligation(bundle, target_decl, resolved)
    except (ValueError, TypeError, KeyError) as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}

    # Bounded synthesis / OpenFuture / unproved finite laws delegate to Target B on refute/check_claim
    if spec is None or not localization["complete"]:
        missing_list = localization["missing_premises"]
        if not missing_list and target_decl is not None:
            missing_list = [
                {
                    "theorem": resolved["resolved_theorem"] or target_decl.id,
                    "missing_binder": "unmatched_obligation",
                    "role": "theorem_match",
                    "expected_type": "Registered CompilerTarget theorem",
                    "ir_location": target_decl.id,
                }
            ]
        # A manifest telescope is an abstract obligation. A failed binder match
        # can be refuted only when the bundle also supplies a finite instance.
        finite_instance = (isinstance(target_decl, PairDecl) or
                           system is not None and system.carrier.get("kind") not in {"Nat", "Real"})
        query_only_theorem = target_decl is None and (spec is not None or "theorem" in bundle.query)
        if (allow_refutation_fallback and target_lib != PERIPHERY_LIBRARY and not query_only_theorem
                and (spec is None or finite_instance)):
            ref_bundle = _refutation_bundle(bundle)
            tb = target_b.evaluate_target_b(
                ref_bundle,
                bound_n=bound_n,
                bound_k=bound_k,
                smt_mode=smt_mode,
                verify_lean=verify_lean,
                repo_root=repo_root,
            )
            if tb["verdict"] == ir.VERDICT_REFUTED:
                if tb.get("lean_source"):
                    _maybe_write_lean(emit_lean_path, tb["lean_source"])
                return {
                    "taint": taint_info,
                    **tb,
                    "target_lib": target_lib,
                    "missing_premises": missing_list,
                }
            if tb["verdict"] == ir.VERDICT_UNBOUNDED_DELEGATE or tb["exit_code"] in (1, 2, 4):
                return {**tb, "target_lib": target_lib, "missing_premises": missing_list}
        return {
            "verdict": ir.COMPILE_ERR_MISSING_PREMISE,
            "exit_code": ir.verdict_exit_code(ir.COMPILE_ERR_MISSING_PREMISE),
            "target_lib": target_lib,
            "theorem": localization["theorem"],
            "missing_premises": missing_list,
            "taint": taint_info,
        }

    # Check if a finite instance refutes even when spec matched (e.g. G06 quotient blindness, G07 clocks, G08 anti_ranking, G15.a vs G01.b_rival)
    check_finite = bundle.stage == "refute" or (
        bundle.stage == "compile" and system is not None and "clocks" in system.raw
    )
    if (allow_refutation_fallback and check_finite and not spec.is_dynamic_manifest
            and spec.supports_finite_refutation
            and spec.builtin_spec_id in {"quotient_blindness", "competing_clocks_iff", "anti_ranking"}):
        ref_bundle = _refutation_bundle(bundle)
        tb = target_b.evaluate_target_b(
            ref_bundle, bound_n=bound_n, bound_k=bound_k, smt_mode=smt_mode,
            verify_lean=verify_lean, repo_root=repo_root,
        )
        if tb["verdict"] == ir.VERDICT_REFUTED or tb["exit_code"] in (1, 2, 4):
            if tb.get("lean_source"):
                _maybe_write_lean(emit_lean_path, tb["lean_source"])
            return {"taint": taint_info, **tb, "target_lib": target_lib}

    # Emit Lean 4 obligation targeting CompilerTarget / Way / Periphery (+ optional DaoliDSL)
    try:
        src, sig = _emit_theorem_obligation_lean(bundle, spec, target_decl, v_set, use_dsl)
    except (ValueError, TypeError, KeyError) as exc:
        return {"verdict": "INVALID_INPUT", "exit_code": 2, "detail": str(exc)}
    _maybe_write_lean(emit_lean_path, src)
    if not verify_lean:
        return {
            "verdict": ir.VERDICT_OBLIGATION_EMITTED,
            "exit_code": 0,
            "target_lib": target_lib,
            "theorem": spec.lean_thm,
            "en_theorem": spec.en_thm,
            "use_dsl": use_dsl,
            "lean_source": src,
            "expected_signature": sig,
            "taint": taint_info,
        }

    extra_imports = (
        frozenset({spec.module})
        if spec.is_dynamic_manifest and spec.module
        else frozenset()
    )
    ver = verify_target_a_lean(
        src,
        expected_signature=sig,
        allowed_axioms=allowed_axioms,
        extra_allowed_imports=extra_imports,
        timeout_seconds=timeout_seconds,
        repo_root=repo_root,
    )
    return {
        "verdict": ver["verdict"],
        "exit_code": ver["exit_code"],
        "target_lib": target_lib,
        "theorem": spec.lean_thm,
        "en_theorem": spec.en_thm,
        "use_dsl": use_dsl,
        "execution_class": spec.execution_class,
        "lean_source": src,
        "expected_signature": sig,
        "lean_verification": ver,
        "taint": taint_info,
    }
