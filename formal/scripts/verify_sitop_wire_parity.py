#!/usr/bin/env python3
"""Parity verifier between Lean `Dao.Core.WenSemantics.SituationOperator.Wire` and SitOp JSON specs.

Pure Python 3 standard library only, `EXACT_LEAN=0`, `PYTHONDONTWRITEBYTECODE=1`,
100% `-O` safe (zero bare `assert` statements; errors are accumulated explicitly).
Auto-locates `wen/spec/<file>` first, falling back to `spec/<file>`.
"""
from __future__ import annotations

import json
import re
import sys
from collections import Counter
from pathlib import Path

EXPECTED_WIRE_FUNCTIONS: tuple[str, ...] = (
    "actionPolarityWire",
    "sketchOriginWire",
    "trustBadgeWire",
    "openSubcodeWire",
    "compareVerdictWire",
    "carrierSortWire",
    "causalRoleWire",
    "stratumWire",
    "parentLawStatusWire",
    "seedLawWire",
)

SCHEMA_DEF_TO_WIRE: tuple[tuple[str, str], ...] = (
    ("ActionPolarity", "actionPolarityWire"),
    ("SketchOrigin", "sketchOriginWire"),
    ("TrustBadge", "trustBadgeWire"),
    ("OpenSubcode", "openSubcodeWire"),
    ("CompareVerdict", "compareVerdictWire"),
    ("CarrierSort", "carrierSortWire"),
    ("CausalRole", "causalRoleWire"),
    ("Stratum", "stratumWire"),
)

EXPECTED_GOLDEN_COUNT = 26

DEF_WIRE_RE = re.compile(r"^\s*def\s+([A-Za-z0-9_']+Wire)\b")
ARM_WIRE_RE = re.compile(r'^\s*\|\s*\.([A-Za-z0-9_\']+)(?:[^=]|=(?!>))*=>\s*"([^"]*)"\s*$')


def resolve_spec_file(repo_root: Path, filename: str, errors: list[str]) -> tuple[Path | None, str]:
    """Resolve `wen/spec/<filename>` first, falling back to `spec/<filename>`."""
    primary = repo_root / "wen" / "spec" / filename
    if primary.is_file():
        return primary, f"wen/spec/{filename}"
    fallback = repo_root / "spec" / filename
    if fallback.is_file():
        return fallback, f"spec/{filename}"
    errors.append(f"Missing spec file '{filename}': checked wen/spec/{filename} and spec/{filename}")
    return None, f"missing:{filename}"


def load_json_file(path: Path, label: str, errors: list[str]) -> object | None:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        errors.append(f"Failed to parse {label} ({path}): {exc}")
        return None


def strip_line_comment_preserving_strings(line: str) -> str:
    """Remove trailing `-- ...` Lean comment while keeping string literals intact."""
    in_str = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "-" and i + 1 < n and line[i + 1] == "-":
            return line[:i]
        i += 1
    return line


def parse_lean_wire_namespace(lean_path: Path, errors: list[str]) -> tuple[list[str], dict[str, list[str]]]:
    """Extract ordered `| .ctor => \"STRING\"` arms for each def in `namespace Wire ... end Wire`."""
    if not lean_path.is_file():
        errors.append(f"Missing Lean source file: {lean_path}")
        return [], {}

    try:
        lines = lean_path.read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeDecodeError) as exc:
        errors.append(f"Failed to read {lean_path}: {exc}")
        return [], {}

    in_wire = False
    found_wire = False
    closed_wire = False
    current_def: str | None = None
    decl_order: list[str] = []
    wire_map: dict[str, list[str]] = {}

    for lineno, raw_line in enumerate(lines, 1):
        clean = strip_line_comment_preserving_strings(raw_line).strip()
        if not in_wire:
            if clean == "namespace Wire":
                in_wire = True
                found_wire = True
            continue

        if clean == "end Wire":
            closed_wire = True
            in_wire = False
            current_def = None
            break

        if not clean:
            continue

        def_match = DEF_WIRE_RE.match(clean)
        if def_match:
            fn_name = def_match.group(1)
            current_def = fn_name
            if fn_name in wire_map:
                errors.append(f"{lean_path}:{lineno}: duplicate Wire function '{fn_name}'")
            else:
                decl_order.append(fn_name)
                wire_map[fn_name] = []
            continue

        arm_match = ARM_WIRE_RE.match(clean)
        if arm_match:
            if current_def is None:
                errors.append(f"{lean_path}:{lineno}: match arm outside def in namespace Wire")
                continue
            wire_value = arm_match.group(2)
            wire_map[current_def].append(wire_value)
            continue

        errors.append(f"{lean_path}:{lineno}: unrecognized line inside namespace Wire: {clean!r}")

    if not found_wire:
        errors.append(f"{lean_path}: could not locate 'namespace Wire'")
    elif not closed_wire:
        errors.append(f"{lean_path}: 'namespace Wire' is missing matching 'end Wire'")

    if tuple(decl_order) != EXPECTED_WIRE_FUNCTIONS:
        errors.append(
            f"{lean_path}: Wire declaration order mismatch: "
            f"got {decl_order!r}, expected {list(EXPECTED_WIRE_FUNCTIONS)!r}"
        )

    for fn_name, values in wire_map.items():
        if not values:
            errors.append(f"{lean_path}: Wire function '{fn_name}' has 0 match arms")
        if len(set(values)) != len(values):
            errors.append(f"{lean_path}: Wire function '{fn_name}' emits duplicate wire strings: {values!r}")

    return decl_order, wire_map


def check_graph_wire_fields(
    graph: object,
    context: str,
    wire_sets: dict[str, set[str]],
    errors: list[str],
) -> None:
    """Verify sketch_origin, carrier sort/causal_role/stratum, op polarity/stratum, and seam polarities."""
    if not isinstance(graph, dict):
        errors.append(f"{context}: expected dict graph, got {type(graph).__name__}")
        return

    origin = graph.get("sketch_origin")
    if origin is not None and origin not in wire_sets["sketchOriginWire"]:
        errors.append(f"{context}.sketch_origin={origin!r} not in sketchOriginWire")

    carriers = graph.get("carriers")
    if not isinstance(carriers, list):
        errors.append(f"{context}.carriers must be a list")
    else:
        for idx, carrier in enumerate(carriers):
            if not isinstance(carrier, dict):
                errors.append(f"{context}.carriers[{idx}] must be a dict")
                continue
            cid = carrier.get("id", f"#{idx}")
            sort_val = carrier.get("sort")
            role_val = carrier.get("causal_role")
            stratum_val = carrier.get("stratum")
            if sort_val not in wire_sets["carrierSortWire"]:
                errors.append(f"{context}.carriers[{cid}].sort={sort_val!r} not in carrierSortWire")
            if role_val not in wire_sets["causalRoleWire"]:
                errors.append(f"{context}.carriers[{cid}].causal_role={role_val!r} not in causalRoleWire")
            if stratum_val is not None and stratum_val not in wire_sets["stratumWire"]:
                errors.append(f"{context}.carriers[{cid}].stratum={stratum_val!r} not in stratumWire")

    ops = graph.get("ops")
    if not isinstance(ops, list):
        errors.append(f"{context}.ops must be a list")
    else:
        for idx, op in enumerate(ops):
            if not isinstance(op, dict):
                errors.append(f"{context}.ops[{idx}] must be a dict")
                continue
            oid = op.get("id", f"#{idx}")
            pol_val = op.get("polarity")
            stratum_val = op.get("stratum")
            if pol_val is not None and pol_val not in wire_sets["actionPolarityWire"]:
                errors.append(f"{context}.ops[{oid}].polarity={pol_val!r} not in actionPolarityWire")
            if stratum_val is not None and stratum_val not in wire_sets["stratumWire"]:
                errors.append(f"{context}.ops[{oid}].stratum={stratum_val!r} not in stratumWire")

    seam_lists: list[tuple[str, object]] = []
    if "seam_annotations" in graph:
        seam_lists.append(("seam_annotations", graph.get("seam_annotations")))
    mirror_seam = graph.get("mirror_seam")
    if isinstance(mirror_seam, dict) and "sentinel_findings" in mirror_seam:
        seam_lists.append(("mirror_seam.sentinel_findings", mirror_seam.get("sentinel_findings")))

    for seam_name, findings in seam_lists:
        if not isinstance(findings, list):
            errors.append(f"{context}.{seam_name} must be a list")
            continue
        for idx, item in enumerate(findings):
            if not isinstance(item, dict):
                errors.append(f"{context}.{seam_name}[{idx}] must be a dict")
                continue
            pol = item.get("action_polarity")
            if pol is not None and pol not in wire_sets["actionPolarityWire"]:
                errors.append(
                    f"{context}.{seam_name}[{idx}].action_polarity={pol!r} not in actionPolarityWire"
                )
            claimed_pol = item.get("llm_claimed_polarity")
            if claimed_pol is not None and claimed_pol not in wire_sets["actionPolarityWire"]:
                errors.append(
                    f"{context}.{seam_name}[{idx}].llm_claimed_polarity={claimed_pol!r} not in actionPolarityWire"
                )


def verify_schema_spec(
    schema_doc: object,
    wire_map: dict[str, list[str]],
    wire_sets: dict[str, set[str]],
    errors: list[str],
) -> int:
    """Verify all 8 `$defs` enums and `MatchedLaw.properties.status.enum` against Lean `Wire`."""
    if not isinstance(schema_doc, dict):
        errors.append("wenli_sitop_v1.json root must be a JSON object")
        return 0
    defs = schema_doc.get("$defs")
    if not isinstance(defs, dict):
        errors.append("wenli_sitop_v1.json is missing '$defs' object")
        return 0

    matched_defs = 0
    for def_name, wire_fn in SCHEMA_DEF_TO_WIRE:
        def_obj = defs.get(def_name)
        if not isinstance(def_obj, dict) or not isinstance(def_obj.get("enum"), list):
            errors.append(f"wenli_sitop_v1.json $defs.{def_name}.enum is missing or not a list")
            continue
        actual = def_obj["enum"]
        expected = wire_map.get(wire_fn, [])
        if actual != expected:
            errors.append(
                f"wenli_sitop_v1.json $defs.{def_name}.enum mismatch vs Lean {wire_fn}: "
                f"json={actual!r} != lean={expected!r}"
            )
        else:
            matched_defs += 1

    matched_law_status = (
        defs.get("MatchedLaw", {})
        .get("properties", {})
        .get("status", {})
        .get("enum")
    )
    expected_status = wire_map.get("parentLawStatusWire", [])
    if matched_law_status != expected_status:
        errors.append(
            f"wenli_sitop_v1.json $defs.MatchedLaw.properties.status.enum mismatch vs Lean parentLawStatusWire: "
            f"json={matched_law_status!r} != lean={expected_status!r}"
        )

    lgg_status = (
        defs.get("CheckLggResult", {})
        .get("properties", {})
        .get("status", {})
        .get("const")
    )
    if lgg_status is not None and lgg_status not in wire_sets["parentLawStatusWire"]:
        errors.append(
            f"wenli_sitop_v1.json $defs.CheckLggResult.properties.status.const={lgg_status!r} "
            f"not in parentLawStatusWire"
        )

    eval_badges = (
        defs.get("EvalCounterexampleResult", {})
        .get("properties", {})
        .get("trust_badge", {})
        .get("enum")
    )
    if isinstance(eval_badges, list):
        for badge in eval_badges:
            if badge not in wire_sets["trustBadgeWire"]:
                errors.append(
                    f"wenli_sitop_v1.json $defs.EvalCounterexampleResult.properties.trust_badge.enum "
                    f"value {badge!r} not in trustBadgeWire"
                )

    return matched_defs


def verify_parent_laws(
    parent_doc: object,
    wire_map: dict[str, list[str]],
    wire_sets: dict[str, set[str]],
    errors: list[str],
) -> int:
    """Verify all 6 seed law IDs, `open_growth_policy.candidate_status`, and law graph enums."""
    if not isinstance(parent_doc, dict):
        errors.append("parent_laws_v1.json root must be a JSON object")
        return 0

    policy = parent_doc.get("open_growth_policy")
    if isinstance(policy, dict) and "candidate_status" in policy:
        cand_status = policy.get("candidate_status")
        if cand_status not in wire_sets["parentLawStatusWire"]:
            errors.append(
                f"parent_laws_v1.json open_growth_policy.candidate_status={cand_status!r} "
                f"not in parentLawStatusWire"
            )

    laws = parent_doc.get("laws")
    if not isinstance(laws, list):
        errors.append("parent_laws_v1.json 'laws' must be a list")
        return 0

    law_ids: list[object] = []
    for idx, law in enumerate(laws):
        if not isinstance(law, dict):
            errors.append(f"parent_laws_v1.json laws[{idx}] must be a dict")
            continue
        law_id = law.get("id")
        law_ids.append(law_id)
        if "graph" in law and law["graph"] is not None:
            check_graph_wire_fields(law["graph"], f"parent_laws_v1.laws[{law_id}]", wire_sets, errors)

    expected_seed_laws = wire_map.get("seedLawWire", [])
    if law_ids != expected_seed_laws:
        errors.append(
            f"parent_laws_v1.json seed law IDs mismatch vs Lean seedLawWire: "
            f"json={law_ids!r} != lean={expected_seed_laws!r}"
        )

    return len(laws)


def verify_golden_vectors(
    golden_doc: object,
    wire_sets: dict[str, set[str]],
    errors: list[str],
) -> tuple[int, int]:
    """Verify all 26 golden vectors, counts summary, verdicts/subcodes/badges/laws/toggles/graphs."""
    if not isinstance(golden_doc, dict):
        errors.append("wenli_sitop_golden_v1.json root must be a JSON object")
        return 0, 0

    vectors = golden_doc.get("vectors")
    if not isinstance(vectors, list):
        errors.append("wenli_sitop_golden_v1.json 'vectors' must be a list")
        return 0, 0

    total_vectors = len(vectors)
    if total_vectors != EXPECTED_GOLDEN_COUNT:
        errors.append(
            f"wenli_sitop_golden_v1.json vector count={total_vectors}, expected {EXPECTED_GOLDEN_COUNT}"
        )

    counts = golden_doc.get("counts")
    if not isinstance(counts, dict):
        errors.append("wenli_sitop_golden_v1.json 'counts' must be a dict")
    else:
        if counts.get("total") != total_vectors:
            errors.append(
                f"wenli_sitop_golden_v1.json counts.total={counts.get('total')!r} != len(vectors)={total_vectors}"
            )
        cat_counter: Counter[str] = Counter()
        for idx, vec in enumerate(vectors):
            if isinstance(vec, dict):
                cat = vec.get("category")
                if not isinstance(cat, str) or not cat:
                    errors.append(f"golden vector[{idx}] missing string 'category'")
                else:
                    cat_counter[cat] += 1
        for key, declared in counts.items():
            if key == "total":
                continue
            actual = cat_counter.get(key, 0)
            if declared != actual:
                errors.append(
                    f"wenli_sitop_golden_v1.json counts[{key!r}]={declared!r} != actual {actual}"
                )
        extra_cats = set(cat_counter.keys()) - (set(counts.keys()) - {"total"})
        if extra_cats:
            errors.append(
                f"wenli_sitop_golden_v1.json counts missing category keys: {sorted(extra_cats)!r}"
            )

    passed_vectors = 0
    for idx, vec in enumerate(vectors):
        before_err_count = len(errors)
        if not isinstance(vec, dict):
            errors.append(f"golden vector[{idx}] must be a dict")
            continue

        vid = vec.get("id", f"#{idx}")
        ctx = f"golden[{vid}]"

        verdict = vec.get("expected_verdict")
        if verdict is not None and verdict not in wire_sets["compareVerdictWire"]:
            errors.append(f"{ctx}.expected_verdict={verdict!r} not in compareVerdictWire")

        subcode = vec.get("expected_subcode")
        if subcode is not None:
            if subcode not in wire_sets["openSubcodeWire"]:
                errors.append(f"{ctx}.expected_subcode={subcode!r} not in openSubcodeWire")
            if verdict != "OPEN_LOCUS":
                errors.append(
                    f"{ctx}.expected_subcode={subcode!r} requires expected_verdict='OPEN_LOCUS', got {verdict!r}"
                )
        elif verdict == "OPEN_LOCUS":
            errors.append(f"{ctx}: expected_verdict='OPEN_LOCUS' requires non-null expected_subcode")

        badge = vec.get("expected_badge")
        if badge not in wire_sets["trustBadgeWire"]:
            errors.append(f"{ctx}.expected_badge={badge!r} not in trustBadgeWire")

        prose_badge = vec.get("expected_prose_badge")
        if prose_badge is not None and prose_badge not in wire_sets["trustBadgeWire"]:
            errors.append(f"{ctx}.expected_prose_badge={prose_badge!r} not in trustBadgeWire")

        matched_laws = vec.get("expected_matched_laws")
        if matched_laws is not None:
            if not isinstance(matched_laws, list):
                errors.append(f"{ctx}.expected_matched_laws must be a list")
            else:
                for law_id in matched_laws:
                    if law_id not in wire_sets["seedLawWire"]:
                        errors.append(f"{ctx}.expected_matched_laws item {law_id!r} not in seedLawWire")

        toggles = vec.get("toggles")
        if toggles is not None:
            if not isinstance(toggles, list):
                errors.append(f"{ctx}.toggles must be a list")
            else:
                for t_idx, toggle in enumerate(toggles):
                    if not isinstance(toggle, dict):
                        errors.append(f"{ctx}.toggles[{t_idx}] must be a dict")
                        continue
                    eff = toggle.get("effect_verdict_by_value")
                    if eff is not None:
                        if not isinstance(eff, dict):
                            errors.append(f"{ctx}.toggles[{t_idx}].effect_verdict_by_value must be a dict")
                        else:
                            for t_val, t_verdict in eff.items():
                                if t_verdict not in wire_sets["compareVerdictWire"]:
                                    errors.append(
                                        f"{ctx}.toggles[{t_idx}].effect_verdict_by_value[{t_val!r}]="
                                        f"{t_verdict!r} not in compareVerdictWire"
                                    )

        for graph_key in ("left_graph", "right_graph", "left_sketch", "right_sketch"):
            obj = vec.get(graph_key)
            if isinstance(obj, dict):
                check_graph_wire_fields(obj, f"{ctx}.{graph_key}", wire_sets, errors)

        if len(errors) == before_err_count:
            passed_vectors += 1

    return passed_vectors, total_vectors


def resolve_sitop_lean_path(repo_root: Path, errors: list[str]) -> Path | None:
    dao_dir = repo_root / "formal" / "Dao"
    hits = sorted(p for p in dao_dir.rglob("SituationOperator.lean") if ".lake" not in p.parts)
    if len(hits) != 1:
        errors.append(
            f"formal/Dao: expected exactly 1 SituationOperator.lean, found {len(hits)}: "
            f"{[p.relative_to(repo_root).as_posix() for p in hits]}"
        )
        return None
    return hits[0]


def main() -> int:
    repo_root = Path(__file__).resolve().parents[2]
    errors: list[str] = []
    lean_path = resolve_sitop_lean_path(repo_root, errors)
    if lean_path is None:
        for err in errors:
            print(err, file=sys.stderr)
        return 1

    decl_order, wire_map = parse_lean_wire_namespace(lean_path, errors)
    wire_sets: dict[str, set[str]] = {
        fn_name: set(wire_map.get(fn_name, []))
        for fn_name in EXPECTED_WIRE_FUNCTIONS
    }

    schema_path, schema_rel = resolve_spec_file(repo_root, "wenli_sitop_v1.json", errors)
    parent_path, parent_rel = resolve_spec_file(repo_root, "parent_laws_v1.json", errors)
    golden_path, golden_rel = resolve_spec_file(repo_root, "wenli_sitop_golden_v1.json", errors)

    schema_doc = load_json_file(schema_path, schema_rel, errors) if schema_path else None
    parent_doc = load_json_file(parent_path, parent_rel, errors) if parent_path else None
    golden_doc = load_json_file(golden_path, golden_rel, errors) if golden_path else None

    matched_defs = 0
    if schema_doc is not None:
        matched_defs = verify_schema_spec(schema_doc, wire_map, wire_sets, errors)

    seed_law_count = 0
    if parent_doc is not None:
        seed_law_count = verify_parent_laws(parent_doc, wire_map, wire_sets, errors)

    passed_vectors = 0
    total_vectors = 0
    if golden_doc is not None:
        passed_vectors, total_vectors = verify_golden_vectors(golden_doc, wire_sets, errors)

    wire_counts_str = ", ".join(f"{name}={len(wire_map.get(name, []))}" for name in decl_order)
    status = "PASS" if not errors else "FAIL"

    print(f"sitop-wire-parity: {status}")
    lean_rel = lean_path.relative_to(repo_root).as_posix()
    print(f"  lean_wire_source: {lean_rel} ({len(decl_order)}/{len(EXPECTED_WIRE_FUNCTIONS)} Wire functions)")
    print(f"  wire_enum_counts: {wire_counts_str}")
    print(f"  schema_spec:      {schema_rel} ($defs enums matched: {matched_defs}/{len(SCHEMA_DEF_TO_WIRE)})")
    print(f"  parent_laws:      {parent_rel} (seed laws: {seed_law_count}/{len(wire_map.get('seedLawWire', []))})")
    print(f"  golden_vectors:   {golden_rel} ({passed_vectors}/{total_vectors} vectors verified)")

    if errors:
        print(f"  errors ({len(errors)}):", file=sys.stderr)
        for err in errors:
            print(f"    - {err}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
