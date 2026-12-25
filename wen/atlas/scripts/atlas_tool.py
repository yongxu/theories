#!/usr/bin/env python3
"""Git-native validator, query engine, and offline renderer for wen/atlas/.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements). Reads ``wen/atlas/``, ``formal/Dao/``, ``formal/layers.toml``, and
(optionally, read-only) ``wen/crates/daoli-wen-skin/`` static tables.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
import html
import json
from pathlib import Path
import re
import sys
import tomllib
from typing import Any

FORMAL_SCRIPTS = Path(__file__).resolve().parents[3] / "formal" / "scripts"
if str(FORMAL_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(FORMAL_SCRIPTS))

from lean_source import (  # noqa: E402
    DAO_MODULE_RE as MODULE_RE,
    MODULE_RANKS,
    reexports as _reexports,
    scrub_lean_comments_and_strings,
)
from check_architecture import scan_status_header  # noqa: E402

# ---------------------------------------------------------------------------
# Schema constants
# ---------------------------------------------------------------------------

ERAS = ("H0", "H1", "H2", "H3", "H4")
ERA_LABELS = {
    "H0": "初象",
    "H1": "先秦",
    "H2": "汉唐佛典",
    "H3": "宋明",
    "H4": "近现代",
}
SLOTS = (
    "carrier",
    "scale",
    "pred",
    "step_op",
    "intervention_op",
    "obs_op",
    "modal",
    "connective",
    "quantifier",
    "scope",
    "adverb",
    "meta",
)
SHIFT_MODES = ("none", "shi_dong", "yi_dong", "ming_dong", "nominalize")
STRATA = ("S1", "S2", "Fa", "S3", "U")
STATUSES = ("mapped", "candidate", "historical_only", "collision_flagged")
FAMILY_IDS = (
    "01_unfolding_time",
    "02_observation_fiber",
    "03_dissipation_viability",
    "04_boundary_gluing_feedback",
    "05_quant_learning_dynamics",
    "06_governance_timing_harmony",
    "07_walls_logic_particles",
)
INTRA_EDGE_TYPES = (
    "evolves_to",
    "polyphonic_pair",
    "shift_derives",
    "stratum_split",
    "conflation_hazard",
)
INTER_EDGE_TYPES = (
    "dual_of",
    "near_synonym_diff",
    "causal_chain",
    "inverse_of",
    "tension_axis",
)
S2D_FITS = (
    "exact_primitive",
    "partial_facet",
    "structural_analogy",
    "counter_regime",
    "wall_marker",
)
COMPOUND_KINDS = ("ordered_ab_ne_ba", "spanning_dim", "reduplication", "idiom_pair")
COMPOUND_FITS = ("exact_combinator", "partial_facet", "structural_analogy", "counter_regime")
DYNREL_TYPES = (
    "refines",
    "analogous_to",
    "instantiates",
    "lifts_to",
    "dual_of",
    "obstructs",
    "composes_with",
    "counter_regime_of",
)
DYNREL_EVIDENCES = ("lean_refines", "lean_analogous", "lean_import", "xmod_spine", "math_dual")
WASM_BINARY_DYNAMICS = frozenset({"D-ALN-029", "D-ALN-030", "D-ALN-031", "D-ALN-032", "D-ALN-033"})
LAW_KINDS = ("law_formula", "wall_law", "instance_binding")
LAW_SLOTS = ("premises", "mechanism", "conclusion")
WALL_LAW_EXEMPT_DYNAMICS = frozenset({"D-XMOD-008", "D-XMOD-009"})
L4_LAYERS = ("L4_machine_refinement", "L4_meta_index")
ARCH_LAYERS = ("L1_primitive", "L2_combinator", "L3_law", "L4_contract", "unrepresented")
RANKS = (*MODULE_RANKS, "CrossRank")
RANK_PREFIX = {
    "Core": "CORE",
    "Analysis": "ANAL",
    "Learning": "LRN",
    "Alignment": "ALN",
    "CrossRank": "XMOD",
}
PILLARS = ("none", "P1", "P2", "P3", "P4")
WALLS = ("none", "W1", "W2", "W3", "W4")
AXIOM_TIERS = ("zero", "mathlib")

SENSE_ID_RE = re.compile(r"^([^@#\s]+)@([^@#\s]+)@(H[0-4])(?:#([0-9]+))?$")
DYNAMIC_ID_RE = re.compile(r"^D-(CORE|ANAL|LRN|ALN|XMOD)-([0-9]{3})$")
LAW_ID_RE = re.compile(r"^LAW-[0-9]{3}$")
L4_ID_RE = re.compile(r"^L4-[0-9]{3}$")
SPECIMEN_ID_RE = re.compile(r"^SPEC-[0-9]{2,}$")
CJK_RE = re.compile(r"[\u4e00-\u9fff]")
QUOTED_RE = re.compile(r"「[^」]*」")
NUMERAL_CHARS = frozenset("一二三四五六七八九十百千万零")

NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'\.]*)")
SEC_RE = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z_][A-Za-z0-9_'\.]*))?\s*$")
MUT_RE = re.compile(r"^\s*mutual\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'\.]*))?\s*$")
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(private|local)\s+)?"
    r"(?:(?:protected|scoped|noncomputable|partial|unsafe)\s+)*"
    r"(structure|inductive|coinductive|def|abbrev|class|theorem|lemma|opaque)\s+"
    r"([A-Za-z_][A-Za-z0-9_'\.]*)"
)


def default_atlas_root() -> Path:
    return Path(__file__).resolve().parent.parent


def default_formal_root(atlas_root: Path) -> Path:
    return atlas_root.parent.parent / "formal" / "Dao"


# ---------------------------------------------------------------------------
# Lean parser (namespace-aware, comment- & string-safe)
# ---------------------------------------------------------------------------

def parse_lean_declarations(src: str) -> tuple[set[str], set[str]]:
    """Return (public_fqns, private_or_local_fqns) from a Lean 4 source file."""
    cleaned = scrub_lean_comments_and_strings(src)
    stack: list[tuple[str, list[str]]] = []
    public_decls: set[str] = set()
    private_decls: set[str] = set()
    in_attr_block = False

    for line in cleaned.splitlines():
        stripped = line.strip()
        if in_attr_block:
            if "]" in stripped:
                in_attr_block = False
            continue
        if stripped.startswith("@[") and "]" not in stripped:
            in_attr_block = True
            continue

        m = NS_RE.match(line)
        if m:
            stack.append(("ns", m.group(1).split(".")))
            continue
        m = SEC_RE.match(line)
        if m:
            nm = m.group(1)
            stack.append(("sec", nm.split(".") if nm else []))
            continue
        if MUT_RE.match(line):
            stack.append(("mut", []))
            continue
        m = END_RE.match(line)
        if m:
            if stack:
                stack.pop()
            continue

        # Declarations inside `mutual … end` are conventionally indented.
        in_mutual = bool(stack) and stack[-1][0] == "mut"
        if line and (in_mutual or not line[0].isspace()):
            m = DECL_RE.match(stripped if in_mutual else line)
            if m:
                vis, _kind, name = m.group(1), m.group(2), m.group(3)
                ns_parts = [p for kind, pts in stack if kind == "ns" for p in pts]
                fqn = ".".join(ns_parts + [name]) if ns_parts else name
                if vis:
                    private_decls.add(fqn)
                else:
                    public_decls.add(fqn)
    return public_decls, private_decls


def scan_formal_modules(
    formal_dao_dir: Path, *, statuses: dict[str, str] | None = None,
) -> tuple[dict[str, Path], dict[str, set[str]], dict[str, set[str]]]:
    """Index all source modules under the four rank directories."""
    mod_paths: dict[str, Path] = {}
    mod_pub: dict[str, set[str]] = {}
    mod_priv: dict[str, set[str]] = {}
    formal_parent = formal_dao_dir.parent
    for rank in MODULE_RANKS:
        rank_dir = formal_dao_dir / rank
        if not rank_dir.is_dir():
            continue
        for p in sorted(rank_dir.rglob("*.lean")):
            rel = p.relative_to(formal_parent).with_suffix("")
            mod = ".".join(rel.parts)
            src = p.read_text(encoding="utf-8")
            if statuses is not None and (status := scan_status_header(src)):
                statuses[mod] = status
            pub, priv = parse_lean_declarations(src)
            mod_paths[mod] = p
            mod_pub[mod] = pub
            mod_priv[mod] = priv
    return mod_paths, mod_pub, mod_priv


def module_caveats(formal_dao_dir: Path, statuses: dict[str, str], errors: list[str]) -> dict[str, list[str]]:
    """Keep import isolation separate from the scope of the original claim."""
    path = formal_dao_dir.parent / "layers.toml"
    quarantined: set[str] = set()
    if path.is_file():  # Standalone miniature fixtures may have no layer policy.
        try:
            with path.open("rb") as f:
                names = tomllib.load(f)["policy"]["quarantined_modules"]
            if not isinstance(names, list) or not all(isinstance(m, str) for m in names):
                raise ValueError("expected a list of module names")
            quarantined = set(names)
        except (KeyError, TypeError, ValueError) as exc:
            errors.append(f"formal/layers.toml: invalid policy.quarantined_modules ({exc})")
    return {
        m: (["quarantined"] if m in quarantined else []) + ([statuses[m]] if m in statuses else [])
        for m in sorted(quarantined | statuses.keys())
    }


# ---------------------------------------------------------------------------
# Loading atlas data
# ---------------------------------------------------------------------------

def _load_json(path: Path, errors: list[str]) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        errors.append(f"missing file: {path}")
        return None
    except json.JSONDecodeError as exc:
        errors.append(f"invalid JSON in {path}: {exc}")
        return None


def load_atlas(atlas_root: Path, include_shards: bool = False) -> dict[str, Any]:
    """Load all JSON files under atlas_root into a normalized dictionary."""
    errors: list[str] = []
    dynamics_catalog = _load_json(atlas_root / "dynamics_catalog.json", errors)
    compounds_data = _load_json(atlas_root / "compounds.json", errors)
    intra_data = _load_json(atlas_root / "edges" / "intra_glyph.json", errors)
    inter_data = _load_json(atlas_root / "edges" / "inter_glyph.json", errors)
    s2d_data = _load_json(atlas_root / "edges" / "sense_to_dynamic.json", errors)
    dynrel_path = atlas_root / "edges" / "dynamic_relations.json"
    dynrel_data = _load_json(dynrel_path, errors) if dynrel_path.exists() else None
    laws_path = atlas_root / "laws.json"
    laws_data = _load_json(laws_path, errors) if laws_path.exists() else None
    lowering_path = atlas_root / "lowering_contracts.json"
    lowering_data = _load_json(lowering_path, errors) if lowering_path.exists() else None

    components_path = atlas_root / "components.json"
    components_data = _load_json(components_path, errors) if components_path.exists() else None
    bases_path = atlas_root / "bases.json"
    bases_data = _load_json(bases_path, errors) if bases_path.exists() else None
    expectation_path = atlas_root / "expectation.json"
    expectation_data = _load_json(expectation_path, errors) if expectation_path.exists() else None

    glyph_shards: list[tuple[str, Any]] = []
    glyphs_dir = atlas_root / "glyphs"
    if glyphs_dir.is_dir():
        for p in sorted(glyphs_dir.glob("*.json")):
            obj = _load_json(p, errors)
            if obj is not None:
                glyph_shards.append((p.name, obj))
    else:
        errors.append(f"missing directory: {glyphs_dir}")

    intra_edges: list[tuple[str, Any]] = []
    if isinstance(intra_data, dict) and isinstance(intra_data.get("edges"), list):
        for e in intra_data["edges"]:
            intra_edges.append(("edges/intra_glyph.json", e))

    inter_edges: list[tuple[str, Any]] = []
    if isinstance(inter_data, dict) and isinstance(inter_data.get("edges"), list):
        for e in inter_data["edges"]:
            inter_edges.append(("edges/inter_glyph.json", e))

    s2d_mappings: list[tuple[str, Any]] = []
    if isinstance(s2d_data, dict) and isinstance(s2d_data.get("mappings"), list):
        for m in s2d_data["mappings"]:
            s2d_mappings.append(("edges/sense_to_dynamic.json", m))

    dynrel_edges: list[tuple[str, Any]] = []
    if isinstance(dynrel_data, dict) and isinstance(dynrel_data.get("relations"), list):
        for r in dynrel_data["relations"]:
            dynrel_edges.append(("edges/dynamic_relations.json", r))

    law_entries: list[tuple[str, Any]] = []
    if isinstance(laws_data, dict) and isinstance(laws_data.get("laws"), list):
        for lw in laws_data["laws"]:
            law_entries.append(("laws.json", lw))

    lowering_entries: list[tuple[str, Any]] = []
    if isinstance(lowering_data, dict) and isinstance(lowering_data.get("contracts"), list):
        for ct in lowering_data["contracts"]:
            lowering_entries.append(("lowering_contracts.json", ct))

    shard_files_loaded: list[str] = []
    if include_shards and (atlas_root / "edges").is_dir():
        for p in sorted((atlas_root / "edges").glob("shard_*.json")):
            obj = _load_json(p, errors)
            if not isinstance(obj, dict):
                continue
            sv = obj.get("schema_version")
            rel = f"edges/{p.name}"
            if sv == "wen-atlas-intra-v1" and isinstance(obj.get("edges"), list):
                for e in obj["edges"]:
                    intra_edges.append((rel, e))
                shard_files_loaded.append(rel)
            elif sv == "wen-atlas-inter-v1" and isinstance(obj.get("edges"), list):
                for e in obj["edges"]:
                    inter_edges.append((rel, e))
                shard_files_loaded.append(rel)
            elif sv == "wen-atlas-s2d-v1" and isinstance(obj.get("mappings"), list):
                for m in obj["mappings"]:
                    s2d_mappings.append((rel, m))
                shard_files_loaded.append(rel)
            else:
                errors.append(f"{rel}: unrecognized shard schema_version={sv!r}")

    if include_shards and atlas_root.is_dir():
        for p in sorted(atlas_root.glob("laws_shard_*.json")):
            obj = _load_json(p, errors)
            if not isinstance(obj, dict):
                continue
            rel = p.name
            _check_keys(obj, {"schema_version", "laws"}, {"schema_version", "laws"}, rel, errors)
            sv = obj.get("schema_version")
            if sv == "wen-atlas-laws-v1" and isinstance(obj.get("laws"), list):
                for lw in obj["laws"]:
                    law_entries.append((rel, lw))
                shard_files_loaded.append(rel)
            else:
                errors.append(f"{rel}: invalid laws shard schema_version={sv!r} or missing 'laws' list")

    return {
        "load_errors": errors,
        "dynamics_catalog": dynamics_catalog,
        "glyph_shards": glyph_shards,
        "intra_data": intra_data,
        "inter_data": inter_data,
        "s2d_data": s2d_data,
        "dynrel_data": dynrel_data,
        "laws_data": laws_data,
        "lowering_data": lowering_data,
        "intra_edges": intra_edges,
        "inter_edges": inter_edges,
        "s2d_mappings": s2d_mappings,
        "dynrel_edges": dynrel_edges,
        "law_entries": law_entries,
        "lowering_entries": lowering_entries,
        "compounds_data": compounds_data,
        "components_data": components_data,
        "bases_data": bases_data,
        "expectation_data": expectation_data,
        "shard_files_loaded": shard_files_loaded,
    }


# ---------------------------------------------------------------------------
# Validation + pair classification
# ---------------------------------------------------------------------------

def _check_keys(obj: dict[str, Any], required: set[str], allowed: set[str], ctx: str, errors: list[str]) -> bool:
    ok = True
    for k in sorted(required):
        if k not in obj:
            errors.append(f"{ctx}: missing required key '{k}'")
            ok = False
    for k in sorted(obj.keys()):
        if k not in allowed:
            errors.append(f"{ctx}: unexpected key '{k}'")
            ok = False
    return ok


def _nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and len(val) > 0


def classify_intra_glyph_pairs(
    glyphs: dict[str, dict[str, Any]],
    intra_edges: list[dict[str, Any]],
    s2d_by_sense: dict[str, list[dict[str, Any]]],
) -> dict[str, Any]:
    """Classify every unordered pair of senses within each glyph."""
    # Map (min_id, max_id) -> list of edge dicts
    pair_edges: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    evolves_adj: dict[str, set[str]] = defaultdict(set)
    for e in intra_edges:
        a, b = e.get("from", ""), e.get("to", "")
        if not a or not b or a == b:
            continue
        key = (a, b) if a < b else (b, a)
        pair_edges[key].append(e)
        if e.get("type") == "evolves_to":
            evolves_adj[a].add(b)
            evolves_adj[b].add(a)

    def connected_by_evolves(u: str, v: str, allowed_ids: set[str]) -> bool:
        if u not in evolves_adj or v not in evolves_adj:
            return False
        seen = {u}
        q: deque[str] = deque([u])
        while q:
            cur = q.popleft()
            if cur == v:
                return True
            for nxt in evolves_adj.get(cur, ()):
                if nxt in allowed_ids and nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return False

    green_pairs: list[dict[str, Any]] = []
    yellow_pairs: list[dict[str, Any]] = []
    red_pairs: list[dict[str, Any]] = []
    pair_errors: list[str] = []

    yellow_edge_types = {"evolves_to", "stratum_split", "conflation_hazard", "shift_derives"}
    red_edge_types = {"conflation_hazard", "shift_derives"}

    for ch in sorted(glyphs.keys()):
        senses = sorted(glyphs[ch]["senses"], key=lambda s: s["id"])
        allowed_ids = {s["id"] for s in senses}
        for i in range(len(senses)):
            for j in range(i + 1, len(senses)):
                s1, s2 = senses[i], senses[j]
                key = (s1["id"], s2["id"])
                edges_here = pair_edges.get(key, [])
                edge_types = sorted({e["type"] for e in edges_here})
                has_shift = "shift_derives" in edge_types

                same_reading = s1["reading"] == s2["reading"]
                same_slot = s1["slot"] == s2["slot"]
                same_era = s1["era"] == s2["era"]
                same_stratum = s1["stratum"] == s2["stratum"]

                d1 = sorted({m["dynamic_id"] for m in s2d_by_sense.get(s1["id"], [])})
                d2 = sorted({m["dynamic_id"] for m in s2d_by_sense.get(s2["id"], [])})

                rec = {
                    "char": ch,
                    "s1": s1["id"],
                    "s2": s2["id"],
                    "reading1": s1["reading"],
                    "reading2": s2["reading"],
                    "slot1": s1["slot"],
                    "slot2": s2["slot"],
                    "era1": s1["era"],
                    "era2": s2["era"],
                    "stratum1": s1["stratum"],
                    "stratum2": s2["stratum"],
                    "status1": s1["status"],
                    "status2": s2["status"],
                    "dynamics1": d1,
                    "dynamics2": d2,
                    "edge_types": edge_types,
                }

                if not same_reading or (not same_slot and not has_shift):
                    rec["kind"] = "GREEN_ORTHOGONAL"
                    green_pairs.append(rec)
                elif not same_slot and has_shift:
                    rec["kind"] = "YELLOW_DIACHRONIC_OR_STRATUM"
                    rec["documented"] = True
                    rec["via"] = "shift_derives"
                    yellow_pairs.append(rec)
                elif not same_era or not same_stratum:
                    direct_ok = any(t in yellow_edge_types for t in edge_types)
                    path_ok = connected_by_evolves(s1["id"], s2["id"], allowed_ids)
                    rec["kind"] = "YELLOW_DIACHRONIC_OR_STRATUM"
                    rec["documented"] = direct_ok or path_ok
                    rec["via"] = (
                        ",".join(t for t in edge_types if t in yellow_edge_types)
                        if direct_ok
                        else ("evolves_to_path" if path_ok else "MISSING")
                    )
                    yellow_pairs.append(rec)
                    if not rec["documented"]:
                        pair_errors.append(
                            f"YELLOW pair without connecting edge in glyph '{ch}': "
                            f"{s1['id']} ({s1['era']}/{s1['stratum']}) <-> "
                            f"{s2['id']} ({s2['era']}/{s2['stratum']})"
                        )
                else:
                    both_mapped = s1["status"] == "mapped" and s2["status"] == "mapped"
                    distinct_dyn = bool(d1 and d2 and d1 != d2)
                    flagged = s1["status"] == "collision_flagged" or s2["status"] == "collision_flagged"
                    explicit_edge = any(t in red_edge_types for t in edge_types)
                    rec["kind"] = "RED_SAME_SLOT_COLLISION"
                    rec["resolved"] = explicit_edge or flagged or (not both_mapped and not distinct_dyn)
                    rec["via"] = (
                        ",".join(t for t in edge_types if t in red_edge_types)
                        if explicit_edge
                        else ("collision_flagged" if flagged else ("non_mapped" if not both_mapped and not distinct_dyn else "UNRESOLVED"))
                    )
                    red_pairs.append(rec)
                    if (both_mapped or distinct_dyn) and not (explicit_edge or flagged):
                        pair_errors.append(
                            f"Unresolved RED collision in glyph '{ch}': "
                            f"{s1['id']} <-> {s2['id']} "
                            f"(same reading={s1['reading']}, slot={s1['slot']}, era={s1['era']}, stratum={s1['stratum']})"
                        )

    return {
        "green": green_pairs,
        "yellow": yellow_pairs,
        "red": red_pairs,
        "errors": pair_errors,
    }


def _check_exact_anchors(
    names: Any, public: set[str], private: set[str], where: str, ctx: str, errors: list[str]
) -> tuple[int, int]:
    """Check the declarations an entry points at. Returns (checked, verified)."""
    if not isinstance(names, list) or not names or not all(_nonempty_str(a) for a in names):
        errors.append(f"{ctx}: 'lean_anchors' must be a non-empty list of names when present")
        return 0, 0
    if len(set(names)) != len(names):
        errors.append(f"{ctx}: duplicate entries in 'lean_anchors'")
    for a in names:
        if a in public:
            continue
        if a in private:
            errors.append(f"{ctx}: Lean anchor is private/local: {a}")
        else:
            errors.append(f"{ctx}: Lean anchor not found in {where}: {a}")
    return len(names), sum(a in public for a in names)


def _validate_components(data: Any, glyphs: dict[str, Any], errors: list[str]) -> list[dict[str, Any]]:
    """Validate components.json: which characters share a component, and what is left without it."""
    if data is None:
        return []
    ctx = "components.json"
    if not isinstance(data, dict):
        errors.append(f"{ctx}: must be object")
        return []
    _check_keys(data, {"schema_version", "groups"}, {"schema_version", "groups"}, ctx, errors)
    if data.get("schema_version") != "wen-atlas-components-v1":
        errors.append(f"{ctx}: bad schema_version={data.get('schema_version')!r}")
    raw = data.get("groups")
    if not isinstance(raw, list):
        errors.append(f"{ctx}: 'groups' must be a list")
        return []
    groups: list[dict[str, Any]] = []
    seen_components: set[str] = set()
    for gi, g in enumerate(raw):
        gctx = f"{ctx}:groups[{gi}]"
        if not isinstance(g, dict):
            errors.append(f"{gctx}: must be object")
            continue
        fields = {"component", "aliases", "scope", "note", "members"}
        _check_keys(g, fields, fields, gctx, errors)
        aliases = g.get("aliases")
        names = [g.get("component"), *(aliases if isinstance(aliases, list) else [None])]
        if not all(_nonempty_str(n) for n in names):
            errors.append(f"{gctx}: 'component' and 'aliases' must be non-empty strings")
        for n in names:
            if n in seen_components:
                errors.append(f"{gctx}: component listed twice: {n!r}")
            if isinstance(n, str):
                seen_components.add(n)
        for key in ("scope", "note"):
            if not _nonempty_str(g.get(key)):
                errors.append(f"{gctx}: empty {key}")
        members = g.get("members")
        if not isinstance(members, list) or not members:
            errors.append(f"{gctx}: 'members' must be a non-empty list")
            continue
        chars = {m.get("char") for m in members if isinstance(m, dict) and isinstance(m.get("char"), str)}
        by_char: dict[str, dict[str, Any]] = {}
        for mi, m in enumerate(members):
            mctx = f"{gctx}:members[{mi}]"
            if not isinstance(m, dict):
                errors.append(f"{mctx}: must be object")
                continue
            _check_keys(m, {"char", "rest"}, {"char", "rest", "same_as", "why_unmapped"}, mctx, errors)
            ch = m.get("char")
            if not _nonempty_str(ch) or len(ch) != 1 or not _nonempty_str(m.get("rest")):
                errors.append(f"{mctx}: needs one 'char' and a non-empty 'rest'")
                continue
            if ch in by_char:
                errors.append(f"{mctx}: character listed twice: {ch}")
            by_char[ch] = m
            if "same_as" in m and (m["same_as"] == ch or m["same_as"] not in chars):
                errors.append(f"{mctx} ({ch}): 'same_as' must name another member: {m['same_as']!r}")
            if "why_unmapped" in m:
                if not _nonempty_str(m["why_unmapped"]):
                    errors.append(f"{mctx} ({ch}): empty why_unmapped")
                if ch in glyphs:
                    errors.append(f"{mctx} ({ch}): has a glyph entry, so 'why_unmapped' does not apply")
        for ch, m in by_char.items():
            target = by_char.get(m.get("same_as", ""))
            if target and "same_as" in target:
                errors.append(f"{gctx} ({ch}): 'same_as' must point at a form that is not itself a variant")
        groups.append(g)
    return groups


WORD_JOINS = ("并列", "相接", "修饰", "带后", "补后", "其他")
WORD_VERDICTS = ("推得出", "推出一半", "推不出")


def _validate_bases(data: Any, errors: list[str]) -> dict[str, Any]:
    """Validate the shape of bases.json. Lean anchors on relations are checked by the caller."""
    empty: dict[str, Any] = {"note": "", "characters": [], "relations": [], "gaps": []}
    if data is None:
        return empty
    ctx = "bases.json"
    if not isinstance(data, dict):
        errors.append(f"{ctx}: must be object")
        return empty
    fields = {"schema_version", "note", "characters", "relations", "gaps"}
    _check_keys(data, fields, fields, ctx, errors)
    if data.get("schema_version") != "wen-atlas-bases-v1":
        errors.append(f"{ctx}: bad schema_version={data.get('schema_version')!r}")
    if not _nonempty_str(data.get("note")):
        errors.append(f"{ctx}: empty note")
    out: dict[str, Any] = {**empty, "note": data.get("note") or ""}
    for key in ("characters", "relations", "gaps"):
        if not isinstance(data.get(key), list):
            errors.append(f"{ctx}: {key!r} must be a list")

    def texts(entry: Any, names: set[str], where: str) -> bool:
        if not isinstance(entry, dict):
            errors.append(f"{where}: must be object")
            return False
        before = len(errors)
        _check_keys(entry, names, names, where, errors)
        errors.extend(f"{where}: empty {k}" for k in sorted(names)
                      if k in entry and not isinstance(entry[k], list) and not _nonempty_str(entry[k]))
        return len(errors) == before

    seen: set[str] = set()
    for i, c in enumerate(data["characters"] if isinstance(data.get("characters"), list) else []):
        cctx = f"{ctx}:characters[{i}]"
        if not texts(c, {"char", "senses", "words"}, cctx):
            continue
        if len(c["char"]) != 1 or c["char"] in seen:
            errors.append(f"{cctx}: 'char' must be one character, listed once: {c['char']!r}")
        seen.add(c["char"])
        if not all(isinstance(c[k], list) and c[k] for k in ("senses", "words")):
            errors.append(f"{cctx}: 'senses' and 'words' must be non-empty lists")
            continue
        good = [x for j, x in enumerate(c["senses"]) if texts(x, {"id", "says", "unsaid"}, f"{cctx}:senses[{j}]")]
        ids = [x["id"] for x in good]
        if ids != [f"{c['char']}{n}" for n in range(1, len(ids) + 1)]:
            errors.append(f"{cctx}: sense ids must run {c['char']}1, {c['char']}2, …")
        forms: set[str] = set()
        words = []
        for j, w in enumerate(c["words"]):
            wctx = f"{cctx}:words[{j}]"
            if not texts(w, {"form", "sense", "partner", "join", "adds", "verdict", "meaning"}, wctx):
                continue
            words.append(w)
            # A bracket after the word tells two words of the same shape apart: 复合（複合）, 复合（復合）.
            if not re.fullmatch(r"[\u4e00-\u9fff]{2}(（[^（）]+）)?", w["form"]) or c["char"] not in w["form"][:2] \
                    or w["form"] in forms:
                errors.append(f"{wctx}: 'form' must be two characters with {c['char']} in it, listed once: {w['form']!r}")
            forms.add(w["form"])
            if w["sense"] != "无" and w["sense"] not in ids:
                errors.append(f"{wctx} ({w['form']}): unknown sense {w['sense']!r}")
            if w["join"] not in WORD_JOINS:
                errors.append(f"{wctx} ({w['form']}): invalid join={w['join']!r}")
            if w["verdict"] not in WORD_VERDICTS:
                errors.append(f"{wctx} ({w['form']}): invalid verdict={w['verdict']!r}")
            if (w["adds"] == "无") != (w["verdict"] == "推得出"):
                errors.append(f"{wctx} ({w['form']}): 'adds' holds what a reader would miss, so it is 无 exactly when 推得出")
            if w["sense"] == "无" and w["verdict"] == "推得出":
                errors.append(f"{wctx} ({w['form']}): no sense of {c['char']} fits, so it cannot be derived from it")
        out["characters"].append({**c, "senses": good, "words": words})
    for i, r in enumerate(data["relations"] if isinstance(data.get("relations"), list) else []):
        rctx = f"{ctx}:relations[{i}]"
        if not texts(r, {"chars", "says", "needs", "lean_anchors", "dynamic_ids"}, rctx):
            continue
        if not isinstance(r["chars"], list) or len(r["chars"]) < 2 or not all(ch in seen for ch in r["chars"]):
            errors.append(f"{rctx}: 'chars' must name at least two of the characters above: {r['chars']!r}")
        out["relations"].append(r)
    if isinstance(data.get("gaps"), list):
        out["gaps"] = [g for g in data["gaps"] if _nonempty_str(g)]
        if len(out["gaps"]) != len(data["gaps"]):
            errors.append(f"{ctx}: 'gaps' must hold non-empty strings")
    return out


EXPECTATION_FIELDS = {
    "parts": {"name", "says"},
    "words": {"char", "group", "says", "yields", "in_proof", "limits", "trial1", "trial2"},
    "relations": {"chars", "status", "says", "needs", "wen_anchors", "sentence"},
    "compounds": {"form", "parts", "says", "verdict"},
    "misfits": {"char", "why"},
}
EXPECTATION_GROUPS = ("立料", "换料", "对上", "对不上", "驳回", "排次序")
RELATION_STATUSES = ("已证", "提议", "收回")


def _validate_expectation(data: Any, chapters: Path, errors: list[str]) -> dict[str, Any]:
    """Validate expectation.json. An anchor `chapter.gwen#name` must be a 律 of that chapter, which the
    compiler tests check; here only the name is looked up."""
    out: dict[str, Any] = {"note": "", "gaps": [], **{k: [] for k in EXPECTATION_FIELDS}}
    if data is None:
        return out
    ctx = "expectation.json"
    if not isinstance(data, dict):
        errors.append(f"{ctx}: must be object")
        return out
    names = {"schema_version", "note", "gaps", *EXPECTATION_FIELDS}
    _check_keys(data, names, names, ctx, errors)
    if data.get("schema_version") != "wen-atlas-expectation-v1":
        errors.append(f"{ctx}: bad schema_version={data.get('schema_version')!r}")
    out["note"] = data.get("note") or ""
    out["gaps"] = data.get("gaps") or []
    if not all(map(_nonempty_str, [out["note"], *out["gaps"]])):
        errors.append(f"{ctx}: 'note' and 'gaps' must hold non-empty text")
    for key, fields in EXPECTATION_FIELDS.items():
        for i, entry in enumerate(data.get(key) or []):
            where = f"{ctx}:{key}[{i}]"
            if not isinstance(entry, dict) or set(entry) != fields:
                errors.append(f"{where}: must hold exactly {sorted(fields)}")
            elif not all(v if isinstance(v, list) else _nonempty_str(v) for k, v in entry.items() if k != "wen_anchors"):
                errors.append(f"{where}: empty field")
            else:
                out[key].append(entry)
    chars = [w["char"] for w in out["words"]]
    if len(set(chars)) != len(chars):
        errors.append(f"{ctx}: a word is listed twice")
    errors.extend(f"{ctx}: {w['char']}: unknown group {w['group']!r}" for w in out["words"] if w["group"] not in EXPECTATION_GROUPS)
    for r in out["relations"]:
        where = f"{ctx}: {'、'.join(r['chars'])}"
        if r["status"] not in RELATION_STATUSES:
            errors.append(f"{where}: unknown status {r['status']!r}")
        if (r["status"] == "已证") != bool(r["wen_anchors"]):
            errors.append(f"{where}: 已证 names the 律 that proves it, and nothing else does")
        for anchor in r["wen_anchors"]:
            chapter, _, name = anchor.partition("#")
            path = chapters / chapter
            if not name or not path.is_file() or not re.search(
                    rf"^律曰 [^|\n]+\|{re.escape(name)}(?![A-Za-z0-9_])", path.read_text(encoding="utf-8"), re.M):
                errors.append(f"{where}: no such 律: {anchor}")
    return out


def validate_atlas(
    atlas_root: Path,
    formal_dao_dir: Path,
    include_shards: bool = False,
    strict_topology: bool = False,
    require_full_4layer: bool = False,
) -> dict[str, Any]:
    """Run all schema, reference, Lean anchor, Four-Wall, and collision checks."""
    data = load_atlas(atlas_root, include_shards=include_shards)
    errors: list[str] = list(data["load_errors"])
    warnings: list[str] = []

    # 1. Validate dynamics_catalog.json & live formal/Dao/
    statuses: dict[str, str] = {}
    mod_paths, mod_pub, mod_priv = scan_formal_modules(formal_dao_dir, statuses=statuses)
    caveats = module_caveats(formal_dao_dir, statuses, errors)
    # An unrecognized declaration may be invisible to DECL_RE. Only
    # exempt a file after positively identifying its entire contents.
    reexports = set()
    for mod, path in mod_paths.items():
        if mod_pub[mod] or mod_priv[mod]:
            continue
        cleaned = scrub_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        if targets := _reexports(cleaned):
            reexports.add(mod)
            if missing := sorted(targets - mod_paths.keys()):
                errors.append(f"{mod}: missing re-export targets: {missing}")
    live_mods = sorted(mod_paths.keys() - reexports)
    if missing := sorted(caveats.keys() - set(live_mods)):
        errors.append(f"module caveats refer to missing or import-only modules: {missing}")
    all_pub_decls: set[str] = set()
    all_priv_decls: set[str] = set()
    for m in live_mods:
        all_pub_decls |= mod_pub[m]
        all_priv_decls |= mod_priv[m]

    dynamics_by_id: dict[str, dict[str, Any]] = {}
    dyn_cat = data["dynamics_catalog"]
    anchors_checked = 0
    anchors_verified = 0
    cat_covered_mods: set[str] = set()

    if isinstance(dyn_cat, dict):
        _check_keys(
            dyn_cat,
            {"schema_version", "total_leaf_modules", "modules", "dynamics"},
            {"schema_version", "total_leaf_modules", "modules", "dynamics", "module_caveats"},
            "dynamics_catalog.json",
            errors,
        )
        if dyn_cat.get("schema_version") != "wen-atlas-dynamics-v1":
            errors.append(f"dynamics_catalog.json: bad schema_version={dyn_cat.get('schema_version')!r}")
        cat_mods = dyn_cat.get("modules", [])
        if not isinstance(cat_mods, list):
            errors.append("dynamics_catalog.json: 'modules' must be a list")
            cat_mods = []
        cat_mod_set = set(cat_mods)
        if len(cat_mod_set) != len(cat_mods):
            errors.append("dynamics_catalog.json: duplicate entries in 'modules'")
        if dyn_cat.get("total_leaf_modules") != len(live_mods):
            errors.append(
                f"dynamics_catalog.json: total_leaf_modules={dyn_cat.get('total_leaf_modules')} "
                f"!= live formal/Dao leaf module count {len(live_mods)}"
            )
        missing_from_cat = sorted(set(live_mods) - cat_mod_set)
        extra_in_cat = sorted(cat_mod_set - set(live_mods))
        if missing_from_cat:
            errors.append(f"dynamics_catalog.json: missing live modules: {missing_from_cat}")
        if extra_in_cat:
            errors.append(f"dynamics_catalog.json: unknown/stale modules: {extra_in_cat}")
        recorded = dyn_cat.get("module_caveats", {})
        if not isinstance(recorded, dict):
            errors.append("dynamics_catalog.json: 'module_caveats' must be an object")
        else:
            for m in sorted(caveats.keys() | recorded.keys()):
                if m not in recorded or m not in caveats or recorded[m] != caveats[m]:
                    errors.append(f"dynamics_catalog.json: module_caveats drift for {m}, "
                                  f"expected {caveats.get(m, 'no entry')} from layers.toml and STATUS")

        dyns = dyn_cat.get("dynamics", [])
        if not isinstance(dyns, list):
            errors.append("dynamics_catalog.json: 'dynamics' must be a list")
            dyns = []
        for idx, d in enumerate(dyns):
            ctx = f"dynamics_catalog.json:dynamics[{idx}]"
            if not isinstance(d, dict):
                errors.append(f"{ctx}: must be object")
                continue
            _check_keys(
                d,
                {"id", "rank", "family", "title", "summary", "modules", "lean_anchors", "pillar", "wall", "axiom_tier"},
                {"id", "rank", "family", "title", "summary", "modules", "lean_anchors", "pillar", "wall", "axiom_tier"},
                ctx,
                errors,
            )
            did = d.get("id", "")
            if not isinstance(did, str) or not DYNAMIC_ID_RE.match(did):
                errors.append(f"{ctx}: invalid Dynamic.id={did!r}")
                continue
            if did in dynamics_by_id:
                errors.append(f"{ctx}: duplicate Dynamic.id={did!r}")
                continue
            dynamics_by_id[did] = d
            rank = d.get("rank")
            if rank not in RANKS:
                errors.append(f"{ctx} ({did}): invalid rank={rank!r}")
            else:
                expected_prefix = f"D-{RANK_PREFIX[rank]}-"
                if not did.startswith(expected_prefix):
                    errors.append(f"{ctx} ({did}): id prefix does not match rank {rank}")
            if d.get("family") not in FAMILY_IDS:
                errors.append(f"{ctx} ({did}): invalid family={d.get('family')!r}")
            if not _nonempty_str(d.get("title")):
                errors.append(f"{ctx} ({did}): empty title")
            if not _nonempty_str(d.get("summary")):
                errors.append(f"{ctx} ({did}): empty summary")
            if d.get("pillar") not in PILLARS:
                errors.append(f"{ctx} ({did}): invalid pillar={d.get('pillar')!r}")
            if d.get("wall") not in WALLS:
                errors.append(f"{ctx} ({did}): invalid wall={d.get('wall')!r}")
            if d.get("axiom_tier") not in AXIOM_TIERS:
                errors.append(f"{ctx} ({did}): invalid axiom_tier={d.get('axiom_tier')!r}")

            d_mods = d.get("modules", [])
            if not isinstance(d_mods, list) or not d_mods:
                errors.append(f"{ctx} ({did}): 'modules' must be non-empty list")
                d_mods = []
            if rank == "CrossRank" and len(d_mods) < 2:
                errors.append(f"{ctx} ({did}): CrossRank dynamic must span >= 2 modules (got {len(d_mods)})")
            anchors = d.get("lean_anchors", [])
            if not isinstance(anchors, list) or not anchors:
                errors.append(f"{ctx} ({did}): 'lean_anchors' must be non-empty list")
                anchors = []
            d_pub: set[str] = set()
            d_priv: set[str] = set()
            for m in d_mods:
                if not isinstance(m, str) or not MODULE_RE.match(m):
                    errors.append(f"{ctx} ({did}): invalid module name {m!r}")
                elif m in reexports:
                    errors.append(f"{ctx} ({did}): pure re-export cannot own an anchor: {m}")
                elif m not in mod_paths:
                    errors.append(f"{ctx} ({did}): module not found on disk: {m}")
                else:
                    # Namespace and module path can differ. Require evidence
                    # from the file itself in at least one associated dynamic.
                    if any(isinstance(a, str) and a in mod_pub[m] for a in anchors):
                        cat_covered_mods.add(m)
                    d_pub |= mod_pub[m]
                    d_priv |= mod_priv[m]
                    if rank in MODULE_RANKS and not m.startswith(f"Dao.{rank}."):
                        errors.append(f"{ctx} ({did}): module {m} does not match rank {rank}")

            for a in anchors:
                anchors_checked += 1
                if not isinstance(a, str) or not a:
                    errors.append(f"{ctx} ({did}): invalid anchor {a!r}")
                elif a in d_pub:
                    anchors_verified += 1
                elif a in d_priv:
                    errors.append(f"{ctx} ({did}): Lean anchor is private/local: {a}")
                else:
                    errors.append(f"{ctx} ({did}): Lean anchor not found in modules {d_mods}: {a}")

        uncovered = sorted(set(live_mods) - cat_covered_mods)
        if uncovered:
            errors.append(f"dynamics_catalog.json: leaf modules without a public anchor in any associated Dynamic: {uncovered}")

    # 2. Validate glyphs/*.json
    glyphs: dict[str, dict[str, Any]] = {}
    senses_by_id: dict[str, dict[str, Any]] = {}
    sense_to_char: dict[str, str] = {}
    shards_meta: list[dict[str, Any]] = []

    for fname, shard in data["glyph_shards"]:
        ctx = f"glyphs/{fname}"
        if not isinstance(shard, dict):
            errors.append(f"{ctx}: must be object")
            continue
        _check_keys(
            shard,
            {"schema_version", "family_id", "family_title", "glyphs"},
            {"schema_version", "family_id", "family_title", "glyphs"},
            ctx,
            errors,
        )
        if shard.get("schema_version") != "wen-atlas-glyphs-v1":
            errors.append(f"{ctx}: bad schema_version={shard.get('schema_version')!r}")
        fid = shard.get("family_id")
        if fid not in FAMILY_IDS:
            errors.append(f"{ctx}: invalid family_id={fid!r}")
        if not _nonempty_str(shard.get("family_title")):
            errors.append(f"{ctx}: empty family_title")
        g_list = shard.get("glyphs", [])
        if not isinstance(g_list, list):
            errors.append(f"{ctx}: 'glyphs' must be a list")
            continue
        shards_meta.append({"file": fname, "family_id": fid, "family_title": shard.get("family_title", ""), "count": len(g_list)})
        for gi, g in enumerate(g_list):
            gctx = f"{ctx}:glyphs[{gi}]"
            if not isinstance(g, dict):
                errors.append(f"{gctx}: must be object")
                continue
            _check_keys(
                g,
                {"char", "family", "readings", "etymology_h0", "unifying_core", "atlas_position", "senses"},
                {"char", "family", "readings", "etymology_h0", "unifying_core", "atlas_position", "h0_exempt", "senses"},
                gctx,
                errors,
            )
            if "h0_exempt" in g and not isinstance(g["h0_exempt"], bool):
                errors.append(f"{gctx}: 'h0_exempt' must be a boolean")
            ch = g.get("char")
            if not _nonempty_str(ch):
                errors.append(f"{gctx}: empty char")
                continue
            if ch in glyphs:
                errors.append(f"{gctx}: duplicate Glyph.char={ch!r}")
                continue
            if g.get("family") != fid:
                errors.append(f"{gctx} ({ch}): family={g.get('family')!r} != shard family_id={fid!r}")
            readings = g.get("readings", [])
            if not isinstance(readings, list) or not readings or not all(_nonempty_str(r) for r in readings):
                errors.append(f"{gctx} ({ch}): 'readings' must be non-empty list of strings")
                readings = []
            elif len(set(readings)) != len(readings):
                errors.append(f"{gctx} ({ch}): duplicate entries in 'readings'")
            s_list = g.get("senses", [])
            if not isinstance(s_list, list):
                errors.append(f"{gctx} ({ch}): 'senses' must be list")
                s_list = []
            glyphs[ch] = g
            for si, s in enumerate(s_list):
                sctx = f"{gctx}:senses[{si}]"
                if not isinstance(s, dict):
                    errors.append(f"{sctx}: must be object")
                    continue
                _check_keys(
                    s,
                    {"id", "reading", "era", "slot", "shifts_allowed", "stratum", "status", "gloss"},
                    {"id", "reading", "era", "slot", "shifts_allowed", "stratum", "status", "gloss", "source_hint", "excludes"},
                    sctx,
                    errors,
                )
                sid = s.get("id", "")
                m = SENSE_ID_RE.match(sid) if isinstance(sid, str) else None
                if not m:
                    errors.append(f"{sctx}: invalid Sense.id format: {sid!r}")
                    continue
                if sid in senses_by_id:
                    errors.append(f"{sctx}: duplicate Sense.id: {sid!r}")
                    continue
                id_char, id_py, id_era, _id_num = m.groups()
                if id_char != ch:
                    errors.append(f"{sctx} ({sid}): Sense.id char '{id_char}' != glyph char '{ch}'")
                if s.get("reading") != id_py:
                    errors.append(f"{sctx} ({sid}): Sense.id pinyin '{id_py}' != reading {s.get('reading')!r}")
                if s.get("era") != id_era:
                    errors.append(f"{sctx} ({sid}): Sense.id era '{id_era}' != era {s.get('era')!r}")
                if readings and s.get("reading") not in readings:
                    errors.append(f"{sctx} ({sid}): reading {s.get('reading')!r} not in glyph.readings {readings}")
                if s.get("era") not in ERAS:
                    errors.append(f"{sctx} ({sid}): invalid era={s.get('era')!r}")
                if s.get("slot") not in SLOTS:
                    errors.append(f"{sctx} ({sid}): invalid slot={s.get('slot')!r}")
                shifts = s.get("shifts_allowed", [])
                if not isinstance(shifts, list) or not shifts or not all(sh in SHIFT_MODES for sh in shifts):
                    errors.append(f"{sctx} ({sid}): invalid shifts_allowed={shifts!r}")
                elif len(set(shifts)) != len(shifts):
                    errors.append(f"{sctx} ({sid}): duplicate entries in shifts_allowed")
                if s.get("stratum") not in STRATA:
                    errors.append(f"{sctx} ({sid}): invalid stratum={s.get('stratum')!r}")
                if s.get("status") not in STATUSES:
                    errors.append(f"{sctx} ({sid}): invalid status={s.get('status')!r}")
                if not _nonempty_str(s.get("gloss")):
                    errors.append(f"{sctx} ({sid}): empty gloss")
                senses_by_id[sid] = s
                sense_to_char[sid] = ch

    # 3. Validate intra_glyph edges
    if isinstance(data["intra_data"], dict):
        if data["intra_data"].get("schema_version") != "wen-atlas-intra-v1":
            errors.append(f"edges/intra_glyph.json: bad schema_version={data['intra_data'].get('schema_version')!r}")
    valid_intra_edges: list[dict[str, Any]] = []
    for idx, (src_file, e) in enumerate(data["intra_edges"]):
        ctx = f"{src_file}[{idx}]"
        if not isinstance(e, dict):
            errors.append(f"{ctx}: must be object")
            continue
        _check_keys(
            e,
            {"from", "to", "type", "note"},
            {"from", "to", "type", "note", "shift", "hazard_kind"},
            ctx,
            errors,
        )
        fr, to, et = e.get("from"), e.get("to"), e.get("type")
        if fr not in senses_by_id:
            errors.append(f"{ctx}: dangling intra_glyph 'from' sense_id: {fr!r}")
        if to not in senses_by_id:
            errors.append(f"{ctx}: dangling intra_glyph 'to' sense_id: {to!r}")
        if fr in senses_by_id and to in senses_by_id and sense_to_char[fr] != sense_to_char[to]:
            errors.append(f"{ctx}: intra_glyph edge crosses glyphs: {fr} -> {to}")
        if et not in INTRA_EDGE_TYPES:
            errors.append(f"{ctx}: invalid intra_glyph type={et!r}")
        if not _nonempty_str(e.get("note")):
            errors.append(f"{ctx}: empty note")
        if "shift" in e and e["shift"] not in SHIFT_MODES:
            errors.append(f"{ctx}: invalid shift={e['shift']!r}")
        valid_intra_edges.append(e)

    # 4. Validate inter_glyph edges
    if isinstance(data["inter_data"], dict):
        if data["inter_data"].get("schema_version") != "wen-atlas-inter-v1":
            errors.append(f"edges/inter_glyph.json: bad schema_version={data['inter_data'].get('schema_version')!r}")
    valid_inter_edges: list[dict[str, Any]] = []
    for idx, (src_file, e) in enumerate(data["inter_edges"]):
        ctx = f"{src_file}[{idx}]"
        if not isinstance(e, dict):
            errors.append(f"{ctx}: must be object")
            continue
        _check_keys(e, {"from", "to", "type", "note"}, {"from", "to", "type", "note", "lean_anchors"}, ctx, errors)
        if "lean_anchors" in e:
            checked, verified = _check_exact_anchors(
                e["lean_anchors"], all_pub_decls, all_priv_decls, "formal/Dao", ctx, errors)
            anchors_checked += checked
            anchors_verified += verified
        fr, to, et = e.get("from"), e.get("to"), e.get("type")
        if fr not in senses_by_id and fr not in glyphs:
            errors.append(f"{ctx}: dangling inter_glyph 'from' ref: {fr!r}")
        if to not in senses_by_id and to not in glyphs:
            errors.append(f"{ctx}: dangling inter_glyph 'to' ref: {to!r}")
        if et not in INTER_EDGE_TYPES:
            errors.append(f"{ctx}: invalid inter_glyph type={et!r}")
        if not _nonempty_str(e.get("note")):
            errors.append(f"{ctx}: empty note")
        valid_inter_edges.append(e)

    # 5. Validate sense_to_dynamic + Four-Wall / historical_only gates
    if isinstance(data["s2d_data"], dict):
        if data["s2d_data"].get("schema_version") != "wen-atlas-s2d-v1":
            errors.append(f"edges/sense_to_dynamic.json: bad schema_version={data['s2d_data'].get('schema_version')!r}")
    valid_s2d: list[dict[str, Any]] = []
    s2d_by_sense: dict[str, list[dict[str, Any]]] = defaultdict(list)
    s2d_by_dynamic: dict[str, list[dict[str, Any]]] = defaultdict(list)

    for idx, (src_file, m) in enumerate(data["s2d_mappings"]):
        ctx = f"{src_file}[{idx}]"
        if not isinstance(m, dict):
            errors.append(f"{ctx}: must be object")
            continue
        _check_keys(m, {"sense_id", "dynamic_id", "fit", "note"},
                    {"sense_id", "dynamic_id", "fit", "note", "lean_anchors"}, ctx, errors)
        sid, did, fit = m.get("sense_id"), m.get("dynamic_id"), m.get("fit")
        if "lean_anchors" in m:
            own = [x for x in dynamics_by_id.get(did, {}).get("modules", []) if x in mod_pub]
            checked, verified = _check_exact_anchors(
                m["lean_anchors"], set().union(*(mod_pub[x] for x in own)),
                set().union(*(mod_priv[x] for x in own)), f"the modules of {did}", ctx, errors)
            anchors_checked += checked
            anchors_verified += verified
        if sid not in senses_by_id:
            errors.append(f"{ctx}: dangling sense_to_dynamic sense_id: {sid!r}")
        if did not in dynamics_by_id:
            errors.append(f"{ctx}: dangling sense_to_dynamic dynamic_id: {did!r}")
        if fit not in S2D_FITS:
            errors.append(f"{ctx}: invalid fit={fit!r}")
        if not _nonempty_str(m.get("note")):
            errors.append(f"{ctx}: empty note")
        if sid in senses_by_id and fit in S2D_FITS:
            s = senses_by_id[sid]
            if s["stratum"] in {"S3", "U"} and fit not in {"counter_regime", "wall_marker"}:
                errors.append(
                    f"{ctx}: Four-Wall violation: stratum {s['stratum']} sense '{sid}' "
                    f"cannot map with fit='{fit}' (only 'counter_regime' or 'wall_marker' allowed)"
                )
            if s["status"] == "historical_only" and fit == "exact_primitive":
                errors.append(
                    f"{ctx}: historical_only sense '{sid}' cannot map with fit='exact_primitive'"
                )
        valid_s2d.append(m)
        if isinstance(sid, str):
            s2d_by_sense[sid].append(m)
        if isinstance(did, str):
            s2d_by_dynamic[did].append(m)

    for sid, s in senses_by_id.items():
        if s["status"] == "mapped" and sid not in s2d_by_sense:
            errors.append(f"sense '{sid}' is marked mapped but no mapping names it; use candidate")

    # 5b. Validate components.json
    components = _validate_components(data["components_data"], glyphs, errors)

    # 5c. Validate bases.json
    bases = _validate_bases(data["bases_data"], errors)
    for idx, r in enumerate(bases["relations"]):
        ctx = f"bases.json:relations[{idx}]"
        dids = r["dynamic_ids"] if isinstance(r["dynamic_ids"], list) else []
        if not dids or any(did not in dynamics_by_id for did in dids):
            errors.append(f"{ctx}: 'dynamic_ids' must name existing dynamics: {r['dynamic_ids']!r}")
        own = {x for did in dids for x in dynamics_by_id.get(did, {}).get("modules", []) if x in mod_pub}
        checked, verified = _check_exact_anchors(
            r["lean_anchors"], set().union(*(mod_pub[x] for x in own)), set().union(*(mod_priv[x] for x in own)),
            f"the modules of {dids}", ctx, errors)
        anchors_checked += checked
        anchors_verified += verified

    # 5d. Validate expectation.json
    expectation = _validate_expectation(data["expectation_data"], atlas_root.parent / "examples" / "general", errors)

    # 6. Validate compounds.json
    compounds_list: list[dict[str, Any]] = []
    specimens_list: list[dict[str, Any]] = []
    seen_specimens: set[str] = set()
    cdata = data["compounds_data"]
    if isinstance(cdata, dict):
        _check_keys(
            cdata,
            {"schema_version", "compounds", "specimens"},
            {"schema_version", "compounds", "specimens"},
            "compounds.json",
            errors,
        )
        if cdata.get("schema_version") != "wen-atlas-compounds-v1":
            errors.append(f"compounds.json: bad schema_version={cdata.get('schema_version')!r}")
        for idx, c in enumerate(cdata.get("compounds", [])):
            ctx = f"compounds.json:compounds[{idx}]"
            if not isinstance(c, dict):
                errors.append(f"{ctx}: must be object")
                continue
            _check_keys(
                c,
                {"form", "kind", "parts", "meaning", "dynamic_ids"},
                {"form", "kind", "fit", "parts", "meaning", "contrast_with", "dynamic_ids", "lean_anchors", "coined"},
                ctx,
                errors,
            )
            if "coined" in c and c["coined"] is not True:
                errors.append(f"{ctx}: 'coined' must be true or left out")
            if c.get("fit") == "exact_combinator" and not c.get("coined") and "lean_anchors" not in c:
                errors.append(f"{ctx} ({c.get('form')}): exact_combinator on a word needs lean_anchors")
            if not _nonempty_str(c.get("form")):
                errors.append(f"{ctx}: empty form")
            if c.get("kind") not in COMPOUND_KINDS:
                errors.append(f"{ctx}: invalid kind={c.get('kind')!r}")
            if "fit" in c and c["fit"] not in COMPOUND_FITS:
                errors.append(f"{ctx}: invalid fit={c.get('fit')!r}")
            for p in c.get("parts", []):
                if p not in senses_by_id:
                    errors.append(f"{ctx}: dangling compound part sense_id: {p!r}")
            for did in c.get("dynamic_ids", []):
                if did not in dynamics_by_id:
                    errors.append(f"{ctx}: dangling compound dynamic_id: {did!r}")
            if "lean_anchors" in c:
                own = {x for did in c.get("dynamic_ids", []) for x in dynamics_by_id.get(did, {}).get("modules", [])
                       if x in mod_pub}
                checked, verified = _check_exact_anchors(
                    c["lean_anchors"], set().union(*(mod_pub[x] for x in own)),
                    set().union(*(mod_priv[x] for x in own)),
                    f"the modules of {c.get('dynamic_ids')}", ctx, errors)
                anchors_checked += checked
                anchors_verified += verified
            compounds_list.append(c)

        for idx, sp in enumerate(cdata.get("specimens", [])):
            ctx = f"compounds.json:specimens[{idx}]"
            if not isinstance(sp, dict):
                errors.append(f"{ctx}: must be object")
                continue
            _check_keys(
                sp,
                {"id", "title", "text", "sense_ids", "dynamic_ids", "lean_anchors", "note"},
                {"id", "title", "text", "sense_ids", "dynamic_ids", "lean_anchors", "note"},
                ctx,
                errors,
            )
            spid = sp.get("id", "")
            if not isinstance(spid, str) or not SPECIMEN_ID_RE.match(spid):
                errors.append(f"{ctx}: invalid specimen id: {spid!r}")
            elif spid in seen_specimens:
                errors.append(f"{ctx}: duplicate specimen id: {spid!r}")
            seen_specimens.add(spid)
            for sid in sp.get("sense_ids", []):
                if sid not in senses_by_id:
                    errors.append(f"{ctx}: dangling specimen sense_id: {sid!r}")
            for did in sp.get("dynamic_ids", []):
                if did not in dynamics_by_id:
                    errors.append(f"{ctx}: dangling specimen dynamic_id: {did!r}")
            for a in sp.get("lean_anchors", []):
                anchors_checked += 1
                if a in all_pub_decls:
                    anchors_verified += 1
                elif a in all_priv_decls:
                    errors.append(f"{ctx}: specimen Lean anchor is private/local: {a}")
                else:
                    errors.append(f"{ctx}: specimen Lean anchor not found in formal/Dao: {a}")
            specimens_list.append(sp)

    # 6b. Validate edges/dynamic_relations.json
    valid_dynrels: list[dict[str, Any]] = []
    dynrel_by_from: dict[str, list[dict[str, Any]]] = defaultdict(list)
    dynrel_by_to: dict[str, list[dict[str, Any]]] = defaultdict(list)
    seen_dynrels: set[tuple[str, str, str]] = set()
    dynrel_deg: Counter[str] = Counter()
    dynrel_data = data.get("dynrel_data")
    if isinstance(dynrel_data, dict):
        _check_keys(
            dynrel_data,
            {"schema_version", "relations"},
            {"schema_version", "relations"},
            "edges/dynamic_relations.json",
            errors,
        )
        if dynrel_data.get("schema_version") != "wen-atlas-dynrel-v1":
            errors.append(
                f"edges/dynamic_relations.json: bad schema_version={dynrel_data.get('schema_version')!r}"
            )
    elif dynrel_data is not None:
        errors.append("edges/dynamic_relations.json: must be object")

    for idx, (src_file, r) in enumerate(data.get("dynrel_edges", [])):
        ctx = f"{src_file}[{idx}]"
        if not isinstance(r, dict):
            errors.append(f"{ctx}: must be object")
            continue
        _check_keys(
            r,
            {"from", "to", "type", "evidence", "note"},
            {"from", "to", "type", "evidence", "note"},
            ctx,
            errors,
        )
        fr, to, rt, ev = r.get("from"), r.get("to"), r.get("type"), r.get("evidence")
        if fr not in dynamics_by_id:
            errors.append(f"{ctx}: dangling dynamic_relations 'from' dynamic_id: {fr!r}")
        if to not in dynamics_by_id:
            errors.append(f"{ctx}: dangling dynamic_relations 'to' dynamic_id: {to!r}")
        if isinstance(fr, str) and fr == to:
            errors.append(f"{ctx}: self-loop in dynamic_relations: {fr}")
        if rt not in DYNREL_TYPES:
            errors.append(f"{ctx}: invalid dynamic_relations type={rt!r}")
        if ev not in DYNREL_EVIDENCES:
            errors.append(f"{ctx}: invalid dynamic_relations evidence={ev!r}")
        if not _nonempty_str(r.get("note")):
            errors.append(f"{ctx}: empty note")
        if isinstance(fr, str) and isinstance(to, str) and isinstance(rt, str):
            key = (fr, to, rt)
            if key in seen_dynrels:
                errors.append(f"{ctx}: duplicate dynamic_relations triple ({fr}, {to}, {rt})")
            else:
                seen_dynrels.add(key)
        valid_dynrels.append(r)
        if fr in dynamics_by_id and to in dynamics_by_id and fr != to:
            dynrel_by_from[fr].append(r)
            dynrel_by_to[to].append(r)
            dynrel_deg[fr] += 1
            dynrel_deg[to] += 1

    isolated_dynamics = sorted(did for did in dynamics_by_id if dynrel_deg[did] == 0)

    # 6c. Validate laws.json (+ optional laws_shard_*.json)
    compounds_by_form: dict[str, dict[str, Any]] = {}
    for c in compounds_list:
        fm = c.get("form")
        if isinstance(fm, str) and fm and fm not in compounds_by_form:
            compounds_by_form[fm] = c

    valid_laws: list[dict[str, Any]] = []
    laws_by_id: dict[str, dict[str, Any]] = {}
    laws_by_dynamic: dict[str, dict[str, Any]] = {}
    laws_data = data.get("laws_data")
    if isinstance(laws_data, dict):
        _check_keys(laws_data, {"schema_version", "laws"}, {"schema_version", "laws"}, "laws.json", errors)
        if laws_data.get("schema_version") != "wen-atlas-laws-v1":
            errors.append(f"laws.json: bad schema_version={laws_data.get('schema_version')!r}")
        if not isinstance(laws_data.get("laws"), list):
            errors.append("laws.json: 'laws' must be a list")
    elif laws_data is not None:
        errors.append("laws.json: must be object")

    for idx, (src_file, lw) in enumerate(data.get("law_entries", [])):
        ctx = f"{src_file}[{idx}]"
        if not isinstance(lw, dict):
            errors.append(f"{ctx}: must be object")
            continue
        req_keys = {
            "id", "dynamic_id", "kind", "title", "text", "slots",
            "sense_ids", "compound_forms", "lean_anchors", "note",
        }
        allow_keys = req_keys | {"instantiation_of", "domain_witness"}
        _check_keys(lw, req_keys, allow_keys, ctx, errors)

        lid = lw.get("id", "")
        if not isinstance(lid, str) or not LAW_ID_RE.match(lid):
            errors.append(f"{ctx}: invalid law id={lid!r}")
        elif lid in laws_by_id:
            errors.append(f"{ctx}: duplicate law id={lid!r}")
        else:
            laws_by_id[lid] = lw

        did = lw.get("dynamic_id", "")
        if not isinstance(did, str) or did not in dynamics_by_id:
            errors.append(f"{ctx} ({lid}): dangling law dynamic_id={did!r}")
        elif did in laws_by_dynamic:
            errors.append(f"{ctx} ({lid}): duplicate law dynamic_id={did!r}")
        else:
            laws_by_dynamic[did] = lw

        kind = lw.get("kind")
        if kind not in LAW_KINDS:
            errors.append(f"{ctx} ({lid}): invalid law kind={kind!r}")
        elif kind == "wall_law" and isinstance(did, str) and did in dynamics_by_id:
            if dynamics_by_id[did].get("wall") == "none" and did not in WALL_LAW_EXEMPT_DYNAMICS:
                errors.append(
                    f"{ctx} ({lid}): wall_law dynamic {did} must have wall != 'none' "
                    f"(or be in {sorted(WALL_LAW_EXEMPT_DYNAMICS)})"
                )
        elif kind == "instance_binding":
            inst_of = lw.get("instantiation_of")
            if not isinstance(inst_of, str) or inst_of not in dynamics_by_id:
                errors.append(
                    f"{ctx} ({lid}): instance_binding requires valid 'instantiation_of' dynamic_id (got {inst_of!r})"
                )
            dw = lw.get("domain_witness")
            if not _nonempty_str(dw):
                errors.append(f"{ctx} ({lid}): instance_binding requires non-empty 'domain_witness'")

        if "instantiation_of" in lw and kind != "instance_binding":
            inst_of = lw.get("instantiation_of")
            if not isinstance(inst_of, str) or inst_of not in dynamics_by_id:
                errors.append(f"{ctx} ({lid}): dangling instantiation_of dynamic_id={inst_of!r}")
        if "domain_witness" in lw and kind != "instance_binding":
            if not _nonempty_str(lw.get("domain_witness")):
                errors.append(f"{ctx} ({lid}): empty domain_witness")

        for field in ("title", "text", "note"):
            if not _nonempty_str(lw.get(field)):
                errors.append(f"{ctx} ({lid}): empty {field}")

        slots = lw.get("slots")
        if not isinstance(slots, dict):
            errors.append(f"{ctx} ({lid}): 'slots' must be an object")
        else:
            _check_keys(slots, set(LAW_SLOTS), set(LAW_SLOTS), f"{ctx}.slots", errors)
            for sk in LAW_SLOTS:
                if not _nonempty_str(slots.get(sk)):
                    errors.append(f"{ctx} ({lid}): empty slots.{sk}")

        sids = lw.get("sense_ids")
        if not isinstance(sids, list):
            errors.append(f"{ctx} ({lid}): 'sense_ids' must be a list")
        else:
            for sid in sids:
                if not isinstance(sid, str) or sid not in senses_by_id:
                    errors.append(f"{ctx} ({lid}): dangling law sense_id={sid!r}")

        cforms = lw.get("compound_forms")
        if not isinstance(cforms, list):
            errors.append(f"{ctx} ({lid}): 'compound_forms' must be a list")
        else:
            for cf in cforms:
                if not isinstance(cf, str) or cf not in compounds_by_form:
                    errors.append(f"{ctx} ({lid}): dangling law compound_form={cf!r}")

        l_anchors = lw.get("lean_anchors")
        if not isinstance(l_anchors, list):
            errors.append(f"{ctx} ({lid}): 'lean_anchors' must be a list")
        else:
            seen_la: set[str] = set()
            for a in l_anchors:
                anchors_checked += 1
                if not _nonempty_str(a):
                    errors.append(f"{ctx} ({lid}): invalid law lean_anchor={a!r}")
                    continue
                if a in seen_la:
                    errors.append(f"{ctx} ({lid}): duplicate law lean_anchor={a!r}")
                seen_la.add(a)
                if a in all_pub_decls:
                    anchors_verified += 1
                elif a in all_priv_decls:
                    errors.append(f"{ctx} ({lid}): law Lean anchor is private/local: {a}")
                else:
                    errors.append(f"{ctx} ({lid}): law Lean anchor not found in formal/Dao: {a}")

        valid_laws.append(lw)

    # 6d. Validate lowering_contracts.json
    valid_contracts: list[dict[str, Any]] = []
    contracts_by_id: dict[str, dict[str, Any]] = {}
    contracts_by_dynamic: dict[str, dict[str, Any]] = {}
    lowering_data = data.get("lowering_data")
    if isinstance(lowering_data, dict):
        _check_keys(
            lowering_data,
            {"schema_version", "contracts"},
            {"schema_version", "contracts"},
            "lowering_contracts.json",
            errors,
        )
        if lowering_data.get("schema_version") != "wen-atlas-lowering-v1":
            errors.append(
                f"lowering_contracts.json: bad schema_version={lowering_data.get('schema_version')!r}"
            )
        if not isinstance(lowering_data.get("contracts"), list):
            errors.append("lowering_contracts.json: 'contracts' must be a list")
    elif lowering_data is not None:
        errors.append("lowering_contracts.json: must be object")

    for idx, (src_file, ct) in enumerate(data.get("lowering_entries", [])):
        ctx = f"{src_file}[{idx}]"
        if not isinstance(ct, dict):
            errors.append(f"{ctx}: must be object")
            continue
        ct_keys = {
            "id", "dynamic_id", "layer", "no_classical_glyph_by_design",
            "title", "lowering_of", "invariants", "lean_anchors", "rationale",
        }
        _check_keys(ct, ct_keys, ct_keys, ctx, errors)

        cid = ct.get("id", "")
        if not isinstance(cid, str) or not L4_ID_RE.match(cid):
            errors.append(f"{ctx}: invalid contract id={cid!r}")
        elif cid in contracts_by_id:
            errors.append(f"{ctx}: duplicate contract id={cid!r}")
        else:
            contracts_by_id[cid] = ct

        did = ct.get("dynamic_id", "")
        if not isinstance(did, str) or did not in dynamics_by_id:
            errors.append(f"{ctx} ({cid}): dangling contract dynamic_id={did!r}")
        elif did in contracts_by_dynamic:
            errors.append(f"{ctx} ({cid}): duplicate contract dynamic_id={did!r}")
        else:
            contracts_by_dynamic[did] = ct

        if ct.get("layer") not in L4_LAYERS:
            errors.append(f"{ctx} ({cid}): invalid contract layer={ct.get('layer')!r}")

        if ct.get("no_classical_glyph_by_design") is not True:
            errors.append(
                f"{ctx} ({cid}): no_classical_glyph_by_design must be literally true "
                f"(got {ct.get('no_classical_glyph_by_design')!r})"
            )

        for field in ("title", "rationale"):
            if not _nonempty_str(ct.get(field)):
                errors.append(f"{ctx} ({cid}): empty {field}")

        lof = ct.get("lowering_of")
        if not isinstance(lof, list) or not lof:
            errors.append(f"{ctx} ({cid}): 'lowering_of' must be a non-empty list")
        else:
            seen_lof: set[str] = set()
            for target in lof:
                if not isinstance(target, str) or target not in dynamics_by_id:
                    errors.append(f"{ctx} ({cid}): dangling lowering_of dynamic_id={target!r}")
                elif target in seen_lof:
                    errors.append(f"{ctx} ({cid}): duplicate lowering_of dynamic_id={target!r}")
                else:
                    seen_lof.add(target)

        invs = ct.get("invariants")
        if not isinstance(invs, list) or not invs or not all(_nonempty_str(iv) for iv in invs):
            errors.append(f"{ctx} ({cid}): 'invariants' must be a non-empty list of non-empty strings")

        c_anchors = ct.get("lean_anchors")
        if not isinstance(c_anchors, list) or not c_anchors:
            errors.append(f"{ctx} ({cid}): 'lean_anchors' must be a non-empty list")
        else:
            seen_ca: set[str] = set()
            for a in c_anchors:
                anchors_checked += 1
                if not _nonempty_str(a):
                    errors.append(f"{ctx} ({cid}): invalid contract lean_anchor={a!r}")
                    continue
                if a in seen_ca:
                    errors.append(f"{ctx} ({cid}): duplicate contract lean_anchor={a!r}")
                seen_ca.add(a)
                if a in all_pub_decls:
                    anchors_verified += 1
                elif a in all_priv_decls:
                    errors.append(f"{ctx} ({cid}): contract Lean anchor is private/local: {a}")
                else:
                    errors.append(f"{ctx} ({cid}): contract Lean anchor not found in formal/Dao: {a}")

        valid_contracts.append(ct)

    # Zero overlap between laws and lowering contracts
    overlap_l3_l4 = sorted(set(laws_by_dynamic) & set(contracts_by_dynamic))
    for did in overlap_l3_l4:
        errors.append(
            f"dynamic_id {did} appears in both laws.json ({laws_by_dynamic[did].get('id')}) "
            f"and lowering_contracts.json ({contracts_by_dynamic[did].get('id')})"
        )

    # 7. Intra-glyph pair classification
    pairs = classify_intra_glyph_pairs(glyphs, valid_intra_edges, s2d_by_sense)
    errors.extend(pairs["errors"])

    # 8. Topology & purity metrics (+ optional --strict-topology gate)
    inter_deg: Counter[str] = Counter()
    inter_bare_endpoints: list[dict[str, str]] = []
    for e in valid_inter_edges:
        for side in ("from", "to"):
            end = e.get(side, "")
            if isinstance(end, str):
                if "@" not in end or end not in senses_by_id:
                    inter_bare_endpoints.append({"side": side, "ref": end, "type": e.get("type", "")})
                ch_end = sense_to_char.get(end) or (end if end in glyphs else None)
                if ch_end:
                    inter_deg[ch_end] += 1

    islands = sorted(ch for ch in glyphs if inter_deg[ch] == 0)
    deg_1 = sum(1 for ch in glyphs if inter_deg[ch] == 1)
    deg_2plus = sum(1 for ch in glyphs if inter_deg[ch] >= 2)

    h0_with = sum(1 for g in glyphs.values() if any(s["era"] == "H0" for s in g["senses"]))
    h0_exempt_chars = sorted(ch for ch, g in glyphs.items() if g.get("h0_exempt") is True)
    h0_missing_chars = sorted(
        ch for ch, g in glyphs.items()
        if not any(s["era"] == "H0" for s in g["senses"]) and g.get("h0_exempt") is not True
    )

    specimen_missing_chars_set: set[str] = set()
    specimen_missing_by_id: list[tuple[str, list[str]]] = []
    for sp in specimens_list:
        txt = sp.get("text", "")
        if not isinstance(txt, str):
            continue
        cleaned = QUOTED_RE.sub("", txt)
        miss = sorted({c for c in CJK_RE.findall(cleaned) if c not in glyphs and c not in NUMERAL_CHARS})
        if miss:
            specimen_missing_chars_set.update(miss)
            specimen_missing_by_id.append((sp.get("id", "?"), miss))
    specimen_missing_chars = sorted(specimen_missing_chars_set)

    law_missing_chars_set: set[str] = set()
    law_missing_by_id: list[tuple[str, str, list[str]]] = []
    for lw in valid_laws:
        lid = lw.get("id", "?")
        fields_to_check: list[tuple[str, Any]] = [("text", lw.get("text", ""))]
        slots_obj = lw.get("slots")
        if isinstance(slots_obj, dict):
            for sk in LAW_SLOTS:
                fields_to_check.append((f"slots.{sk}", slots_obj.get(sk, "")))
        for fname, ftxt in fields_to_check:
            if not isinstance(ftxt, str):
                continue
            cleaned = QUOTED_RE.sub("", ftxt)
            miss = sorted({c for c in CJK_RE.findall(cleaned) if c not in glyphs and c not in NUMERAL_CHARS})
            if miss:
                law_missing_chars_set.update(miss)
                law_missing_by_id.append((lid, fname, miss))
    law_missing_chars = sorted(law_missing_chars_set)

    shift_derives_edges = sum(1 for e in valid_intra_edges if e.get("type") == "shift_derives")
    shifts_allowed_non_none = sum(
        1 for s in senses_by_id.values() if any(sh != "none" for sh in s.get("shifts_allowed", []))
    )

    if strict_topology:
        if islands:
            errors.append(
                f"strict-topology: {len(islands)} glyph(s) with 0 inter_glyph edges: {islands}"
            )
        for be in inter_bare_endpoints:
            errors.append(
                f"strict-topology: bare-char / non-sense inter_glyph '{be['side']}' endpoint: {be['ref']!r} ({be['type']})"
            )
        for ch in h0_missing_chars:
            errors.append(
                f"strict-topology: glyph '{ch}' has no H0 sense and is not marked h0_exempt=true"
            )
        for spid, miss in specimen_missing_by_id:
            errors.append(
                f"strict-topology: specimen {spid} contains non-atlas CJK char(s) outside 「…」: {miss}"
            )
        for lid, fname, miss in law_missing_by_id:
            errors.append(
                f"strict-topology: law {lid} field '{fname}' contains non-atlas CJK char(s) outside 「…」: {miss}"
            )
        if isolated_dynamics:
            errors.append(
                f"strict-topology: {len(isolated_dynamics)} isolated dynamic(s) with degree 0 in dynamic_relations.json: {isolated_dynamics}"
            )

    # Stats
    mapped_dynamics = {m["dynamic_id"] for m in valid_s2d if m.get("dynamic_id") in dynamics_by_id}
    exact_sense_dynamics = {
        m["dynamic_id"] for m in valid_s2d
        if m.get("dynamic_id") in dynamics_by_id and m.get("fit") == "exact_primitive"
    }
    exact_compound_dynamics = {
        did for c in compounds_list
        if c.get("fit") == "exact_combinator"
        for did in c.get("dynamic_ids", [])
        if did in dynamics_by_id
    }
    named_only_dynamics = exact_compound_dynamics - exact_sense_dynamics - {
        did for c in compounds_list
        if c.get("fit") == "exact_combinator" and not c.get("coined")
        for did in c.get("dynamic_ids", [])
    }
    combined_exact_dynamics = exact_sense_dynamics | exact_compound_dynamics
    non_wasm_dynamics = {did for did in dynamics_by_id if did not in WASM_BINARY_DYNAMICS}
    combined_exact_non_wasm = combined_exact_dynamics & non_wasm_dynamics

    # Disjoint 4-Layer Architectural Coverage (precedence: L1 > L2 > L3 > L4 > unrepresented)
    dynamic_arch_layer: dict[str, str] = {}
    for did in sorted(dynamics_by_id.keys()):
        if did in exact_sense_dynamics:
            dynamic_arch_layer[did] = "L1_primitive"
        elif did in exact_compound_dynamics:
            dynamic_arch_layer[did] = "L2_combinator"
        elif did in laws_by_dynamic:
            dynamic_arch_layer[did] = "L3_law"
        elif did in contracts_by_dynamic:
            dynamic_arch_layer[did] = "L4_contract"
        else:
            dynamic_arch_layer[did] = "unrepresented"
    arch_layer_counts = Counter(dynamic_arch_layer.values())
    unrepresented_dynamics = sorted(did for did, lyr in dynamic_arch_layer.items() if lyr == "unrepresented")
    laws_by_kind_counts = Counter(lw.get("kind", "") for lw in valid_laws)
    contracts_by_layer_counts = Counter(ct.get("layer", "") for ct in valid_contracts)

    if require_full_4layer and unrepresented_dynamics:
        errors.append(
            f"require-full-4layer: {len(unrepresented_dynamics)} dynamic(s) unrepresented across L1–L4: "
            f"{unrepresented_dynamics}"
        )
    dynrel_by_type = Counter(r.get("type", "") for r in valid_dynrels)
    dynrel_by_evidence = Counter(r.get("evidence", "") for r in valid_dynrels)
    compound_fit_counts = Counter(c.get("fit", "unspecified") for c in compounds_list)
    rank_counts = Counter(d["rank"] for d in dynamics_by_id.values())
    rank_mapped_counts = Counter(dynamics_by_id[did]["rank"] for did in mapped_dynamics)
    era_counts = Counter(s["era"] for s in senses_by_id.values())
    stratum_counts = Counter(s["stratum"] for s in senses_by_id.values())
    status_counts = Counter(s["status"] for s in senses_by_id.values())
    hazard_edges = [e for e in valid_intra_edges if e.get("type") == "conflation_hazard"]

    stats = {
        "glyphs": len(glyphs),
        "senses": len(senses_by_id),
        "dynamics": len(dynamics_by_id),
        "dynamics_by_rank": {r: rank_counts.get(r, 0) for r in RANKS},
        "mapped_dynamics": len(mapped_dynamics),
        "mapped_dynamics_by_rank": {r: rank_mapped_counts.get(r, 0) for r in RANKS},
        "unmapped_dynamics": len(dynamics_by_id) - len(mapped_dynamics),
        "non_wasm_dynamics": len(non_wasm_dynamics),
        "exact_primitive_dynamics": len(exact_sense_dynamics),
        "exact_combinator_dynamics": len(exact_compound_dynamics),
        "named_only_dynamics": len(named_only_dynamics),
        "coined_compounds": sum(bool(c.get("coined")) for c in compounds_list),
        "combined_exact_dynamics": len(combined_exact_dynamics),
        "combined_exact_non_wasm": len(combined_exact_non_wasm),
        "dynamic_relations": len(valid_dynrels),
        "dynamic_relations_by_type": {t: dynrel_by_type.get(t, 0) for t in DYNREL_TYPES},
        "dynamic_relations_by_evidence": {e: dynrel_by_evidence.get(e, 0) for e in DYNREL_EVIDENCES},
        "isolated_dynamics": len(isolated_dynamics),
        "isolated_dynamics_ids": isolated_dynamics,
        "compound_fits": {k: compound_fit_counts.get(k, 0) for k in (*COMPOUND_FITS, "unspecified")},
        "live_leaf_modules": len(live_mods),
        "module_caveats": caveats,
        "quarantined_leaf_modules": sum("quarantined" in tags for tags in caveats.values()),
        "covered_leaf_modules": len(cat_covered_mods),
        "uncovered_modules": sorted(set(live_mods) - cat_covered_mods),
        "reexport_modules": sorted(reexports),
        "anchors_checked": anchors_checked,
        "anchors_verified": anchors_verified,
        "intra_edges": len(valid_intra_edges),
        "inter_edges": len(valid_inter_edges),
        "sense_to_dynamic": len(valid_s2d),
        "s2d_with_exact_anchor": sum("lean_anchors" in m for m in valid_s2d),
        "inter_with_exact_anchor": sum("lean_anchors" in e for e in valid_inter_edges),
        "compounds_with_exact_anchor": sum("lean_anchors" in c for c in compounds_list),
        "component_members": {g["component"]: len(g["members"]) for g in components},
        "shift_derives_edges": shift_derives_edges,
        "shifts_allowed_non_none": shifts_allowed_non_none,
        "inter_degree_0": len(islands),
        "inter_degree_1": deg_1,
        "inter_degree_2plus": deg_2plus,
        "inter_degree_0_chars": islands,
        "inter_bare_endpoints": len(inter_bare_endpoints),
        "h0_with": h0_with,
        "h0_exempt": len(h0_exempt_chars),
        "h0_exempt_chars": h0_exempt_chars,
        "h0_missing": len(h0_missing_chars),
        "h0_missing_chars": h0_missing_chars,
        "specimen_missing_chars": specimen_missing_chars,
        "law_missing_chars": law_missing_chars,
        "laws": len(valid_laws),
        "laws_by_kind": {k: laws_by_kind_counts.get(k, 0) for k in LAW_KINDS},
        "lowering_contracts": len(valid_contracts),
        "lowering_contracts_by_layer": {k: contracts_by_layer_counts.get(k, 0) for k in L4_LAYERS},
        "arch_layers": {k: arch_layer_counts.get(k, 0) for k in ARCH_LAYERS},
        "unrepresented_dynamics": len(unrepresented_dynamics),
        "unrepresented_dynamics_ids": unrepresented_dynamics,
        "compounds": len(compounds_list),
        "specimens": len(specimens_list),
        "hazards": len(hazard_edges),
        "eras": {e: era_counts.get(e, 0) for e in ERAS},
        "strata": {st: stratum_counts.get(st, 0) for st in STRATA},
        "statuses": {st: status_counts.get(st, 0) for st in STATUSES},
        "pairs_green": len(pairs["green"]),
        "pairs_yellow": len(pairs["yellow"]),
        "pairs_red": len(pairs["red"]),
        "shards_loaded": data["shard_files_loaded"],
    }

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "warnings": warnings,
        "stats": stats,
        "live_modules": live_mods,
        "covered_modules": sorted(cat_covered_mods),
        "dynamics_by_id": dynamics_by_id,
        "glyphs": glyphs,
        "shards_meta": shards_meta,
        "senses_by_id": senses_by_id,
        "sense_to_char": sense_to_char,
        "intra_edges": valid_intra_edges,
        "inter_edges": valid_inter_edges,
        "components": components,
        "bases": bases,
        "expectation": expectation,
        "s2d_mappings": valid_s2d,
        "s2d_by_sense": dict(s2d_by_sense),
        "s2d_by_dynamic": dict(s2d_by_dynamic),
        "dynamic_relations": valid_dynrels,
        "dynrel_by_from": dict(dynrel_by_from),
        "dynrel_by_to": dict(dynrel_by_to),
        "compounds": compounds_list,
        "specimens": specimens_list,
        "laws": valid_laws,
        "lowering_contracts": valid_contracts,
        "laws_by_dynamic": laws_by_dynamic,
        "contracts_by_dynamic": contracts_by_dynamic,
        "dynamic_arch_layer": dynamic_arch_layer,
        "pairs": pairs,
        "classical_keywords": load_classical_keywords(atlas_root),
    }


# ---------------------------------------------------------------------------
# Rendering (deterministic, zero timestamps, zero external CDN URLs)
# ---------------------------------------------------------------------------

def render_coverage_report(res: dict[str, Any]) -> str:
    st = res["stats"]
    dyns = res["dynamics_by_id"]
    s2d_by_dyn = res["s2d_by_dynamic"]
    laws_kind_str = ", ".join(f"`{k}` {st['laws_by_kind'][k]}" for k in LAW_KINDS)
    l4_layer_str = ", ".join(f"`{k}` {st['lowering_contracts_by_layer'][k]}" for k in L4_LAYERS)

    lines: list[str] = [
        "# Wen Atlas Coverage Report",
        "",
        "## Summary",
        "",
        f"- Leaf Lean modules covered: **{st['covered_leaf_modules']}/{st['live_leaf_modules']}**",
        f"- Includes **{st['quarantined_leaf_modules']}** quarantined modules retained for audit. "
        "Coverage checks public names. A retracted claim cannot support a general conclusion, "
        "and a narrowed claim applies only within its source header’s stated scope.",
        "- Import-only modules outside the leaf count: " + (", ".join(f"`{m}`" for m in st["reexport_modules"]) or "none"),
        f"- Dynamics catalog entries: **{st['dynamics']}** (mapped: **{st['mapped_dynamics']}**, `unmapped_yet`: **{st['unmapped_dynamics']}**)",
        f"- Lean anchors verified: **{st['anchors_verified']}/{st['anchors_checked']}**",
        f"- Glyphs: **{st['glyphs']}** | Senses: **{st['senses']}** | Compounds: **{st['compounds']}** | Specimens: **{st['specimens']}**",
        f"- L3 Laws: **{st['laws']}** ({laws_kind_str}) | L4 Lowering Contracts: **{st['lowering_contracts']}** ({l4_layer_str})",
        f"- Edges: intra **{st['intra_edges']}**, inter **{st['inter_edges']}**, sense→dynamic **{st['sense_to_dynamic']}**, dynamic_relations **{st['dynamic_relations']}** (isolated dynamics: **{st['isolated_dynamics']}**)",
        f"- **L1+L2 Lexical Precision**: **{st['combined_exact_dynamics']}/{st['dynamics']}** total (**{st['combined_exact_non_wasm']}/{st['non_wasm_dynamics']}** non-Wasm) — `exact_primitive` dynamics: **{st['exact_primitive_dynamics']}**, `exact_combinator` dynamics: **{st['exact_combinator_dynamics']}**",
        f"- Of the {st['compounds']} compounds, **{st['coined_compounds']}** are names made here for a dynamic. "
        f"**{st['named_only_dynamics']}** dynamics have an exact match only through such a name, "
        "which is no evidence that Chinese already says it.",
        "",
        "## 4-Layer Architectural Coverage (`L1–L4` Disjoint)",
        "",
        "Precedence per dynamic: `L1_primitive` (`exact_primitive` Sense) → `L2_combinator` (`exact_combinator` Compound) → `L3_law` (`laws.json`) → `L4_contract` (`lowering_contracts.json`) → `unrepresented`.",
        "",
        "| Layer | Dynamics | Share |",
        "|---|---:|---:|",
    ]
    denom_dyn = max(st["dynamics"], 1)
    for lyr in ARCH_LAYERS:
        cnt = st["arch_layers"][lyr]
        lines.append(f"| `{lyr}` | {cnt} | {100.0 * cnt / denom_dyn:.1f}% |")
    lines.extend([
        "",
        "## Dynamic Relations Graph (`dynamic_relations.json`)",
        "",
        f"- Total edges: **{st['dynamic_relations']}** | Isolated dynamics (degree 0): **{st['isolated_dynamics']}**",
        "- By type: " + ", ".join(f"`{t}` **{st['dynamic_relations_by_type'][t]}**" for t in DYNREL_TYPES),
        "- By evidence: " + ", ".join(f"`{e}` **{st['dynamic_relations_by_evidence'][e]}**" for e in DYNREL_EVIDENCES),
        "",
        "## Coverage by Rank",
        "",
        "| Rank | Dynamics | Mapped | `unmapped_yet` |",
        "|---|---:|---:|---:|",
    ])
    for r in RANKS:
        tot = st["dynamics_by_rank"][r]
        mp = st["mapped_dynamics_by_rank"][r]
        lines.append(f"| {r} | {tot} | {mp} | {tot - mp} |")

    # Topology & purity summary
    island_str = ", ".join(st["inter_degree_0_chars"]) if st["inter_degree_0_chars"] else "none"
    h0_miss_str = ", ".join(st["h0_missing_chars"]) if st["h0_missing_chars"] else "none"
    sp_miss_str = ", ".join(st["specimen_missing_chars"]) if st["specimen_missing_chars"] else "none"
    law_miss_str = ", ".join(st["law_missing_chars"]) if st["law_missing_chars"] else "none"
    lines.extend([
        "",
        "## Topology & Purity Metrics",
        "",
        f"- `shift_derives` edges: **{st['shift_derives_edges']}** vs senses with non-`none` `shifts_allowed`: **{st['shifts_allowed_non_none']}**",
        f"- `inter_glyph` degree histogram: `0-deg` **{st['inter_degree_0']}**, `1-deg` **{st['inter_degree_1']}**, `2+-deg` **{st['inter_degree_2plus']}** | bare-char endpoints: **{st['inter_bare_endpoints']}**",
        f"  - 0-degree glyphs: {island_str}",
        f"- `H0` coverage: with `H0` **{st['h0_with']}** / `h0_exempt` **{st['h0_exempt']}** / missing `H0` **{st['h0_missing']}**",
        f"  - Missing `H0` glyphs: {h0_miss_str}",
        f"- Specimen CJK purity (outside `「…」` & numerals): **{len(st['specimen_missing_chars'])}** missing char(s)",
        f"  - Missing chars: {sp_miss_str}",
        f"- L3 law CJK purity (`text` + `slots`, outside `「…」` & numerals): **{len(st['law_missing_chars'])}** missing char(s)",
        f"  - Missing chars: {law_miss_str}",
    ])

    # Module table
    mod_to_dyns: dict[str, list[str]] = defaultdict(list)
    for did in sorted(dyns.keys()):
        for m in dyns[did]["modules"]:
            mod_to_dyns[m].append(did)

    lines.extend([
        "",
        "## Leaf Module Coverage",
        "",
        "| Module | Rank | Axiom Tier | Dynamics | Mapped Senses |",
        "|---|---|---|---|---:|",
    ])
    for m in res["live_modules"]:
        dids = sorted(mod_to_dyns.get(m, []))
        rank = m.split(".")[1] if len(m.split(".")) > 1 else "?"
        tier = dyns[dids[0]]["axiom_tier"] if dids else "?"
        mapped_cnt = sum(len(s2d_by_dyn.get(d, [])) for d in dids)
        dids_str = ", ".join(f"`{d}`" for d in dids) if dids else "MISSING"
        labels = "".join(f" **{tag}**" for tag in st["module_caveats"].get(m, []))
        lines.append(f"| `{m}`{labels} | {rank} | `{tier}` | {dids_str} | {mapped_cnt} |")

    # Unmapped dynamics
    unmapped = [did for did in sorted(dyns.keys()) if not s2d_by_dyn.get(did)]
    lines.extend([
        "",
        f"## `unmapped_yet` Dynamics ({len(unmapped)})",
        "",
    ])
    if not unmapped:
        lines.append("All catalog dynamics have at least one mapped sense.")
    else:
        lines.extend([
            "| ID | Rank | Family | Title | Modules |",
            "|---|---|---|---|---|",
        ])
        for did in unmapped:
            d = dyns[did]
            mods = ", ".join(f"`{m}`" for m in d["modules"])
            lines.append(f"| `{did}` | {d['rank']} | `{d['family']}` | {d['title']} | {mods} |")

    return "\n".join(lines) + "\n"


def render_collision_matrix(res: dict[str, Any]) -> str:
    pairs = res["pairs"]
    hazards = [e for e in res["intra_edges"] if e.get("type") == "conflation_hazard"]
    lines: list[str] = [
        "# Wen Atlas Collision & Stratification Matrix",
        "",
        "## Summary",
        "",
        f"- `GREEN_ORTHOGONAL`: **{len(pairs['green'])}**",
        f"- `YELLOW_DIACHRONIC_OR_STRATUM`: **{len(pairs['yellow'])}**",
        f"- `RED_SAME_SLOT_COLLISION`: **{len(pairs['red'])}**",
        f"- Explicit `conflation_hazard` edges: **{len(hazards)}**",
        "",
        "## YELLOW: Diachronic / Stratum / Shift Pairs",
        "",
    ]
    if not pairs["yellow"]:
        lines.append("None.")
    else:
        lines.extend([
            "| Glyph | Sense 1 | Sense 2 | Era / Stratum | Slots | Documented Via |",
            "|---|---|---|---|---|---|",
        ])
        for p in sorted(pairs["yellow"], key=lambda x: (x["char"], x["s1"], x["s2"])):
            lines.append(
                f"| {p['char']} | `{p['s1']}` | `{p['s2']}` | "
                f"{p['era1']}/{p['stratum1']} → {p['era2']}/{p['stratum2']} | "
                f"{p['slot1']} / {p['slot2']} | `{p['via']}` |"
            )

    lines.extend([
        "",
        "## RED: Same-Reading / Same-Slot / Same-Era / Same-Stratum Pairs",
        "",
    ])
    if not pairs["red"]:
        lines.append("None.")
    else:
        lines.extend([
            "| Glyph | Sense 1 | Sense 2 | Status | Dynamics | Resolution |",
            "|---|---|---|---|---|---|",
        ])
        for p in sorted(pairs["red"], key=lambda x: (x["char"], x["s1"], x["s2"])):
            d1 = ",".join(p["dynamics1"]) or "—"
            d2 = ",".join(p["dynamics2"]) or "—"
            lines.append(
                f"| {p['char']} | `{p['s1']}` | `{p['s2']}` | "
                f"{p['status1']} / {p['status2']} | `{d1}` vs `{d2}` | `{p['via']}` |"
            )

    lines.extend([
        "",
        "## Explicit `conflation_hazard` Edges",
        "",
    ])
    if not hazards:
        lines.append("None.")
    else:
        lines.extend([
            "| From | To | Hazard Kind | Note |",
            "|---|---|---|---|",
        ])
        for e in sorted(hazards, key=lambda x: (x["from"], x["to"])):
            hk = e.get("hazard_kind", "—")
            note = e.get("note", "").replace("|", "\\|")
            lines.append(f"| `{e['from']}` | `{e['to']}` | `{hk}` | {note} |")

    return "\n".join(lines) + "\n"


CLASSICAL_WEN_PRESETS: list[dict[str, str]] = [
    {
        "id": "ad1_overlap_overclaim",
        "label": "AD1 重叠泛放 (overclaim)",
        "channel": "A",
        "source_ref": "wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz",
        "wall": "理",
        "note": "真实 .wenz 模块（AD1-OVERLAP-OVERCLAIM）：断言泛放无漏，实证重叠区有漏（ReopenedQue）。仅前端表面互转预览，不运行 WASM/Lean。",
        "wenz": (
            '(子 AD1-OVERLAP-OVERCLAIM|"银行泛放律"|"Ad1OverlapOverclaim"\n'
            '(出 体 透 代理迹态|Ad1TraceState 代理归|Ad1TraceState.rec (理) () : (型 零)\n'
            '  (构 代理迹录|Ad1TraceState.mk ([non_overlap_ok : 然否] [overlap_safe : 然否]) : 代理迹态))\n'
            '(出 用 透 泛放无漏核|ad1_blanket_allow_ok (理) ([s : 代理迹态]) : 理境 :=\n'
            '  (然真 (析 s : (函 ([_ : 代理迹态]) 然否) [代理迹录 (n o) => o])))\n'
            '(出 律 藏 银行泛放律|ad1_blanket_allow_law (理)\n'
            '  ([s : 代理迹态] [hb : (泛放无漏核 s)]) : (泛放无漏核 s) := hb)\n'
            ')'
        ),
    },
    {
        "id": "ad1_non_overlap_allow",
        "label": "AD1 非重叠放行 (narrowed)",
        "channel": "A",
        "source_ref": "wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_non_overlap_allow.wenz",
        "wall": "理",
        "note": "真实 .wenz 模块（AD1-NON-OVERLAP-LAW）：将精确证收束至非重叠放行纤维，重叠区另设决前探针。仅前端表面互转预览，不运行 WASM/Lean。",
        "wenz": (
            '(子 AD1-NON-OVERLAP-LAW|"非重叠放行律"|"Ad1NonOverlapLaw"\n'
            '(出 体 透 分纤迹态|Ad1FiberState 分纤归|Ad1FiberState.rec (理) () : (型 零)\n'
            '  (构 分纤录|Ad1FiberState.mk ([non_overlap_ok : 然否] [overlap_probe_ok : 然否]) : 分纤迹态))\n'
            '(出 用 透 非重叠放行核|ad1_non_overlap_ok (理) ([x : 分纤迹态]) : 理境 :=\n'
            '  (然真 (析 x : (函 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => n])))\n'
            '(出 用 透 重叠探针核|ad1_overlap_probe_ok (理) ([x : 分纤迹态]) : 理境 :=\n'
            '  (然真 (析 x : (函 ([_ : 分纤迹态]) 然否) [分纤录 (n p) => p])))\n'
            '(出 用 透 分纤护界|ad1_fiber_guarded (理) ([x : 分纤迹态]) : 理境 :=\n'
            '  (合 (非重叠放行核 x) (重叠探针核 x)))\n'
            '(出 律 藏 非重叠放行律|ad1_non_overlap_allow_law (理)\n'
            '  ([x : 分纤迹态] [hn : (非重叠放行核 x)] [hp : (重叠探针核 x)]) : (分纤护界 x) :=\n'
            '  (合立 (非重叠放行核 x) (重叠探针核 x) hn hp))\n'
            ')'
        ),
    },
    {
        "id": "snow_crab_l3",
        "label": "雪蟹并发违界 (L3 Claim)",
        "channel": "B",
        "source_ref": "Channel B L3 claim (CLI: CARGO_BUILD_JOBS=2 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin-legacy --test classical_gates)",
        "wall": "验",
        "note": "Channel B L3 陈述预览（〔验〕墙）：展示表面三体排版与词界检查；真实古典皮肤与门禁核验请运行 CARGO_BUILD_JOBS=2 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin-legacy --test classical_gates。",
        "wenz": (
            '境「雪蟹并发违界」〔验〕：\n'
            '设：群额将空，两队并发取之，季末无余。\n'
            '行：先验余量而未锁，后行捕捞，截后不复。\n'
            '则：单步自察不拦并耗，致翌季无种可生。\n'
            '截：二网终\n'
            '耗：一尾\n'
            '补：零'
        ),
    },
    {
        "id": "constitutional_brake_l3",
        "label": "宪制刹停 (L3 Law · 〔愿〕)",
        "channel": "B",
        "source_ref": "Channel B L3 normative wall (DE-30 separated from 〔理〕)",
        "wall": "愿",
        "note": "Channel B 规范墙〔愿〕预览（严守 DE-30）：正门槛刹停与期满解禁属规范取舍，不得降格为〔理〕定理；核验请运行 CARGO_BUILD_JOBS=2 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin-legacy --test classical_gates。",
        "wenz": (
            '境「宪制刹停」〔愿〕：\n'
            '设：启刹之阈为正，众议难撤，唯期满乃解。\n'
            '行：设限期以待复审，守止而留改道之门。\n'
            '则：此属规范取舍〔愿〕，不得冒充〔理〕之定理。\n'
            '期：届满复议'
        ),
    },
]


_CLASSICAL_KEYWORDS_BLOCK_RE = re.compile(
    r"pub\s+const\s+CLASSICAL_KEYWORDS\s*:\s*&\s*\[\s*\(\s*Ck\s*,\s*&str\s*\)\s*\]\s*=\s*&\s*\[(?P<body>.*?)\]\s*;",
    re.S,
)
_CLASSICAL_KEYWORD_ENTRY_RE = re.compile(
    r'\(\s*Ck::([A-Za-z_][A-Za-z0-9_]*)\s*,\s*"((?:\\.|[^"\\])*)"\s*\)'
)


def _unescape_rust_str(raw: str) -> str:
    """Decode basic Rust string escapes without executing code."""
    out: list[str] = []
    i = 0
    n = len(raw)
    escapes = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "'": "'", "0": "\0"}
    while i < n:
        ch = raw[i]
        if ch == "\\" and i + 1 < n:
            nxt = raw[i + 1]
            out.append(escapes.get(nxt, nxt))
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _strip_rust_line_comments(src: str) -> str:
    """Strip ``//`` line comments outside double-quoted string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        elif ch == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _parse_rust_classical_keywords(lexer_path: Path) -> list[tuple[str, str]]:
    """Statically parse ``CLASSICAL_KEYWORDS`` pairs ``(variant, spelling)`` from lexer.rs."""
    if not lexer_path.is_file():
        return []
    try:
        src = lexer_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return []
    m = _CLASSICAL_KEYWORDS_BLOCK_RE.search(src)
    if not m:
        return []
    body = _strip_rust_line_comments(m.group("body"))
    pairs: list[tuple[str, str]] = []
    for em in _CLASSICAL_KEYWORD_ENTRY_RE.finditer(body):
        variant = em.group(1)
        spelling = _unescape_rust_str(em.group(2)).strip()
        if spelling:
            pairs.append((variant, spelling))
    return pairs


def _parse_trunk_notation_tsv(tsv_path: Path) -> list[tuple[str, str, str]]:
    """Statically parse ``(item, cls, word)`` rows from notation/trunk.tsv."""
    if not tsv_path.is_file():
        return []
    try:
        text = tsv_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return []
    rows: list[tuple[str, str, str]] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        cols = [c.strip() for c in line.split("\t")]
        if len(cols) < 6:
            continue
        item, cls, word = cols[0], cols[1], cols[2]
        if item and cls and word:
            rows.append((item, cls, word))
    return rows


def load_classical_keywords(atlas_root: Path) -> dict[str, Any]:
    """Load classical keywords statically from Rust ``daoli-wen-skin-legacy`` sources.

    Reads ``wen/crates/daoli-wen-skin-legacy/src/lexer.rs``
    (``CLASSICAL_KEYWORDS``) and ``wen/crates/daoli-wen-skin-legacy/notation/trunk.tsv``
    relative to ``atlas_root`` without executing any code. Gracefully returns an
    empty fallback when absent (e.g. isolated temp-dir fixtures).
    """
    skin_dir = atlas_root.parent / "crates" / "daoli-wen-skin-legacy"
    lexer_path = skin_dir / "src" / "lexer.rs"
    notation_path = skin_dir / "notation" / "trunk.tsv"
    empty: dict[str, Any] = {
        "schema_version": None,
        "keywords": [],
        "bindings": [],
        "wenz_ir_mapping": {},
    }
    lexer_pairs = _parse_rust_classical_keywords(lexer_path)
    notation_rows = _parse_trunk_notation_tsv(notation_path)
    if not lexer_pairs and not notation_rows:
        return empty

    by_kw: dict[str, dict[str, Any]] = {}
    clean_bindings: list[dict[str, Any]] = []

    def _add(
        tok: str,
        role: str,
        category: str,
        source: str,
        sense_id: str,
        style: str,
        wall: str = "理",
        stratum: str = "S1",
        allowed_in_s1: bool = True,
    ) -> None:
        tok = tok.strip()
        if not tok:
            return
        existing = by_kw.get(tok)
        if existing is not None:
            if style not in existing["styles"]:
                existing["styles"].append(style)
            return
        rec: dict[str, Any] = {
            "keyword": tok,
            "role": role,
            "wall": wall,
            "source": source,
            "sense_id": sense_id,
            "category": category,
            "stratum": stratum,
            "status": "active_skin",
            "allowed_in_s1_proof": allowed_in_s1,
            "styles": [style],
        }
        by_kw[tok] = rec
        clean_bindings.append(rec)

    for variant, tok in lexer_pairs:
        _add(
            tok,
            role=f"ck_{variant.lower()}",
            category="keyword",
            source="daoli_wen_skin_lexer",
            sense_id=f"daoli_wen_skin_lexer:Ck::{variant}",
            style="lexer",
        )
    for item, cls, tok in notation_rows:
        _add(
            tok,
            role=f"notation:{item}",
            category=f"notation_{cls}",
            source="daoli_wen_skin_notation",
            sense_id=f"daoli_wen_skin_notation:{item}:{cls}",
            style="notation",
        )

    if not clean_bindings:
        return empty
    clean_bindings.sort(key=lambda b: b["keyword"])
    clean_map = {b["keyword"]: b["role"] for b in clean_bindings}
    return {
        "schema_version": "daoli-wen-skin-static-v1",
        "keywords": [b["keyword"] for b in clean_bindings],
        "bindings": clean_bindings,
        "wenz_ir_mapping": clean_map,
    }


def _safe_json_for_script(obj: Any) -> str:
    """Serialize JSON safely for inline <script> embedding."""
    raw = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return (
        raw.replace("&", "\\u0026")
        .replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


def render_html_explorer(res: dict[str, Any]) -> str:
    """Render single-file 100% offline 7-tab HTML explorer (zero external URLs)."""
    pairs_red = sorted(res["pairs"]["red"], key=lambda x: (x["char"], x["s1"], x["s2"]))
    pairs_yellow = sorted(res["pairs"]["yellow"], key=lambda x: (x["char"], x["s1"], x["s2"]))
    payload = {
        "stats": res["stats"],
        "families": sorted(res["shards_meta"], key=lambda x: x["family_id"]),
        "glyphs": [res["glyphs"][k] for k in sorted(res["glyphs"].keys())],
        "dynamics": [res["dynamics_by_id"][k] for k in sorted(res["dynamics_by_id"].keys())],
        "dynamic_arch_layer": res.get("dynamic_arch_layer", {}),
        "intra_edges": sorted(res["intra_edges"], key=lambda e: (e["from"], e["to"], e["type"])),
        "inter_edges": sorted(res["inter_edges"], key=lambda e: (e["from"], e["to"], e["type"])),
        "s2d": sorted(res["s2d_mappings"], key=lambda m: (m["sense_id"], m["dynamic_id"], m["fit"])),
        "dynamic_relations": sorted(res["dynamic_relations"], key=lambda r: (r["from"], r["to"], r["type"])),
        "compounds": sorted(res["compounds"], key=lambda c: c["form"]),
        "specimens": sorted(res["specimens"], key=lambda sp: sp["id"]),
        "laws": sorted(res.get("laws", []), key=lambda lw: lw.get("id", "")),
        "lowering_contracts": sorted(res.get("lowering_contracts", []), key=lambda ct: ct.get("id", "")),
        "pairs_red": pairs_red,
        "pairs_yellow": pairs_yellow,
        "eras": list(ERAS),
        "era_labels": ERA_LABELS,
        "strata": list(STRATA),
        "ranks": list(RANKS),
        "compound_kinds": list(COMPOUND_KINDS),
        "law_kinds": list(LAW_KINDS),
        "l4_layers": list(L4_LAYERS),
        "classical_keywords": res.get("classical_keywords") or {
            "schema_version": None,
            "keywords": [],
            "bindings": [],
            "wenz_ir_mapping": {},
        },
        "classical_presets": CLASSICAL_WEN_PRESETS,
    }
    embedded = _safe_json_for_script(payload)
    title_escaped = html.escape("文 · 字义理势图谱 — Wen Atlas Explorer")

    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title_escaped}</title>
<style>
:root {{
  --bg: #12110f;
  --surface: #1b1916;
  --surface-2: #24211d;
  --border: #38332b;
  --text: #ece6dc;
  --muted: #a69c8e;
  --accent: #d4a359;
  --accent-soft: rgba(212, 163, 89, 0.14);
  --green: #6ba583;
  --yellow: #d9a74a;
  --red: #d06558;
  --blue: #6b9ac4;
  --purple: #9e82b5;
  --serif: "Songti SC", "Noto Serif SC", "STSong", Georgia, serif;
  --sans: "PingFang SC", "Noto Sans SC", -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
  --mono: ui-monospace, SFMono-Regular, "SF Mono", Menlo, Consolas, monospace;
}}
* {{ box-sizing: border-box; }}
html, body {{ margin: 0; padding: 0; background: var(--bg); color: var(--text); font-family: var(--sans); font-size: 14px; line-height: 1.55; }}
header {{
  padding: 18px 24px 14px;
  border-bottom: 1px solid var(--border);
  background: var(--surface);
  display: flex; flex-wrap: wrap; align-items: baseline; justify-content: space-between; gap: 12px;
}}
header h1 {{
  margin: 0; font-family: var(--serif); font-size: 22px; font-weight: 600; letter-spacing: 0.04em; color: var(--accent);
}}
header .subtitle {{ color: var(--muted); font-size: 12px; font-family: var(--mono); }}
nav.tabs {{
  display: flex; flex-wrap: wrap; gap: 6px; padding: 10px 24px 0;
  background: var(--surface); border-bottom: 1px solid var(--border);
}}
nav.tabs button {{
  background: transparent; color: var(--muted); border: 1px solid transparent; border-bottom: none;
  padding: 8px 14px; cursor: pointer; font-family: var(--serif); font-size: 14px; border-radius: 6px 6px 0 0;
}}
nav.tabs button.active {{
  color: var(--accent); background: var(--bg); border-color: var(--border);
}}
main {{ padding: 18px 24px 36px; max-width: 1440px; margin: 0 auto; }}
.hidden {{ display: none !important; }}
.stats-bar {{ display: flex; flex-wrap: wrap; gap: 10px; margin-bottom: 16px; }}
.stat-pill {{
  background: var(--surface); border: 1px solid var(--border); border-radius: 6px; padding: 6px 12px;
  font-size: 12px; color: var(--muted);
}}
.stat-pill b {{ color: var(--text); font-family: var(--mono); font-weight: 600; margin-left: 4px; }}
.filters {{
  display: flex; flex-wrap: wrap; gap: 10px; align-items: center; margin-bottom: 16px;
  padding: 12px; background: var(--surface); border: 1px solid var(--border); border-radius: 8px;
}}
.filters input, .filters select {{
  background: var(--surface-2); color: var(--text); border: 1px solid var(--border);
  border-radius: 5px; padding: 6px 10px; font-size: 13px; font-family: var(--sans);
}}
.filters input {{ min-width: 210px; }}
.filters label {{ display: inline-flex; align-items: center; gap: 6px; color: var(--muted); font-size: 13px; cursor: pointer; }}
.split {{ display: grid; grid-template-columns: 320px 1fr; gap: 16px; align-items: start; }}
@media (max-width: 900px) {{ .split {{ grid-template-columns: 1fr; }} }}
.list-panel {{
  background: var(--surface); border: 1px solid var(--border); border-radius: 8px;
  max-height: 72vh; overflow-y: auto;
}}
.list-item {{
  padding: 10px 14px; border-bottom: 1px solid var(--border); cursor: pointer;
  display: flex; align-items: baseline; justify-content: space-between; gap: 8px;
}}
.list-item:last-child {{ border-bottom: none; }}
.list-item:hover {{ background: var(--surface-2); }}
.list-item.active {{ background: var(--accent-soft); border-left: 3px solid var(--accent); }}
.glyph-big {{ font-family: var(--serif); font-size: 24px; color: var(--text); margin-right: 8px; }}
.detail-panel {{
  background: var(--surface); border: 1px solid var(--border); border-radius: 8px; padding: 18px 22px; min-height: 360px;
}}
.detail-panel h2 {{ font-family: var(--serif); font-size: 32px; margin: 0 0 4px; color: var(--accent); display: flex; align-items: baseline; gap: 12px; }}
.meta-line {{ color: var(--muted); font-size: 12px; font-family: var(--mono); margin-bottom: 12px; }}
.section-title {{
  font-family: var(--serif); font-size: 15px; color: var(--accent); margin: 18px 0 8px;
  padding-bottom: 4px; border-bottom: 1px solid var(--border);
}}
.timeline {{ display: grid; grid-template-columns: repeat(5, 1fr); gap: 8px; margin-top: 8px; }}
@media (max-width: 1100px) {{ .timeline {{ grid-template-columns: repeat(2, 1fr); }} }}
.era-col {{ background: var(--surface-2); border: 1px solid var(--border); border-radius: 6px; padding: 8px; }}
.era-head {{ font-family: var(--serif); font-size: 13px; color: var(--accent); margin-bottom: 6px; display: flex; justify-content: space-between; }}
.sense-card {{
  background: var(--bg); border: 1px solid var(--border); border-radius: 5px; padding: 7px 8px; margin-bottom: 6px; font-size: 12px;
}}
.sense-card:last-child {{ margin-bottom: 0; }}
.badge {{
  display: inline-block; padding: 1px 6px; border-radius: 4px; font-family: var(--mono); font-size: 10px;
  margin-right: 4px; margin-top: 2px; border: 1px solid var(--border); color: var(--muted); text-decoration: none;
}}
a.badge:hover, button.badge:hover {{ border-color: var(--accent); color: var(--accent); }}
.badge.s1 {{ color: var(--green); border-color: rgba(107,165,131,0.4); }}
.badge.s2 {{ color: var(--blue); border-color: rgba(107,154,196,0.4); }}
.badge.fa {{ color: var(--purple); border-color: rgba(158,130,181,0.4); }}
.badge.s3, .badge.u {{ color: var(--yellow); border-color: rgba(217,167,74,0.4); }}
.badge.hazard, .badge.red {{ color: var(--red); border-color: rgba(208,101,88,0.5); background: rgba(208,101,88,0.1); }}
.badge.yellow {{ color: var(--yellow); border-color: rgba(217,167,74,0.5); background: rgba(217,167,74,0.08); }}
.badge.zero {{ color: var(--green); border-color: rgba(107,165,131,0.4); }}
.badge.mathlib {{ color: var(--blue); border-color: rgba(107,154,196,0.4); }}
.badge.crossrank {{ color: var(--accent); border-color: rgba(212,163,89,0.55); background: var(--accent-soft); }}
.badge.layer-l1 {{ color: var(--green); border-color: rgba(107,165,131,0.55); background: rgba(107,165,131,0.1); }}
.badge.layer-l2 {{ color: var(--blue); border-color: rgba(107,154,196,0.55); background: rgba(107,154,196,0.1); }}
.badge.layer-l3 {{ color: var(--accent); border-color: rgba(212,163,89,0.55); background: var(--accent-soft); }}
.badge.layer-l4 {{ color: var(--purple); border-color: rgba(158,130,181,0.55); background: rgba(158,130,181,0.12); }}
.badge.layer-unrep {{ color: var(--muted); border-color: var(--border); }}
.slot-chain {{ display: flex; flex-wrap: wrap; align-items: center; gap: 6px; margin: 8px 0; }}
.slot-pill {{ background: var(--surface-2); border: 1px solid var(--border); border-radius: 5px; padding: 4px 8px; font-size: 12px; }}
.slot-pill b {{ color: var(--accent); font-family: var(--serif); margin-right: 4px; }}
.slot-arrow {{ color: var(--muted); font-family: var(--mono); font-size: 12px; }}
.invariant-list {{ margin: 6px 0 8px 18px; padding: 0; font-size: 12px; color: var(--text); }}
.invariant-list li {{ margin-bottom: 3px; }}
.graph-box {{
  background: var(--bg); border: 1px solid var(--border); border-radius: 6px; padding: 8px; margin-top: 8px; overflow: hidden;
}}
svg.graph {{ width: 100%; height: 270px; display: block; }}
.node-label {{ font-family: var(--serif); font-size: 13px; fill: var(--text); pointer-events: none; }}
.node-sub {{ font-family: var(--mono); font-size: 10px; fill: var(--muted); pointer-events: none; }}
.edge-item {{ font-size: 12px; padding: 6px 8px; background: var(--surface-2); border: 1px solid var(--border); border-radius: 5px; margin-bottom: 6px; }}
.edge-item code, .anchor-list code {{ font-family: var(--mono); font-size: 11px; color: var(--accent); }}
.empty-state {{ color: var(--muted); padding: 28px 18px; text-align: center; font-family: var(--serif); font-size: 15px; }}
.dyn-card {{ background: var(--surface-2); border: 1px solid var(--border); border-radius: 6px; padding: 12px 14px; margin-bottom: 10px; }}
.dyn-card h3 {{ margin: 0 0 4px; font-family: var(--serif); font-size: 17px; color: var(--text); }}
.card-grid {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(360px, 1fr)); gap: 12px; }}
.atlas-card {{ background: var(--surface); border: 1px solid var(--border); border-radius: 8px; padding: 14px 16px; }}
.atlas-card h3 {{ margin: 0 0 6px; font-family: var(--serif); font-size: 18px; color: var(--accent); display: flex; align-items: baseline; justify-content: space-between; gap: 8px; }}
.data-table-wrap {{ background: var(--surface); border: 1px solid var(--border); border-radius: 8px; overflow-x: auto; }}
table.data-table {{ width: 100%; border-collapse: collapse; font-size: 12px; }}
table.data-table th, table.data-table td {{ padding: 8px 10px; border-bottom: 1px solid var(--border); text-align: left; vertical-align: top; }}
table.data-table th {{ color: var(--accent); font-family: var(--serif); background: var(--surface-2); position: sticky; top: 0; }}
table.data-table tr:last-child td {{ border-bottom: none; }}
.chip-btn {{ background: var(--surface-2); color: var(--accent); border: 1px solid var(--border); border-radius: 4px; padding: 2px 6px; font-family: var(--mono); font-size: 11px; cursor: pointer; margin: 2px 4px 2px 0; }}
.chip-btn:hover {{ border-color: var(--accent); background: var(--accent-soft); }}
.specimen-text {{ font-family: var(--serif); font-size: 16px; color: var(--text); padding: 8px 10px; background: var(--surface-2); border-left: 3px solid var(--accent); border-radius: 4px; margin: 6px 0 8px; }}
.rank-tree {{ margin-bottom: 10px; padding: 10px 12px; background: var(--surface); border: 1px solid var(--border); border-radius: 8px; display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }}
.cw-card {{ margin-top: 16px; background: var(--surface); border: 1px solid var(--border); border-radius: 8px; padding: 12px 14px; }}
.cw-card > summary {{ cursor: pointer; font-family: var(--serif); font-size: 16px; color: var(--accent); font-weight: 600; list-style: none; display: flex; flex-wrap: wrap; align-items: center; gap: 8px; }}
.cw-card > summary::-webkit-details-marker {{ display: none; }}
.cw-card[open] > summary {{ margin-bottom: 10px; padding-bottom: 8px; border-bottom: 1px solid var(--border); }}
.cw-note {{ font-size: 12px; color: var(--muted); background: var(--surface-2); border-left: 3px solid var(--blue); border-radius: 4px; padding: 7px 10px; margin: 6px 0 10px; }}
.cw-note code {{ font-family: var(--mono); font-size: 11px; color: var(--accent); }}
.cw-controls {{ display: flex; flex-wrap: wrap; gap: 8px; align-items: center; justify-content: space-between; margin-bottom: 10px; }}
.cw-group {{ display: flex; flex-wrap: wrap; gap: 4px; align-items: center; }}
.cw-style-btn.active {{ border-color: var(--accent); background: var(--accent-soft); color: var(--text); }}
.cw-grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(340px, 1fr)); gap: 10px; }}
.cw-pane {{ display: flex; flex-direction: column; gap: 6px; }}
.cw-pane-head {{ display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 6px; font-size: 12px; color: var(--muted); }}
.cw-textarea {{ width: 100%; min-height: 210px; resize: vertical; background: var(--bg); color: var(--text); border: 1px solid var(--border); border-radius: 6px; padding: 10px; font-family: var(--mono); font-size: 12px; line-height: 1.5; }}
.cw-pre {{ width: 100%; min-height: 210px; max-height: 360px; overflow: auto; margin: 0; background: var(--bg); color: var(--text); border: 1px solid var(--border); border-radius: 6px; padding: 10px; font-family: var(--mono); font-size: 12px; line-height: 1.5; white-space: pre-wrap; word-break: break-word; }}
.cw-kw-row {{ display: flex; flex-wrap: wrap; gap: 4px; align-items: center; margin-top: 8px; }}
.cw-kw-chip {{ display: inline-flex; align-items: center; gap: 3px; font-size: 11px; padding: 2px 6px; border-radius: 4px; border: 1px solid var(--border); background: var(--surface-2); font-family: var(--mono); }}
.cw-kw-chip .cw-kw-ch {{ font-family: var(--serif); font-size: 12px; color: var(--accent); font-weight: 600; }}
</style>
</head>
<body>
<header>
  <h1>文 · 字义理势图谱</h1>
  <div class="subtitle" id="header-summary"></div>
</header>
<nav class="tabs" role="tablist">
  <button id="tab-glyphs" class="active" type="button" data-tab="glyphs">字谱视图</button>
  <button id="tab-dynamics" type="button" data-tab="dynamics">道核与动力学关系</button>
  <button id="tab-polyphony" type="button" data-tab="polyphony">多音破音专列</button>
  <button id="tab-hazards" type="button" data-tab="hazards">跨代混用红线</button>
  <button id="tab-compounds" type="button" data-tab="compounds">复合与文言范例</button>
  <button id="tab-resolver" type="button" data-tab="resolver">文句试解</button>
  <button id="tab-laws" type="button" data-tab="laws">律句与执核层</button>
</nav>
<main>
  <div class="stats-bar" id="stats-bar"></div>

  <section id="view-glyphs">
    <div class="filters">
      <input id="g-search" type="search" placeholder="搜索字 / 拼音 / 释义 / 道核ID...">
      <select id="g-family"><option value="">全部字族</option></select>
      <select id="g-era"><option value="">全部时代 (H0–H4)</option></select>
      <select id="g-stratum"><option value="">全部层阶 (S1–U)</option></select>
      <label><input id="g-hazard" type="checkbox"> 仅看含混用风险</label>
    </div>
    <div class="split">
      <div class="list-panel" id="glyph-list"></div>
      <div class="detail-panel" id="glyph-detail"></div>
    </div>
  </section>

  <section id="view-dynamics" class="hidden">
    <div class="rank-tree" id="d-rank-chips"></div>
    <div class="filters">
      <input id="d-search" type="search" placeholder="搜索 Dynamic ID / 模块 / 锚点 / 标题...">
      <select id="d-rank"><option value="">全部层序 (Rank)</option></select>
      <select id="d-module"><option value="">全部模块 (Module)</option></select>
      <select id="d-family"><option value="">全部字族</option></select>
      <select id="d-axiom"><option value="">全部公理层</option><option value="zero">zero</option><option value="mathlib">mathlib</option></select>
      <label><input id="d-unmapped" type="checkbox"> 仅看 unmapped_yet</label>
    </div>
    <div class="split">
      <div class="list-panel" id="dyn-list"></div>
      <div class="detail-panel" id="dyn-detail"></div>
    </div>
  </section>

  <section id="view-polyphony" class="hidden">
    <div class="filters">
      <input id="p-search" type="search" placeholder="搜索字 / 读音 / 活用 / 义项...">
      <select id="p-mode">
        <option value="poly">全部多音字 (readings &gt; 1)</option>
        <option value="shift">仅含 shift_derives</option>
        <option value="pair">仅含 polyphonic_pair</option>
        <option value="all_shift">全部多音或含转类衍生</option>
      </select>
      <span class="meta-line" id="p-count" style="margin:0"></span>
    </div>
    <div class="card-grid" id="poly-grid"></div>
  </section>

  <section id="view-hazards" class="hidden">
    <div class="filters">
      <input id="h-search" type="search" placeholder="搜索字 / 义项 / 风险类型 / 说明...">
      <select id="h-kind">
        <option value="ALL">全部红黄与混用边</option>
        <option value="RED">RED 同槽冲突</option>
        <option value="HAZARD">conflation_hazard 显式边</option>
        <option value="YELLOW">YELLOW 跨代/跨层/转类</option>
      </select>
      <select id="h-stratum"><option value="">全部层阶 (S1–U)</option></select>
      <span class="meta-line" id="h-count" style="margin:0"></span>
    </div>
    <div class="data-table-wrap">
      <table class="data-table">
        <thead>
          <tr><th>类别</th><th>字</th><th>义项 1</th><th>义项 2</th><th>时代 / 层阶</th><th>说明 / 判据</th></tr>
        </thead>
        <tbody id="hazard-tbody"></tbody>
      </table>
    </div>
  </section>

  <section id="view-compounds" class="hidden">
    <div class="filters">
      <input id="c-search" type="search" placeholder="搜索复合词 / 范例 / 字 / 义项 / 锚点...">
      <select id="c-kind">
        <option value="">全部复合词类</option>
        <option value="ordered_ab_ne_ba">ordered_ab_ne_ba (序异)</option>
        <option value="spanning_dim">spanning_dim (张维)</option>
        <option value="reduplication">reduplication (叠字)</option>
        <option value="idiom_pair">idiom_pair (偶对)</option>
      </select>
      <span class="meta-line" id="c-count" style="margin:0"></span>
    </div>
    <div class="section-title">复合构词 (Compounds)</div>
    <div class="card-grid" id="compound-grid"></div>
    <div class="section-title">文言范例 (Specimens)</div>
    <div class="card-grid" id="specimen-grid"></div>
  </section>

  <section id="view-resolver" class="hidden">
    <div class="filters" style="flex-direction:column;align-items:stretch;gap:10px">
      <div style="display:flex;gap:8px;flex-wrap:wrap;align-items:center">
        <input id="r-input" type="text" style="flex:1;min-width:260px" placeholder="输入文句试解（如：闭而无补 / 度以度之 / 象闭可读）...">
        <button id="r-run" type="button" class="chip-btn" style="padding:6px 14px;font-size:13px;border-color:var(--accent);background:var(--accent-soft)">解析</button>
      </div>
      <div id="r-presets" style="display:flex;flex-wrap:wrap;gap:4px;align-items:center"></div>
    </div>
    <div id="r-output"></div>
    <details id="cw-preview-card" class="cw-card" open>
      <summary>
        <span>文言 ↔ .wenz 双向预览（三体切换）</span>
        <span class="badge" id="cw-kw-count-badge">keywords: 0</span>
        <span class="badge zero" id="cw-rt-badge">预览就绪</span>
      </summary>
      <div class="cw-note">
        <b>诚实边界说明：</b>本栏仅执行浏览器端确定性表面升降/排版与字义预警预览，<b>不在浏览器中运行 Lean 或 WASM</b>。
        真实古典皮肤往返与门禁校验，请运行：<code>CARGO_BUILD_JOBS=2 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin-legacy --test classical_gates</code>（词表源：<code>wen/crates/daoli-wen-skin-legacy/src/lexer.rs</code>、<code>wen/crates/daoli-wen-skin-legacy/notation/trunk.tsv</code>）。
      </div>
      <div class="cw-controls">
        <div class="cw-group" id="cw-style-toggle">
          <span class="meta-line" style="margin:0 4px 0 0">表面文体:</span>
          <button type="button" class="chip-btn cw-style-btn active" data-style="mojing">墨经体 (mojing)</button>
          <button type="button" class="chip-btn cw-style-btn" data-style="sanwen">浅近说理体 (sanwen)</button>
          <button type="button" class="chip-btn cw-style-btn" data-style="jingshuo">经说双层体 (jingshuo)</button>
        </div>
        <div class="cw-group">
          <button type="button" class="chip-btn" id="cw-swap-btn" title="将右侧预览结果回填到左侧编辑区以验证双向往返">⇄ 回填预览到编辑区</button>
        </div>
      </div>
      <div class="cw-group" id="cw-presets" style="margin-bottom:8px"></div>
      <div id="cw-preset-note" class="meta-line" style="margin:0 0 8px"></div>
      <div class="cw-grid">
        <div class="cw-pane">
          <div class="cw-pane-head">
            <span id="cw-input-label">输入（支持 .wenz S-expr / 三体文言 / L3 境「…」）</span>
            <span id="cw-input-walls"></span>
          </div>
          <textarea id="cw-input" class="cw-textarea" spellcheck="false" placeholder="粘贴 .wenz、墨经/浅近说理/经说文言，或 L3 境「…」〔验〕：陈述..."></textarea>
        </div>
        <div class="cw-pane">
          <div class="cw-pane-head">
            <span id="cw-output-label">实时双向预览</span>
            <span id="cw-output-meta"></span>
          </div>
          <pre id="cw-output" class="cw-pre"></pre>
        </div>
      </div>
      <div id="cw-warnings" style="margin-top:8px"></div>
      <div id="cw-keywords" class="cw-kw-row"></div>
    </details>
  </section>

  <section id="view-laws" class="hidden">
    <div class="filters">
      <input id="l-search" type="search" placeholder="搜索 LAW/L4 ID / Dynamic ID / 标题 / 律句 / 不变式 / 锚点...">
      <select id="l-kind">
        <option value="ALL">全部 L3 律句与 L4 执核</option>
        <option value="law_formula">L3 · law_formula</option>
        <option value="wall_law">L3 · wall_law</option>
        <option value="instance_binding">L3 · instance_binding</option>
        <option value="L4_machine_refinement">L4 · L4_machine_refinement</option>
        <option value="L4_meta_index">L4 · L4_meta_index</option>
      </select>
      <span class="meta-line" id="l-count" style="margin:0"></span>
    </div>
    <div class="section-title">L3 律句层 (Laws: law_formula / wall_law / instance_binding)</div>
    <div class="card-grid" id="law-grid"></div>
    <div class="section-title">L4 执核层 (Lowering Contracts: L4_machine_refinement / L4_meta_index)</div>
    <div class="card-grid" id="contract-grid"></div>
  </section>
</main>

<script id="atlas-data" type="application/json">{embedded}</script>
<script>
(function() {{
  "use strict";
  const DATA = JSON.parse(document.getElementById("atlas-data").textContent);
  const GLYPH_MAP = new Map(DATA.glyphs.map(g => [g.char, g]));
  const DYN_MAP = new Map(DATA.dynamics.map(d => [d.id, d]));
  const SENSE_MAP = new Map();
  const SENSE_TO_CHAR = new Map();
  for (const g of DATA.glyphs) {{
    for (const s of g.senses) {{
      SENSE_MAP.set(s.id, s);
      SENSE_TO_CHAR.set(s.id, g.char);
    }}
  }}
  const S2D_BY_SENSE = new Map();
  const S2D_BY_DYN = new Map();
  for (const m of DATA.s2d) {{
    if (!S2D_BY_SENSE.has(m.sense_id)) S2D_BY_SENSE.set(m.sense_id, []);
    S2D_BY_SENSE.get(m.sense_id).push(m);
    if (!S2D_BY_DYN.has(m.dynamic_id)) S2D_BY_DYN.set(m.dynamic_id, []);
    S2D_BY_DYN.get(m.dynamic_id).push(m);
  }}
  const INTRA_BY_CHAR = new Map();
  const HAZARD_CHARS = new Set();
  for (const e of DATA.intra_edges) {{
    const ch = SENSE_TO_CHAR.get(e.from) || SENSE_TO_CHAR.get(e.to);
    if (ch) {{
      if (!INTRA_BY_CHAR.has(ch)) INTRA_BY_CHAR.set(ch, []);
      INTRA_BY_CHAR.get(ch).push(e);
      if (e.type === "conflation_hazard") HAZARD_CHARS.add(ch);
    }}
  }}
  const ALL_MODULES = Array.from(new Set(DATA.dynamics.flatMap(d => d.modules))).sort();
  const DYNREL_OUT = new Map();
  const DYNREL_IN = new Map();
  for (const r of (DATA.dynamic_relations || [])) {{
    if (!DYNREL_OUT.has(r.from)) DYNREL_OUT.set(r.from, []);
    DYNREL_OUT.get(r.from).push(r);
    if (!DYNREL_IN.has(r.to)) DYNREL_IN.set(r.to, []);
    DYNREL_IN.get(r.to).push(r);
  }}
  const COMP_BY_DYN = new Map();
  const COMP_BY_FORM = new Map();
  let MAX_COMP_LEN = 0;
  for (const c of DATA.compounds) {{
    if (!COMP_BY_FORM.has(c.form)) COMP_BY_FORM.set(c.form, c);
    if (c.form.length > MAX_COMP_LEN) MAX_COMP_LEN = c.form.length;
    for (const did of (c.dynamic_ids || [])) {{
      if (!COMP_BY_DYN.has(did)) COMP_BY_DYN.set(did, []);
      COMP_BY_DYN.get(did).push(c);
    }}
  }}
  const LAW_BY_DYN = new Map((DATA.laws || []).map(lw => [lw.dynamic_id, lw]));
  const L4_BY_DYN = new Map((DATA.lowering_contracts || []).map(ct => [ct.dynamic_id, ct]));
  const ARCH_LAYER = DATA.dynamic_arch_layer || {{}};
  function layerBadgeHtml(did) {{
    const lyr = ARCH_LAYER[did] || "unrepresented";
    if (lyr === "L1_primitive") return `<span class="badge layer-l1">L1</span>`;
    if (lyr === "L2_combinator") return `<span class="badge layer-l2">L2</span>`;
    if (lyr === "L3_law") return `<span class="badge layer-l3">L3</span>`;
    if (lyr === "L4_contract") return `<span class="badge layer-l4">L4</span>`;
    return `<span class="badge layer-unrep">未表征</span>`;
  }}
  const HAZARDS_BY_CHAR = new Map();
  for (const e of DATA.intra_edges) {{
    if (e.type !== "conflation_hazard") continue;
    const ch = SENSE_TO_CHAR.get(e.from) || SENSE_TO_CHAR.get(e.to);
    if (ch) {{
      if (!HAZARDS_BY_CHAR.has(ch)) HAZARDS_BY_CHAR.set(ch, []);
      HAZARDS_BY_CHAR.get(ch).push(e);
    }}
  }}

  function esc(v) {{
    return String(v == null ? "" : v)
      .replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;").replace(/'/g, "&#39;");
  }}

  const st = DATA.stats;
  const caveatText = {{quarantined: "已隔离", retracted: "原主张已撤回", narrowed: "适用范围已收窄"}};
  function moduleCaveats(m) {{
    return (st.module_caveats[m] || []).map(tag =>
      `<span class="badge ${{tag === "narrowed" ? "yellow" : "red"}}">${{esc(caveatText[tag])}}</span>`
    ).join("");
  }}
  document.getElementById("header-summary").textContent =
    `${{st.covered_leaf_modules}}/${{st.live_leaf_modules}} Lean leaf modules (含 ${{st.quarantined_leaf_modules}} 个隔离模块) · ${{st.reexport_modules.length}} import-only modules · ${{st.dynamics}} dynamics (${{st.dynamics_by_rank.CrossRank || 0}} CrossRank) · ${{st.anchors_verified}} names resolved`;

  const pills = [
    ["字头", st.glyphs],
    ["义项", st.senses],
    ["道核理势", st.dynamics],
    ["CrossRank", st.dynamics_by_rank.CrossRank || 0],
    ["动力边", st.dynamic_relations || 0],
    ["L1+L2精确", `${{st.combined_exact_non_wasm || 0}}/${{st.non_wasm_dynamics || st.dynamics}}`],
    ["L3律句", st.laws || 0],
    ["L4执核", st.lowering_contracts || 0],
    ["待表征", st.unrepresented_dynamics ?? 0],
    ["混用风险", st.hazards],
    ["GREEN/YELLOW/RED", `${{st.pairs_green}}/${{st.pairs_yellow}}/${{st.pairs_red}}`]
  ];
  document.getElementById("stats-bar").innerHTML = pills.map(([k, v]) =>
    `<div class="stat-pill">${{esc(k)}}<b>${{esc(v)}}</b></div>`).join("");

  // Populate selects
  const famSelG = document.getElementById("g-family");
  const famSelD = document.getElementById("d-family");
  for (const f of DATA.families) {{
    famSelG.add(new Option(`${{f.family_id}} · ${{f.family_title}}`, f.family_id));
    famSelD.add(new Option(`${{f.family_id}} · ${{f.family_title}}`, f.family_id));
  }}
  const eraSel = document.getElementById("g-era");
  for (const e of DATA.eras) eraSel.add(new Option(`${{e}} · ${{DATA.era_labels[e]}}`, e));
  const strSel = document.getElementById("g-stratum");
  const hStrSel = document.getElementById("h-stratum");
  for (const s of DATA.strata) {{
    strSel.add(new Option(s, s));
    hStrSel.add(new Option(s, s));
  }}
  const rankSel = document.getElementById("d-rank");
  for (const r of DATA.ranks) rankSel.add(new Option(`${{r}} (${{st.dynamics_by_rank[r] || 0}})`, r));
  const modSel = document.getElementById("d-module");
  for (const m of ALL_MODULES) modSel.add(new Option(m, m));

  // Quick Rank chips in Dao tab
  const rankChipsEl = document.getElementById("d-rank-chips");
  function renderRankChips() {{
    const cur = rankSel.value;
    const items = [["", `ALL (${{st.dynamics}})`]].concat(DATA.ranks.map(r => [r, `${{r}} (${{st.dynamics_by_rank[r] || 0}})`]));
    rankChipsEl.innerHTML = `<span class="meta-line" style="margin:0 4px 0 0">层序:</span>` + items.map(([val, lbl]) =>
      `<button type="button" class="chip-btn ${{cur === val ? "active" : ""}}" data-rank-chip="${{esc(val)}}" style="${{cur === val ? "border-color:var(--accent);background:var(--accent-soft)" : ""}}">${{esc(lbl)}}</button>`
    ).join("");
    rankChipsEl.querySelectorAll("[data-rank-chip]").forEach(btn => {{
      btn.addEventListener("click", () => {{
        rankSel.value = btn.getAttribute("data-rank-chip");
        renderRankChips();
        renderDynList();
        renderDynDetail();
      }});
    }});
  }}

  // State
  let selectedChar = DATA.glyphs.length ? DATA.glyphs[0].char : null;
  let selectedDyn = DATA.dynamics.length ? DATA.dynamics[0].id : null;

  // Tabs
  const TAB_NAMES = ["glyphs", "dynamics", "polyphony", "hazards", "compounds", "resolver", "laws"];
  function showTab(which) {{
    for (const name of TAB_NAMES) {{
      document.getElementById("tab-" + name).classList.toggle("active", name === which);
      document.getElementById("view-" + name).classList.toggle("hidden", name !== which);
    }}
  }}
  for (const name of TAB_NAMES) {{
    document.getElementById("tab-" + name).addEventListener("click", () => showTab(name));
  }}

  function jumpToDyn(did) {{
    selectedDyn = did;
    rankSel.value = "";
    modSel.value = "";
    famSelD.value = "";
    document.getElementById("d-search").value = "";
    document.getElementById("d-unmapped").checked = false;
    renderRankChips();
    showTab("dynamics");
    renderDynList();
    renderDynDetail();
  }}
  function jumpToChar(ch) {{
    if (!GLYPH_MAP.has(ch)) return;
    selectedChar = ch;
    famSelG.value = "";
    eraSel.value = "";
    strSel.value = "";
    document.getElementById("g-search").value = "";
    document.getElementById("g-hazard").checked = false;
    showTab("glyphs");
    renderGlyphList();
    renderGlyphDetail();
  }}

  function bindJumps(root) {{
    root.querySelectorAll(".dyn-jump").forEach(a => {{
      a.addEventListener("click", ev => {{ ev.preventDefault(); jumpToDyn(a.getAttribute("data-dyn")); }});
    }});
    root.querySelectorAll(".char-jump").forEach(a => {{
      a.addEventListener("click", ev => {{ ev.preventDefault(); jumpToChar(a.getAttribute("data-char")); }});
    }});
    root.querySelectorAll(".mod-jump").forEach(a => {{
      a.addEventListener("click", ev => {{
        ev.preventDefault();
        modSel.value = a.getAttribute("data-mod");
        rankSel.value = "";
        renderRankChips();
        showTab("dynamics");
        renderDynList();
        renderDynDetail();
      }});
    }});
    root.querySelectorAll(".law-jump").forEach(a => {{
      a.addEventListener("click", ev => {{
        ev.preventDefault();
        document.getElementById("l-search").value = a.getAttribute("data-law-q") || "";
        document.getElementById("l-kind").value = "ALL";
        showTab("laws");
        renderLaws();
      }});
    }});
    root.querySelectorAll(".comp-jump").forEach(a => {{
      a.addEventListener("click", ev => {{
        ev.preventDefault();
        document.getElementById("c-search").value = a.getAttribute("data-comp") || "";
        document.getElementById("c-kind").value = "";
        showTab("compounds");
        renderCompounds();
      }});
    }});
  }}

  // ---- Tab 1: Glyph Explorer ----
  function renderGlyphList() {{
    const q = document.getElementById("g-search").value.trim().toLowerCase();
    const fam = famSelG.value;
    const era = eraSel.value;
    const str = strSel.value;
    const hazOnly = document.getElementById("g-hazard").checked;

    const list = DATA.glyphs.filter(g => {{
      if (fam && g.family !== fam) return false;
      if (hazOnly && !HAZARD_CHARS.has(g.char)) return false;
      if (era && !g.senses.some(s => s.era === era)) return false;
      if (str && !g.senses.some(s => s.stratum === str)) return false;
      if (q) {{
        const hay = [
          g.char, g.readings.join(" "), g.unifying_core, g.atlas_position,
          ...g.senses.map(s => `${{s.id}} ${{s.gloss}} ${{(S2D_BY_SENSE.get(s.id)||[]).map(m=>m.dynamic_id).join(" ")}}`)
        ].join(" ").toLowerCase();
        if (!hay.includes(q)) return false;
      }}
      return true;
    }});
    const el = document.getElementById("glyph-list");
    if (!list.length) {{
      el.innerHTML = `<div class="empty-state">暂无匹配字目（当前字谱含 ${{DATA.glyphs.length}} 字）。</div>`;
      return;
    }}
    if (!list.some(g => g.char === selectedChar)) selectedChar = list[0].char;
    el.innerHTML = list.map(g => {{
      const haz = HAZARD_CHARS.has(g.char) ? `<span class="badge hazard">险</span>` : "";
      const poly = g.readings.length > 1 ? `<span class="badge yellow">多音</span>` : "";
      return `<div class="list-item ${{g.char === selectedChar ? "active" : ""}}" data-char="${{esc(g.char)}}">
        <div><span class="glyph-big">${{esc(g.char)}}</span><span class="meta-line">${{esc(g.readings.join(" / "))}}</span></div>
        <div>${{poly}}${{haz}}<span class="badge">${{g.senses.length}} 义</span></div>
      </div>`;
    }}).join("");
    el.querySelectorAll(".list-item").forEach(node => {{
      node.addEventListener("click", () => {{
        selectedChar = node.getAttribute("data-char");
        renderGlyphList();
        renderGlyphDetail();
      }});
    }});
  }}

  function buildNeighborhoodSvg(g) {{
    const ch = g.char;
    const neighbors = [];
    const seen = new Set();

    for (const e of DATA.inter_edges) {{
      const fromChar = SENSE_TO_CHAR.get(e.from) || (GLYPH_MAP.has(e.from) ? e.from : null);
      const toChar = SENSE_TO_CHAR.get(e.to) || (GLYPH_MAP.has(e.to) ? e.to : null);
      if (fromChar === ch && toChar && toChar !== ch && !seen.has("G:" + toChar)) {{
        seen.add("G:" + toChar);
        neighbors.push({{ kind: "glyph", id: toChar, label: toChar, sub: e.type, target: toChar }});
      }} else if (toChar === ch && fromChar && fromChar !== ch && !seen.has("G:" + fromChar)) {{
        seen.add("G:" + fromChar);
        neighbors.push({{ kind: "glyph", id: fromChar, label: fromChar, sub: e.type, target: fromChar }});
      }}
    }}
    for (const s of g.senses) {{
      for (const m of (S2D_BY_SENSE.get(s.id) || [])) {{
        if (!seen.has("D:" + m.dynamic_id)) {{
          seen.add("D:" + m.dynamic_id);
          neighbors.push({{ kind: "dyn", id: m.dynamic_id, label: m.dynamic_id, sub: m.fit }});
        }}
      }}
    }}
    const capped = neighbors.slice(0, 12);
    if (!capped.length) return `<div class="meta-line">暂无跨字或道核邻接边。</div>`;
    const cx = 310, cy = 135, rx = 210, ry = 95;
    let lines = "", nodes = "";
    capped.forEach((n, idx) => {{
      const ang = (2 * Math.PI * idx) / capped.length - Math.PI / 2;
      const x = Math.round(cx + rx * Math.cos(ang));
      const y = Math.round(cy + ry * Math.sin(ang));
      const stroke = n.kind === "dyn" ? "#6b9ac4" : "#d4a359";
      lines += `<line x1="${{cx}}" y1="${{cy}}" x2="${{x}}" y2="${{y}}" stroke="${{stroke}}" stroke-opacity="0.55" stroke-width="1.5"/>`;
      lines += `<text x="${{Math.round((cx+x)/2)}}" y="${{Math.round((cy+y)/2)-3}}" text-anchor="middle" class="node-sub">${{esc(n.sub)}}</text>`;
      nodes += `<g class="svg-node" data-kind="${{n.kind}}" data-id="${{esc(n.id)}}" style="cursor:pointer">
        <rect x="${{x-54}}" y="${{y-16}}" width="108" height="32" rx="6" fill="#24211d" stroke="${{stroke}}" stroke-width="1.2"/>
        <text x="${{x}}" y="${{y+4}}" text-anchor="middle" class="node-label">${{esc(n.label)}}</text>
      </g>`;
    }});
    return `<div class="graph-box"><svg class="graph" viewBox="0 0 620 270">${{lines}}${{nodes}}
      <g><circle cx="${{cx}}" cy="${{cy}}" r="26" fill="#1b1916" stroke="#d4a359" stroke-width="2"/>
      <text x="${{cx}}" y="${{cy+7}}" text-anchor="middle" style="font-family:var(--serif);font-size:22px;fill:#ece6dc">${{esc(ch)}}</text></g>
    </svg></div>`;
  }}

  function renderGlyphDetail() {{
    const el = document.getElementById("glyph-detail");
    if (!selectedChar || !GLYPH_MAP.has(selectedChar)) {{
      el.innerHTML = `<div class="empty-state">请选择左侧字目。</div>`;
      return;
    }}
    const g = GLYPH_MAP.get(selectedChar);
    const eraBuckets = {{}};
    for (const e of DATA.eras) eraBuckets[e] = [];
    for (const s of g.senses) eraBuckets[s.era].push(s);

    const timelineHtml = `<div class="timeline">` + DATA.eras.map(e => {{
      const cards = eraBuckets[e].map(s => {{
        const s2d = (S2D_BY_SENSE.get(s.id) || []).map(m =>
          `<a href="#" class="dyn-jump badge" data-dyn="${{esc(m.dynamic_id)}}">${{esc(m.dynamic_id)}} · ${{esc(m.fit)}}</a>`
          + (m.lean_anchors || []).map(a => ` <code>${{esc(a)}}</code>`).join("")
        ).join("");
        return `<div class="sense-card">
          <div><b>${{esc(s.id)}}</b></div>
          <div style="margin:3px 0">${{esc(s.gloss)}}</div>
          <div>
            <span class="badge">${{esc(s.slot)}}</span>
            <span class="badge ${{esc(s.stratum.toLowerCase())}}">${{esc(s.stratum)}}</span>
            <span class="badge">${{esc(s.status)}}</span>
          </div>
          ${{s.shifts_allowed.length ? `<div class="meta-line" style="margin:3px 0 0">shifts: ${{esc(s.shifts_allowed.join(", "))}}</div>` : ""}}
          ${{s2d ? `<div style="margin-top:4px">${{s2d}}</div>` : ""}}
        </div>`;
      }}).join("") || `<div class="meta-line">—</div>`;
      return `<div class="era-col"><div class="era-head"><span>${{e}} ${{esc(DATA.era_labels[e])}}</span><span>${{eraBuckets[e].length}}</span></div>${{cards}}</div>`;
    }}).join("") + `</div>`;

    const sids = new Set(g.senses.map(s => s.id));
    const intraHere = INTRA_BY_CHAR.get(g.char) || [];
    const intraHtml = intraHere.length ? intraHere.map(e =>
      `<div class="edge-item"><span class="badge ${{e.type === "conflation_hazard" ? "hazard" : ""}}">${{esc(e.type)}}</span>
      <code>${{esc(e.from)}}</code> → <code>${{esc(e.to)}}</code> — ${{esc(e.note)}}</div>`
    ).join("") : `<div class="meta-line">无字内边。</div>`;
    const compHere = DATA.compounds.filter(c => c.parts.some(p => sids.has(p)));
    const compHtml = compHere.length ? `<div class="section-title">关联复合词 (${{compHere.length}})</div>` + compHere.map(c =>
      `<div class="edge-item"><b>${{esc(c.form)}}</b> <span class="badge">${{esc(c.kind)}}</span>${{c.contrast_with ? ` <span class="meta-line">对照：${{esc(c.contrast_with)}}</span>` : ""}} — ${{esc(c.meaning)}}</div>`
    ).join("") : "";
    const exemptBadge = g.h0_exempt ? `<span class="badge yellow">h0_exempt</span>` : "";

    el.innerHTML = `
      <h2><span>${{esc(g.char)}}</span><span class="meta-line">${{esc(g.readings.join(" / "))}} · ${{esc(g.family)}}</span>${{exemptBadge}}</h2>
      <div class="meta-line">H0 初象：${{esc(g.etymology_h0 || "—")}}</div>
      <div><b>统一核心：</b>${{esc(g.unifying_core || "—")}}</div>
      <div><b>图谱定位：</b>${{esc(g.atlas_position || "—")}}</div>
      <div class="section-title">H0–H4 历时义项</div>
      ${{timelineHtml}}
      <div class="section-title">邻接关系图（可点击节点跳转）</div>
      ${{buildNeighborhoodSvg(g)}}
      <div class="section-title">字内关系与混用风险</div>
      ${{intraHtml}}
      ${{compHtml}}
    `;
    bindJumps(el);
    el.querySelectorAll(".svg-node").forEach(node => {{
      node.addEventListener("click", () => {{
        const kind = node.getAttribute("data-kind");
        const id = node.getAttribute("data-id");
        if (kind === "dyn") jumpToDyn(id);
        else jumpToChar(id);
      }});
    }});
  }}

  // ---- Tab 2: Dao Dynamics Reverse Map ----
  function renderDynList() {{
    const q = document.getElementById("d-search").value.trim().toLowerCase();
    const rk = rankSel.value;
    const mod = modSel.value;
    const fam = famSelD.value;
    const ax = document.getElementById("d-axiom").value;
    const unmappedOnly = document.getElementById("d-unmapped").checked;

    const list = DATA.dynamics.filter(d => {{
      if (rk && d.rank !== rk) return false;
      if (mod && !d.modules.includes(mod)) return false;
      if (fam && d.family !== fam) return false;
      if (ax && d.axiom_tier !== ax) return false;
      const mapped = (S2D_BY_DYN.get(d.id) || []).length;
      if (unmappedOnly && mapped > 0) return false;
      if (q) {{
        const tags = d.modules.flatMap(m => st.module_caveats[m] || []);
        const hay = `${{d.id}} ${{d.title}} ${{d.summary}} ${{d.modules.join(" ")}} ${{d.lean_anchors.join(" ")}} ${{tags.join(" ")}} ${{tags.map(t => caveatText[t]).join(" ")}}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }}
      return true;
    }});
    const el = document.getElementById("dyn-list");
    if (!list.length) {{
      el.innerHTML = `<div class="empty-state">无匹配道核理势。</div>`;
      return;
    }}
    if (!list.some(d => d.id === selectedDyn)) selectedDyn = list[0].id;
    el.innerHTML = list.map(d => {{
      const cnt = (S2D_BY_DYN.get(d.id) || []).length;
      const rkCls = d.rank === "CrossRank" ? "crossrank" : "";
      return `<div class="list-item ${{d.id === selectedDyn ? "active" : ""}}" data-dyn="${{esc(d.id)}}">
        <div><div><b>${{esc(d.title)}}</b> ${{d.modules.some(m => st.module_caveats[m]?.includes("quarantined")) ? '<span class="badge red">含隔离模块</span>' : ""}}</div><div class="meta-line" style="margin:0">${{esc(d.id)}} · <span class="badge ${{rkCls}}">${{esc(d.rank)}}</span>${{layerBadgeHtml(d.id)}}</div></div>
        <div><span class="badge ${{esc(d.axiom_tier)}}">${{esc(d.axiom_tier)}}</span><span class="badge">${{cnt}}</span></div>
      </div>`;
    }}).join("");
    el.querySelectorAll(".list-item").forEach(node => {{
      node.addEventListener("click", () => {{
        selectedDyn = node.getAttribute("data-dyn");
        renderDynList();
        renderDynDetail();
      }});
    }});
  }}

  function renderDynDetail() {{
    const el = document.getElementById("dyn-detail");
    const d = DYN_MAP.get(selectedDyn);
    if (!d) {{
      el.innerHTML = `<div class="empty-state">请选择左侧道核理势。</div>`;
      return;
    }}
    const mappings = S2D_BY_DYN.get(d.id) || [];
    const historical = d.modules.some(m => st.module_caveats[m]?.includes("quarantined"));
    const mappedHtml = mappings.length ? mappings.map(m => {{
      const s = SENSE_MAP.get(m.sense_id);
      const ch = SENSE_TO_CHAR.get(m.sense_id) || "";
      return `<div class="edge-item">
        <a href="#" class="char-jump" data-char="${{esc(ch)}}"><b>${{esc(m.sense_id)}}</b></a>
        <span class="badge">${{esc(m.fit)}}</span>
        ${{s ? `<span class="badge ${{esc(s.stratum.toLowerCase())}}">${{esc(s.stratum)}}</span>` : ""}}
        <div>${{s ? esc(s.gloss) : ""}} — ${{historical ? '<span class="badge red">历史注，适用范围见上方说明</span> ' : ""}}${{esc(m.note)}}</div>
      </div>`;
    }}).join("") : `<div class="meta-line">unmapped_yet — 尚无已映射义项。</div>`;

    const specHere = DATA.specimens.filter(sp => sp.dynamic_ids.includes(d.id));
    const specHtml = specHere.length ? `<div class="section-title">关联古文标本 (${{specHere.length}})</div>` + specHere.map(sp =>
      `<div class="edge-item"><b>${{esc(sp.id)}} · ${{esc(sp.title)}}</b><div>「${{esc(sp.text)}}」</div><div class="meta-line" style="margin:2px 0 0">${{esc(sp.note)}}</div></div>`
    ).join("") : "";

    const outRels = DYNREL_OUT.get(d.id) || [];
    const inRels = DYNREL_IN.get(d.id) || [];
    const compHere = COMP_BY_DYN.get(d.id) || [];
    const compDynHtml = compHere.length ? `<div class="section-title">关联复合词 (${{compHere.length}})</div>` + compHere.map(c =>
      `<div class="edge-item"><b>${{esc(c.form)}}</b> <span class="badge">${{esc(c.kind)}}</span>${{c.fit ? ` <span class="badge ${{c.fit === "exact_combinator" ? "zero" : "yellow"}}">${{esc(c.fit)}}</span>` : ""}} — ${{esc(c.meaning)}}</div>`
    ).join("") : "";

    function buildDynRelSvg(centerId, outs, ins) {{
      const nodes = [];
      const seenN = new Set();
      for (const r of outs) {{
        if (!seenN.has("OUT:" + r.to)) {{ seenN.add("OUT:" + r.to); nodes.push({{ id: r.to, dir: "out", type: r.type }}); }}
      }}
      for (const r of ins) {{
        if (!seenN.has("IN:" + r.from)) {{ seenN.add("IN:" + r.from); nodes.push({{ id: r.from, dir: "in", type: r.type }}); }}
      }}
      const capped = nodes.slice(0, 12);
      if (!capped.length) return `<div class="meta-line">暂无 dynamic_relations 边。</div>`;
      const cx = 310, cy = 135, rx = 215, ry = 95;
      let lines = "", gs = "";
      capped.forEach((n, idx) => {{
        const ang = (2 * Math.PI * idx) / capped.length - Math.PI / 2;
        const x = Math.round(cx + rx * Math.cos(ang));
        const y = Math.round(cy + ry * Math.sin(ang));
        const stroke = n.dir === "out" ? "#d4a359" : "#6ba583";
        const arrow = n.dir === "out" ? `→ ${{n.type}}` : `← ${{n.type}}`;
        lines += `<line x1="${{cx}}" y1="${{cy}}" x2="${{x}}" y2="${{y}}" stroke="${{stroke}}" stroke-opacity="0.6" stroke-width="1.5"/>`;
        lines += `<text x="${{Math.round((cx+x)/2)}}" y="${{Math.round((cy+y)/2)-3}}" text-anchor="middle" class="node-sub">${{esc(arrow)}}</text>`;
        gs += `<g class="dyn-svg-node" data-dyn="${{esc(n.id)}}" style="cursor:pointer">
          <rect x="${{x-58}}" y="${{y-15}}" width="116" height="30" rx="6" fill="#24211d" stroke="${{stroke}}" stroke-width="1.2"/>
          <text x="${{x}}" y="${{y+4}}" text-anchor="middle" class="node-label">${{esc(n.id)}}</text>
        </g>`;
      }});
      return `<div class="graph-box"><svg class="graph" viewBox="0 0 620 270">${{lines}}${{gs}}
        <g><rect x="${{cx-66}}" y="${{cy-20}}" width="132" height="40" rx="8" fill="#1b1916" stroke="#d4a359" stroke-width="2"/>
        <text x="${{cx}}" y="${{cy+5}}" text-anchor="middle" style="font-family:var(--mono);font-size:13px;fill:#ece6dc">${{esc(centerId)}}</text></g>
      </svg></div>`;
    }}

    const relOutHtml = outRels.map(r =>
      `<div class="edge-item"><span class="badge yellow">${{esc(r.type)}} →</span> <button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(r.to)}}">${{esc(r.to)}}</button> <span class="badge">${{esc(r.evidence)}}</span> — ${{esc(r.note)}}</div>`
    ).join("");
    const relInHtml = inRels.map(r =>
      `<div class="edge-item"><span class="badge zero">← ${{esc(r.type)}}</span> <button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(r.from)}}">${{esc(r.from)}}</button> <span class="badge">${{esc(r.evidence)}}</span> — ${{esc(r.note)}}</div>`
    ).join("");
    const relSection = `<div class="section-title">动力学关系图谱 (上游 ${{inRels.length}} / 下游 ${{outRels.length}})</div>
      ${{buildDynRelSvg(d.id, outRels, inRels)}}
      ${{relOutHtml || relInHtml ? `<div style="margin-top:8px">${{relOutHtml}}${{relInHtml}}</div>` : ""}}`;

    const rkCls = d.rank === "CrossRank" ? "crossrank" : "";
    const lawHere = LAW_BY_DYN.get(d.id);
    const l4Here = L4_BY_DYN.get(d.id);
    const l3l4Html = (lawHere || l4Here) ? `<div class="section-title">L3 / L4 表征绑定</div>` +
      (lawHere ? `<div class="edge-item"><span class="badge layer-l3">${{esc(lawHere.kind)}}</span> <button type="button" class="chip-btn law-jump" data-law-q="${{esc(lawHere.id)}}">${{esc(lawHere.id)}}</button> — ${{esc(lawHere.text)}}</div>` : "") +
      (l4Here ? `<div class="edge-item"><span class="badge layer-l4">${{esc(l4Here.layer)}}</span> <button type="button" class="chip-btn law-jump" data-law-q="${{esc(l4Here.id)}}">${{esc(l4Here.id)}}</button> <span class="badge yellow">no_classical_glyph_by_design</span> — ${{esc(l4Here.rationale)}}</div>` : "")
      : "";
    el.innerHTML = `
      <div class="dyn-card">
        <h3>${{esc(d.title)}} <span class="badge ${{rkCls}}">${{esc(d.id)}}</span> ${{layerBadgeHtml(d.id)}}</h3>
        <div class="meta-line">Rank: ${{esc(d.rank)}} · Family: ${{esc(d.family)}} · Pillar: ${{esc(d.pillar)}} · Wall: ${{esc(d.wall)}} · Axiom: ${{esc(d.axiom_tier)}}</div>
        <div>${{esc(d.summary)}}</div>
      </div>
      ${{l3l4Html}}
      ${{relSection}}
      <div class="section-title">Lean 模块 (${{d.modules.length}}) — 点击按模块筛选</div>
      <div class="anchor-list">${{d.modules.map(m => `<a href="#" class="badge mod-jump" data-mod="${{esc(m)}}"><code>${{esc(m)}}</code>${{moduleCaveats(m)}}</a>`).join(" ")}}</div>
      <div class="section-title">可定位的 Lean 声明 (${{d.lean_anchors.length}})</div>
      <div class="anchor-list">${{d.lean_anchors.map(a => `<div class="edge-item"><code>${{esc(a)}}</code></div>`).join("")}}</div>
      <div class="section-title">映射义项 (${{mappings.length}})</div>
      ${{mappedHtml}}
      ${{compDynHtml}}
      ${{specHtml}}
    `;
    bindJumps(el);
    el.querySelectorAll(".dyn-svg-node").forEach(node => {{
      node.addEventListener("click", () => jumpToDyn(node.getAttribute("data-dyn")));
    }});
  }}

  // ---- Tab 3: Polyphony & Shifts ----
  function renderPolyphony() {{
    const q = document.getElementById("p-search").value.trim().toLowerCase();
    const mode = document.getElementById("p-mode").value;
    const cards = DATA.glyphs.filter(g => {{
      const intra = INTRA_BY_CHAR.get(g.char) || [];
      const hasShift = intra.some(e => e.type === "shift_derives");
      const hasPair = intra.some(e => e.type === "polyphonic_pair");
      const isPoly = g.readings.length > 1;
      if (mode === "poly" && !isPoly) return false;
      if (mode === "shift" && !hasShift) return false;
      if (mode === "pair" && !hasPair) return false;
      if (mode === "all_shift" && !(isPoly || hasShift)) return false;
      if (q) {{
        const hay = [
          g.char, g.readings.join(" "), g.unifying_core,
          ...g.senses.map(s => `${{s.id}} ${{s.gloss}} ${{s.shifts_allowed.join(" ")}}`),
          ...intra.map(e => `${{e.type}} ${{e.shift || ""}} ${{e.note}}`)
        ].join(" ").toLowerCase();
        if (!hay.includes(q)) return false;
      }}
      return true;
    }});
    document.getElementById("p-count").textContent = `显示 ${{cards.length}} 字`;
    const el = document.getElementById("poly-grid");
    if (!cards.length) {{
      el.innerHTML = `<div class="empty-state">无匹配多音或转类字目。</div>`;
      return;
    }}
    el.innerHTML = cards.map(g => {{
      const intra = INTRA_BY_CHAR.get(g.char) || [];
      const pairEdges = intra.filter(e => e.type === "polyphonic_pair");
      const shiftEdges = intra.filter(e => e.type === "shift_derives");
      const byReading = g.readings.map(r => {{
        const rs = g.senses.filter(s => s.reading === r);
        const slots = Array.from(new Set(rs.map(s => s.slot))).join(", ");
        const sample = rs[0] ? rs[0].gloss : "";
        return `<div class="edge-item"><b>${{esc(r)}}</b> <span class="badge">${{rs.length}} 义</span> <span class="meta-line" style="margin:0">${{esc(slots)}}</span><div>${{esc(sample)}}</div></div>`;
      }}).join("");
      const pairHtml = pairEdges.map(e =>
        `<div class="edge-item"><span class="badge yellow">polyphonic_pair</span> <code>${{esc(e.from)}}</code> ↔ <code>${{esc(e.to)}}</code> — ${{esc(e.note)}}</div>`
      ).join("");
      const shiftHtml = shiftEdges.map(e =>
        `<div class="edge-item"><span class="badge fa">shift_derives${{e.shift ? ":" + esc(e.shift) : ""}}</span> <code>${{esc(e.from)}}</code> → <code>${{esc(e.to)}}</code> — ${{esc(e.note)}}</div>`
      ).join("");
      return `<div class="atlas-card">
        <h3><span><a href="#" class="char-jump" data-char="${{esc(g.char)}}" style="color:inherit;text-decoration:none">${{esc(g.char)}}</a> <span class="meta-line">${{esc(g.readings.join(" / "))}}</span></span>
          <button type="button" class="chip-btn char-jump" data-char="${{esc(g.char)}}">详情</button></h3>
        ${{byReading}}
        ${{pairHtml}}
        ${{shiftHtml}}
      </div>`;
    }}).join("");
    bindJumps(el);
  }}

  // ---- Tab 4: Hazards & Collisions ----
  const HAZARD_ROWS = [];
  for (const p of DATA.pairs_red) {{
    const s1 = SENSE_MAP.get(p.s1);
    const s2 = SENSE_MAP.get(p.s2);
    HAZARD_ROWS.push({{
      kind: "RED",
      badgeClass: "red",
      char: p.char,
      s1: p.s1,
      s2: p.s2,
      eraStratum: `${{p.era1}}/${{p.stratum1}} ↔ ${{p.era2}}/${{p.stratum2}}`,
      strata: [p.stratum1, p.stratum2],
      note: `status: ${{p.status1}} / ${{p.status2}} · via: ${{p.via}} · ${{s1 ? s1.gloss : ""}} | ${{s2 ? s2.gloss : ""}}`
    }});
  }}
  for (const e of DATA.intra_edges) {{
    if (e.type !== "conflation_hazard") continue;
    const ch = SENSE_TO_CHAR.get(e.from) || SENSE_TO_CHAR.get(e.to) || "?";
    const s1 = SENSE_MAP.get(e.from);
    const s2 = SENSE_MAP.get(e.to);
    HAZARD_ROWS.push({{
      kind: "HAZARD",
      badgeClass: "hazard",
      char: ch,
      s1: e.from,
      s2: e.to,
      eraStratum: `${{s1 ? s1.era + "/" + s1.stratum : "?"}} ↔ ${{s2 ? s2.era + "/" + s2.stratum : "?"}}`,
      strata: [s1 ? s1.stratum : "", s2 ? s2.stratum : ""],
      note: `[${{e.hazard_kind || "hazard"}}] ${{e.note}}`
    }});
  }}
  for (const p of DATA.pairs_yellow) {{
    HAZARD_ROWS.push({{
      kind: "YELLOW",
      badgeClass: "yellow",
      char: p.char,
      s1: p.s1,
      s2: p.s2,
      eraStratum: `${{p.era1}}/${{p.stratum1}} → ${{p.era2}}/${{p.stratum2}}`,
      strata: [p.stratum1, p.stratum2],
      note: `slot: ${{p.slot1}}/${{p.slot2}} · via: ${{p.via}}`
    }});
  }}

  function renderHazards() {{
    const q = document.getElementById("h-search").value.trim().toLowerCase();
    const kind = document.getElementById("h-kind").value;
    const str = hStrSel.value;
    const rows = HAZARD_ROWS.filter(r => {{
      if (kind !== "ALL" && r.kind !== kind) return false;
      if (str && !r.strata.includes(str)) return false;
      if (q) {{
        const hay = `${{r.kind}} ${{r.char}} ${{r.s1}} ${{r.s2}} ${{r.eraStratum}} ${{r.note}}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }}
      return true;
    }});
    document.getElementById("h-count").textContent = `显示 ${{rows.length}} 条（共 ${{HAZARD_ROWS.length}}）`;
    const tbody = document.getElementById("hazard-tbody");
    if (!rows.length) {{
      tbody.innerHTML = `<tr><td colspan="6" class="empty-state">无匹配风险项。</td></tr>`;
      return;
    }}
    tbody.innerHTML = rows.map(r => `<tr>
      <td><span class="badge ${{esc(r.badgeClass)}}">${{esc(r.kind)}}</span></td>
      <td><button type="button" class="chip-btn char-jump" data-char="${{esc(r.char)}}">${{esc(r.char)}}</button></td>
      <td><code>${{esc(r.s1)}}</code></td>
      <td><code>${{esc(r.s2)}}</code></td>
      <td class="meta-line" style="margin:0;white-space:nowrap">${{esc(r.eraStratum)}}</td>
      <td>${{esc(r.note)}}</td>
    </tr>`).join("");
    bindJumps(tbody);
  }}

  // ---- Tab 5: Compounds & Specimens ----
  function renderCompounds() {{
    const q = document.getElementById("c-search").value.trim().toLowerCase();
    const kind = document.getElementById("c-kind").value;
    const comps = DATA.compounds.filter(c => {{
      if (kind && c.kind !== kind) return false;
      if (q) {{
        const hay = `${{c.form}} ${{c.kind}} ${{c.meaning}} ${{c.contrast_with || ""}} ${{c.parts.join(" ")}} ${{c.dynamic_ids.join(" ")}} ${{(c.lean_anchors || []).join(" ")}}`.toLowerCase();
        if (!hay.includes(q)) return false;
      }}
      return true;
    }});
    const specs = DATA.specimens.filter(sp => {{
      if (!q) return true;
      const hay = `${{sp.id}} ${{sp.title}} ${{sp.text}} ${{sp.note}} ${{sp.sense_ids.join(" ")}} ${{sp.dynamic_ids.join(" ")}} ${{sp.lean_anchors.join(" ")}}`.toLowerCase();
      return hay.includes(q);
    }});
    document.getElementById("c-count").textContent = `复合词 ${{comps.length}} · 范例 ${{specs.length}}`;

    const cEl = document.getElementById("compound-grid");
    cEl.innerHTML = comps.length ? comps.map(c => {{
      const partChips = c.parts.map(sid => {{
        const ch = SENSE_TO_CHAR.get(sid) || "";
        return ch ? `<button type="button" class="chip-btn char-jump" data-char="${{esc(ch)}}">${{esc(sid)}}</button>`
                  : `<span class="badge">${{esc(sid)}}</span>`;
      }}).join("");
      const dynChips = c.dynamic_ids.map(did =>
        `<button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(did)}}">${{esc(did)}}</button>`
      ).join("");
      const fitBadge = c.fit ? `<span class="badge ${{c.fit === "exact_combinator" ? "zero" : (c.fit === "counter_regime" ? "red" : "yellow")}}">${{esc(c.fit)}}</span>` : "";
      return `<div class="atlas-card">
        <h3><span>${{esc(c.form)}}</span><span>${{fitBadge}}${{c.coined ? '<span class="badge">自造名</span>' : ""}}<span class="badge">${{esc(c.kind)}}</span></span></h3>
        <div>${{esc(c.meaning)}}</div>
        ${{c.contrast_with ? `<div class="meta-line" style="margin:4px 0 6px">对照：${{esc(c.contrast_with)}}</div>` : ""}}
        <div style="margin-top:6px">${{partChips}}</div>
        ${{dynChips ? `<div style="margin-top:4px">${{dynChips}}</div>` : ""}}
        ${{(c.lean_anchors || []).map(a => `<div class="edge-item"><code>${{esc(a)}}</code></div>`).join("")}}
      </div>`;
    }}).join("") : `<div class="empty-state">无匹配复合词。</div>`;

    const sEl = document.getElementById("specimen-grid");
    sEl.innerHTML = specs.length ? specs.map(sp => {{
      const senseChips = sp.sense_ids.map(sid => {{
        const ch = SENSE_TO_CHAR.get(sid) || "";
        return ch ? `<button type="button" class="chip-btn char-jump" data-char="${{esc(ch)}}">${{esc(sid)}}</button>`
                  : `<span class="badge">${{esc(sid)}}</span>`;
      }}).join("");
      const dynChips = sp.dynamic_ids.map(did =>
        `<button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(did)}}">${{esc(did)}}</button>`
      ).join("");
      const anchors = sp.lean_anchors.map(a => `<div class="edge-item"><code>${{esc(a)}}</code></div>`).join("");
      return `<div class="atlas-card">
        <h3><span>${{esc(sp.title)}}</span><span class="badge">${{esc(sp.id)}}</span></h3>
        <div class="specimen-text">${{esc(sp.text)}}</div>
        <div>${{esc(sp.note)}}</div>
        <div style="margin-top:8px">${{senseChips}}</div>
        ${{dynChips ? `<div style="margin-top:4px">${{dynChips}}</div>` : ""}}
        ${{anchors ? `<div class="section-title" style="margin-top:10px">Lean 锚点 (${{sp.lean_anchors.length}})</div>${{anchors}}` : ""}}
      </div>`;
    }}).join("") : `<div class="empty-state">无匹配文言范例。</div>`;

    bindJumps(cEl);
    bindJumps(sEl);
  }}

  // Event wiring
  ["g-search", "g-family", "g-era", "g-stratum", "g-hazard"].forEach(id => {{
    document.getElementById(id).addEventListener("input", () => {{ renderGlyphList(); renderGlyphDetail(); }});
    document.getElementById(id).addEventListener("change", () => {{ renderGlyphList(); renderGlyphDetail(); }});
  }});
  ["d-search", "d-rank", "d-module", "d-family", "d-axiom", "d-unmapped"].forEach(id => {{
    document.getElementById(id).addEventListener("input", () => {{ renderRankChips(); renderDynList(); renderDynDetail(); }});
    document.getElementById(id).addEventListener("change", () => {{ renderRankChips(); renderDynList(); renderDynDetail(); }});
  }});
  ["p-search", "p-mode"].forEach(id => {{
    document.getElementById(id).addEventListener("input", renderPolyphony);
    document.getElementById(id).addEventListener("change", renderPolyphony);
  }});
  ["h-search", "h-kind", "h-stratum"].forEach(id => {{
    document.getElementById(id).addEventListener("input", renderHazards);
    document.getElementById(id).addEventListener("change", renderHazards);
  }});
  ["c-search", "c-kind"].forEach(id => {{
    document.getElementById(id).addEventListener("input", renderCompounds);
    document.getElementById(id).addEventListener("change", renderCompounds);
  }});

  // ---- Tab 6: Interactive Resolver (mirrors resolve_wen.py) ----
  const R_NUMERALS = new Set(Array.from("一二三四五六七八九十百千万零"));
  const R_BREAKS = new Set(Array.from("，。；：？！（）()《》"));
  const R_PUNCT = /^[，。；：、？！（）\\(\\)\\[\\]《》〈〉·—\\-–\\/\\|,\\.;:\\?!\\s]+$/;
  const R_VERBAL = new Set(["step_op", "intervention_op", "obs_op"]);
  const R_NOUN = new Set(["carrier", "scale", "scope", "meta"]);
  const R_ERA_PREF = {{ H1: 0, H4: 1, H2: 2, H3: 3, H0: 4 }};
  const R_STR_PREF = {{ S1: 0, S2: 1, Fa: 2, S3: 3, U: 4 }};
  const R_ST_PREF = {{ mapped: 0, candidate: 1, collision_flagged: 2, historical_only: 3 }};

  function rCands(g) {{
    const nonH0 = g.senses.filter(s => s.era !== "H0");
    return nonH0.length ? nonH0 : g.senses;
  }}
  function rDefault(senses) {{
    return senses.slice().sort((a, b) =>
      (R_ST_PREF[a.status] ?? 9) - (R_ST_PREF[b.status] ?? 9) ||
      (R_STR_PREF[a.stratum] ?? 9) - (R_STR_PREF[b.stratum] ?? 9) ||
      (R_ERA_PREF[a.era] ?? 9) - (R_ERA_PREF[b.era] ?? 9) ||
      a.id.localeCompare(b.id)
    )[0];
  }}
  function rDisambig(ch, text, pos) {{
    const g = GLYPH_MAP.get(ch);
    const cands = rCands(g);
    const left = (pos > 0 && !R_BREAKS.has(text[pos - 1])) ? text[pos - 1] : "";
    const right = (pos + 1 < text.length && !R_BREAKS.has(text[pos + 1])) ? text[pos + 1] : "";
    const pick = (sid, note) => {{ const s = SENSE_MAP.get(sid); return s ? {{ s, rule: true, note }} : null; }};
    if (ch === "闭") {{
      if (left === "象" || "集合包可".includes(right) && right) {{ const h = pick("闭@bì@H4", "象/可/集 → 数学闭合 (H4 pred)"); if (h) return h; }}
      if ("而门关之塞".includes(right) && right || text.slice(pos, pos + 4).includes("无补")) {{ const h = pick("闭@bì@H1", "闭而无补/闭门 → H1 断绝补给"); if (h) return h; }}
    }}
    if (ch === "象" && right === "闭") {{ const h = pick("象@xiàng@H4", "象闭 → 数学之像 (H4 carrier)"); if (h) return h; }}
    if (ch === "度") {{
      if (left === "以" || ("之其彼".includes(right) && right)) {{ const h = pick("度@duó@H1", "以/之语境 → duó 揣度估量"); if (h) return h; }}
      if (("以量衡支守".includes(right) && right) || ("有无守其一尺".includes(left) && left)) {{ const h = pick("度@dù@H1", "量度名词 → dù 尺度底线"); if (h) return h; }}
    }}
    if (ch === "分") {{
      if (("其守安名本之".includes(left) && left) || ("度定".includes(right) && right)) {{ const h = pick("分@fèn@H1", "其/守/名后 → fèn 分量配额"); if (h) return h; }}
      if (("其异别析离之".includes(right) && right) || ("相明欲".includes(left) && left)) {{ const h = pick("分@fēn@H1", "动宾语境 → fēn 剖分分辨"); if (h) return h; }}
    }}
    if (ch === "应") {{
      if ("当须必".includes(right) && right) {{ const h = pick("应@yīng@H2", "应当 → yīng 规范应当 (S3, 独⊭)"); if (h) return h; }}
      if (("之变答验声".includes(right) && right) || ("相感所回".includes(left) && left)) {{ const h = pick("应@yìng@H1", "应之/响应 → yìng 因果回应"); if (h) return h; }}
    }}
    if (ch === "当") {{
      if (left === "应") {{ const h = pick("当@dāng@H3", "应当 → dāng 规范当然 (S3, 独⊭)"); if (h) return h; }}
      if (right === "且" || text.slice(pos, pos + 4) === "当且仅当") {{ const h = pick("当@dāng@H4", "当且仅当 → dāng IFF"); if (h) return h; }}
      if ("不适恰妥".includes(left) && left) {{ const h = pick("当@dàng@H2", "评价语境 → dàng 恰当"); if (h) return h; }}
    }}
    if (ch === "藏") {{
      if ("于之宝府库其".includes(left) && left) {{ const h = pick("藏@zàng@H1", "于后名词 → zàng 府库仓藏"); if (h) return h; }}
      if ("于之迹隐诸匿".includes(right) && right) {{ const h = pick("藏@cáng@H1", "动词用法 → cáng 隐匿收匿"); if (h) return h; }}
    }}
    if (ch === "缝") {{
      if (R_NUMERALS.has(right) || ("补合缀".includes(right) && right && !R_NUMERALS.has(left))) {{ const h = pick("缝@féng@H1", "量词前动词 → féng 缝缀粘合"); if (h) return h; }}
      if (R_NUMERALS.has(left) || ("一五单其之".includes(left) && left)) {{ const h = pick("缝@fèng@H4", "数词后 → fèng 接口缝"); if (h) return h; }}
    }}
    if (ch === "省") {{
      if (("自三反内".includes(left) && left) || ("身察".includes(right) && right)) {{ const h = pick("省@xǐng@H1", "自省/三省 → xǐng 反思察省"); if (h) return h; }}
      if ("约文略刑费减".includes(right) && right) {{ const h = pick("省@shěng@H1", "省约/省文 → shěng 减省压缩"); if (h) return h; }}
    }}
    if (ch === "之") {{
      if (!right || "而则故于".includes(right)) {{ const h = pick("之@zhī@H1#2", "句末/连词前 → 宾格代词之"); if (h) return h; }}
      if (GLYPH_MAP.has(left)) {{
        const ls = rCands(GLYPH_MAP.get(left)).map(x => x.slot);
        if (ls.some(x => R_VERBAL.has(x)) && !ls.some(x => R_NOUN.has(x))) {{ const h = pick("之@zhī@H1#2", "动后 → 宾格代词之"); if (h) return h; }}
      }}
      const h = pick("之@zhī@H1#1", "领属/字段投影之"); if (h) return h;
    }}
    if (ch === "而") {{
      if (text.slice(pos, pos + 3).includes("不") || text.slice(pos, pos + 3).includes("无") || text.slice(Math.max(0, pos - 2), pos).includes("异")) {{
        const h = pick("而@ér@H1#2", "转折连词 (yet/but)"); if (h) return h;
      }}
      const h = pick("而@ér@H1#1", "顺承连词 (Seq-AND)"); if (h) return h;
    }}
    if (ch === "自" && GLYPH_MAP.has(right) && rCands(GLYPH_MAP.get(right)).some(x => R_VERBAL.has(x.slot))) {{
      const h = pick("自@zì@H1#1", "动前反身 (自-X)"); if (h) return h;
    }}
    if (ch === "与") {{
      if (("政事之谋纠".includes(right) && right) || ("参共不".includes(left) && left)) {{ const h = pick("与@yù@H1", "参与义 → yù"); if (h) return h; }}
      if (left && right) {{ const h = pick("与@yǔ@H1", "并列连词 → yǔ"); if (h) return h; }}
    }}
    if (ch === "读" && left === "可") {{ const h = pick("读@dú@H4", "可读 → readout (H4)"); if (h) return h; }}
    return {{ s: rDefault(cands), rule: false, note: "默认最高优先 S1 义项" }};
  }}

  function resolveTextJs(text) {{
    const tokens = [], dynSet = new Set(), warns = [];
    let i = 0;
    while (i < text.length) {{
      const ch = text[i];
      if (ch === "「") {{
        const close = text.indexOf("」", i + 1);
        if (close !== -1) {{
          tokens.push({{ kind: "DOMAIN_TERM", surface: text.slice(i, close + 1) }});
          i = close + 1; continue;
        }}
      }}
      if (R_PUNCT.test(ch)) {{ i++; continue; }}
      let comp = null;
      for (let len = Math.min(MAX_COMP_LEN, text.length - i); len >= 2; len--) {{
        const sub = text.slice(i, i + len);
        if (sub.includes("「") || sub.includes("」")) continue;
        if (COMP_BY_FORM.has(sub)) {{ comp = COMP_BY_FORM.get(sub); break; }}
      }}
      if (comp) {{
        (comp.dynamic_ids || []).forEach(d => dynSet.add(d));
        tokens.push({{ kind: "COMPOUND", surface: comp.form, comp }});
        i += comp.form.length; continue;
      }}
      if (R_NUMERALS.has(ch)) {{ tokens.push({{ kind: "NUMERAL", surface: ch }}); i++; continue; }}
      if (GLYPH_MAP.has(ch)) {{
        const g = GLYPH_MAP.get(ch);
        const {{ s, rule, note }} = rDisambig(ch, text, i);
        const left = (i > 0 && !R_BREAKS.has(text[i - 1])) ? text[i - 1] : "";
        const right = (i + 1 < text.length && !R_BREAKS.has(text[i + 1])) ? text[i + 1] : "";
        const hz = HAZARDS_BY_CHAR.get(ch) || [];
        const cands = rCands(g);
        const strata = new Set(cands.map(x => x.stratum));
        const hasRed = cands.some(x => x.status === "collision_flagged");
        const isBare = !left && !right;
        const reasons = [];
        if (!rule && isBare) {{
          if (g.readings.length > 1) reasons.push(`裸露多音字 (${{g.readings.join("/")}})`);
          if (hz.length) reasons.push(`含 ${{hz.length}} 条 conflation_hazard`);
          if (strata.size > 1 && (strata.has("S3") || strata.has("U"))) reasons.push(`跨层阶混用 (${{Array.from(strata).sort().join("/")}})`);
          if (hasRed) reasons.push("含 collision_flagged 义项");
        }}
        const dids = Array.from(new Set((S2D_BY_SENSE.get(s.id) || []).map(m => m.dynamic_id))).sort();
        dids.forEach(d => dynSet.add(d));
        if (reasons.length) {{
          warns.push({{ kind: "AMBIGUOUS_OPEN_LOCUS", ch, msg: reasons.join("；"), cands: cands.map(x => x.id) }});
          tokens.push({{ kind: "AMBIGUOUS_OPEN_LOCUS", surface: ch, s, dids, note: reasons.join("；"), cands: cands.map(x => x.id) }});
        }} else {{
          if (s.stratum === "S3" || s.stratum === "U" || s.status === "collision_flagged") {{
            warns.push({{ kind: "WATCH", ch, msg: `${{s.id}} (${{s.stratum}}/${{s.status}}) 需核验四壁边界`, cands: [] }});
          }}
          tokens.push({{ kind: "SENSE", surface: ch, s, dids, note }});
        }}
        i++; continue;
      }}
      tokens.push({{ kind: "UNMAPPED_CHAR", surface: ch }});
      i++;
    }}
    return {{ tokens, warns, dynamics: Array.from(dynSet).sort() }};
  }}

  const ADV_PRESETS = ["闭而无补", "象闭可读", "度以度之", "分其分", "应之", "应当", "藏于藏", "缝五缝", "省约与自省", "闭"];
  const rPresetsEl = document.getElementById("r-presets");
  const lawPresetsHtml = (DATA.laws || []).length
    ? `<span class="meta-line" style="margin:0 4px 0 8px">L3律句:</span>` +
      DATA.laws.map(lw => `<button type="button" class="chip-btn r-preset" data-text="${{esc(lw.text)}}" title="${{esc(lw.title)}}">${{esc(lw.id)}}</button>`).join("")
    : "";
  rPresetsEl.innerHTML = `<span class="meta-line" style="margin:0 4px 0 0">对抗示例:</span>` +
    ADV_PRESETS.map(p => `<button type="button" class="chip-btn r-preset" data-text="${{esc(p)}}">${{esc(p)}}</button>`).join("") +
    `<span class="meta-line" style="margin:0 4px 0 8px">范例:</span>` +
    DATA.specimens.map(sp => `<button type="button" class="chip-btn r-preset" data-text="${{esc(sp.text)}}">${{esc(sp.id)}}</button>`).join("") +
    lawPresetsHtml;

  function runResolver() {{
    const txt = document.getElementById("r-input").value.trim();
    const out = document.getElementById("r-output");
    if (!txt) {{ out.innerHTML = `<div class="empty-state">请输入或点击上方预设文句。</div>`; return; }}
    const res = resolveTextJs(txt);
    const warnHtml = res.warns.length ? `<div class="section-title">预警与未定处 (${{res.warns.length}})</div>` + res.warns.map(w =>
      `<div class="edge-item" style="border-color:rgba(208,101,88,0.55)"><span class="badge red">${{esc(w.kind)}}</span> <b>${{esc(w.ch)}}</b> — ${{esc(w.msg)}}${{w.cands.length ? ` <div class="meta-line" style="margin:3px 0 0">候选: ${{esc(w.cands.join(" | "))}}</div>` : ""}}</div>`
    ).join("") : "";
    const rows = res.tokens.map(t => {{
      if (t.kind === "DOMAIN_TERM") return `<tr><td><b>${{esc(t.surface)}}</b></td><td><span class="badge">DOMAIN_TERM</span></td><td>—</td><td>—</td><td>保留领域专名</td></tr>`;
      if (t.kind === "NUMERAL") return `<tr><td><b>${{esc(t.surface)}}</b></td><td><span class="badge">NUMERAL</span></td><td>—</td><td>—</td><td>数词字面</td></tr>`;
      if (t.kind === "UNMAPPED_CHAR") return `<tr><td><b>${{esc(t.surface)}}</b></td><td><span class="badge yellow">UNMAPPED_CHAR</span></td><td>—</td><td>—</td><td>尚未收录</td></tr>`;
      if (t.kind === "COMPOUND") {{
        const c = t.comp;
        const dChips = (c.dynamic_ids || []).map(d => `<button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(d)}}">${{esc(d)}}</button>`).join("");
        return `<tr><td><b>${{esc(t.surface)}}</b></td><td><span class="badge zero">COMPOUND</span><span class="badge">${{esc(c.kind)}}</span>${{c.fit ? `<span class="badge">${{esc(c.fit)}}</span>` : ""}}</td><td><code>${{esc(c.parts.join(", "))}}</code></td><td>${{dChips || "—"}}</td><td>${{esc(c.meaning)}}</td></tr>`;
      }}
      const s = t.s;
      const badge = t.kind === "AMBIGUOUS_OPEN_LOCUS" ? `<span class="badge red">AMBIGUOUS_OPEN_LOCUS · 未</span>` : `<span class="badge ${{esc(s.stratum.toLowerCase())}}">${{esc(s.stratum)}}</span><span class="badge">${{esc(s.era)}}</span><span class="badge">${{esc(s.slot)}}</span>`;
      const dChips = t.dids.map(d => `<button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(d)}}">${{esc(d)}}</button>`).join("");
      return `<tr><td><button type="button" class="chip-btn char-jump" data-char="${{esc(t.surface)}}">${{esc(t.surface)}}</button></td><td>${{badge}}</td><td><code>${{esc(s.id)}}</code> <span class="meta-line">${{esc(s.reading)}}</span></td><td>${{dChips || "—"}}</td><td>${{esc(t.note)}}</td></tr>`;
    }}).join("");
    const dynBar = res.dynamics.length ? `<div class="section-title">触发动力学 (${{res.dynamics.length}})</div><div>${{res.dynamics.map(d => `<button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(d)}}">${{esc(d)}}</button>`).join("")}}</div>` : "";
    out.innerHTML = `<div class="specimen-text">${{esc(txt)}}</div>${{warnHtml}}<div class="data-table-wrap"><table class="data-table"><thead><tr><th>词元</th><th>类别/层阶</th><th>Sense.id / 读音</th><th>动力学</th><th>判据说明</th></tr></thead><tbody>${{rows}}</tbody></table></div>${{dynBar}}`;
    bindJumps(out);
  }}
  document.getElementById("r-run").addEventListener("click", runResolver);
  document.getElementById("r-input").addEventListener("keydown", ev => {{ if (ev.key === "Enter") runResolver(); }});
  rPresetsEl.querySelectorAll(".r-preset").forEach(btn => {{
    btn.addEventListener("click", () => {{
      document.getElementById("r-input").value = btn.getAttribute("data-text");
      runResolver();
    }});
  }});
  document.getElementById("r-input").value = "度以度之";

  // ---- Tab 6 Additive Panel: Client-side Classical Wen <-> .wenz Live Preview ----
  const CW_KW_DATA = DATA.classical_keywords || {{ schema_version: null, keywords: [], bindings: [], wenz_ir_mapping: {{}} }};
  const CW_KW_LIST = CW_KW_DATA.bindings || [];
  const CW_KW_MAP = new Map(CW_KW_LIST.map(b => [b.keyword, b]));
  const CW_PRESETS = DATA.classical_presets || [];
  const CW_WALL_TAGS = new Set(["理", "验", "愿", "未", "述"]);
  const CW_VIS_TAGS = new Set(["透", "藏", "立"]);
  const CW_NORMATIVE_MARKERS = ["应当", "必须", "理当", "应予", "须当"];
  const CW_L3_CLAUSE_KEYS = new Set(["设", "行", "则", "故"]);
  const CW_L3_META_KEYS = new Set(["截", "护", "底", "耗", "补", "期", "限"]);
  const CW_WENZ_TO_SURF = {{
    "析": "辨", "函": "映", "箭": "往", "型": "形", "界": "界", "大": "大", "升": "升",
    "全": "凡", "有": "有", "合": "合", "合立": "成", "分命": "分命", "或": "或", "非": "非", "然真": "然"
  }};
  const CW_SURF_TO_WENZ = {{}};
  for (const [k, v] of Object.entries(CW_WENZ_TO_SURF)) CW_SURF_TO_WENZ[v] = k;
  const CW_ZH_DIGITS = "零一二三四五六七八九十";
  function cwIntToZh(n) {{
    if (n >= 0 && n <= 10) return CW_ZH_DIGITS[n];
    if (n > 10 && n < 20) return "十" + CW_ZH_DIGITS[n - 10];
    if (n >= 20 && n < 100) {{
      const t = Math.floor(n / 10), r = n % 10;
      return CW_ZH_DIGITS[t] + "十" + (r ? CW_ZH_DIGITS[r] : "");
    }}
    return String(n);
  }}
  function cwWallBadgeClass(w) {{
    if (w === "理") return "s1";
    if (w === "验") return "s2";
    if (w === "愿") return "s3";
    if (w === "未") return "red";
    return "";
  }}
  function cwTokSexpr(src) {{
    const toks = [];
    let i = 0;
    const n = src.length;
    while (i < n) {{
      const ch = src[i];
      if (ch === " " || ch === "\\t" || ch === "\\r" || ch === "\\n") {{ i++; continue; }}
      if (ch === ";") {{
        while (i < n && src[i] !== "\\n") i++;
        continue;
      }}
      if (ch === "(" || ch === ")" || ch === "[" || ch === "]") {{
        toks.push({{ k: ch, v: ch }}); i++; continue;
      }}
      if (ch === '"') {{
        let j = i + 1, s = '"';
        while (j < n) {{
          const c = src[j];
          s += c;
          if (c === "\\\\" && j + 1 < n) {{ s += src[j + 1]; j += 2; continue; }}
          if (c === '"') {{ j++; break; }}
          j++;
        }}
        if (s.length < 2 || s[s.length - 1] !== '"') throw new Error("未闭合字符串字面量");
        toks.push({{ k: "STR", v: s }});
        i = j; continue;
      }}
      let j = i;
      while (j < n && !" \\t\\r\\n()[];".includes(src[j])) {{
        if (src[j] === '"') {{
          j++;
          while (j < n) {{
            if (src[j] === "\\\\" && j + 1 < n) {{ j += 2; continue; }}
            if (src[j] === '"') {{ j++; break; }}
            j++;
          }}
        }} else {{
          j++;
        }}
      }}
      if (j === i) {{ i++; continue; }}
      toks.push({{ k: "SYM", v: src.slice(i, j) }});
      i = j;
    }}
    return toks;
  }}
  function cwParseSexprList(toks) {{
    let p = 0;
    function readOne() {{
      if (p >= toks.length) throw new Error("意外结束");
      const t = toks[p++];
      if (t.k === "(" || t.k === "[") {{
        const close = t.k === "(" ? ")" : "]";
        const items = [];
        while (p < toks.length && toks[p].k !== close) items.push(readOne());
        if (p >= toks.length) throw new Error(`括号未闭合: ${{t.k}}`);
        p++;
        return {{ kind: t.k === "(" ? "list" : "bracket", items }};
      }}
      if (t.k === ")" || t.k === "]") throw new Error(`多余闭括号: ${{t.k}}`);
      return {{ kind: t.k === "STR" ? "str" : "sym", value: t.v }};
    }}
    const out = [];
    while (p < toks.length) out.push(readOne());
    return out;
  }}
  function cwSexprEq(a, b) {{
    if (!a || !b || a.kind !== b.kind) return false;
    if (a.kind === "sym" || a.kind === "str") return a.value === b.value;
    if (a.items.length !== b.items.length) return false;
    for (let i = 0; i < a.items.length; i++) {{
      if (!cwSexprEq(a.items[i], b.items[i])) return false;
    }}
    return true;
  }}
  function cwSexprToStr(node, mapFn) {{
    if (node.kind === "str") return node.value;
    if (node.kind === "sym") return mapFn ? mapFn(node.value) : node.value;
    const open = node.kind === "list" ? "(" : "[";
    const close = node.kind === "list" ? ")" : "]";
    if (node.kind === "list" && node.items.length > 0 && node.items[0].kind === "sym") {{
      const headRaw = node.items[0].value;
      const head = mapFn ? mapFn(headRaw) : headRaw;
      const rest = node.items.slice(1).map(x => cwSexprToStr(x, mapFn));
      return open + [head].concat(rest).join(" ") + close;
    }}
    return open + node.items.map(x => cwSexprToStr(x, mapFn)).join(" ") + close;
  }}
  function cwMapExprWenzToSurf(node) {{
    if (node.kind !== "list" && node.kind !== "bracket") return node;
    const items = node.items.map((it, idx) => {{
      if (node.kind === "list" && idx === 0 && it.kind === "sym" && CW_WENZ_TO_SURF[it.value]) {{
        return {{ kind: "sym", value: CW_WENZ_TO_SURF[it.value] }};
      }}
      return cwMapExprWenzToSurf(it);
    }});
    return {{ kind: node.kind, items }};
  }}
  function cwMapExprSurfToWenz(node) {{
    if (node.kind !== "list" && node.kind !== "bracket") return node;
    const items = node.items.map((it, idx) => {{
      if (node.kind === "list" && idx === 0 && it.kind === "sym" && CW_SURF_TO_WENZ[it.value]) {{
        return {{ kind: "sym", value: CW_SURF_TO_WENZ[it.value] }};
      }}
      return cwMapExprSurfToWenz(it);
    }});
    return {{ kind: node.kind, items }};
  }}
  function cwParseWenzModules(src) {{
    const forms = cwParseSexprList(cwTokSexpr(src));
    const modules = [];
    for (const f of forms) {{
      if (f.kind !== "list" || f.items.length < 2 || f.items[0].kind !== "sym" || f.items[0].value !== "子") {{
        return {{ ok: false, error: "顶层须为 (子 MOD|\\"中文\\"|\\"English\\" ...) 模块形式" }};
      }}
      const header = f.items[1].kind === "sym" ? f.items[1].value : "";
      const decls = [];
      for (let i = 2; i < f.items.length; i++) {{
        const df = f.items[i];
        if (df.kind === "list" && df.items.length >= 4 && df.items[0].kind === "sym" && df.items[0].value === "出") {{
          const kind = df.items[1].value;
          const vis = df.items[2].value;
          const name = df.items[3].value;
          if (kind === "体") {{
            let idx = 4;
            const rec = df.items[idx++].value;
            const univ = (df.items[idx] && df.items[idx].kind === "bracket") ? df.items[idx++] : null;
            const wallNode = df.items[idx++];
            const wall = (wallNode && wallNode.kind === "list" && wallNode.items.length === 1) ? wallNode.items[0].value : "?";
            const params = df.items[idx++];
            idx++; // ":"
            const ret = df.items[idx++];
            const ctors = [];
            while (idx < df.items.length) {{
              const cf = df.items[idx++];
              if (cf.kind === "list" && cf.items[0].value === "构") {{
                ctors.push({{ name: cf.items[1].value, params: cf.items[2], ret: cf.items[4] }});
              }}
            }}
            decls.push({{ kind: "inductive", vis, name, rec, univ, wall, params, ret, ctors, raw: df }});
            continue;
          }}
          if (kind === "用" || kind === "律") {{
            let idx = 4;
            const univ = (df.items[idx] && df.items[idx].kind === "bracket") ? df.items[idx++] : null;
            const wallNode = df.items[idx++];
            const wall = (wallNode && wallNode.kind === "list" && wallNode.items.length === 1) ? wallNode.items[0].value : "?";
            const params = df.items[idx++];
            idx++; // ":"
            const ret = df.items[idx++];
            let body = null;
            if (idx < df.items.length && df.items[idx].kind === "sym" && df.items[idx].value === ":=") {{
              idx++;
              body = df.items[idx++];
            }}
            decls.push({{ kind: kind === "用" ? "fn" : "law", vis, name, univ, wall, params, ret, body, raw: df }});
            continue;
          }}
        }}
        decls.push({{ kind: "raw", raw: df }});
      }}
      modules.push({{ header, decls }});
    }}
    return {{ ok: true, modules, forms }};
  }}
  function cwVisProse(vis) {{
    if (vis === "透") return "显透";
    if (vis === "藏") return "隐藏";
    return vis;
  }}
  function cwFormatModuleStyle(mod, style) {{
    const lines = [];
    const pipe = mod.header.indexOf("|");
    const modId = pipe >= 0 ? mod.header.slice(0, pipe) : mod.header;
    const modTitle = pipe >= 0 ? mod.header.slice(pipe + 1) : "";
    if (style === "sanwen") {{
      lines.push(modTitle ? `卷「${{modId}}」· ${{modTitle}}` : `卷「${{modId}}」`);
    }} else if (style === "jingshuo") {{
      lines.push(`【标】卷 ${{mod.header}}`);
    }} else {{
      lines.push(`卷 ${{mod.header}}`);
    }}
    for (const d of mod.decls) {{
      if (d.kind === "raw") {{
        lines.push(`录 ${{cwSexprToStr(d.raw)}}`);
        continue;
      }}
      const uStr = d.univ ? " " + cwSexprToStr(d.univ) : "";
      const pStr = cwSexprToStr(cwMapExprWenzToSurf(d.params));
      const rStr = cwSexprToStr(cwMapExprWenzToSurf(d.ret));
      const bStr = d.body ? cwSexprToStr(cwMapExprWenzToSurf(d.body)) : "";
      const pCnt = (d.params && d.params.items) ? d.params.items.length : 0;
      if (d.kind === "inductive") {{
        if (style === "sanwen") {{
          lines.push(`${{cwVisProse(d.vis)}} 体 ${{d.name}} 归 ${{d.rec}}${{uStr}} 〔${{d.wall}}〕 设 ${{pStr}} 则 ${{rStr}}`);
          for (const c of d.ctors) {{
            lines.push(`  器 ${{c.name}} 设 ${{cwSexprToStr(cwMapExprWenzToSurf(c.params))}} 则 ${{cwSexprToStr(cwMapExprWenzToSurf(c.ret))}}`);
          }}
        }} else if (style === "jingshuo") {{
          lines.push(`【标】体「${{d.name}}」〔${{d.wall}}〕，器${{cwIntToZh(d.ctors.length)}}。`);
          lines.push(`【说】体 ${{d.vis}} ${{d.name}} 归 ${{d.rec}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}}`);
          for (const c of d.ctors) {{
            lines.push(`  器 ${{c.name}} ${{cwSexprToStr(cwMapExprWenzToSurf(c.params))}} : ${{cwSexprToStr(cwMapExprWenzToSurf(c.ret))}}`);
          }}
        }} else {{
          lines.push(`体 ${{d.vis}} ${{d.name}} 归 ${{d.rec}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}}`);
          for (const c of d.ctors) {{
            lines.push(`  器 ${{c.name}} ${{cwSexprToStr(cwMapExprWenzToSurf(c.params))}} : ${{cwSexprToStr(cwMapExprWenzToSurf(c.ret))}}`);
          }}
        }}
      }} else if (d.kind === "fn") {{
        if (style === "sanwen") {{
          if (d.body) {{
            lines.push(`${{cwVisProse(d.vis)}} 用 ${{d.name}}${{uStr}} 〔${{d.wall}}〕 设 ${{pStr}} 则 ${{rStr}} 为`);
            lines.push(`  ${{bStr}}`);
          }} else {{
            lines.push(`${{cwVisProse(d.vis)}} 用 ${{d.name}}${{uStr}} 〔${{d.wall}}〕 设 ${{pStr}} 则 ${{rStr}}`);
          }}
        }} else if (style === "jingshuo") {{
          lines.push(`【标】用「${{d.name}}」〔${{d.wall}}〕，参${{cwIntToZh(pCnt)}}，得 ${{rStr}}。`);
          if (d.body) {{
            lines.push(`【说】用 ${{d.vis}} ${{d.name}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}} :=`);
            lines.push(`  ${{bStr}}`);
          }} else {{
            lines.push(`【说】用 ${{d.vis}} ${{d.name}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}}`);
          }}
        }} else {{
          if (d.body) {{
            lines.push(`用 ${{d.vis}} ${{d.name}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}} :=`);
            lines.push(`  ${{bStr}}`);
          }} else {{
            lines.push(`用 ${{d.vis}} ${{d.name}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}}`);
          }}
        }}
      }} else if (d.kind === "law") {{
        if (style === "sanwen") {{
          lines.push(`${{cwVisProse(d.vis)}} 律 ${{d.name}}${{uStr}} 〔${{d.wall}}〕 设 ${{pStr}} 则 ${{rStr}} 证以`);
          lines.push(`  ${{bStr}}`);
        }} else if (style === "jingshuo") {{
          lines.push(`【标】律「${{d.name}}」〔${{d.wall}}〕，参${{cwIntToZh(pCnt)}}，得 ${{rStr}}。`);
          lines.push(`【说】律 ${{d.vis}} ${{d.name}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}}`);
          lines.push(`【证】${{bStr}}`);
        }} else {{
          lines.push(`律 ${{d.vis}} ${{d.name}}${{uStr}} 〔${{d.wall}}〕 ${{pStr}} : ${{rStr}} :=`);
          lines.push(`  ${{bStr}}`);
        }}
      }}
    }}
    lines.push(style === "sanwen" ? `终「${{modId}}」` : `终 ${{modId}}`);
    return lines.join("\\n");
  }}
  function cwModulesToWenz(modules) {{
    const out = [];
    for (const mod of modules) {{
      const dStrs = [];
      for (const d of mod.decls) {{
        if (d.kind === "raw") {{ dStrs.push(cwSexprToStr(d.raw)); continue; }}
        const uStr = d.univ ? " " + cwSexprToStr(d.univ) : "";
        const pStr = cwSexprToStr(cwMapExprSurfToWenz(d.params));
        const rStr = cwSexprToStr(cwMapExprSurfToWenz(d.ret));
        if (d.kind === "inductive") {{
          const cStrs = d.ctors.map(c => `  (构 ${{c.name}} ${{cwSexprToStr(cwMapExprSurfToWenz(c.params))}} : ${{cwSexprToStr(cwMapExprSurfToWenz(c.ret))}})`);
          dStrs.push(`(出 体 ${{d.vis}} ${{d.name}} ${{d.rec}}${{uStr}} (${{d.wall}}) ${{pStr}} : ${{rStr}}${{cStrs.length ? "\\n" + cStrs.join("\\n") : ""}})`);
        }} else if (d.kind === "fn") {{
          const bStr = d.body ? ` :=\\n  ${{cwSexprToStr(cwMapExprSurfToWenz(d.body))}}` : "";
          dStrs.push(`(出 用 ${{d.vis}} ${{d.name}}${{uStr}} (${{d.wall}}) ${{pStr}} : ${{rStr}}${{bStr}})`);
        }} else if (d.kind === "law") {{
          const bStr = d.body ? cwSexprToStr(cwMapExprSurfToWenz(d.body)) : "";
          dStrs.push(`(出 律 ${{d.vis}} ${{d.name}}${{uStr}} (${{d.wall}}) ${{pStr}} : ${{rStr}} := ${{bStr}})`);
        }}
      }}
      out.push(`(子 ${{mod.header}}\\n${{dStrs.join("\\n")}}\\n)`);
    }}
    return out.join("\\n\\n");
  }}
  function cwTokSurface(src) {{
    const toks = [];
    let i = 0, n = src.length;
    while (i < n) {{
      const ch = src[i];
      if (ch === " " || ch === "\\t" || ch === "\\r" || ch === "\\n") {{ i++; continue; }}
      if (ch === ";") {{ while (i < n && src[i] !== "\\n") i++; continue; }}
      if (ch === "〔") {{
        const end = src.indexOf("〕", i + 1);
        if (end < 0) throw new Error("墙标 〔 未闭合");
        toks.push({{ k: "WALL", v: src.slice(i + 1, end) }});
        i = end + 1; continue;
      }}
      if (ch === "【") {{
        const end = src.indexOf("】", i + 1);
        if (end < 0) throw new Error("标签 【 未闭合");
        toks.push({{ k: "TAG", v: src.slice(i + 1, end) }});
        i = end + 1; continue;
      }}
      if (ch === "「") {{
        const end = src.indexOf("」", i + 1);
        if (end < 0) throw new Error("引号 「 未闭合");
        toks.push({{ k: "QUOTE", v: src.slice(i + 1, end) }});
        i = end + 1; continue;
      }}
      if (ch === "(" || ch === ")" || ch === "[" || ch === "]") {{
        toks.push({{ k: ch, v: ch }}); i++; continue;
      }}
      if (ch === ":" && src[i + 1] === "=") {{
        toks.push({{ k: "ASSIGN", v: ":=" }}); i += 2; continue;
      }}
      if (ch === ":") {{ toks.push({{ k: "COLON", v: ":" }}); i++; continue; }}
      if (ch === "·") {{ toks.push({{ k: "DOT", v: "·" }}); i++; continue; }}
      if (ch === "|") {{ toks.push({{ k: "PIPE", v: "|" }}); i++; continue; }}
      if (ch === '"') {{
        let j = i + 1, s = '"';
        while (j < n) {{
          const c = src[j]; s += c;
          if (c === "\\\\" && j + 1 < n) {{ s += src[j + 1]; j += 2; continue; }}
          if (c === '"') {{ j++; break; }}
          j++;
        }}
        if (s.length < 2 || s[s.length - 1] !== '"') throw new Error("未闭合字符串");
        toks.push({{ k: "STR", v: s }});
        i = j; continue;
      }}
      let j = i;
      while (j < n && !" \\t\\r\\n()[]〔〕【】「」:·|\\";".includes(src[j])) j++;
      if (j === i) {{ i++; continue; }}
      toks.push({{ k: "SYM", v: src.slice(i, j) }});
      i = j;
    }}
    return toks;
  }}
  function cwParseSurfaceModules(src) {{
    const toks = cwTokSurface(src);
    let p = 0;
    const peek = () => toks[p];
    const next = () => toks[p++];
    function readSexpr() {{
      const t = next();
      if (!t) throw new Error("表达式意外结束");
      if (t.k === "(" || t.k === "[") {{
        const close = t.k === "(" ? ")" : "]";
        const items = [];
        while (p < toks.length && toks[p].k !== close) items.push(readSexpr());
        if (p >= toks.length) throw new Error(`括号未闭合: ${{t.k}}`);
        p++;
        return {{ kind: t.k === "(" ? "list" : "bracket", items }};
      }}
      if (t.k === "STR") return {{ kind: "str", value: t.v }};
      if (t.k === "COLON") return {{ kind: "sym", value: ":" }};
      if (t.k === "PIPE") return {{ kind: "sym", value: "|" }};
      if (t.k === "ASSIGN") return {{ kind: "sym", value: ":=" }};
      return {{ kind: "sym", value: t.v }};
    }}
    function readBilingualSym() {{
      let s = next().v;
      while (peek() && peek().k === "PIPE") {{
        next();
        s += "|" + next().v;
      }}
      return s;
    }}
    const modules = [];
    while (p < toks.length) {{
      let isJingshuo = false;
      if (peek().k === "TAG" && peek().v === "标") {{ isJingshuo = true; next(); }}
      if (!peek() || peek().k !== "SYM" || peek().v !== "卷") {{
        throw new Error(`期望卷头 '卷'，实际: ${{peek() ? peek().v : "EOF"}}`);
      }}
      next();
      let header = "";
      if (peek().k === "QUOTE") {{
        header = next().v;
        if (peek() && peek().k === "DOT") {{
          next();
          header += "|" + readBilingualSym();
        }}
      }} else {{
        header = readBilingualSym();
      }}
      const decls = [];
      while (p < toks.length) {{
        if (peek().k === "SYM" && peek().v === "终") {{
          next();
          if (peek() && (peek().k === "QUOTE" || peek().k === "SYM")) next();
          break;
        }}
        if (isJingshuo && peek().k === "TAG" && peek().v === "标") {{
          next();
          while (p < toks.length && !(peek().k === "TAG" && peek().v === "说")) next();
          if (peek() && peek().k === "TAG" && peek().v === "说") next();
        }}
        if (peek().k === "SYM" && peek().v === "录") {{
          next();
          decls.push({{ kind: "raw", raw: readSexpr() }});
          continue;
        }}
        let vis = null;
        if (peek().k === "SYM" && (peek().v === "显透" || peek().v === "隐藏")) {{
          vis = next().v === "显透" ? "透" : "藏";
        }} else if (peek().k === "SYM" && peek().v === "立" && toks[p + 1] && ["体", "用", "律"].includes(toks[p + 1].v)) {{
          vis = next().v;
        }}
        const kwTok = next();
        if (!kwTok || !["体", "用", "律"].includes(kwTok.v)) {{
          throw new Error(`未知声明关键字: ${{kwTok ? kwTok.v : "EOF"}}`);
        }}
        const kw = kwTok.v;
        if (!vis) {{
          const vt = next();
          if (!vt || !CW_VIS_TAGS.has(vt.v)) throw new Error(`无效可见性标签: ${{vt ? vt.v : "EOF"}}`);
          vis = vt.v;
        }}
        const name = readBilingualSym();
        if (kw === "体") {{
          if (peek() && peek().k === "SYM" && peek().v === "归") next();
          const rec = readBilingualSym();
          const univ = (peek() && peek().k === "[") ? readSexpr() : null;
          const wt = next();
          if (!wt || wt.k !== "WALL" || !CW_WALL_TAGS.has(wt.v)) throw new Error("无效墙标");
          if (peek() && peek().k === "SYM" && peek().v === "设") next();
          const params = readSexpr();
          if (peek() && (peek().k === "COLON" || (peek().k === "SYM" && peek().v === "则"))) next();
          const ret = readSexpr();
          const ctors = [];
          while (peek() && peek().k === "SYM" && peek().v === "器") {{
            next();
            const cname = readBilingualSym();
            if (peek() && peek().k === "SYM" && peek().v === "设") next();
            const cparams = readSexpr();
            if (peek() && (peek().k === "COLON" || (peek().k === "SYM" && peek().v === "则"))) next();
            const cret = readSexpr();
            ctors.push({{ name: cname, params: cparams, ret: cret }});
          }}
          decls.push({{ kind: "inductive", vis, name, rec, univ, wall: wt.v, params, ret, ctors }});
        }} else {{
          const univ = (peek() && peek().k === "[") ? readSexpr() : null;
          const wt = next();
          if (!wt || wt.k !== "WALL" || !CW_WALL_TAGS.has(wt.v)) throw new Error("无效墙标");
          if (peek() && peek().k === "SYM" && peek().v === "设") next();
          const params = readSexpr();
          if (peek() && (peek().k === "COLON" || (peek().k === "SYM" && peek().v === "则"))) next();
          const ret = readSexpr();
          let body = null;
          if (peek() && (peek().k === "ASSIGN" || (peek().k === "SYM" && (peek().v === "为" || peek().v === "证以")) || (peek().k === "TAG" && peek().v === "证"))) {{
            next();
            body = readSexpr();
          }}
          decls.push({{ kind: kw === "用" ? "fn" : "law", vis, name, univ, wall: wt.v, params, ret, body }});
        }}
      }}
      modules.push({{ header, decls }});
    }}
    return {{ ok: true, modules }};
  }}
  function cwParseL3(src) {{
    const lines = src.split(/\\r?\\n/).map(s => s.trim()).filter(s => s && !s.startsWith(";"));
    if (!lines.length) return {{ ok: false, error: "L3 陈述为空" }};
    const hm = lines[0].match(/^境「([^」]+)」〔(理|验|愿|未|述)〕[：:]$/);
    if (!hm) return {{ ok: false, error: "L3 标题须匹配: 境「名称」〔理|验|愿|未|述〕：" }};
    const clauses = [];
    const meta = [];
    for (let i = 1; i < lines.length; i++) {{
      const lm = lines[i].match(/^([\\u4e00-\\u9fff])[：:]\\s*(.+)$/);
      if (!lm) return {{ ok: false, error: `第 ${{i + 1}} 行子句格式无效: ${{lines[i]}}` }};
      const k = lm[1], v = lm[2];
      if (CW_L3_CLAUSE_KEYS.has(k)) clauses.push({{ key: k, val: v }});
      else if (CW_L3_META_KEYS.has(k)) meta.push({{ key: k, val: v }});
      else return {{ ok: false, error: `未知 L3 子句键 '${{k}}'` }};
    }}
    return {{ ok: true, claim_id: hm[1], wall: hm[2], clauses, meta }};
  }}
  function cwFormatL3Style(ast, style) {{
    const lines = [];
    if (style === "sanwen") {{
      lines.push(`境「${{ast.claim_id}}」〔${{ast.wall}}〕：`);
      for (const c of ast.clauses) {{
        const lead = c.key === "设" ? "若设" : (c.key === "行" ? "而行" : (c.key === "则" ? "则得" : "故曰"));
        lines.push(`  ${{lead}}：${{c.val}}`);
      }}
      for (const m of ast.meta) lines.push(`  ${{m.key}}：${{m.val}}`);
    }} else if (style === "jingshuo") {{
      const keys = ast.clauses.map(c => c.key).join("·");
      lines.push(`【标】境「${{ast.claim_id}}」〔${{ast.wall}}〕（${{keys || "无子句"}}）`);
      for (const c of ast.clauses) lines.push(`【说】${{c.key}}：${{c.val}}`);
      for (const m of ast.meta) lines.push(`【注】${{m.key}}：${{m.val}}`);
    }} else {{
      lines.push(`境「${{ast.claim_id}}」〔${{ast.wall}}〕：`);
      for (const c of ast.clauses) lines.push(`${{c.key}}：${{c.val}}`);
      for (const m of ast.meta) lines.push(`${{m.key}}：${{m.val}}`);
    }}
    return lines.join("\\n");
  }}
  function cwCollectWarnings(kind, wallList, proseTexts, src) {{
    const warns = [];
    const hasLi = wallList.includes("理");
    if (wallList.includes("愿") && kind === "channel_a") {{
      warns.push({{ level: "red", tag: "WALL_SEP", msg: "含〔愿〕规范墙内容：严禁降格为〔理〕(S1) 定理，仅作分墙保留预览。" }});
    }}
    if (kind === "l3" && hasLi) {{
      for (const txt of proseTexts) {{
        for (const mk of CW_NORMATIVE_MARKERS) {{
          if (txt.includes(mk)) {{
            warns.push({{ level: "red", tag: "WALL_LEAK", msg: `〔理〕陈述内出现规范词「${{mk}}」，须迁至〔愿〕墙！` }});
          }}
        }}
        const r = resolveTextJs(txt);
        for (const tok of r.tokens) {{
          if (tok.kind === "SENSE" && tok.s && tok.s.stratum === "S3") {{
            warns.push({{ level: "red", tag: "WALL_LEAK", msg: `〔理〕陈述内含 S3 规范义项「${{tok.s.id}}」` }});
          }}
        }}
      }}
    }}
    if (kind === "l3") {{
      for (const txt of proseTexts) {{
        const r = resolveTextJs(txt);
        for (const tok of r.tokens) {{
          if (tok.kind === "AMBIGUOUS_OPEN_LOCUS") {{
            warns.push({{ level: "red", tag: "AMBIGUOUS_OPEN_LOCUS", msg: `裸危险字「${{tok.surface}}」未加「…」定界（${{tok.note}}）` }});
          }}
        }}
      }}
    }} else {{
      // Scan Channel A identifiers/body for bare unframed single-char hazard glyphs
      const stripped = src.replace(/「[^」]*」/g, "").replace(/"[^"]*"/g, "");
      const seenHaz = new Set();
      for (let i = 0; i < stripped.length; i++) {{
        const ch = stripped[i];
        if (!HAZARD_CHARS.has(ch) || seenHaz.has(ch)) continue;
        // Skip surface keywords bound explicitly in daoli-wen-skin
        if (CW_KW_MAP.has(ch)) continue;
        seenHaz.add(ch);
        warns.push({{ level: "yellow", tag: "HAZARD_GLYPH", msg: `文本含跨代混用敏感字「${{ch}}」，若作自由语词请用「…」定界。` }});
      }}
    }}
    return warns;
  }}

  let cwStyle = "mojing";
  let cwLastOutput = "";
  const cwPresetsEl = document.getElementById("cw-presets");
  const cwPresetNoteEl = document.getElementById("cw-preset-note");
  const cwInputEl = document.getElementById("cw-input");
  const cwOutputEl = document.getElementById("cw-output");
  const cwRtBadgeEl = document.getElementById("cw-rt-badge");
  const cwKwBadgeEl = document.getElementById("cw-kw-count-badge");
  const cwInputLabelEl = document.getElementById("cw-input-label");
  const cwInputWallsEl = document.getElementById("cw-input-walls");
  const cwOutputLabelEl = document.getElementById("cw-output-label");
  const cwOutputMetaEl = document.getElementById("cw-output-meta");
  const cwWarnsEl = document.getElementById("cw-warnings");
  const cwKeywordsEl = document.getElementById("cw-keywords");

  cwKwBadgeEl.textContent = `keywords: ${{CW_KW_LIST.length}}`;
  cwPresetsEl.innerHTML = `<span class="meta-line" style="margin:0 4px 0 0">真实预设:</span>` +
    CW_PRESETS.map(p => `<button type="button" class="chip-btn cw-preset-btn" data-pid="${{esc(p.id)}}">${{esc(p.label)}}</button>`).join("");

  function cwRenderKeywords(text) {{
    if (!CW_KW_LIST.length) {{
      cwKeywordsEl.innerHTML = `<span class="meta-line" style="margin:0">未加载 wen/crates/daoli-wen-skin-legacy/{{src/lexer.rs,notation/trunk.tsv}}（离线精简夹具模式）。</span>`;
      return;
    }}
    const found = [];
    const seen = new Set();
    for (const b of CW_KW_LIST) {{
      if (b.keyword && text.includes(b.keyword) && !seen.has(b.keyword)) {{
        seen.add(b.keyword);
        found.push(b);
      }}
    }}
    const head = `<span class="meta-line" style="margin:0 4px 0 0">命中绑定词元 (${{found.length}}/${{CW_KW_LIST.length}}):</span>`;
    cwKeywordsEl.innerHTML = head + found.slice(0, 32).map(b => {{
      const tip = `${{b.role}} | wall=${{b.wall || b.stratum}} | src=${{b.source || ""}} | ${{b.sense_id}} | ${{b.stratum}}/${{b.status}} | styles=${{(b.styles || []).join(",")}} | s1_ok=${{b.allowed_in_s1_proof}}`;
      const warnStyle = !b.allowed_in_s1_proof ? ` style="border-color:rgba(208,101,88,0.65)"` : "";
      return `<span class="cw-kw-chip" title="${{esc(tip)}}"${{warnStyle}}><span class="cw-kw-ch">${{esc(b.keyword)}}</span><span>${{esc(b.role)}}</span></span>`;
    }}).join("") + (found.length > 32 ? `<span class="meta-line" style="margin:0">…+${{found.length - 32}}</span>` : "");
  }}

  function cwSetBadge(text, cls) {{
    cwRtBadgeEl.className = "badge" + (cls ? " " + cls : "");
    cwRtBadgeEl.textContent = text;
  }}

  function runClassicalPreview() {{
    const src = cwInputEl.value;
    const trimmed = src.replace(/^\\s*(;[^\\n]*\\n\\s*)*/, "").trim();
    cwWarnsEl.innerHTML = "";
    cwInputWallsEl.innerHTML = "";
    cwOutputMetaEl.textContent = "";
    cwLastOutput = "";
    if (!trimmed) {{
      cwOutputEl.textContent = "";
      cwSetBadge("待输入", "");
      cwRenderKeywords("");
      return;
    }}
    try {{
      if (trimmed.startsWith("境「")) {{
        const ast = cwParseL3(trimmed);
        if (!ast.ok) throw new Error(ast.error);
        const formatted = cwFormatL3Style(ast, cwStyle);
        const prose = ast.clauses.map(c => c.val).concat(ast.meta.map(m => m.val));
        const warns = cwCollectWarnings("l3", [ast.wall], prose, trimmed);
        const previewJson = JSON.stringify({{
          kind: "l3_claim_preview",
          note: "仅前端结构预览；真实古典皮肤与门禁核验请运行 CARGO_BUILD_JOBS=2 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin-legacy --test classical_gates",
          claim_id: ast.claim_id,
          wall: ast.wall,
          clauses: ast.clauses,
          meta: ast.meta,
        }}, null, 2);
        cwInputLabelEl.textContent = "输入 · Channel B L3 陈述";
        cwOutputLabelEl.textContent = `三体排版预览 (${{cwStyle}}) + L3 结构预览`;
        cwInputWallsEl.innerHTML = `<span class="badge ${{esc(cwWallBadgeClass(ast.wall))}}">〔${{esc(ast.wall)}}〕</span>`;
        cwOutputMetaEl.textContent = `clauses=${{ast.clauses.length}} · meta=${{ast.meta.length}}`;
        cwOutputEl.textContent = formatted + "\\n\\n--- L3 AST 预览（非 .wenz / 非 WASM 判决）---\\n" + previewJson;
        cwLastOutput = formatted;
        cwSetBadge(warns.some(w => w.level === "red") ? "⚠ 存在预警" : "✓ L3 结构有效", warns.some(w => w.level === "red") ? "red" : "zero");
        cwWarnsEl.innerHTML = warns.map(w =>
          `<div class="edge-item" style="border-color:rgba(208,101,88,0.55)"><span class="badge ${{esc(w.level)}}">${{esc(w.tag)}}</span> ${{esc(w.msg)}}</div>`
        ).join("");
        cwRenderKeywords(src + "\\n" + formatted);
        return;
      }}
      if (trimmed.startsWith("(子 ") || trimmed.startsWith("(子\\n")) {{
        const parsed = cwParseWenzModules(trimmed);
        if (!parsed.ok) throw new Error(parsed.error);
        const surface = parsed.modules.map(m => cwFormatModuleStyle(m, cwStyle)).join("\\n\\n");
        const rtParsed = cwParseSurfaceModules(surface);
        const rtWenz = cwModulesToWenz(rtParsed.modules);
        const rtForms = cwParseSexprList(cwTokSexpr(rtWenz));
        let eq = rtForms.length === parsed.forms.length;
        for (let i = 0; eq && i < rtForms.length; i++) eq = cwSexprEq(parsed.forms[i], rtForms[i]);
        const walls = Array.from(new Set(parsed.modules.flatMap(m => m.decls.map(d => d.wall).filter(Boolean))));
        const warns = cwCollectWarnings("channel_a", walls, [], surface);
        cwInputLabelEl.textContent = "输入 · Channel A .wenz IR";
        cwOutputLabelEl.textContent = `输出 · ${{cwStyle}} 表面预览`;
        cwInputWallsEl.innerHTML = walls.map(w => `<span class="badge ${{esc(cwWallBadgeClass(w))}}">〔${{esc(w)}}〕</span>`).join("");
        cwOutputMetaEl.textContent = `${{surface.length}} chars · ${{parsed.modules.length}} module(s)`;
        cwOutputEl.textContent = surface;
        cwLastOutput = surface;
        cwSetBadge(eq ? "✓ 往返一致 (sexpr_eq)" : "⚠ 往返有差异", eq ? "zero" : "yellow");
        cwWarnsEl.innerHTML = warns.map(w =>
          `<div class="edge-item" style="border-color:rgba(217,167,74,0.55)"><span class="badge ${{esc(w.level)}}">${{esc(w.tag)}}</span> ${{esc(w.msg)}}</div>`
        ).join("");
        cwRenderKeywords(surface);
        return;
      }}
      // Classical surface -> .wenz S-expr preview
      const surfAst = cwParseSurfaceModules(trimmed);
      const wenzOut = cwModulesToWenz(surfAst.modules);
      const reparsed = cwParseWenzModules(wenzOut);
      if (!reparsed.ok) throw new Error(reparsed.error);
      const reSurf = reparsed.modules.map(m => cwFormatModuleStyle(m, cwStyle)).join("\\n\\n");
      const reAst = cwParseSurfaceModules(reSurf);
      const reWenz = cwModulesToWenz(reAst.modules);
      const f1 = cwParseSexprList(cwTokSexpr(wenzOut));
      const f2 = cwParseSexprList(cwTokSexpr(reWenz));
      let eq = f1.length === f2.length;
      for (let i = 0; eq && i < f1.length; i++) eq = cwSexprEq(f1[i], f2[i]);
      const walls = Array.from(new Set(surfAst.modules.flatMap(m => m.decls.map(d => d.wall).filter(Boolean))));
      const warns = cwCollectWarnings("channel_a", walls, [], trimmed);
      cwInputLabelEl.textContent = "输入 · 文言表面（自动识别三体）";
      cwOutputLabelEl.textContent = "输出 · .wenz S-expr 预览";
      cwInputWallsEl.innerHTML = walls.map(w => `<span class="badge ${{esc(cwWallBadgeClass(w))}}">〔${{esc(w)}}〕</span>`).join("");
      cwOutputMetaEl.textContent = `${{wenzOut.length}} chars · ${{surfAst.modules.length}} module(s)`;
      cwOutputEl.textContent = wenzOut;
      cwLastOutput = wenzOut;
      cwSetBadge(eq ? "✓ 往返一致 (sexpr_eq)" : "⚠ 往返有差异", eq ? "zero" : "yellow");
      cwWarnsEl.innerHTML = warns.map(w =>
        `<div class="edge-item" style="border-color:rgba(217,167,74,0.55)"><span class="badge ${{esc(w.level)}}">${{esc(w.tag)}}</span> ${{esc(w.msg)}}</div>`
      ).join("");
      cwRenderKeywords(trimmed);
    }} catch (err) {{
      cwOutputEl.textContent = "解析错误：" + String(err && err.message ? err.message : err);
      cwSetBadge("✗ 解析失败", "red");
      cwRenderKeywords(src);
    }}
  }}

  document.querySelectorAll(".cw-style-btn").forEach(btn => {{
    btn.addEventListener("click", () => {{
      cwStyle = btn.getAttribute("data-style") || "mojing";
      document.querySelectorAll(".cw-style-btn").forEach(b => b.classList.toggle("active", b === btn));
      runClassicalPreview();
    }});
  }});
  cwPresetsEl.querySelectorAll(".cw-preset-btn").forEach(btn => {{
    btn.addEventListener("click", () => {{
      const pid = btn.getAttribute("data-pid");
      const preset = CW_PRESETS.find(p => p.id === pid);
      if (!preset) return;
      cwInputEl.value = preset.wenz;
      cwPresetNoteEl.textContent = `来源：${{preset.source_ref}} — ${{preset.note}}`;
      runClassicalPreview();
    }});
  }});
  document.getElementById("cw-swap-btn").addEventListener("click", () => {{
    if (!cwLastOutput) return;
    cwInputEl.value = cwLastOutput;
    runClassicalPreview();
  }});
  cwInputEl.addEventListener("input", runClassicalPreview);
  if (CW_PRESETS.length) {{
    cwInputEl.value = CW_PRESETS[0].wenz;
    cwPresetNoteEl.textContent = `来源：${{CW_PRESETS[0].source_ref}} — ${{CW_PRESETS[0].note}}`;
    runClassicalPreview();
  }}

  // ---- Tab 7: L3 Laws & L4 Lowering Contracts ----
  function renderLaws() {{
    const q = document.getElementById("l-search").value.trim().toLowerCase();
    const kindFilter = document.getElementById("l-kind").value;
    const lawList = (DATA.laws || []).filter(lw => {{
      if (kindFilter !== "ALL" && lw.kind !== kindFilter) return false;
      if (q) {{
        const slots = lw.slots || {{}};
        const hay = [
          lw.id, lw.dynamic_id, lw.kind, lw.title, lw.text, lw.note,
          slots.premises || "", slots.mechanism || "", slots.conclusion || "",
          lw.instantiation_of || "", lw.domain_witness || "",
          ...(lw.sense_ids || []), ...(lw.compound_forms || []), ...(lw.lean_anchors || [])
        ].join(" ").toLowerCase();
        if (!hay.includes(q)) return false;
      }}
      return true;
    }});
    const ctList = (DATA.lowering_contracts || []).filter(ct => {{
      if (kindFilter !== "ALL" && ct.layer !== kindFilter) return false;
      if (q) {{
        const hay = [
          ct.id, ct.dynamic_id, ct.layer, ct.title, ct.rationale,
          ...(ct.lowering_of || []), ...(ct.invariants || []), ...(ct.lean_anchors || [])
        ].join(" ").toLowerCase();
        if (!hay.includes(q)) return false;
      }}
      return true;
    }});
    document.getElementById("l-count").textContent = `L3 律句 ${{lawList.length}} · L4 执核 ${{ctList.length}}`;

    const lawEl = document.getElementById("law-grid");
    lawEl.innerHTML = lawList.length ? lawList.map(lw => {{
      const slots = lw.slots || {{}};
      const kindCls = lw.kind === "wall_law" ? "red" : (lw.kind === "instance_binding" ? "yellow" : "layer-l3");
      const instHtml = (lw.instantiation_of || lw.domain_witness) ? `<div class="edge-item" style="margin-top:6px">
        ${{lw.instantiation_of ? `<span class="meta-line" style="margin:0 4px 0 0">实例化母律:</span><button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(lw.instantiation_of)}}">${{esc(lw.instantiation_of)}}</button>` : ""}}
        ${{lw.domain_witness ? `<div class="meta-line" style="margin:3px 0 0">域见证: ${{esc(lw.domain_witness)}}</div>` : ""}}
      </div>` : "";
      const senseChips = (lw.sense_ids || []).map(sid => {{
        const ch = SENSE_TO_CHAR.get(sid) || "";
        return ch ? `<button type="button" class="chip-btn char-jump" data-char="${{esc(ch)}}">${{esc(sid)}}</button>`
                  : `<span class="badge">${{esc(sid)}}</span>`;
      }}).join("");
      const compChips = (lw.compound_forms || []).map(cf =>
        `<button type="button" class="chip-btn comp-jump" data-comp="${{esc(cf)}}">${{esc(cf)}}</button>`
      ).join("");
      const anchors = (lw.lean_anchors || []).map(a => `<div class="edge-item"><code>${{esc(a)}}</code></div>`).join("");
      return `<div class="atlas-card">
        <h3><span>${{esc(lw.title)}}</span><span><span class="badge ${{kindCls}}">${{esc(lw.kind)}}</span><span class="badge">${{esc(lw.id)}}</span></span></h3>
        <div style="margin-bottom:4px"><button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(lw.dynamic_id)}}">${{esc(lw.dynamic_id)}}</button></div>
        <div class="specimen-text">${{esc(lw.text)}}</div>
        <div class="slot-chain">
          <div class="slot-pill"><b>前提</b>${{esc(slots.premises || "—")}}</div>
          <span class="slot-arrow">→</span>
          <div class="slot-pill"><b>机制</b>${{esc(slots.mechanism || "—")}}</div>
          <span class="slot-arrow">→</span>
          <div class="slot-pill"><b>结论</b>${{esc(slots.conclusion || "—")}}</div>
        </div>
        ${{instHtml}}
        <div style="margin-top:6px">${{esc(lw.note)}}</div>
        ${{senseChips ? `<div style="margin-top:6px">${{senseChips}}</div>` : ""}}
        ${{compChips ? `<div style="margin-top:4px">${{compChips}}</div>` : ""}}
        ${{anchors ? `<div class="section-title" style="margin-top:10px">Lean 锚点 (${{lw.lean_anchors.length}})</div>${{anchors}}` : ""}}
      </div>`;
    }}).join("") : `<div class="empty-state">暂无匹配 L3 律句（当前收录 ${{(DATA.laws || []).length}} 条）。</div>`;

    const ctEl = document.getElementById("contract-grid");
    ctEl.innerHTML = ctList.length ? ctList.map(ct => {{
      const lofChips = (ct.lowering_of || []).map(did =>
        `<button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(did)}}">${{esc(did)}}</button>`
      ).join("");
      const invHtml = (ct.invariants || []).map(iv => `<li>${{esc(iv)}}</li>`).join("");
      const anchors = (ct.lean_anchors || []).map(a => `<div class="edge-item"><code>${{esc(a)}}</code></div>`).join("");
      return `<div class="atlas-card">
        <h3><span>${{esc(ct.title)}}</span><span><span class="badge layer-l4">${{esc(ct.layer)}}</span><span class="badge">${{esc(ct.id)}}</span></span></h3>
        <div style="margin-bottom:6px">
          <button type="button" class="chip-btn dyn-jump" data-dyn="${{esc(ct.dynamic_id)}}">${{esc(ct.dynamic_id)}}</button>
          <span class="badge yellow">no_classical_glyph_by_design</span>
        </div>
        <div class="meta-line" style="margin:0 0 4px">lowering_of:</div>
        <div style="margin-bottom:6px">${{lofChips}}</div>
        <div class="section-title" style="margin-top:8px">不变量 (Invariants)</div>
        <ul class="invariant-list">${{invHtml}}</ul>
        <div style="margin-top:6px">${{esc(ct.rationale)}}</div>
        ${{anchors ? `<div class="section-title" style="margin-top:10px">Lean 锚点 (${{ct.lean_anchors.length}})</div>${{anchors}}` : ""}}
      </div>`;
    }}).join("") : `<div class="empty-state">暂无匹配 L4 执核契约（当前收录 ${{(DATA.lowering_contracts || []).length}} 条）。</div>`;

    bindJumps(lawEl);
    bindJumps(ctEl);
  }}
  ["l-search", "l-kind"].forEach(id => {{
    document.getElementById(id).addEventListener("input", renderLaws);
    document.getElementById(id).addEventListener("change", renderLaws);
  }});

  renderRankChips();
  renderGlyphList();
  renderGlyphDetail();
  renderDynList();
  renderDynDetail();
  renderPolyphony();
  renderHazards();
  renderCompounds();
  renderLaws();
  runResolver();
}})();
</script>
</body>
</html>
"""


def render_components(res: dict[str, Any]) -> str:
    """Render every component group: what maps, what was considered and left out, and the rest."""
    lines = ["# 部件索引", "",
             "由 `components.json` 与图谱生成，勿手改。每个对应落在字的某个义项上，不落在拆下来的部件上。", ""]
    for g in res["components"]:
        rows = component_rows(res, g)
        main = [r for r in rows if "same_as" not in r]
        mapped = [r for r in main if r["mappings"]]
        lines += [f"## {g['component']}", "", g["scope"], "", g["note"], "",
                  f"共 {len(rows)} 字：{len(rows) - len(main)} 个是异体或繁体，其余 {len(main)} 字里 "
                  f"{len(mapped)} 字有对应。", "",
                  "### 有对应", "", "| 字 | 余下 | 义项 | 契合 | Lean 声明 | 说明 |", "|---|---|---|---|---|---|"]
        for r in mapped:
            for m in r["mappings"]:
                names = "<br>".join(f"`{a.removeprefix('Dao.')}`" for a in m.get("lean_anchors", []))
                lines.append(f"| {r['char']} | {r['rest']} | `{m['sense_id']}` | `{m['fit']}` | "
                             f"{names or '仅到 ' + m['dynamic_id']} | {m['note'].replace('|', chr(92) + '|')} |")
        chars = {r["char"] for r in mapped}
        edges = [e for e in res["inter_edges"] if "lean_anchors" in e
                 and chars & {res["sense_to_char"].get(e["from"]), res["sense_to_char"].get(e["to"])}]
        if edges:
            lines += ["", "### 字与字之间，由定理分开或接起", "", "| 从 | 到 | 关系 | Lean 声明 | 说明 |", "|---|---|---|---|---|"]
            for e in edges:
                names = "<br>".join(f"`{a.removeprefix('Dao.')}`" for a in e["lean_anchors"])
                lines.append(f"| `{e['from']}` | `{e['to']}` | `{e['type']}` | {names} | {e['note'].replace('|', chr(92) + '|')} |")
        why = [r for r in main if not r["mappings"] and "why_unmapped" in r]
        if why:
            lines += ["", "### 想过，没有给对应", ""] + [f"- {r['char']}（{r['rest']}）：{r['why_unmapped']}" for r in why]
        left = [r for r in main if not r["mappings"] and "why_unmapped" not in r]
        lines += ["", "### 没找到对应", "", "、".join(f"{r['char']}→{r['rest']}" for r in left) or "无"]
        same = [r for r in rows if "same_as" in r]
        if same:
            lines += ["", "### 异体与繁体", "", "、".join(f"{r['char']}（{r['rest']}）＝{r['same_as']}" for r in same)]
        lines.append("")
    return "\n".join(lines)


def render_bases(res: dict[str, Any]) -> str:
    """Render the basic characters: senses, how each word is read, and what Lean proves between them."""
    b = res["bases"]
    cell = lambda t: t.replace("|", chr(92) + "|").replace("\n", " ")
    lines = ["# 基本字", "", "由 `bases.json` 生成，勿手改。", "", b["note"], ""]
    if b["relations"]:
        lines += ["## 字与字之间，已证的关系", "", "| 字 | 说什么 | 要什么前提 | Lean 声明 |", "|---|---|---|---|"]
        for r in b["relations"]:
            names = "<br>".join(f"`{a.removeprefix('Dao.')}`" for a in r["lean_anchors"])
            lines.append(f"| {'、'.join(r['chars'])} | {cell(r['says'])} | {cell(r['needs'])} | {names} |")
        lines.append("")
    if b["gaps"]:
        lines += ["没有找到的：", ""] + [f"- {g}" for g in b["gaps"]] + [""]
    for c in b["characters"]:
        n = Counter(w["verdict"] for w in c["words"])
        lines += [f"## {c['char']}", "", "| 意思 | 说什么 | 没说什么 |", "|---|---|---|"]
        lines += [f"| {s['id']} | {cell(s['says'])} | {cell(s['unsaid'])} |" for s in c["senses"]]
        lines += ["", f"{len(c['words'])} 个词：" + "，".join(f"{v} {n[v]}" for v in WORD_VERDICTS) + "。", "",
                  "| 词 | 用哪个意思 | 另一个字说什么 | 怎么接 | 另添了什么 | 推不推得出 | 今天的意思 |",
                  "|---|---|---|---|---|---|---|"]
        lines += ["| " + " | ".join(cell(w[k]) for k in ("form", "sense", "partner", "join", "adds", "verdict", "meaning"))
                  + " |" for w in c["words"]]
        lines.append("")
    return "\n".join(lines)


def render_expectation(res: dict[str, Any]) -> str:
    """Render the words that weigh what was expected against what is so, and how they are related."""
    e = res["expectation"]
    cell = lambda t: t.replace("|", chr(92) + "|").replace("\n", " ")
    row = lambda *cells: "| " + " | ".join(map(cell, cells)) + " |"
    lines = ["# 料与此：岂、果、竟、虽、微这一类字", "", "由 `expectation.json` 生成，勿手改。", "", e["note"], "",
             "## 要哪几样", "", "| 名 | 是什么 |", "|---|---|", *(row(x["name"], x["says"]) for x in e["parts"]), "",
             "## 字", "", "考试一栏是「两位标注者都合预测的句数／算分的句数」，两次的格子不同，不能相比。", "",
             "| 字 | 做什么 | 说什么 | 对不上时 | 在证明里 | 没包括什么 | 第一次 | 第二次 |", "|---|---|---|---|---|---|---|---|"]
    lines += [row(w["char"], w["group"], w["says"], w["yields"], w["in_proof"], w["limits"], w["trial1"], w["trial2"])
              for w in e["words"]]
    for status in RELATION_STATUSES:
        lines += ["", f"## 关系：{status}", "", "| 字 | 说什么 | 要什么前提，或为什么 | 原句 | 律 |", "|---|---|---|---|---|"]
        for r in (r for r in e["relations"] if r["status"] == status):
            laws = "<br>".join(f"`{a.partition('#')[2]}`" for a in r["wen_anchors"]) or "无"
            lines.append(row("、".join(r["chars"]), r["says"], r["needs"], r["sentence"], laws))
    lines += ["", "## 拆不拆得开", "", "| 词 | 拆法 | 说什么 | 判断 |", "|---|---|---|---|",
              *(row(c["form"], c["parts"], c["says"], c["verdict"]) for c in e["compounds"]), "",
              "## 放不进来的字", "", *(f"- **{m['char']}**：{m['why']}" for m in e["misfits"]), "",
              "## 还没有解决的", "", *(f"- {g}" for g in e["gaps"]), ""]
    return "\n".join(lines)


def write_views(atlas_root: Path, res: dict[str, Any]) -> list[Path]:
    views_dir = atlas_root / "views"
    views_dir.mkdir(parents=True, exist_ok=True)
    cov_path = views_dir / "coverage_report.md"
    col_path = views_dir / "collision_matrix.md"
    html_path = views_dir / "atlas_explorer.html"
    cov_path.write_text(render_coverage_report(res), encoding="utf-8")
    col_path.write_text(render_collision_matrix(res), encoding="utf-8")
    html_path.write_text(render_html_explorer(res), encoding="utf-8")
    written = [cov_path, col_path, html_path]
    if res["components"]:
        comp_path = views_dir / "components.md"
        comp_path.write_text(render_components(res), encoding="utf-8")
        written.append(comp_path)
    if res["bases"]["characters"]:
        bases_path = views_dir / "bases.md"
        bases_path.write_text(render_bases(res), encoding="utf-8")
        written.append(bases_path)
    if res["expectation"]["words"]:
        expectation_path = views_dir / "expectation.md"
        expectation_path.write_text(render_expectation(res), encoding="utf-8")
        written.append(expectation_path)
    return written


# ---------------------------------------------------------------------------
# Query
# ---------------------------------------------------------------------------

def _anchor_tail(entry: dict[str, Any]) -> str:
    names = entry.get("lean_anchors")
    return f" ⟦{', '.join(names)}⟧" if names else ""


def component_rows(res: dict[str, Any], group: dict[str, Any]) -> list[dict[str, Any]]:
    """Join one component group with the glyph entries. A variant form follows its main form."""
    rows = []
    for m in group["members"]:
        ch = m["char"] if m["char"] in res["glyphs"] else m.get("same_as", m["char"])
        senses = [s["id"] for s in res["glyphs"].get(ch, {}).get("senses", [])]
        mappings = [x for sid in senses for x in res["s2d_by_sense"].get(sid, [])]
        row = {**m, "component": group["component"], "in_atlas": bool(senses), "mappings": mappings}
        if senses and not mappings:  # the glyph entry itself says why
            row["why_unmapped"] = res["glyphs"][ch]["atlas_position"]
        rows.append(row)
    return rows


def query_anchor(res: dict[str, Any], name: str) -> dict[str, Any]:
    """Find what points at a Lean declaration, given its full name or its last parts."""
    def hit(a: str) -> bool:
        return a == name or a.endswith("." + name)

    short = re.compile(r"(?<![A-Za-z0-9_.'])(?:[A-Za-z0-9_']+\.)*" + re.escape(name.split(".")[-1])
                       + r"(?![A-Za-z0-9_'])")
    exact = [m for m in res["s2d_mappings"] if any(map(hit, m.get("lean_anchors", [])))]
    dynamics = [did for did, d in sorted(res["dynamics_by_id"].items()) if any(map(hit, d["lean_anchors"]))]
    return {
        "anchor": name,
        "mappings": exact,
        "inter_edges": [e for e in res["inter_edges"] if any(map(hit, e.get("lean_anchors", [])))],
        "compounds": [c for c in res["compounds"] if any(map(hit, c.get("lean_anchors", [])))],
        "base_relations": [r for r in res["bases"]["relations"] if any(map(hit, r["lean_anchors"]))],
        "dynamics": dynamics,
        # A note can name a declaration in order to warn against it, so these are not correspondences.
        "named_in_notes": [m for m in res["s2d_mappings"] if m not in exact and short.search(m["note"])],
    }


def query_atlas(res: dict[str, Any], args: argparse.Namespace) -> dict[str, Any]:
    senses_out: list[dict[str, Any]] = []
    dyns_out: list[dict[str, Any]] = []
    hazards_out: list[dict[str, Any]] = []

    if args.hazards:
        hazards_out = [e for e in res["intra_edges"] if e.get("type") == "conflation_hazard"]

    if args.dynamic or args.module:
        for did in sorted(res["dynamics_by_id"].keys()):
            d = res["dynamics_by_id"][did]
            if args.dynamic and did != args.dynamic:
                continue
            if args.module and args.module not in d["modules"]:
                continue
            dyns_out.append({
                "dynamic": d,
                "module_caveats": {m: res["stats"]["module_caveats"][m] for m in d["modules"]
                                   if m in res["stats"]["module_caveats"]},
                "mapped_senses": res["s2d_by_dynamic"].get(did, []),
            })

    if any([args.char, args.pinyin, args.era, args.stratum]):
        for sid in sorted(res["senses_by_id"].keys()):
            s = res["senses_by_id"][sid]
            ch = res["sense_to_char"][sid]
            if args.char and ch != args.char:
                continue
            if args.pinyin and s["reading"] != args.pinyin:
                continue
            if args.era and s["era"] != args.era:
                continue
            if args.stratum and s["stratum"] != args.stratum:
                continue
            intra = [e for e in res["intra_edges"] if e.get("from") == sid or e.get("to") == sid]
            inter = [e for e in res["inter_edges"] if e.get("from") in (sid, ch) or e.get("to") in (sid, ch)]
            senses_out.append({
                "char": ch,
                "sense": s,
                "mappings": res["s2d_by_sense"].get(sid, []),
                "intra_edges": intra,
                "inter_edges": inter,
            })

    out: dict[str, Any] = {
        "senses": senses_out,
        "dynamics": dyns_out,
        "hazards": hazards_out,
    }
    component, rest, anchor = (getattr(args, k, None) for k in ("component", "rest", "anchor"))
    if component or rest:
        out["components"] = [
            r for g in res["components"]
            if not component or component in (g["component"], *g["aliases"])
            for r in component_rows(res, g)
            if not rest or r["rest"] == rest
        ]
    if anchor:
        out["anchor"] = query_anchor(res, anchor)
    if char := getattr(args, "expectation", None):  # one word that weighs what was expected against what is so
        e = res["expectation"]
        out["expectation"] = [
            *(w for w in e["words"] if w["char"] == char), *(r for r in e["relations"] if char in r["chars"]),
            *(c for c in e["compounds"] if char in c["form"]), *(m for m in e["misfits"] if m["char"] == char)]
    if base := getattr(args, "base", None):  # one basic character, or one word built on it
        out["bases"] = [
            {**c, "words": [w for w in c["words"] if base in (c["char"], w["form"], w["form"][:2])],
             "relations": [r for r in res["bases"]["relations"] if c["char"] in r["chars"]]}
            for c in res["bases"]["characters"] if base == c["char"] or any(base in (w["form"], w["form"][:2]) for w in c["words"])
        ]
    return out


# ---------------------------------------------------------------------------
# CLI entry point
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="atlas_tool", description="Wen Glyph-Sense-Dynamic Atlas CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    def add_common(p: argparse.ArgumentParser) -> None:
        p.add_argument("--root", type=Path, default=default_atlas_root(), help="Path to wen/atlas/")
        p.add_argument("--formal-root", type=Path, default=None, help="Path to formal/Dao/")
        p.add_argument("--include-shards", action="store_true", help="Also load edges/shard_*.json")

    p_val = sub.add_parser("validate", help="Validate atlas schemas, refs, Lean anchors, Four-Wall gate, and collisions")
    add_common(p_val)
    p_val.add_argument("--strict-topology", action="store_true", help="Enforce zero island glyphs, sense-id inter_glyph endpoints, H0 coverage, and specimen/law char purity")
    p_val.add_argument("--require-full-4layer", action="store_true", help="Fail if any dynamic is unrepresented across L1_primitive / L2_combinator / L3_law / L4_contract")
    p_val.add_argument("--json", action="store_true", help="Output JSON summary")

    p_st = sub.add_parser("stats", help="Print atlas statistics")
    add_common(p_st)
    p_st.add_argument("--json", action="store_true", help="Output JSON")

    p_q = sub.add_parser("query", help="Query glyphs, senses, dynamics, modules, or hazards")
    add_common(p_q)
    p_q.add_argument("--char", default=None)
    p_q.add_argument("--pinyin", default=None)
    p_q.add_argument("--era", choices=ERAS, default=None)
    p_q.add_argument("--stratum", choices=STRATA, default=None)
    p_q.add_argument("--dynamic", default=None)
    p_q.add_argument("--module", default=None)
    p_q.add_argument("--component", default=None, help="List characters that share a component, e.g. 辶")
    p_q.add_argument("--rest", default=None, help="List characters by what is left without the component, e.g. 失")
    p_q.add_argument("--anchor", default=None, help="Find words and word relations from a Lean name, e.g. Unfolding.Reach")
    p_q.add_argument("--expectation", default=None, help="Read a word that weighs what was expected against what is so, e.g. 岂")
    p_q.add_argument("--base", default=None, help="Read a basic character, e.g. 失, or a word built on one, e.g. 失明")
    p_q.add_argument("--hazards", action="store_true")
    p_q.add_argument("--json", action="store_true")

    p_ren = sub.add_parser("render", help="Render coverage_report.md, collision_matrix.md, and atlas_explorer.html")
    add_common(p_ren)

    p_res = sub.add_parser("resolve", help="Delegate to resolve_wen.py for contextual Classical Chinese resolution")
    p_res.add_argument("--root", type=Path, default=default_atlas_root(), help="Path to wen/atlas/")
    p_res.add_argument("--include-shards", action="store_true", help="Also load laws_shard_*.json")
    res_grp = p_res.add_mutually_exclusive_group(required=True)
    res_grp.add_argument("--text", help="Classical Chinese text to resolve")
    res_grp.add_argument("--check-specimens", action="store_true", help="Resolve and verify all SPEC-* specimens")
    res_grp.add_argument("--check-laws", action="store_true", help="Resolve and verify all L3 law text and slot fields")
    p_res.add_argument("--json", action="store_true", help="Output JSON")

    args = parser.parse_args(argv)
    atlas_root: Path = args.root.resolve()
    formal_root: Path = args.formal_root.resolve() if getattr(args, "formal_root", None) else default_formal_root(atlas_root)

    if args.cmd == "resolve":
        import resolve_wen  # type: ignore[import-not-found]
        r_argv: list[str] = ["--root", str(atlas_root)]
        if args.include_shards:
            r_argv.append("--include-shards")
        if args.check_specimens:
            r_argv.append("--check-specimens")
        elif args.check_laws:
            r_argv.append("--check-laws")
        else:
            r_argv.extend(["--text", args.text])
        if args.json:
            r_argv.append("--json")
        return resolve_wen.main(r_argv)

    res = validate_atlas(
        atlas_root,
        formal_root,
        include_shards=args.include_shards,
        strict_topology=getattr(args, "strict_topology", False),
        require_full_4layer=getattr(args, "require_full_4layer", False),
    )

    if args.cmd == "validate":
        if args.json:
            print(json.dumps({"ok": res["ok"], "errors": res["errors"], "warnings": res["warnings"], "stats": res["stats"]}, ensure_ascii=False, indent=2))
        else:
            st = res["stats"]
            status = "PASS" if res["ok"] else "FAIL"
            print(
                f"atlas validate: {status} | "
                f"modules={st['covered_leaf_modules']}/{st['live_leaf_modules']} reexports={len(st['reexport_modules'])} "
                f"dynamics={st['dynamics']} anchors={st['anchors_verified']}/{st['anchors_checked']} "
                f"glyphs={st['glyphs']} senses={st['senses']} "
                f"pairs(G/Y/R)={st['pairs_green']}/{st['pairs_yellow']}/{st['pairs_red']}"
            )
            for err in res["errors"]:
                print(f"ERROR: {err}", file=sys.stderr)
        return 0 if res["ok"] else 1

    if args.cmd == "stats":
        if args.json:
            print(json.dumps(res["stats"], ensure_ascii=False, indent=2))
        else:
            st = res["stats"]
            print(f"Leaf modules covered: {st['covered_leaf_modules']}/{st['live_leaf_modules']}")
            print(f"Quarantined leaf modules included: {st['quarantined_leaf_modules']}")
            print("Import-only modules: " + (", ".join(st["reexport_modules"]) or "none"))
            print(f"Dynamics: {st['dynamics']} (by rank: {st['dynamics_by_rank']})")
            print(f"Mapped dynamics: {st['mapped_dynamics']} | unmapped_yet: {st['unmapped_dynamics']}")
            print(
                f"L1+L2 lexical precision: {st['combined_exact_dynamics']}/{st['dynamics']} total "
                f"({st['combined_exact_non_wasm']}/{st['non_wasm_dynamics']} non-Wasm) "
                f"[exact_primitive={st['exact_primitive_dynamics']}, exact_combinator={st['exact_combinator_dynamics']}]"
            )
            print(
                f"4-layer architectural coverage: {st['arch_layers']} | "
                f"laws={st['laws']} lowering_contracts={st['lowering_contracts']} "
                f"unrepresented={st['unrepresented_dynamics']}"
            )
            print(
                f"Dynamic relations: {st['dynamic_relations']} edges | "
                f"isolated={st['isolated_dynamics']} | by_type={st['dynamic_relations_by_type']}"
            )
            print(f"Lean anchors verified: {st['anchors_verified']}/{st['anchors_checked']}")
            print(f"Glyphs: {st['glyphs']} | Senses: {st['senses']}")
            print(f"Edges: intra={st['intra_edges']} inter={st['inter_edges']} s2d={st['sense_to_dynamic']} hazards={st['hazards']}")
            print(f"Shifts: shift_derives={st['shift_derives_edges']} vs shifts_allowed(non-none)={st['shifts_allowed_non_none']}")
            print(
                f"Inter degree: 0-deg={st['inter_degree_0']} 1-deg={st['inter_degree_1']} "
                f"2+-deg={st['inter_degree_2plus']} bare_endpoints={st['inter_bare_endpoints']}"
            )
            print(f"H0 coverage: with_h0={st['h0_with']} exempt={st['h0_exempt']} missing_h0={st['h0_missing']}")
            print(f"Specimen missing CJK chars: {len(st['specimen_missing_chars'])}")
            print(f"Compounds: {st['compounds']} | Specimens: {st['specimens']}")
            print(f"Pairs: GREEN={st['pairs_green']} YELLOW={st['pairs_yellow']} RED={st['pairs_red']}")
        return 0 if res["ok"] else 1

    if args.cmd == "query":
        if not res["ok"]:
            for err in res["errors"]:
                print(f"WARN/ERR: {err}", file=sys.stderr)
        qres = query_atlas(res, args)
        if args.json:
            print(json.dumps(qres, ensure_ascii=False, indent=2))
        else:
            for item in qres["senses"]:
                s = item["sense"]
                print(f"[{item['char']}] {s['id']} ({s['slot']}, {s['stratum']}, {s['status']}): {s['gloss']}")
                for m in item["mappings"]:
                    print(f"  -> {m['dynamic_id']} ({m['fit']}): {m['note']}{_anchor_tail(m)}")
                for e in item["intra_edges"]:
                    print(f"  ~intra[{e['type']}] {e['from']} -> {e['to']}: {e['note']}")
                for e in item["inter_edges"]:
                    print(f"  ~inter[{e['type']}] {e['from']} -> {e['to']}: {e['note']}{_anchor_tail(e)}")
            for item in qres["dynamics"]:
                d = item["dynamic"]
                print(f"[{d['id']}] {d['title']} ({d['rank']}, {d['family']}, {d['axiom_tier']})")
                print(f"  modules: {', '.join(d['modules'])}")
                for m, tags in item["module_caveats"].items():
                    print(f"  {m} [{', '.join(tags)}]")
                print(f"  anchors: {', '.join(d['lean_anchors'])}")
                for m in item["mapped_senses"]:
                    print(f"  <- {m['sense_id']} ({m['fit']}): {m['note']}")
            for e in qres["hazards"]:
                print(f"[HAZARD] {e['from']} <-> {e['to']} ({e.get('hazard_kind', '-') }): {e['note']}")
            for r in qres.get("components", []):
                same = f" = {r['same_as']}" if "same_as" in r else ""
                if r["mappings"]:
                    for m in r["mappings"]:
                        print(f"{r['char']}{same} [{r['component']}+{r['rest']}] {m['sense_id']} -> "
                              f"{m['dynamic_id']} ({m['fit']}): {m['note']}{_anchor_tail(m)}")
                else:
                    print(f"{r['char']}{same} [{r['component']}+{r['rest']}] "
                          + r.get("why_unmapped", "no mapping"))
            for c in qres.get("bases", []):
                if args.base == c["char"]:
                    for x in c["senses"]:
                        print(f"{x['id']}: {x['says']} （没说：{x['unsaid']}）")
                    for r in c["relations"]:
                        print(f"  {'·'.join(r['chars'])}: {r['says']} ⟦{', '.join(r['lean_anchors'])}⟧")
                for w in c["words"]:
                    print(f"  {w['form']} [{w['sense']} · {w['join']} · {w['verdict']}] {w['meaning']}"
                          + (f" 另添：{w['adds']}" if w["adds"] != "无" else ""))
            for x in qres.get("expectation", []):
                if "group" in x:
                    print(f"{x['char']} [{x['group']}] {x['says']} 对不上时：{x['yields']} 在证明里：{x['in_proof']} 没包括：{x['limits']}")
                elif "status" in x:
                    print(f"  [{x['status']}] {'·'.join(x['chars'])}: {x['says']} （{x['needs']}） {x['sentence']}"
                          + (f" ⟦{', '.join(x['wen_anchors'])}⟧" if x["wen_anchors"] else ""))
                else:
                    print(f"  {x.get('form', x.get('char'))}: {x.get('says', x.get('why'))}")
            if found := qres.get("anchor"):
                for m in found["mappings"]:
                    print(f"{m['sense_id']} -> {m['dynamic_id']} ({m['fit']}): {m['note']}{_anchor_tail(m)}")
                for e in found["inter_edges"]:
                    print(f"{e['from']} ~[{e['type']}] {e['to']}: {e['note']}{_anchor_tail(e)}")
                for c in found["compounds"]:
                    print(f"{c['form']} -> {', '.join(c['dynamic_ids'])} ({c.get('fit', '-')}): {c['meaning']}{_anchor_tail(c)}")
                for r in found["base_relations"]:
                    print(f"{'·'.join(r['chars'])}: {r['says']}{_anchor_tail(r)}")
                if found["dynamics"]:
                    print(f"listed under: {', '.join(found['dynamics'])}")
                for m in found["named_in_notes"]:
                    print(f"named in a note only: {m['sense_id']} -> {m['dynamic_id']} ({m['fit']}): {m['note']}")
            if not any(qres[k] for k in ("senses", "dynamics", "hazards")) and not qres.get("components") \
                    and not qres.get("bases") and not qres.get("expectation") \
                    and not any(v for k, v in qres.get("anchor", {}).items() if k != "anchor"):
                print("No matching entries.")
        return 0

    if args.cmd == "render":
        if not res["ok"]:
            for err in res["errors"]:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        written = write_views(atlas_root, res)
        for p in written:
            print(f"wrote {p}")
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
