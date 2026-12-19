# 文 · 字义理势图谱 (`wen/atlas/`)

A Git-native, mechanically verified, offline-browsable **Glyph–Sense–Dynamic Atlas** mapping Classical Chinese characters (with polyphony, positional shifts, `H0–H4` diachronic strata, and Four-Wall splits) to the purified `formal/Dao/` Lean formalization.

## Completed 4-Layer Architecture (`216 / 216`, `unrepresented = 0`)

Across **120 / 120** Dao leaf modules and **1,322 / 1,322** live-verified public Lean anchors, every dynamic has a unique primary layer under the disjoint precedence `L1_primitive → L2_combinator → L3_law → L4_contract`:

| Layer | Count | Artifact / Basis | Details |
|---|---:|---|---|
| `L1_primitive` | **117** | `edges/sense_to_dynamic.json` | Single-character `exact_primitive` mappings |
| `L2_combinator` | **55** | `compounds.json` | Disjoint `exact_combinator` compounds (transparent **L1+L2 Lexical Precision = 172/216**, **172/211 non-Wasm**, 81.5%) |
| `L3_law` | **36** | [laws.json](laws.json) | `2` `wall_law` + `3` `instance_binding` + `31` `law_formula` (`LAW-001..LAW-036`), **36/36** clean in `resolve_wen.py --check-laws` |
| `L4_contract` | **8** | [lowering_contracts.json](lowering_contracts.json) | `5` `L4_machine_refinement` + `3` `L4_meta_index` (`L4-001..L4-008`), `no_classical_glyph_by_design: true` |
| `unrepresented` | **0** | `--require-full-4layer` | Full 4-layer closure achieved (`216 / 216`) |

All layers, relations, hazards, specimens, laws, and contracts can be browsed offline in the **7-tab** [views/atlas_explorer.html](views/atlas_explorer.html) (zero external URLs, deterministic output).

## Directory Layout

- [schema.json](schema.json) — JSON Schema (Draft 2020-12) defining all atlas artifacts and enums.
- [dynamics_catalog.json](dynamics_catalog.json) — **216** entries covering **120/120** leaf `.lean` modules under `formal/Dao/{Core,Analysis,Learning,Alignment}/`: **204** single-rank orthogonal dynamics (`Core=91`, `Analysis=36`, `Learning=22`, `Alignment=55`) plus **12** `CrossRank` unified mother laws (`D-XMOD-001..012`, each spanning 2+ Lean modules). All **1,322** Lean anchors (catalog + specimens + laws + lowering contracts) are live-verified public declarations in `formal/Dao/`. (Original 130 IDs and Wave-1/2/3/Phase-2/Phase-4 IDs remain intact; `D-CORE-091` = `Dao.Core.Basis` and `D-ALN-055` = `Dao.Alignment.BasisPullbacks`.)
- `glyphs/` — Seven thematic shards (`01_unfolding_time.json` … `07_walls_logic_particles.json`) totaling **514** glyphs (`66+69+56+88+62+85+88`) and **2110** senses (`H0=508, H1=724, H2=259, H3=111, H4=508`; `with_h0=506`, `h0_exempt=8` [`估 刹 嵌 拼 恰 熵 谱 贴`], `missing_h0=0`).
- `edges/` — `intra_glyph.json` (**2154** edges, incl. **303** `conflation_hazard` and **285** `shift_derives`; **0** undirected duplicates), `inter_glyph.json` (**1095** edges; **0** bare-char endpoints; degree histogram `0-deg=0`, `1-deg=0`, `2+-deg=514/514`), `sense_to_dynamic.json` (**1055** mappings; **209/216** mapped, `unmapped_yet=7` [`D-ALN-029..033` Wasm codecs, `D-CORE-091` Basis façade, `D-ALN-055` BasisPullbacks]), and `dynamic_relations.json` (**361** deduplicated, zero-self-loop edges connecting **216/216** dynamics with **0** isolated: `refines=76`, `instantiates=60`, `lifts_to=102`, `dual_of=8`, `obstructs=6`, `composes_with=106`, `counter_regime_of=3`; evidence: `lean_refines=75`, `lean_import=195`, `xmod_spine=60`, `math_dual=31`).
- `compounds.json` — **165** curated compounds (`ordered_ab_ne_ba`: 32, `spanning_dim`: 30, `reduplication`: 6, `idiom_pair`: 97; `fit`: `exact_combinator`: 92, `partial_facet`: 68, `structural_analogy`: 5) delivering honest **L1+L2 Lexical Precision: 172/211 non-Wasm (81.5%; 172/216 total)** — `exact_primitive`: **117** dynamics, `exact_combinator`: **89** dynamics (non-compositional/coined labels, `S3` wall markers, `D-CORE-058` meta infrastructure, and DE-30 quarantined `D-ALN-038` honestly kept `partial_facet`/`structural_analogy`; `D-ALN-029..033` Wasm codecs, `D-CORE-091`, and `D-ALN-055` `unmapped_yet` with `no_classical_glyph_by_design: true`) — and **20** pure-atlas Classical Chinese specimens (`SPEC-01`–`SPEC-20`, **0** non-atlas CJK characters outside `「…」` and numerals).
- [laws.json](laws.json) — **36 L3 Law Formulas & Wall/Instance Bindings** (`wen-atlas-laws-v1`, `LAW-001..LAW-036`: `2` `wall_law` + `3` `instance_binding` + `31` `law_formula`; supports `laws_shard_*.json` via `--include-shards`). Each `LAW-###` entry binds a `Dynamic.id` with `kind` (`law_formula` | `wall_law` | `instance_binding`), pure-atlas Classical Chinese `text`, structured `slots` (`premises` / `mechanism` / `conclusion`), optional `instantiation_of` + `domain_witness` (required for `instance_binding`), `sense_ids`, `compound_forms`, live public `lean_anchors`, and `note`. **36/36** clean in `resolve_wen.py --check-laws` (`unmapped=[]`, `ambig=0`).
- [lowering_contracts.json](lowering_contracts.json) — **8 L4 Lowering & Meta-Infrastructure Contracts** (`wen-atlas-lowering-v1`, `L4-001..L4-008`: `5` `L4_machine_refinement` [`D-ALN-029..033` Wasm codecs] + `3` `L4_meta_index` [`D-CORE-058` pillar meta, `D-CORE-091` `Dao.Core.Basis`, `D-ALN-055` `Dao.Alignment.BasisPullbacks`]). Each `L4-###` entry binds a `Dynamic.id` with `layer`, literal `no_classical_glyph_by_design: true`, `lowering_of` target dynamics, non-empty `invariants`, live public `lean_anchors`, and `rationale`. Disjoint from `laws.json`.
- [scripts/atlas_tool.py](scripts/atlas_tool.py) — Stdlib-only CLI validator, query tool, resolver delegate, and deterministic renderer (safe under `python3 -B -O`). Tracks both **L1+L2 Lexical Precision** and disjoint **4-Layer Architectural Coverage** (`L1_primitive` → `L2_combinator` → `L3_law` → `L4_contract` → `unrepresented`).
- [scripts/resolve_wen.py](scripts/resolve_wen.py) — Deterministic Classical Chinese contextual resolver & conflation-hazard detector (preserves `「…」` domain nouns, greedy longest-match compounds, polyphonic/particle disambiguation, honest `AMBIGUOUS_OPEN_LOCUS` [`未`] warnings, aggregated `Dynamic.id`s and live `lean_anchors`; zero `history/` reads). Supports `--check-laws` (with optional `--include-shards`) verifying `text` and every `slots.*` field strictly without weakening any hazard guard.
- [tests/test_atlas.py](tests/test_atlas.py) — Focused stdlib `unittest` suite covering positive checks, negative gates (incl. `dynamic_relations`, `Compound.fit`, `--strict-topology`, `laws.json`, `lowering_contracts.json`, and `--require-full-4layer`), `resolve_wen.py` (`--check-specimens` and `--check-laws`), and 7-tab HTML/JS checks.
- `views/` — Deterministically generated views (no timestamps, zero external URLs):
  - [views/coverage_report.md](views/coverage_report.md) — module/rank (incl. `CrossRank`), `dynamic_relations`, **L1+L2 Lexical Precision**, **4-Layer Architectural Coverage (`L1–L4`)**, plus topology & purity metrics.
  - [views/collision_matrix.md](views/collision_matrix.md)
  - [views/atlas_explorer.html](views/atlas_explorer.html) — **7-tab** offline interactive explorer:
    1. **字谱视图** (Glyph Explorer with H0–H4 timeline & SVG neighborhood graph)
    2. **道核与动力学关系** (Dao Dynamics with L1/L2/L3/L4 layer badges, mapped Senses/Compounds, clickable upstream/downstream `dynamic_relations` & SVG graph)
    3. **多音破音专列** (Polyphony & `shift_derives` transformations)
    4. **跨代混用红线** (Interactive filterable `RED` / `YELLOW` / `conflation_hazard` table)
    5. **复合与文言范例** (Compounds with `fit` badges & `SPEC-*` specimens with clickable jumps)
    6. **文句试解** (Client-side interactive resolver mirroring `resolve_wen.py`, with `SPEC-01..20`, L3 law presets, & adversarial hazard presets)
    7. **律句与执核层** (L3 `law_formula`/`wall_law`/`instance_binding` cards with `前提 → 机制 → 结论` slot pills & clickable jumps; L4 `L4_machine_refinement`/`L4_meta_index` cards with `no_classical_glyph_by_design` badge, `lowering_of` links & invariants)

## Diachronic Strata (`H0–H4`)

| Era | Label | Scope |
|---|---|---|
| `H0` | 初象 | Oracle-bone / bronze-inscription / *Shuowen* prototype |
| `H1` | 先秦 | Pre-Qin relational and process usage |
| `H2` | 汉唐佛典 | Han–Tang, Buddhist translation, and institutional strata |
| `H3` | 宋明 | Song–Ming moralization and ontological shifts |
| `H4` | 近现代 | Modern scientific, mathematical, legal, and informational borrowing |

## Stratification & Hard Gates

1. **Sense ID format**: `<char>@<pinyin>@<era>` or `<char>@<pinyin>@<era>#<n>`. The `<char>`, `<pinyin>`, and `<era>` segments must match the owning glyph and sense fields.
2. **120/120 live Lean coverage**: Every leaf `.lean` file in `formal/Dao/{Core,Analysis,Learning,Alignment}/` must be covered by at least one `Dynamic.modules` entry, and every `lean_anchor` must resolve to a **public** declaration in the live Lean source (namespace-aware parser, ignoring comments and string literals, rejecting `private`/`local`).
3. **Four-Wall gate (`S3`/`U`)**: Any sense with `stratum` in `{"S3", "U"}` may only map to a `Dynamic` with `fit` in `{"counter_regime", "wall_marker"}` (`exact_primitive`, `partial_facet`, and `structural_analogy` are rejected).
4. **`historical_only` gate**: Senses marked `historical_only` may not map with `fit: "exact_primitive"`.
5. **`CrossRank` mother laws**: `Dynamic` entries with `rank: "CrossRank"` and ID `D-XMOD-###` must span **at least 2** live `Dao.{Core,Analysis,Learning,Alignment}.*` modules, and every listed anchor must exist as a public declaration in one of those modules.
6. **`h0_exempt` flag**: Optional boolean on `Glyph` (rare pure transliteration/particle glyphs whose `etymology_h0` notes why no independent `H0` sense is warranted).
7. **Strict topology gate (`--strict-topology`)**: Optional enforcement on `validate` requiring (a) 0 glyphs with 0 `inter_glyph` edges, (b) 0 bare-char endpoints in `inter_glyph.json` (every `from`/`to` must be a valid `Sense.id` containing `@`), (c) every glyph has an `H0` sense unless `h0_exempt: true`, (d) 100% of CJK ideographs (`\u4e00-\u9fff`) in `compounds.specimens[].text`, `laws[].text`, and `laws[].slots.{premises,mechanism,conclusion}` outside `「…」` quoted domain nouns, numerals (`一二三四五六七八九十百千万零`), and punctuation exist in `glyphs/*.json`, and (e) 0 isolated dynamics (degree 0) in `edges/dynamic_relations.json`.
8. **4-Layer completeness gate (`--require-full-4layer`)**: Optional enforcement on `validate` failing when any dynamic remains `unrepresented` across the disjoint precedence `L1_primitive` → `L2_combinator` → `L3_law` → `L4_contract`. Also enforces zero `dynamic_id` overlap between `laws.json` and `lowering_contracts.json`, `wall_law` dynamics having `wall != "none"` (or `D-XMOD-008`/`D-XMOD-009`), `instance_binding` requiring `instantiation_of` + `domain_witness`, and `no_classical_glyph_by_design: true` on every L4 contract.
9. **Intra-glyph pair classification**:
   - `GREEN_ORTHOGONAL`: distinct `reading`, or distinct `slot` without a `shift_derives` edge connecting them.
   - `YELLOW_DIACHRONIC_OR_STRATUM`: same `reading` and `slot` with different `era` or `stratum` (or linked by `shift_derives`); `validate` fails unless connected by `evolves_to` (direct or undirected intra-glyph path), `stratum_split`, `conflation_hazard`, or `shift_derives`.
   - `RED_SAME_SLOT_COLLISION`: same `reading`, `slot`, `era`, and `stratum`; `validate` fails if both are `mapped` (or map to distinct dynamics) without a connecting `conflation_hazard`/`shift_derives` edge or `collision_flagged` status.

## CLI Usage

```bash
# Validate canonical atlas against live formal/Dao/
python3 -B -O wen/atlas/scripts/atlas_tool.py validate

# Validate with Wave-2/3 strict topology & specimen/law purity gates
python3 -B -O wen/atlas/scripts/atlas_tool.py validate --strict-topology

# Validate requiring full L1–L4 coverage across all 216 dynamics (Phase-4 final gate)
python3 -B -O wen/atlas/scripts/atlas_tool.py validate --strict-topology --require-full-4layer

# Validate including edge shards (edges/shard_*.json) and L3 law shards (laws_shard_*.json)
python3 -B -O wen/atlas/scripts/atlas_tool.py validate --include-shards

# Show summary stats
python3 -B -O wen/atlas/scripts/atlas_tool.py stats

# Query senses, dynamics, modules, or conflation hazards
python3 -B -O wen/atlas/scripts/atlas_tool.py query --dynamic D-CORE-001
python3 -B -O wen/atlas/scripts/atlas_tool.py query --module Dao.Core.Unfolding
python3 -B -O wen/atlas/scripts/atlas_tool.py query --char 分 --era H1
python3 -B -O wen/atlas/scripts/atlas_tool.py query --hazards

# Resolve a Classical Chinese text, verify all SPEC-* specimens, or verify all L3 laws
python3 -B -O wen/atlas/scripts/resolve_wen.py --text "度以度之"
python3 -B -O wen/atlas/scripts/resolve_wen.py --check-specimens
python3 -B -O wen/atlas/scripts/resolve_wen.py --check-laws
python3 -B -O wen/atlas/scripts/resolve_wen.py --check-laws --include-shards
python3 -B -O wen/atlas/scripts/atlas_tool.py resolve --text "闭而无补"

# Regenerate coverage_report.md, collision_matrix.md, and offline atlas_explorer.html
python3 -B -O wen/atlas/scripts/atlas_tool.py render
```
