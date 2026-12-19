# 文 · 字义理势图谱 (`wen/atlas/`)

A Git-native, mechanically verified, offline-browsable **Glyph–Sense–Dynamic Atlas** mapping Classical Chinese characters (with polyphony, positional shifts, `H0–H4` diachronic strata, and Four-Wall splits) to the purified `formal/Dao/` Lean formalization.

## Directory Layout

- [schema.json](schema.json) — JSON Schema (Draft 2020-12) defining all atlas artifacts and enums.
- [dynamics_catalog.json](dynamics_catalog.json) — **214** entries covering **118/118** leaf `.lean` modules under `formal/Dao/{Core,Analysis,Learning,Alignment}/`: **202** single-rank orthogonal dynamics (`Core=90`, `Analysis=36`, `Learning=22`, `Alignment=54`) plus **12** `CrossRank` unified mother laws (`D-XMOD-001..012`, each spanning 2+ Lean modules). All **1037** Lean anchors (catalog + specimens) are live-verified public declarations in `formal/Dao/`. (Original 130 IDs and Wave-1/2/3/Phase-2 IDs remain intact.)
- `glyphs/` — Seven thematic shards (`01_unfolding_time.json` … `07_walls_logic_particles.json`) totaling **514** glyphs (`66+69+56+88+62+85+88`) and **2110** senses (`H0=508, H1=724, H2=259, H3=111, H4=508`; `with_h0=506`, `h0_exempt=8` [`估 刹 嵌 拼 恰 熵 谱 贴`], `missing_h0=0`).
- `edges/` — `intra_glyph.json` (**2154** edges, incl. **303** `conflation_hazard` and **285** `shift_derives`; **0** undirected duplicates), `inter_glyph.json` (**1095** edges; **0** bare-char endpoints; degree histogram `0-deg=0`, `1-deg=0`, `2+-deg=514/514`), `sense_to_dynamic.json` (**1055** mappings; **209/214** mapped, `unmapped_yet=5` [`D-ALN-029..033` Wasm codecs]), and `dynamic_relations.json` (**347** deduplicated, zero-self-loop edges connecting **214/214** dynamics with **0** isolated: `refines=76`, `instantiates=60`, `lifts_to=99`, `dual_of=8`, `obstructs=6`, `composes_with=95`, `counter_regime_of=3`; evidence: `lean_refines=75`, `lean_import=182`, `xmod_spine=60`, `math_dual=30`).
- `compounds.json` — **165** curated compounds (`ordered_ab_ne_ba`: 32, `spanning_dim`: 30, `reduplication`: 6, `idiom_pair`: 97; `fit`: `exact_combinator`: 92, `partial_facet`: 68, `structural_analogy`: 5) delivering honest **Combined Precision Coverage: 172/209 non-Wasm (82.3%; 172/214 total)** — `exact_primitive`: **117** dynamics, `exact_combinator`: **89** dynamics (non-compositional/coined labels, `S3` wall markers, `D-CORE-058` meta infrastructure, and DE-30 quarantined `D-ALN-038` honestly kept `partial_facet`/`structural_analogy`; `D-ALN-029..033` Wasm codecs `unmapped_yet`) — and **20** pure-atlas Classical Chinese specimens (`SPEC-01`–`SPEC-20`, **0** non-atlas CJK characters outside `「…」` and numerals).
- [scripts/atlas_tool.py](scripts/atlas_tool.py) — Stdlib-only CLI validator, query tool, resolver delegate, and deterministic renderer (safe under `python3 -B -O`).
- [scripts/resolve_wen.py](scripts/resolve_wen.py) — Deterministic Classical Chinese contextual resolver & conflation-hazard detector (preserves `「…」` domain nouns, greedy longest-match compounds, polyphonic/particle disambiguation, honest `AMBIGUOUS_OPEN_LOCUS` [`未`] warnings, aggregated `Dynamic.id`s and live `lean_anchors`; zero `history/` reads).
- [tests/test_atlas.py](tests/test_atlas.py) — Focused stdlib `unittest` suite covering positive checks, negative gates (incl. `dynamic_relations`, `Compound.fit`, and `--strict-topology`), `resolve_wen.py`, and 6-tab HTML/JS checks.
- `views/` — Deterministically generated views (no timestamps, zero external URLs):
  - [views/coverage_report.md](views/coverage_report.md) — module/rank (incl. `CrossRank`), `dynamic_relations`, **Combined Precision Coverage**, plus topology & purity metrics.
  - [views/collision_matrix.md](views/collision_matrix.md)
  - [views/atlas_explorer.html](views/atlas_explorer.html) — **6-tab** offline interactive explorer:
    1. **字谱视图** (Glyph Explorer with H0–H4 timeline & SVG neighborhood graph)
    2. **道核与动力学关系** (Dao Dynamics, mapped Senses/Compounds, clickable upstream/downstream `dynamic_relations` & SVG graph)
    3. **多音破音专列** (Polyphony & `shift_derives` transformations)
    4. **跨代混用红线** (Interactive filterable `RED` / `YELLOW` / `conflation_hazard` table)
    5. **复合与文言范例** (Compounds with `fit` badges & `SPEC-*` specimens with clickable jumps)
    6. **文句试解** (Client-side interactive resolver mirroring `resolve_wen.py`, with `SPEC-01..20` & adversarial hazard presets)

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
2. **118/118 live Lean coverage**: Every leaf `.lean` file in `formal/Dao/{Core,Analysis,Learning,Alignment}/` must be covered by at least one `Dynamic.modules` entry, and every `lean_anchor` must resolve to a **public** declaration in the live Lean source (namespace-aware parser, ignoring comments and string literals, rejecting `private`/`local`).
3. **Four-Wall gate (`S3`/`U`)**: Any sense with `stratum` in `{"S3", "U"}` may only map to a `Dynamic` with `fit` in `{"counter_regime", "wall_marker"}` (`exact_primitive`, `partial_facet`, and `structural_analogy` are rejected).
4. **`historical_only` gate**: Senses marked `historical_only` may not map with `fit: "exact_primitive"`.
5. **`CrossRank` mother laws**: `Dynamic` entries with `rank: "CrossRank"` and ID `D-XMOD-###` must span **at least 2** live `Dao.{Core,Analysis,Learning,Alignment}.*` modules, and every listed anchor must exist as a public declaration in one of those modules.
6. **`h0_exempt` flag**: Optional boolean on `Glyph` (rare pure transliteration/particle glyphs whose `etymology_h0` notes why no independent `H0` sense is warranted).
7. **Strict topology gate (`--strict-topology`)**: Optional enforcement on `validate` requiring (a) 0 glyphs with 0 `inter_glyph` edges, (b) 0 bare-char endpoints in `inter_glyph.json` (every `from`/`to` must be a valid `Sense.id` containing `@`), (c) every glyph has an `H0` sense unless `h0_exempt: true`, (d) 100% of CJK ideographs (`\u4e00-\u9fff`) in `compounds.specimens[].text` outside `「…」` quoted domain nouns, numerals (`一二三四五六七八九十百千万零`), and punctuation exist in `glyphs/*.json`, and (e) 0 isolated dynamics (degree 0) in `edges/dynamic_relations.json`.
8. **Intra-glyph pair classification**:
   - `GREEN_ORTHOGONAL`: distinct `reading`, or distinct `slot` without a `shift_derives` edge connecting them.
   - `YELLOW_DIACHRONIC_OR_STRATUM`: same `reading` and `slot` with different `era` or `stratum` (or linked by `shift_derives`); `validate` fails unless connected by `evolves_to` (direct or undirected intra-glyph path), `stratum_split`, `conflation_hazard`, or `shift_derives`.
   - `RED_SAME_SLOT_COLLISION`: same `reading`, `slot`, `era`, and `stratum`; `validate` fails if both are `mapped` (or map to distinct dynamics) without a connecting `conflation_hazard`/`shift_derives` edge or `collision_flagged` status.

## CLI Usage

```bash
# Validate canonical atlas against live formal/Dao/
python3 -B -O wen/atlas/scripts/atlas_tool.py validate

# Validate with Wave-2/3 strict topology & specimen purity gates
python3 -B -O wen/atlas/scripts/atlas_tool.py validate --strict-topology

# Validate including Wave-2 edge shards (edges/shard_*.json)
python3 -B -O wen/atlas/scripts/atlas_tool.py validate --include-shards

# Show summary stats
python3 -B -O wen/atlas/scripts/atlas_tool.py stats

# Query senses, dynamics, modules, or conflation hazards
python3 -B -O wen/atlas/scripts/atlas_tool.py query --dynamic D-CORE-001
python3 -B -O wen/atlas/scripts/atlas_tool.py query --module Dao.Core.Unfolding
python3 -B -O wen/atlas/scripts/atlas_tool.py query --char 分 --era H1
python3 -B -O wen/atlas/scripts/atlas_tool.py query --hazards

# Resolve a Classical Chinese text or verify all SPEC-* specimens
python3 -B -O wen/atlas/scripts/resolve_wen.py --text "度以度之"
python3 -B -O wen/atlas/scripts/resolve_wen.py --check-specimens
python3 -B -O wen/atlas/scripts/atlas_tool.py resolve --text "闭而无补"

# Regenerate coverage_report.md, collision_matrix.md, and offline atlas_explorer.html
python3 -B -O wen/atlas/scripts/atlas_tool.py render
```
