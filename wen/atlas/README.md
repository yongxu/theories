# 文 · 字义理势图谱 (`wen/atlas/`)

A Git-native, mechanically verified, offline-browsable **Glyph–Sense–Dynamic Atlas** mapping Classical Chinese characters (with polyphony, positional shifts, `H0–H4` diachronic strata, and Four-Wall splits) to the purified `formal/Dao/` Lean formalization.

## Directory Layout

- [schema.json](schema.json) — JSON Schema (Draft 2020-12) defining all atlas artifacts and enums.
- [dynamics_catalog.json](dynamics_catalog.json) — **204** entries covering **110/110** leaf `.lean` modules under `formal/Dao/{Core,Analysis,Learning,Alignment}/`: **194** single-rank orthogonal dynamics (`Core=83`, `Analysis=36`, `Learning=22`, `Alignment=53`) plus **10** `CrossRank` unified mother laws (`D-XMOD-001..010`, each spanning 2+ Lean modules). All Lean anchors are live-verified public declarations in `formal/Dao/`. (Original 130 IDs `D-CORE-001..059`, `D-ANAL-001..022`, `D-LRN-001..011`, `D-ALN-001..038` remain intact so existing mappings stay valid.)
- `glyphs/` — Seven thematic shards (`01_unfolding_time.json` … `07_walls_logic_particles.json`) totaling **425** glyphs (`53+52+46+76+49+73+76`) and **1736** senses (`H0=423, H1=620, H2=199, H3=91, H4=403`; `with_h0=422`, `h0_exempt=3` [`估 刹 恰`], `missing_h0=0`).
- `edges/` — `intra_glyph.json` (**1727** edges, incl. **218** `conflation_hazard` and **225** `shift_derives`), `inter_glyph.json` (**794** edges, incl. **182** cross-family / **144** cross-shard-group; **0** bare-char endpoints; degree histogram `0-deg=0`, `1-deg=0`, `2+-deg=425/425`), and `sense_to_dynamic.json` (**756** mappings: `exact_primitive=144` [strictly `H4`], `partial_facet=385`, `wall_marker=87`, `structural_analogy=84`, `counter_regime=56`; **199/199** non-Wasm dynamics mapped with `>=2` senses each, **5** Wasm binary codec dynamics `D-ALN-029..033` honestly `unmapped_yet`). Intra-glyph pair classification: `GREEN=1725`, `YELLOW=1126`, `RED=7` (all resolved).
- `compounds.json` — **84** curated compounds (`ordered_ab_ne_ba`: 32, `spanning_dim`: 30, `reduplication`: 6, `idiom_pair`: 16) and **15** pure-atlas Classical Chinese specimens (`SPEC-01`–`SPEC-15`, **0** non-atlas CJK characters outside `「…」` and numerals).
- [scripts/atlas_tool.py](scripts/atlas_tool.py) — Stdlib-only CLI validator, query tool, and deterministic renderer (safe under `python3 -B -O`).
- [tests/test_atlas.py](tests/test_atlas.py) — Focused stdlib `unittest` suite covering positive checks and negative gate tests.
- `views/` — Deterministically generated views (no timestamps, zero external URLs):
  - [views/coverage_report.md](views/coverage_report.md) — module/rank (incl. `CrossRank`) coverage plus topology & purity metrics.
  - [views/collision_matrix.md](views/collision_matrix.md)
  - [views/atlas_explorer.html](views/atlas_explorer.html) — **5-tab** offline interactive explorer:
    1. **字谱视图** (Glyph Explorer with H0–H4 timeline & SVG neighborhood graph)
    2. **道核反查** (Dao Dynamics Reverse Map with `CrossRank` & module filters)
    3. **多音破音专列** (Polyphony & `shift_derives` transformations)
    4. **跨代混用红线** (Interactive filterable `RED` / `YELLOW` / `conflation_hazard` table)
    5. **复合与文言范例** (Compounds & `SPEC-*` specimens with clickable sense/dynamic jumps)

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
2. **110/110 live Lean coverage**: Every leaf `.lean` file in `formal/Dao/{Core,Analysis,Learning,Alignment}/` must be covered by at least one `Dynamic.modules` entry, and every `lean_anchor` must resolve to a **public** declaration in the live Lean source (namespace-aware parser, ignoring comments and string literals, rejecting `private`/`local`).
3. **Four-Wall gate (`S3`/`U`)**: Any sense with `stratum` in `{"S3", "U"}` may only map to a `Dynamic` with `fit` in `{"counter_regime", "wall_marker"}` (`exact_primitive`, `partial_facet`, and `structural_analogy` are rejected).
4. **`historical_only` gate**: Senses marked `historical_only` may not map with `fit: "exact_primitive"`.
5. **`CrossRank` mother laws**: `Dynamic` entries with `rank: "CrossRank"` and ID `D-XMOD-###` must span **at least 2** live `Dao.{Core,Analysis,Learning,Alignment}.*` modules, and every listed anchor must exist as a public declaration in one of those modules.
6. **`h0_exempt` flag**: Optional boolean on `Glyph` (rare pure transliteration/particle glyphs whose `etymology_h0` notes why no independent `H0` sense is warranted).
7. **Strict topology gate (`--strict-topology`)**: Optional enforcement on `validate` requiring (a) 0 glyphs with 0 `inter_glyph` edges, (b) 0 bare-char endpoints in `inter_glyph.json` (every `from`/`to` must be a valid `Sense.id` containing `@`), (c) every glyph has an `H0` sense unless `h0_exempt: true`, and (d) 100% of CJK ideographs (`\u4e00-\u9fff`) in `compounds.specimens[].text` outside `「…」` quoted domain nouns, numerals (`一二三四五六七八九十百千万零`), and punctuation exist in `glyphs/*.json`.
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

# Regenerate coverage_report.md, collision_matrix.md, and offline atlas_explorer.html
python3 -B -O wen/atlas/scripts/atlas_tool.py render
```
