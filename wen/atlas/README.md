# 文 · 字义理势图谱 (`wen/atlas/`)

A Git-native, mechanically verified, offline-browsable **Glyph–Sense–Dynamic Atlas** mapping Classical Chinese characters (with polyphony, positional shifts, `H0–H4` diachronic strata, and Four-Wall splits) to the purified `formal/Dao/` Lean formalization.

## Directory Layout

- [schema.json](schema.json) — JSON Schema (Draft 2020-12) defining all atlas artifacts and enums.
- [dynamics_catalog.json](dynamics_catalog.json) — 130 orthogonal `Dynamic` entries covering **110/110** leaf `.lean` modules under `formal/Dao/{Core,Analysis,Learning,Alignment}/`, with **533** live-verified public Lean anchors (`zero=95`, `mathlib=35`; plus 40 verified specimen anchors = **573/573** total anchor checks). **125** mapped, **5** `unmapped_yet` (low-level Wasm binary/ULEB codecs `D-ALN-029..033`, left unmapped rather than forcing artificial classical glyphs).
- `glyphs/` — Seven thematic shards (`01_unfolding_time.json` … `07_walls_logic_particles.json`) totaling **195** glyphs and **756** senses.
- `edges/` — `intra_glyph.json` (**704** edges, incl. **120** `conflation_hazard`), `inter_glyph.json` (**178** edges, incl. **65** cross-family / **32** cross-shard-group), and `sense_to_dynamic.json` (**362** mappings). Intra-glyph pair classification: `GREEN=698`, `YELLOW=509`, `RED=6` (all resolved).
- `compounds.json` — **42** curated compounds (`ordered_ab_ne_ba`: 16, `spanning_dim`: 12, `reduplication`: 6, `idiom_pair`: 8) and **10** classical specimens (`SPEC-01`–`SPEC-10`).
- [scripts/atlas_tool.py](scripts/atlas_tool.py) — Stdlib-only CLI validator, query tool, and deterministic renderer (safe under `python3 -B -O`).
- [tests/test_atlas.py](tests/test_atlas.py) — Focused stdlib `unittest` suite covering positive checks and negative gate tests.
- `views/` — Deterministically generated views (no timestamps, zero external URLs):
  - [views/coverage_report.md](views/coverage_report.md)
  - [views/collision_matrix.md](views/collision_matrix.md)
  - [views/atlas_explorer.html](views/atlas_explorer.html)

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
5. **Intra-glyph pair classification**:
   - `GREEN_ORTHOGONAL`: distinct `reading`, or distinct `slot` without a `shift_derives` edge connecting them.
   - `YELLOW_DIACHRONIC_OR_STRATUM`: same `reading` and `slot` with different `era` or `stratum` (or linked by `shift_derives`); `validate` fails unless connected by `evolves_to` (direct or undirected intra-glyph path), `stratum_split`, `conflation_hazard`, or `shift_derives`.
   - `RED_SAME_SLOT_COLLISION`: same `reading`, `slot`, `era`, and `stratum`; `validate` fails if both are `mapped` (or map to distinct dynamics) without a connecting `conflation_hazard`/`shift_derives` edge or `collision_flagged` status.

## CLI Usage

```bash
# Validate canonical atlas against live formal/Dao/
python3 -B -O wen/atlas/scripts/atlas_tool.py validate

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
