# 文 · 字义理势图谱 (`wen/atlas/`)

The **Glyph–Sense–Dynamic Atlas** connects Classical Chinese senses to public declarations in `formal/Dao/`. The [coverage report](views/coverage_report.md) lists the current modules, anchor checks, mappings and gaps. Validation checks that the names resolve in the Lean source. The meaning of each connection still needs review against its hypotheses and counterexamples.

**Reading a mixed entry.** A dynamic can include active results and historical examples. Under `D-ALN-005`, for example, the old two-rule calculation in `ChangeEvidence` is still available for audit. Its general identifiability claim was retracted. The caveat applies to that module alone. The [catalog](dynamics_catalog.json) records these limits in `module_caveats`. The query tool, resolver, coverage report and offline explorer use the same labels.

- `quarantined` means excluded from the default imports under [the layer policy](../../formal/layers.toml). Quarantined modules count towards source coverage.
- `retracted` and `narrowed` describe the original claim. Consult the module’s `STATUS` header for the surviving result and assumptions. For example, `SharedPulse` is both quarantined and narrowed.

When these sources change, update `module_caveats` with the isolation label first and the claim label second, omitting empty entries. Validation compares each label with its source. Refresh the views with `atlas_tool.py render` and the [import graph](../spec/native_def_graph_audit.json) with `python3 -B -O wen/scripts/audit_native_def_graph.py --write` after editing Lean files.

The original edge notes for `D-ALN-038` refer to DE-30. The current catalog explains why DE-36 confines the result to the old table (recorded in the [legacy `DE-30` alias table](../../docs/TCB-ASSUMPTIONS.zh.md)). The explorer labels mapping notes on dynamics with quarantined modules as historical. For the exact input of the earlier shared-roots experiment, use the [commit recorded in its freeze](../../empirical/linguistic/shared-roots-code-v1/FREEZE-SPEC.json).

## Four layers

Each dynamic receives the first applicable layer below. `--require-full-4layer` reports any dynamic with no layer.

**What L2 does not show.** Of the 213 compounds, 116 were made here to name a dynamic, such as 度枢 or 因览, or give an ordinary word a meaning made here, such as 续约. They carry `coined: true`. All 53 dynamics in `L2_combinator` are there only through such names. A name made from a theorem matches it by construction, so this layer is no evidence that Chinese already says it. The pressure to leave no dynamic empty is what produced the names. Two dynamics (`D-ANAL-012`, `D-CORE-055`) are now left empty, and the tests no longer demand a full table.

| Layer | Evidence |
|---|---|
| `L1_primitive` | A single sense with `exact_primitive` in [sense_to_dynamic.json](edges/sense_to_dynamic.json) |
| `L2_combinator` | An `exact_combinator` in [compounds.json](compounds.json) |
| `L3_law` | A law, wall or instance binding in [laws.json](laws.json) |
| `L4_contract` | A machine refinement or metadata contract in [lowering_contracts.json](lowering_contracts.json) |

All layers, relations, hazards, specimens, laws, and contracts can be browsed offline in the **7-tab** [views/atlas_explorer.html](views/atlas_explorer.html) (zero external URLs, deterministic output).

## Directory Layout

- [schema.json](schema.json) — JSON Schema (Draft 2020-12) defining all atlas artifacts and enums.
- [dynamics_catalog.json](dynamics_catalog.json) — Dynamics, their Lean modules and public anchors. A module can contribute to an existing dynamic. For example, [FiniteReading](../../formal/Dao/Core/Kernel/FiniteReading.lean) constructs a reader or exhibits a conflict on listed cases (`D-CORE-062`). [VoteHandoff](../../formal/Dao/Alignment/Governance/VoteHandoff.lean) applies `Observation.Response.conflict` to a fixed voting session (`D-ALN-023`). The caller supplies authenticated ballots and a fresh session ID.
- `glyphs/` — Seven thematic shards (`01_unfolding_time.json` … `07_walls_logic_particles.json`) totaling **621** glyphs (`84+87+71+101+69+101+108`) and **2335** senses (`H0=607, H1=823, H2=262, H3=116, H4=527`; `with_h0=605`, `h0_exempt=16` [`亮 估 做 刹 呆 够 嫒 嵌 拼 恰 熵 癌 站 认 谱 贴`], `missing_h0=0`). Where a character was looked at and no theorem fits, its `atlas_position` says why. Most quotations in `source_hint` were written from memory and have not been checked against an edition.
- `edges/` — Relationships within and between glyphs, sense-to-dynamic mappings, and [relations between dynamics](edges/dynamic_relations.json) with their evidence. A sense-to-dynamic mapping, and a relation between two glyphs, can carry `lean_anchors`: the exact public declaration it rests on. The validator looks each one up in the Lean source. For a mapping it must come from that dynamic’s own modules. Entries without the field reach only the dynamic, and nobody has yet picked out their exact declaration.
- [components.json](components.json) — Characters that share a component, and what is left when it is taken away. The first group is 辶 (260 characters). The second is a short list of characters written with 占. A variant names its main form with `same_as`. A character that was considered and left out says why in `why_unmapped`. Correspondences stay on senses, because what is left is mostly a phonetic part and does not tell what the word asks.
- [compounds.json](compounds.json) — Compound meanings, fit and Classical Chinese specimens. A word can carry `lean_anchors` too, taken from the modules of its dynamics. An empty `dynamic_ids` means that no theorem was found for the word as a whole. The judgement that a form is `coined` was made by reading, without a dictionary. An `exact_combinator` must name its declaration unless it is coined.

  A two-character word is often two words, each with its own change. Then ask three things: what each says, and how they join. Being opposite does not settle the join. In 增减, where removing stops at zero, adding and then removing the same amount always returns; removing first returns when there was enough. In 断续, whether what broke can go on depends on where it is rebuilt from. Not every word splits: 几何 does not, and 闭环 has a modern meaning its characters do not give. Any word can be given a story after the fact, so split one only where two readings would give different answers. An earlier study of 180 words is in [the compound study](../../docs/design/COMPOUND-DYNAMICS-SYSTEM.zh.md), with [its results](../../empirical/linguistic/chinese-compound-dynamics/RESULTS.md); its claim that at least 95% split was refuted.

  The coverage report counts each dynamic once in the combined lexical total, including when both a sense and a compound match exactly.
- [bases.json](bases.json) — Five characters that many words are built with: 生, 存, 失, 复, 传. It gives the senses of each, a reading of 114 words (which sense, what the other character says, how the two join, what the whole word adds, and whether someone who had never met the word could work it out), and nine relations between the characters that Lean proves under stated premises, such as when what is lost can come back. A character is not one change. In [a trial with new words](../../empirical/linguistic/basic-characters-v1/RESULTS.md) 生 matched its expected change in 3 of 14, and 存 in 6. The senses and readings come from language models and were not checked against a dictionary. `adds` is 无 exactly when the verdict is 推得出. Read it in [views/bases.md](views/bases.md).
- [expectation.json](expectation.json) — Seventeen words that weigh what was expected against what is so, such as 岂, 果, 竟, 虽 and 微. Each says what it does, which side gives way, its use in a proof, and what the reading leaves out. A relation is 已证 (proved by the named 律 in [the general chapters](../examples/general/), as those chapters write the words), 提议 (proposed, untried) or 收回 (we said it, and a real sentence refuted it). The validator checks that each named 律 exists; [a compiler test](../crates/daoli-wen-gwen/tests/expectation_words.rs) checks the chapters. Look one up with `query --expectation 岂`, or read [views/expectation.md](views/expectation.md). How it came about is in [the design note](../../docs/design/wen-unification/EXPECTATION-WORDS.zh.md).
- [laws.json](laws.json) — **51 L3 Law Formulas & Wall/Instance Bindings** (`wen-atlas-laws-v1`, `LAW-001..LAW-051`: `2` `wall_law` + `3` `instance_binding` + `46` `law_formula`; supports `laws_shard_*.json` via `--include-shards`). Each `LAW-###` entry binds a `Dynamic.id` with `kind` (`law_formula` | `wall_law` | `instance_binding`), pure-atlas Classical Chinese `text`, structured `slots` (`premises` / `mechanism` / `conclusion`), optional `instantiation_of` + `domain_witness` (required for `instance_binding`), `sense_ids`, `compound_forms`, live public `lean_anchors`, and `note`. **51/51** clean in `resolve_wen.py --check-laws` (`unmapped=[]`, `ambig=0`).
- [lowering_contracts.json](lowering_contracts.json) — Wasm codecs (`D-ALN-029..033`) and pillar metadata (`D-CORE-058`). Each contract records its target dynamics, invariants, public Lean anchors and rationale for `no_classical_glyph_by_design: true`. Disjoint from [laws.json](laws.json).
- [scripts/atlas_tool.py](scripts/atlas_tool.py) — Stdlib-only CLI validator, query tool, resolver delegate, and deterministic renderer (safe under `python3 -B -O`). Tracks both **L1+L2 Lexical Precision** and disjoint **4-Layer Architectural Coverage** (`L1_primitive` → `L2_combinator` → `L3_law` → `L4_contract` → `unrepresented`).
- [scripts/resolve_wen.py](scripts/resolve_wen.py) — Deterministic Classical Chinese contextual resolver & conflation-hazard detector (preserves `「…」` domain nouns, greedy longest-match compounds, polyphonic/particle disambiguation, honest `AMBIGUOUS_OPEN_LOCUS` [`未`] warnings, aggregated `Dynamic.id`s and live `lean_anchors`; zero `history/` reads). Supports `--check-laws` (with optional `--include-shards`) verifying `text` and every `slots.*` field strictly without weakening any hazard guard.
- [tests/test_atlas.py](tests/test_atlas.py) — Focused stdlib `unittest` suite covering positive checks, negative gates (incl. `dynamic_relations`, `Compound.fit`, `--strict-topology`, `laws.json`, `lowering_contracts.json`, and `--require-full-4layer`), `resolve_wen.py` (`--check-specimens` and `--check-laws`), and 7-tab HTML/JS checks.
- `views/` — Deterministically generated views (no timestamps, zero external URLs):
  - [views/components.md](views/components.md) — every component group: what maps and to which declaration, what was considered and left out, and the rest.
  - [views/coverage_report.md](views/coverage_report.md) — module/rank (incl. `CrossRank`), `dynamic_relations`, **L1+L2 Lexical Precision**, **4-Layer Architectural Coverage (`L1–L4`)**, plus topology & purity metrics.
  - [views/bases.md](views/bases.md) — the five basic characters, their words and the proved relations.
  - [views/expectation.md](views/expectation.md) — the words that weigh what was expected against what is so, and how they are related.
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
   A sense is `mapped` only when a mapping names it. Until 24 December 2026, 538 senses carried the label without one; they are now `candidate`, which means not yet checked.
2. **Live Lean coverage**. Each leaf in `formal/Dao/{Core,Analysis,Learning,Alignment}/` must supply a **public** declaration to at least one dynamic that lists the file. Every Lean anchor must resolve in a listed source file. The parser follows namespaces, reads indented declarations inside `mutual` blocks, and ignores comments, strings and `private`/`local` declarations. For example, [Segments](../../formal/Dao/Core/Communication/Segments.lean) defines `Completion.Reader`, while [Completion](../../formal/Dao/Core/Communication/Completion.lean) defines `Completion.PoolCycle.cycleFragment`. The coverage report lists pure re-exports separately. These files must contain at least one Dao import and only imports and comments. A declaration in such a file makes it a leaf again. The [static gate](../scripts/cutover_verify.py) lists the modules that still have no entry. It is a warning and never fails the gate, so a new proof need not wait for its atlas entry.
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

# Check L1–L4 coverage across all catalogued dynamics
python3 -B -O wen/atlas/scripts/atlas_tool.py validate --strict-topology --require-full-4layer   # fails today: two dynamics are empty

# Validate including edge shards (edges/shard_*.json) and L3 law shards (laws_shard_*.json)
python3 -B -O wen/atlas/scripts/atlas_tool.py validate --include-shards

# Show summary stats
python3 -B -O wen/atlas/scripts/atlas_tool.py stats

# Query senses, dynamics, modules, or conflation hazards
python3 -B -O wen/atlas/scripts/atlas_tool.py query --dynamic D-CORE-001
python3 -B -O wen/atlas/scripts/atlas_tool.py query --module Dao.Core.Kernel.FiniteReading
python3 -B -O wen/atlas/scripts/atlas_tool.py query --module Dao.Alignment.Governance.VoteHandoff
python3 -B -O wen/atlas/scripts/atlas_tool.py query --char 分 --era H1
python3 -B -O wen/atlas/scripts/atlas_tool.py query --hazards

# Look up by component, by what is left without it, or from a Lean declaration back to words
python3 -B -O wen/atlas/scripts/atlas_tool.py query --component 辶
python3 -B -O wen/atlas/scripts/atlas_tool.py query --rest 失
python3 -B -O wen/atlas/scripts/atlas_tool.py query --anchor Unfolding.Reach

# Read a basic character with its words and proved relations, or one word
python3 -B -O wen/atlas/scripts/atlas_tool.py query --base 失
python3 -B -O wen/atlas/scripts/atlas_tool.py query --base 传信

# Resolve a Classical Chinese text, verify all SPEC-* specimens, or verify all L3 laws
python3 -B -O wen/atlas/scripts/resolve_wen.py --text "度以度之"
python3 -B -O wen/atlas/scripts/resolve_wen.py --check-specimens
python3 -B -O wen/atlas/scripts/resolve_wen.py --check-laws
python3 -B -O wen/atlas/scripts/resolve_wen.py --check-laws --include-shards
python3 -B -O wen/atlas/scripts/atlas_tool.py resolve --text "闭而无补"

# Regenerate coverage_report.md, collision_matrix.md, and offline atlas_explorer.html
python3 -B -O wen/atlas/scripts/atlas_tool.py render
```
