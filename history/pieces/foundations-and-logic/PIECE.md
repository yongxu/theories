# Piece: Foundations & Logic (`foundations-and-logic`)

- **id**: `piece-foundations-and-logic`
- **source_ref**: `archive/v1-final`
- **commit**: `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb`
- **status**: `historical-unbuilt`
- **horizon_relation**: Preserves the conceptual and logical origin of the entire project — from Ren's 2022 23-line *World of Possibilities* seed (`2022-04-07_World-of-Possibilities.txt`) through the zero-axiom `Becoming/Kernel` pure relational core, `DaoliUCIC` metatheory, `KRWComposition`, `OperationalSpace`, the *Theory of Becoming* chapters, `LINEAGE.md`, and `PROVENANCE{.zh}.md`. Solves the post-cutover "derivation amnesia" (`DE-32`) so future sessions can inspect where the premises of `formal/Dao/Core/` originally came from.

## `what_is_here`

133 text files (10.67 MB, 16 sanitized for local machine paths; see [`../MANIFEST.json`](../MANIFEST.json)):

- **Archived Lean 4 packages (`lean/`)**:
  - `lean/Becoming/Kernel/` — Zero-axiom (`Init`-only, zero `propext`/`Classical.choice`/`Quot.sound`) pure relational kernel.
  - `lean/daoli-ucic-metatheory/` — `DaoliUCIC` metatheory formalization.
  - `lean/krw-composition/` — Karchmer–Wigderson / composition lower-bound formalization.
  - `lean/operational-space/` — Operational space calculus and count studies.
- **Foundational prose, classical lineage & 15 thematic essay trees (`theories/`, `sources/`, `manuscripts/`)**:
  - `theories/becoming/chapters/` — Full pre-cutover *Theory of Becoming* chapter sequence.
  - `theories/becoming/history/` — *《中华变化论》(THE-THEORY-OF-BECOMING-ZHONGHUA)*, *Civilization Thought & Becoming*, and *Chinese Sources & Becoming*.
  - `theories/{relational-self-and-datong,zhishan-intelligence-must-be-good,architecture-for-a-living-earth,keep-the-possibility-space-open,jian-and-wenyan-as-formal-language,meta-attractor,wamotopia-and-the-wamo-protocol,spirit-space-token-and-yi-substrate,the-fork-and-cooperative-infrastructure,context-as-existence-runtimes,alignment-selection-on-cognition,drives-narrative-attractors-and-mind,evolving-community-swarms,human-solutions-museum,selfishness-spiral-and-narrative-value-frames}/` — All 15 public-safe thematic directories (`theories/memories-and-working-style/` remains explicitly excluded as personal memory).
  - `theories/LINEAGE.md` & `theories/LINEAGE.zh.md` — Bilingual intellectual lineage across early works.
  - `theories/becoming/topics/PROVENANCE.md` & `PROVENANCE.zh.md` — Bilingual provenance documentation.
  - `sources/2022-04-07_World-of-Possibilities.txt` — Recovered 2022 seed text (where the self-reference limit first appeared).
  - `manuscripts/datong-future-2026-11-18.md` & `yi-handoff-2026-12-13-before-panel.md` — Unpacked sanitized copies of `refs/salvage/coord/datong-future-1120` (*《大同未来》*) and `refs/salvage/yi-handoff/2026-12-13-before-panel`.

## `premises_and_limits`

- **One-root boundary ("一根之界")**: Oct 2026 audits established that 50 of 117 core claims could not be stated without explicit quantity/accounting premises (`E2`, see [`../../archaeology/epochs/01-genesis-and-foundations.zh.md`](../../archaeology/epochs/01-genesis-and-foundations.zh.md)). Do not treat pre-cutover `Becoming` prose as proving everything from zero assumptions.
- **Historical naming & codenames**: `daoli-ucic-metatheory/` and pre-cutover chapters retain historical track identifiers and terminology from E2–E6; keep historical codenames out of the 7 front-door files (`README.md`, `THEWAY.md`, `docs/README.md`, etc.).
- **Historical unbuilt code**: None of the unpacked `.lean` files are wired into `formal/lakefile.toml`.

## `how_to_plug_into_spine`

1. **Never import directly from `history/`**.
2. Use `Becoming/Kernel` and `theories/becoming/chapters/` to audit the provenance and missing derivation chains of premises currently assumed in `formal/Dao/Core/`.
3. If an archived metatheory or composition lemma is needed on `HEAD`, port it cleanly into `formal/Dao/Core/` (zero axioms, `Init`-only) or `formal/Dao/Computation/` (per `formal/layers.toml`) and verify via `formal/Dao/Test/Axioms.lean`.
