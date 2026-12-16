# Piece: Foundations & Logic (`foundations-and-logic`)

- **id**: `piece-foundations-and-logic`
- **source_ref**: `archive/v1-final`
- **commit**: `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb`
- **status**: `historical-unbuilt`
- **horizon_relation**: Preserves the conceptual and logical origin of the entire project — from Ren's 2022 23-line *World of Possibilities* seed (`2022-04-07_World-of-Possibilities.txt`) through the zero-axiom `Becoming/Kernel` pure relational core, `DaoliUCIC` metatheory, `KRWComposition`, `OperationalSpace`, the *Theory of Becoming* chapters, `LINEAGE.md`, and `PROVENANCE{.zh}.md`. Solves the post-cutover "derivation amnesia" (`DE-32`) so future sessions can inspect where the premises of `formal/Dao/Core/` originally came from.

## `what_is_here`

63 text files (4.00 MB, 1 sanitized for local machine paths; see [`../MANIFEST.json`](../MANIFEST.json)):

- **Archived Lean 4 packages (`lean/`)**:
  - `lean/Becoming/Kernel/` — Zero-axiom (`Init`-only, zero `propext`/`Classical.choice`/`Quot.sound`) pure relational kernel.
  - `lean/daoli-ucic-metatheory/` — `DaoliUCIC` metatheory formalization.
  - `lean/krw-composition/` — Karchmer–Wigderson / composition lower-bound formalization.
  - `lean/operational-space/` — Operational space calculus and count studies.
- **Foundational prose & lineage (`theories/`, `sources/`)**:
  - `theories/becoming/chapters/` — Full pre-cutover *Theory of Becoming* chapter sequence.
  - `theories/LINEAGE.md` — Intellectual lineage across early works.
  - `theories/becoming/topics/PROVENANCE.md` & `PROVENANCE.zh.md` — Bilingual provenance documentation.
  - `sources/2022-04-07_World-of-Possibilities.txt` — Recovered 2022 seed text (where the self-reference limit first appeared).

## `premises_and_limits`

- **One-root boundary ("一根之界")**: Oct 2026 audits established that 50 of 117 core claims could not be stated without explicit quantity/accounting premises (`E2`, see [`../../archaeology/epochs/01-genesis-and-foundations.zh.md`](../../archaeology/epochs/01-genesis-and-foundations.zh.md)). Do not treat pre-cutover `Becoming` prose as proving everything from zero assumptions.
- **Historical naming & codenames**: `daoli-ucic-metatheory/` and pre-cutover chapters retain historical track identifiers and terminology from E2–E6; keep historical codenames out of the 7 front-door files (`README.md`, `THEWAY.md`, `docs/README.md`, etc.).
- **Historical unbuilt code**: None of the unpacked `.lean` files are wired into `formal/lakefile.toml`.

## `how_to_plug_into_spine`

1. **Never import directly from `history/`**.
2. Use `Becoming/Kernel` and `theories/becoming/chapters/` to audit the provenance and missing derivation chains of premises currently assumed in `formal/Dao/Core/`.
3. If an archived metatheory or composition lemma is needed on `HEAD`, port it cleanly into `formal/Dao/Core/` (zero axioms, `Init`-only) or `formal/Dao/Computation/` (per `formal/layers.toml`) and verify via `formal/Dao/Test/Axioms.lean`.
