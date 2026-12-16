# Piece: Alignment & Governance (`alignment-and-governance`)

- **id**: `piece-alignment-and-governance`
- **source_ref**: `archive/v1-final` (Lean packages) & `refs/salvage/37papers-remediated-20261210` (`palomar/` & remediated alignment papers)
- **commit**: `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb` (`archive/v1-final`); `add3cf57031f123d5ecee649e2e5015c8c825e55` (`refs/salvage/37papers-remediated-20261210`)
- **status**: `historical-unbuilt`
- **horizon_relation**: Direct ancestor of the active Alignment spine (`formal/Dao/Alignment/`, `docs/LOOP.md`, and live `docs/papers/`). Supplies mechanism-design walls, self-generating folk-theorem duality, compression-spillover formalization, dynamic-cut unification (`UF2`), the remediated Palomar challenge, and the full 12-paper alignment corpus from Dec 2–10.

## `what_is_here`

168 text files (6.92 MB, 16 sanitized for local machine paths; see [`../MANIFEST.json`](../MANIFEST.json)):

- **Archived Lean 4 packages (`lean/`)** (from `archive/v1-final`):
  - `lean/alignment-deep-frontiers/` — Myerson / Bergemann–Morris / Börgers–Börgers–Mendes anti-bribery walls, Ely–Välimäki belief-free co-governance, and deep alignment boundary results.
  - `lean/constructive-synthesis/` — APS self-generation, folk-theorem constructive duals, and synthesis bridges.
  - `lean/compression-spillover/` — Formalization of compression spillover and scope genesis.
  - `lean/unification-frontiers/` — Four-pillar dynamic-cut core (`UF1`/`UF2`).
- **Remediated Palomar challenge (`palomar/`)** (from `refs/salvage/37papers-remediated-20261210`, fixing the pre-cutover `ReadsShare` stateless gap noted in `DE-01`).
- **Remediated Alignment Papers (`papers/`)** (from `refs/salvage/37papers-remediated-20261210`, including `CATALOG.json` and `README.md`):
  - `knowing-from-within/`, `stopping-conflict-zhige/`, `beyond-prestated-frames/`, `compositional-alignment-formal-answer-and-five-walls/` (`P15`, genuinely remediated relative to `archive/v1-final`), `lightweight-runtime-net-gain-prediction/` (`P19`), `alignment-limits-and-co-alignment/`, `mind-genesis-chain-and-persuasive-framing/`, `attention-commons-and-concurrent-framing/`, `real-llm-alignment-walls-and-resident-guard/`, `unified-theory-of-compositional-alignment/`, `beyond-instrumental-convergence-and-meta-attractor/`, `dynamic-cut-and-full-picture-frontiers/`.

## `premises_and_limits`

- **Historical unbuilt code**: The unpacked Lean packages are preserved as read-only source reference (`status: historical-unbuilt`) and are NOT wired into `formal/lakefile.toml` or `formal/Dao/Test/Axioms.lean`.
- **Known overclaims & scope narrows**: Several Dec 2–9 papers and alignment modules required later premise narrowing (see `DE-01`–`DE-08` in [`../../archaeology/ledgers/dead-ends-and-retractions.zh.md`](../../archaeology/ledgers/dead-ends-and-retractions.zh.md)):
  - `PrivateMonitoringBayesianCoGov` proves `3c < n` arithmetic margins (`DE-04`), not unconditional `c < n` resilience.
  - `InstrumentalConvergenceAndMindFormation` / `RelationalReversalOfInstrumentalConvergence` encode payoff inequalities in structure premises (`DE-03`).
  - Active live editions of key alignment papers live in `docs/papers/`; do not treat historical remediated drafts as superseding post-cutover revisions on `HEAD`.
  - Remediated papers and verification logs retain historical internal identifiers; never copy internal codenames into the 7 front-door documents.

## `how_to_plug_into_spine`

1. **Never import directly from `history/`**. `formal/`, `wen/`, `mirror/`, and `empirical/` must have zero build or runtime dependency on `history/`.
2. To promote a single theorem or mechanism into the active Alignment spine:
   - Identify the exact target row in [`../../../docs/LOOP.md`](../../../docs/LOOP.md) and check `DE-01`–`DE-08` first.
   - Port the minimal zero-axiom (`Init`-only) or explicitly scoped Mathlib proof into `formal/Dao/Alignment/` (respecting `formal/layers.toml`), register its theorem in `formal/Dao/Test/Axioms.lean`, and verify with `(cd formal && ./lakew build Dao.Alignment.<Module> Dao.Test.Axioms)`.
   - Distinguish archived models (e.g. `revocableBrakeProcess`) from live `formal/Dao/` models (`constitutionalBrakeProcess`) whenever citing historical papers alongside active proofs.
