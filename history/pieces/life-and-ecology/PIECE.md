# Piece: Life & Ecology (`life-and-ecology`)

- **id**: `piece-life-and-ecology`
- **source_ref**: `archive/v1-final` (Lean & empirical reports) & `refs/salvage/37papers-remediated-20261210` (remediated life/ecology papers)
- **commit**: `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb` (`archive/v1-final`); `add3cf57031f123d5ecee649e2e5015c8c825e55` (`refs/salvage/37papers-remediated-20261210`)
- **status**: `historical-unbuilt`
- **horizon_relation**: Anchors *生生之问* in biological, evolutionary, and ecological dynamics — preserving both the real-valued free-energy counting bridge (`FreeEnergyReals`) and the decisive empirical ecological falsifications (`UE31b`, `MQ3`, `MQ6`, obligate mutualism, self-rewarding locks) that forced the project to abandon naive 1D collapse predictors (`DE-20`) and crystallize `验 ⊭`.

## `what_is_here`

39 text files (1.28 MB, 3 sanitized for local machine paths; see [`../MANIFEST.json`](../MANIFEST.json)):

- **Archived Lean 4 package (`lean/free-energy/`)** (from `archive/v1-final`):
  - Counting-to-reals free-energy bridge (`FreeEnergyReals`) linking discrete L1/L2 accounting to real-valued thermodynamic/free-energy inequalities.
- **Empirical biological & ecological pearl reports (`empirical/`)** (from `archive/v1-final`):
  - `empirical/margin-measured/README.md` — Empirical test of regime margin vs collapse in real ecosystems.
  - `empirical/state-named-in-advance/README.md` — Pre-registered state naming & falsification study.
  - `empirical/ev18-obligate-mutualism/RESULTS.md` — Obligate mutualism empirical results.
  - `empirical/self-rewarding-lock/README.md` — Self-rewarding lock-in ecological/behavioral dynamics report.
- **Remediated Life & Ecology Papers (`papers/`)** (from `refs/salvage/37papers-remediated-20261210`):
  - `evolutionary-blueprint-maya-liangzhi/`, `seeing-the-way-cross-species-conjecture/`, `evolution-selecting-the-way-and-conscience/`, `compression-spillover-and-scope-genesis/`.

## `premises_and_limits`

- **Honest falsifications stay binding (`DE-20`)**: Real biological/ecological datasets (`MQ3` 113 fish populations 0/4 pass; `UE31b` *Tribolium* flour-beetle multi-stage dynamics 0.83 vs 0.004 residual variance; `MQ6` yeast fold-collapse timing 3/10) falsified the universal 1D `RegimeMargin` collapse predictor. Do NOT revive 1D margin collapse claims when drawing analogies to Alignment.
- **Historical vs active papers**: The live post-cutover edition of `compression-spillover-and-scope-genesis` sits in `docs/papers/`; the unpacked copy here is the `refs/salvage/37papers-remediated-20261210` historical baseline.
- **Normative boundary (`独 ⊭`)**: Evolutionary selection or ecological persistence alone cannot entail ethical value (`formal/Dao/Core/Boundaries.lean`, `THEWAY.md`).

## `how_to_plug_into_spine`

1. **Never import directly from `history/`**.
2. To reuse `FreeEnergyReals` or ecological mechanism bridges:
   - Port only the audited theorem into `formal/Dao/` with explicit real-analysis/Mathlib layer placement per `formal/layers.toml`, and state what physical or ecological observables instantiate its premises in the target domain.
3. Any new ecological or cross-species empirical claim must be pre-registered in `empirical/ecological/` against external datasets and explicitly state its falsification and stop conditions.
