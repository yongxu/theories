# Piece: Physics & Quantum (`physics-and-quantum`)

- **id**: `piece-physics-and-quantum`
- **source_ref**: `archive/v1-final` (Lean packages & `unclaimed-physics-frontiers-wave4`) & `refs/salvage/37papers-remediated-20261210` (remediated physics papers)
- **commit**: `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb` (`archive/v1-final`); `add3cf57031f123d5ecee649e2e5015c8c825e55` (`refs/salvage/37papers-remediated-20261210`)
- **status**: `historical-unbuilt`
- **horizon_relation**: Preserves the deepest pre-cutover mathematical-physics formalizations and 10 physics papers inside the unified *Seeing the Way* panorama (*生生之问* across causal structure, quantum information, and spacetime geometry). Kept explicitly legible on `HEAD` without evicting non-Alignment territories and without borrowing their mathematical prestige as Alignment evidence.

## `what_is_here`

148 text files (6.11 MB, 5 sanitized for local machine paths; see [`../MANIFEST.json`](../MANIFEST.json)):

- **Archived Lean 4 packages (`lean/`)** (from `archive/v1-final`):
  - `lean/quantum-operator-layer/` — Finite-dimensional quantum operator algebra and channel layer.
  - `lean/umegaki-dpi/` — Finite-dimensional Kraus-channel quantum relative entropy Data Processing Inequality (`UmegakiDPI/Core.lean`, `umegakiRelEntMat_dpi_kraus`).
  - `lean/quantum-uniqueness/` — Boxworld / causal-flux constraints toward quantum uniqueness.
  - `lean/causal-space-projection/` — Causal space projection formalism.
  - `lean/cfp9-analytic-quantum-frontiers/` — Analytic quantum frontiers, including `PowersTypeIIIFactors.lean` (which calls `UmegakiDPI` in both directions to prove dilation/partial-trace equality).
  - `lean/typeiii-qnec/` — Type III modular / QNEC exploration.
  - `lean/lorentzian-spacetime-gravity/` — Lorentzian variational geometry, including `PalatiniVariation.lean` (metric compatibility, Christoffel connection, and Einstein equation under explicit variational assumptions).
- **Remediated Physics Papers (`papers/`)** (9 from `refs/salvage/37papers-remediated-20261210`, plus `unclaimed-physics-frontiers-wave4` from `archive/v1-final`):
  - `complex-spaces-situations-and-projections/`, `inevitable-laws-and-information-loss/`, `multi-observer-local-friendliness/`, `causal-flux-and-quantum-uniqueness/`, `beyond-copenhagen-ontic-foundations/`, `multi-observer-qrf-and-emergent-gravity-frontier/`, `unclaimed-physics-frontiers-wave3/`, `unclaimed-physics-frontiers-wave4/`, `emergent-spacetime-and-gravity-window/`, `finite-capacity-information-flow-and-relational-language/`.

## `premises_and_limits`

- **Anti-borrowed-prestige firewall**: These proofs are genuine Mathlib formalizations of quantum information and variational geometry (Axis 1), NOT proofs of AI Alignment theorems (Axis 2). Never cite `UmegakiDPI` or `PalatiniVariation` as evidence for an Alignment claim.
- **Explicit scope & retractions**:
  - `NonPerturbative2DJTAndPageCurve` and over-broad claims that causal order alone forces Born linearity or 4D spacetime were narrowed or retired (see `DE-13` and [`../../archaeology/ledgers/lean-pre-v1.zh.md`](../../archaeology/ledgers/lean-pre-v1.zh.md)).
  - `lean-toolchain` files inside unpacked directories reflect the pre-cutover snapshot and are NOT compiled by `formal/`.

## `how_to_plug_into_spine`

1. **Never import directly from `history/`**.
2. If a physics or quantum-information research line is explicitly resumed:
   - Harvest only the specific verified theorem modules into a dedicated `formal/Dao/Physics/` slot allowed by `formal/layers.toml` (Rank 2, strictly isolated from `formal/core-isolated`), or extract them into an upstream Mathlib contribution.
   - Check post-cutover physics work in `history/archaeology/ledgers/lean-post-v1.zh.md` (e.g. `propagation/geometry/Observers.lean`) before duplicating effort.
