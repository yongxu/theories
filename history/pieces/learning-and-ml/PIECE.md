# Piece: Learning & Machine Learning (`learning-and-ml`)

- **id**: `piece-learning-and-ml`
- **source_ref**: `archive/v1-final`
- **commit**: `51a1415c6735e7d335ae750331a5ea5ef3d6c4eb`
- **status**: `historical-unbuilt`
- **horizon_relation**: Supplies the formal statistical-learning theory foundation (CMI, HRS SGD stability, Attention-SVM, VC/Rademacher) and pre-cutover empirical ML pearls (grokking phase transitions, transformer superposition guard, robotics frontiers, and compression-spillover trials) inside the single Living Panorama. Connects to Alignment whenever learning stability, representation steering, or generalization under distribution shift bears on monitorability (`验 ⊭`) or guard efficacy.

## `what_is_here`

64 text files (3.21 MB, 2 sanitized for local machine paths; see [`../MANIFEST.json`](../MANIFEST.json)):

- **Archived Lean 4 package (`lean/statistical-learning-bounds/`)**:
  - Mathlib-backed formalization covering Conditional Mutual Information (`InformationTheoreticCMI.lean`, including Xu–Raginsky generalization bounds and Gaussian memorization witnesses separating infinite MI from finite CMI), Hardt–Recht–Singer SGD stability, Attention-SVM margin geometry, and `VCRademacher` bridges.
- **Empirical ML pearl reports & suites (`empirical/`)**:
  - `empirical/grokking-scaling-phase-lab/RESULTS.md` — Grokking scaling & phase-transition results report.
  - `empirical/transformer-superposition-guard/` — Transformer superposition & guard empirical suite.
  - `empirical/dl-frontiers-robotics-lab/` — Deep learning frontiers & robotics control trial suite.
  - `empirical/compression-spillover-trial/REPORT.md` — Pre-registered compression-spillover trial report.

## `premises_and_limits`

- **Dual-axis distinction**: `StatisticalLearningBounds` is strong standalone Mathlib formalization (Axis 1), while its direct bridge to LLM alignment boundaries remains unproven unless explicitly instantiated (Axis 2). Never cite textbook CMI/VC bounds as proof of real-LLM alignment safety.
- **Historical unbuilt code**: `lean/statistical-learning-bounds/` depends on the archived Lean/Mathlib environment in `archive/v1-final` and is NOT built by `formal/lakefile.toml`.
- **Empirical contact discipline**: Keep synthetic/toy ML trials strictly separated from real open-weight GPU/LLM evidence (`empirical/llm/`) and check `DE-19` & `DE-22` (100% held-out accuracy or linear probe readability does NOT entail interventional or behavioral generalization).

## `how_to_plug_into_spine`

1. **Never import directly from `history/`**.
2. To promote a learning-theory theorem into the active formal spine:
   - Place Mathlib-dependent theorems only in an explicitly permitted Rank-2 `Dao.Learning.*` module per `formal/layers.toml` (keeping `formal/core-isolated` strictly `Init`-only), or extract as a standalone Mathlib PR candidate.
3. To re-run or extend an empirical ML pearl:
   - Copy the needed script into `empirical/` with a frozen preregistration, record its substrate (`external-model` vs `author-built`), and compare against the simplest null/provenance baseline before claiming gain.
