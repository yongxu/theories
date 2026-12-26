# `wen/classical/` — Retired Python Discourse Prototype (`RETIRED` 2026-12-20)

> **Status: `RETIRED` (2026-12-20).** The frozen Python `wen/classical/discourse/` stack (`15` files: `11` `.py` runtime modules totaling `3,891` LOC, `3` `.md` reports/sheets, `1` `.json` key) and its `5` discourse-only test files (`wen/classical/tests/test_*.py`, `1,772` LOC) have been cleanly retired. Full historical snapshot is preserved at salvage ref `refs/salvage/wen-classical-discourse-2026-12-20` (inspect with `git show refs/salvage/wen-classical-discourse-2026-12-20:wen/classical/discourse/<file>`).
> **Active replacement:** All live classical-skin work lives in Rust [`wen/crates/daoli-wen-skin/`](../crates/daoli-wen-skin/) (`classical::general`); the frozen bracketless signature skin lives in [`wen/crates/daoli-wen-skin-legacy/`](../../history/wen-legacy-archive-20261226/crates/daoli-wen-skin-legacy/) (keyword table: `src/lexer.rs` `CLASSICAL_KEYWORDS`; notation table: `notation/trunk.tsv`). Verify with:
> `CARGO_BUILD_JOBS=2 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin-legacy --test classical_gates`
> **M2 sheet note:** The retired 10-item M2 sheet carried label `ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL` — abbreviation-lookup & syntax check only, NOT a real alignment judgment blind trial.

Earlier in M2, Step-1 mechanical surface files (`14` files: `compiler.py`, `verdict_bridge.py`, `wenz_codec.py`, `keyword_bindings.json`, `grammar.ebnf`, `ast_schema.json`, `STYLE_COMPARISON.zh.md`, `examples/*.wenc`, and legacy tests) and superseded M0 sentence-enum files (`7` files: `experiment_m0.py`, `M0_PROOF_OF_LIFE.zh.md`, `classical_zh_codec.py`, `binary_codec.py`, and their 3 tests) were retired, eradicating all `; @bridge` sidecar headers.

## Surviving Artifacts in This Directory

- **Layer 0 · 理 (Lean Zero-Axiom Basis & Pullbacks — live in `formal/`)**
  - [`formal/Dao/Core/Basis.lean`](../../history/pieces/formal-retired/2026-12/Basis.lean) — zero-copy Rank-0 façade re-exporting 6 independent primitives (`Process`, `Closed`, `Gfp`, `Lfp`, `OrderedScale`, `HorizonAtlas`), `#[]` zero axioms.
  - [`formal/Dao/Alignment/BasisPullbacks.lean`](../../history/pieces/formal-retired/2026-12/BasisPullbacks.lean) — 5 pullbacks (`ad1OverlapPullback`, `landedCatchPullback`, `snowCrabConcurrentPullback`, `brakeReviewPullback`, `macroUnitPullback`) + 6 constructive independence witnesses, `#[]` zero axioms.
- **Historical Direction Anchor**
  - [`SEED-CRYSTAL-DIRECTION.zh.md`](SEED-CRYSTAL-DIRECTION.zh.md) — architectural direction anchor and M0→M1→M2 record (stop-line breach rationale for freezing and retiring `discourse/`).

## Retired Files (Recoverable from `refs/salvage/wen-classical-discourse-2026-12-20`)

- `discourse/` (`15` files): `__init__.py`, `articulation.py`, `blind_trial_m2.py`, `compositional.py`, `idiomatic_parity.py`, `m1_live_bridge.py`, `semantics.py`, `codecs/{__init__,comp_zh_codec,idiomatic_zh_codec,protocol}.py`, `IDIOMATIC_COMPARISON.zh.md`, `M1_INTEGRATED_REPORT.zh.md`, `M2_BLIND_TRIAL_SHEET.zh.md`, `M2_BLIND_TRIAL_KEY.json`.
- `tests/` (`5` files, all exclusively importing `discourse`): `test_blind_trial_m2.py`, `test_discourse_compositional.py`, `test_discourse_core.py`, `test_discourse_m1.py`, `test_idiomatic_zh.py`.

## Live Downstream Re-Pointing

- [`wen/atlas/scripts/atlas_tool.py`](../atlas/scripts/atlas_tool.py) Tab-6 (`load_classical_keywords`) now reads static tables directly from `wen/crates/daoli-wen-skin-legacy/src/lexer.rs` (`CLASSICAL_KEYWORDS`) and `wen/crates/daoli-wen-skin-legacy/notation/trunk.tsv` (schema `daoli-wen-skin-static-v1`).
