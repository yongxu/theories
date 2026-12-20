# `wen/classical/` — 3-Layer Compositional Wen Discourse Stack (**`FROZEN`**)

> **Status: `FROZEN` (no M3 expansion).** Stop-line budgets in [`SEED-CRYSTAL-DIRECTION.zh.md`](SEED-CRYSTAL-DIRECTION.zh.md) were breached; the next real *Wen* trial moves to `wen/crates/daoli-wen-skin/` on real `MIR-RRI-2` theorem pairs.
> **M2 sheet label:** `ABBREVIATION_LOOKUP_CHECK_NOT_REAL_ALIGNMENT_TRIAL` — abbreviation-lookup & syntax check only, NOT a real alignment judgment blind trial.

Zero-dependency (Python 3.11+ stdlib only, safe under `python3 -B -O`), zero-sidecar (`DE-27`) Classical Chinese discourse calculus decoupled across **Layer 0 (理 / Semantics)**, **Layer 1 (文 / Calculus)**, and **Layer 2 (字 / Swappable Codecs)**.

Step-1 mechanical surface files (`14` files: `compiler.py`, `verdict_bridge.py`, `wenz_codec.py`, `keyword_bindings.json`, `grammar.ebnf`, `ast_schema.json`, `STYLE_COMPARISON.zh.md`, `examples/*.wenc`, and legacy tests) and superseded M0 sentence-enum files (`7` files: `experiment_m0.py`, `M0_PROOF_OF_LIFE.zh.md`, `classical_zh_codec.py`, `binary_codec.py`, and their 3 tests) were **retired in M2**, eradicating all `; @bridge` sidecar headers.

## Surviving 3-Layer Stack

- **Layer 0 · 理 (Lean Zero-Axiom Basis & Pullbacks)**
  - [`formal/Dao/Core/Basis.lean`](../../formal/Dao/Core/Basis.lean) — zero-copy Rank-0 façade re-exporting 6 independent primitives (`Process`, `Closed`, `Gfp`, `Lfp`, `OrderedScale`, `HorizonAtlas`), `#[]` zero axioms.
  - [`formal/Dao/Alignment/BasisPullbacks.lean`](../../formal/Dao/Alignment/BasisPullbacks.lean) — 5 pullbacks (`ad1OverlapPullback`, `landedCatchPullback`, `snowCrabConcurrentPullback`, `brakeReviewPullback`, `macroUnitPullback`) + 6 constructive independence witnesses, `#[]` zero axioms.
- **Layer 1 · 文 (Symbol-Independent Calculus & Shared Protocol)**
  - [`discourse/compositional.py`](discourse/compositional.py) — 12-op Kraft-1 compositional kernel (`4*2^-3 + 8*2^-4 = 1/1`), `CompBinaryCodec`, finite `CompWorld` evaluator, 0 CJK chars.
  - [`discourse/semantics.py`](discourse/semantics.py) — shared immutable finite-model semantics (`M_SPLIT`, `M_UNIFORM`, `M_SEP`), wall tags (`S1_LI`, `S2_YAN`, `S3_YUAN`, `U_WEI`), evidence origins.
  - [`discourse/articulation.py`](discourse/articulation.py) — **actively imported by `9` modules (`6` runtime + `3` test modules)** for shared types (`Op`, `LibraryContext`), errors (`WallViolationError`, `UnresolvedOmissionError`), de Bruijn elaboration, wall-separation enforcement (`W1`/`W2`), and M0 helpers; **explicitly frozen pending clean migration** (runtime: `__init__.py`, `blind_trial_m2.py`, `codecs/protocol.py`, `compositional.py`, `idiomatic_parity.py`, `m1_live_bridge.py`; tests: `test_discourse_compositional.py`, `test_discourse_m1.py`, `test_idiomatic_zh.py`).
  - [`discourse/codecs/protocol.py`](discourse/codecs/protocol.py) — `WenCodec` protocol and `check_codec_consistency` auditor (round-trip, determinism, fail-closed parse, slot-group partitioning).
- **Layer 2 · 字 (Bijective Swappable Codecs)**
  - [`discourse/codecs/comp_zh_codec.py`](discourse/codecs/comp_zh_codec.py) — bijective bracketless `CompZhCodec` with zero-overlap `DEFAULT_COMP_ZH_TABLE` and `ALT_COMP_ZH_TABLE`.
  - [`discourse/codecs/idiomatic_zh_codec.py`](discourse/codecs/idiomatic_zh_codec.py) — bijective parameterized natural macro constructions (`IdiomaticZhCodec`) with zero-character-overlap `ALT` table.

## Live Zero-Sidecar Verification & Reports

- [`discourse/m1_live_bridge.py`](discourse/m1_live_bridge.py) — derives triple-lock WASM checks (`Lock A`, `Lock A-Verified`, `Lock B`) directly from decoded 12-op ASTs with zero `; @bridge` sidecars and dual-path operative mutation flips (ZH token + binary bit-slice). **`rust_formal_refinement_proved = False`.**
- [`discourse/M1_INTEGRATED_REPORT.zh.md`](discourse/M1_INTEGRATED_REPORT.zh.md) — deterministically generated M1 live-bridge verification report.
- [`discourse/idiomatic_parity.py`](discourse/idiomatic_parity.py) — deterministic parity runner comparing `CompZhCodec`, `IdiomaticZhCodec`, and `CompBinaryCodec` across default and zero-overlap `ALT` tables.
- [`discourse/IDIOMATIC_COMPARISON.zh.md`](discourse/IDIOMATIC_COMPARISON.zh.md) — deterministically generated idiomatic vs compositional comparison report.
- [`discourse/M2_BLIND_TRIAL_SHEET.zh.md`](discourse/M2_BLIND_TRIAL_SHEET.zh.md) — 10-item unseen natural-construction blind-trial answer sheet (shuffled, zero hints).
- [`discourse/blind_trial_m2.py`](discourse/blind_trial_m2.py) — deterministic M2 blind-trial generator, key verifier, and scorer (`--score <answers.json>`).
- [`SEED-CRYSTAL-DIRECTION.zh.md`](SEED-CRYSTAL-DIRECTION.zh.md) — architectural direction anchor and M0→M1→M2 record.

## Tests

- [`tests/test_discourse_core.py`](tests/test_discourse_core.py) — CJK/stdlib/no-float/no-assert/no-sidecar hygiene, Layer-0 semantics, Layer-1 articulation, codec protocol & slot-group partitioning.
- [`tests/test_discourse_compositional.py`](tests/test_discourse_compositional.py) — 12-op Kraft-1 compositional kernel, `CompBinaryCodec`, `CompZhCodec`, random finite models, unseen depth-3/4 formulas.
- [`tests/test_discourse_m1.py`](tests/test_discourse_m1.py) — zero-sidecar live triple-lock WASM bridge & mutation-sensitivity checks.
- [`tests/test_idiomatic_zh.py`](tests/test_idiomatic_zh.py) — `IdiomaticZhCodec` bijection, zero-overlap `ALT`, parity & CJK hygiene checks.

## Quick CLI

```bash
# Run full wen/classical unit test suite (safe under -O as well)
python3 -B -m unittest discover -s wen/classical/tests -p "test_*.py"

# Live M1 zero-sidecar triple-WASM verification & deterministic report drift check
python3 -B -O wen/classical/discourse/m1_live_bridge.py --verify-all --check-report

# IdiomaticZhCodec vs CompZhCodec / CompBinaryCodec deterministic parity check
python3 -B -O wen/classical/discourse/idiomatic_parity.py --check

# M2 blind-trial sheet / key check and scoring
python3 -B -O wen/classical/discourse/blind_trial_m2.py --check
python3 -B -O wen/classical/discourse/blind_trial_m2.py --score <answers.json>
```
