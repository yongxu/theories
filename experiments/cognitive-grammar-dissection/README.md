# `CGG2`: Cognitive Grammar Spec v1/v1.1, 74-Glue Anatomy, 61-Theorem Dissection & `CGG v2.0` Full-Picture Synthesis

**Owner Row:** [`_process/board/rows/CGG2.md`](../../_process/board/rows/CGG2.md) (`order: 149`, landed on `main`)
**Directive:** [`sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-spec-and-61-theorem-dissection.md`](../../sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-spec-and-61-theorem-dissection.md)

## Deliverables

| Artifact | Purpose |
|---|---|
| [`SPEC-V1-SCHEMA.json`](SPEC-V1-SCHEMA.json) | Canonical machine-readable schema: 6 Sorts (`S0..S5`), 5 Combinators (`C1..C5`), 6 Obligations (`OBL_*`), 4 Glue Classes, Wall Taxonomy (`W1..W8`, `W_OTHER`) |
| [`COGNITIVE-GRAMMAR-SPEC-V1.md`](COGNITIVE-GRAMMAR-SPEC-V1.md) / [中文版](COGNITIVE-GRAMMAR-SPEC-V1.zh.md) | Formal Cognitive Grammar Spec v1 + §9 Spec v1.1 Empirical Back-Propagation Delta (`U1..U8`) |
| [`glue_74_anatomy.json`](glue_74_anatomy.json) / [`GLUE-74-ANATOMY.zh.md`](GLUE-74-ANATOMY.zh.md) | Exhaustive `74/74` dissection of `daoli-glyph-dag.json["strict_glue"]` (`Class_I=28`, `Class_II=10`, `Class_III=29`, `Class_IV=7`) |
| [`dissection_61_theorems.json`](dissection_61_theorems.json) / [`THEOREMS-61-DISSECTION-REPORT.zh.md`](THEOREMS-61-DISSECTION-REPORT.zh.md) | Exhaustive `61/61` empirical dissection of `DaoliNativeKernel` (`41`), `DaoliNativePeriphery` (`10`), and `DaoliNativeSynthesis` (`10`) |
| [`FULL-COGNITIVE-GRAMMAR-V2.md`](FULL-COGNITIVE-GRAMMAR-V2.md) / [中文版](FULL-COGNITIVE-GRAMMAR-V2.zh.md) | **Full Set (Rings 0–3) + Cross-Pollination (`CGG1 × CGG2 × CGG3 × PRC1/2 × daoli-wasm`) + Complete `CGG v2.0` 4-Axis Judgment Calculus** |
| [`CGG-NORTH-STAR-OBJECTIVES.md`](CGG-NORTH-STAR-OBJECTIVES.md) / [中文版](CGG-NORTH-STAR-OBJECTIVES.zh.md) | **North-Star Objectives & Complete-Form Target**: Priority #1 (inevitable structure beneath layers), Live Cognition (`Γ → Γ'`), Pragmatics, Full-Set Falsification (co-equal with `CB`/`CFP`/Alignment/`生生`) |
| [`PRIORITY1-UNITY-BENEATH-LAYERS.md`](PRIORITY1-UNITY-BENEATH-LAYERS.md) / [中文版](PRIORITY1-UNITY-BENEATH-LAYERS.zh.md) | **Priority #1 Breakthrough (`CognitiveSubstrate` `0`-axiom Lean 4):** Unifies `𝒜₀..𝒜₄` under `ValueBase V` + 4 Proved Phase Splits (`240` decls, `82` thms, `28` flagships, `0` axioms, `3/3` tampers) |
| [`lean/CognitiveSubstrate.lean`](lean/CognitiveSubstrate.lean) / [`lean/verify_cognitive_substrate.py`](lean/verify_cognitive_substrate.py) | Standalone `Init`-only `0`-axiom Lean 4 package (`ValueBase`, `PhaseSplits`, `UniversalCombinators`) + `Lean.collectAxioms` receipt [`cognitive-substrate-verification.json`](lean/cognitive-substrate-verification.json) |
| [`HARMONIZATION-CONTRACT.md`](HARMONIZATION-CONTRACT.md) / [`CROSS-SESSION-HANDOFF.md`](CROSS-SESSION-HANDOFF.md) | Zero-overlap crosswalk & actionable cross-session handoff + North-Star broadcast on `main` |
| [`verify_cgg_dissection.py`](verify_cgg_dissection.py) / [`test_cgg_dissection.py`](test_cgg_dissection.py) | `-B -O`-safe parity verifier & 6-test adversarial tamper suite |
| [`dissection-verification-receipt.json`](dissection-verification-receipt.json) | SHA-256 verification receipt (`74/74` glue, `61/61` theorems, `0` Firewall 2 violations) |

## Reproduce Verification

```bash
python3 -B -O experiments/cognitive-grammar-dissection/verify_cgg_dissection.py
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_cgg_dissection.py
python3 -B -O experiments/cognitive-grammar-dissection/lean/verify_cognitive_substrate.py
```
