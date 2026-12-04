# `CGG2`: Cognitive Grammar Spec v1/v1.1, 74-Glue Anatomy, 61-Theorem Dissection & `CGG v2.0` Full-Picture Synthesis

**Owner Row:** [`_process/board/rows/CGG2.md`](../../_process/BECOMING-WORKBOARD.md) (`order: 149`, landed on `main`)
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
| [`PRIORITY1-UNITY-BENEATH-LAYERS.md`](PRIORITY1-UNITY-BENEATH-LAYERS.md) / [中文版](PRIORITY1-UNITY-BENEATH-LAYERS.zh.md) | **Priority #1 Breakthrough (`CognitiveSubstrate` `0`-axiom Lean 4):** Unifies `𝒜₀..𝒜₄` under `ValueBase V` + 4 Proved Phase Splits (`ValueBase`, `PhaseSplits`, `UniversalCombinators`) |
| [`lean/CognitiveSubstrate.lean`](lean/CognitiveSubstrate.lean) / [`lean/verify_cognitive_substrate.py`](lean/verify_cognitive_substrate.py) | Standalone 5-module `Init`-only `0`-axiom Lean 4 package (`ValueBase`, `PhaseSplits`, `UniversalCombinators`, `LiveCognition`, `Pragmatics`) — **`420` decls, `118` theorems, `42/42` flagships, `0` axioms, `3/3` tampers** ([receipt](lean/cognitive-substrate-verification.json)) |
| [`live_cognition_lab.py`](live_cognition_lab.py) / [`test_live_cognition_lab.py`](test_live_cognition_lab.py) | **Objective #2 CRN Lab (`N=60` seeds/arm, 5 regimes):** `LiveRevocableCGG` (`100%` `R2`) vs `FrozenCoarse`/`OverFineExhausted`/`GoodhartSelfRefit`, `R3`/`R4` walls, `9/9 OK` ([results](live_cognition_lab_results.json)) |
| [`pragmatics_engine.py`](pragmatics_engine.py) / [`test_pragmatics_engine.py`](test_pragmatics_engine.py) | **Objective #3 Pragmatics Engine:** `6/6 PASS` (`S1` underspec compression, `S2` drift detection, `S3` `止戈`, `S4` `私探`, `S5` `VDPI` metric concepts, `S6` dual firewalls), `10/10 OK` ([results](pragmatics_verification_results.json)) |
| [`full_set_125_dissection.json`](full_set_125_dissection.json) / [`FULL-SET-125-FALSIFICATION-REPORT.zh.md`](FULL-SET-125-FALSIFICATION-REPORT.zh.md) | **Objective #4 Ring 1–3 Benchmark (`125/125` across `41` `.lean` files):** `70/125` (`56.0%`) absorbed, `26` (`20.8%`) Mathlib bridges, `29` (`23.2%`) residual walls ([verifier](verify_full_set_125.py), [receipt](full_set_125_verification_receipt.json)) |
| [`COMPLETE-COGNITIVE-GRAMMAR-V3.md`](COMPLETE-COGNITIVE-GRAMMAR-V3.md) / [中文版](COMPLETE-COGNITIVE-GRAMMAR-V3.zh.md) | **Complete `CGG v3.0` Culmination** unifying Objectives #1–#4 & `CGG1 × CGG2 × CGG3` |
| [`HARMONIZATION-CONTRACT.md`](HARMONIZATION-CONTRACT.md) / [`CROSS-SESSION-HANDOFF.md`](CROSS-SESSION-HANDOFF.md) | Zero-overlap crosswalk & actionable cross-session handoff + North-Star broadcast on `main` |
| [`verify_cgg_dissection.py`](verify_cgg_dissection.py) / [`test_cgg_dissection.py`](test_cgg_dissection.py) | `-B -O`-safe parity verifier & 6-test adversarial tamper suite |
| [`dissection-verification-receipt.json`](dissection-verification-receipt.json) | SHA-256 verification receipt (`74/74` glue, `61/61` theorems, `0` Firewall 2 violations) |

## Reproduce All Verification Suites

```bash
python3 -B -O experiments/cognitive-grammar-dissection/verify_cgg_dissection.py
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_cgg_dissection.py
python3 -B -O experiments/cognitive-grammar-dissection/lean/verify_cognitive_substrate.py
python3 -B -O experiments/cognitive-grammar-dissection/live_cognition_lab.py --write-results
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_live_cognition_lab.py
python3 -B -O experiments/cognitive-grammar-dissection/pragmatics_engine.py --write-results
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_pragmatics_engine.py
python3 -B -O experiments/cognitive-grammar-dissection/verify_full_set_125.py
```
