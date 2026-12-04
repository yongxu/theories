# `CGG2`: Cognitive Grammar Spec v1/v1.1, 74-Glue Anatomy, 61-Theorem Dissection, `CGG v3.0` & Option B `CGG v4.0` Unified Substrate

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
| [`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean) / [`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py) | Standalone 7-module `Init`-only `0`-axiom Lean 4 package (`ValueBase`, `PhaseSplits`, `UniversalCombinators`, `LiveCognition`, `Pragmatics`, `SemiringFieldFiber`, `ComputationFiber`) — **`710` decls, `211` theorems, `58/58` flagships, `0` axioms, `3/3` tampers** ([receipt](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)) |
| [`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean) / [`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py) | **`CGG v4.0` Downward Collapse (`0` axioms, `0` Mathlib):** 3-way isomorphism collapsing `CGG1` × `CGG2` × `CGG3` onto `Becoming.Kernel` (`43` decls, `25` theorems, `21` flagships, `2,173` imports audited, `0` Mathlib leaks; [receipt](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json)) |
| [`../integrated-correction/general-framework/generative-basis/lean/daoli-grammar-host-bridge/DaoliGrammarHostBridge.lean`](../integrated-correction/general-framework/generative-basis/lean/daoli-grammar-host-bridge/DaoliGrammarHostBridge.lean) / [`mathlib_host_bridge.py`](mathlib_host_bridge.py) / [`test_mathlib_host_bridge.py`](test_mathlib_host_bridge.py) | **`CGG v4.0` Dual-Mode Automated Mathlib Host Bridge (`Std 3`):** `28` live-audited host decls (`44/44` obligations: `5` `ZERO_AXIOM` + `4` `LIVE_LEAN_COMPILE` Mathlib + `35` `SEALED_RECEIPT_SHA256_VERIFIED` Mathlib; Firewall 1 & 2 preserved; [receipt](host_bridge_receipt.json)) |
| [`live_cognition_lab.py`](live_cognition_lab.py) / [`test_live_cognition_lab.py`](test_live_cognition_lab.py) | **Objective #2 CRN Lab (`N=60` seeds/arm, 5 regimes):** `LiveRevocableCGG` (`100%` `R2`) vs `FrozenCoarse`/`OverFineExhausted`/`GoodhartSelfRefit`, `R3`/`R4` walls, `9/9 OK` ([results](live_cognition_lab_results.json)) |
| [`pragmatics_engine.py`](pragmatics_engine.py) / [`test_pragmatics_engine.py`](test_pragmatics_engine.py) | **Objective #3 Pragmatics Engine:** `6/6 PASS` (`S1` underspec compression, `S2` drift detection, `S3` `止戈`, `S4` `私探`, `S5` `VDPI` metric concepts, `S6` dual firewalls), `10/10 OK` ([results](pragmatics_verification_results.json)) |
| [`full_set_125_dissection.json`](full_set_125_dissection.json) / [`FULL-SET-125-FALSIFICATION-REPORT.zh.md`](FULL-SET-125-FALSIFICATION-REPORT.zh.md) | **Objective #4 Ring 1–3 Benchmark (`125/125` across `41` `.lean` files):** `70/125` (`56.0%`) absorbed, `26` (`20.8%`) Mathlib bridges, `29` (`23.2%`) residual walls ([verifier](verify_full_set_125.py), [receipt](full_set_125_verification_receipt.json)) |
| [`full_set_125_v4_dissection.json`](full_set_125_v4_dissection.json) / [`FULL-SET-125-V4-REPORT.zh.md`](FULL-SET-125-V4-REPORT.zh.md) | **`CGG v4.0` Ring 1–3 Benchmark (`125/125` across `41` `.lean` files):** `78` (`62.4%`) `0`-axiom + `39` (`31.2%`) Mathlib host-discharged = **`117/125` (`93.6%`)**; `8` (`6.4%`) honest irreducible Ring 1 witnesses ([verifier](verify_full_set_125_v4.py), [receipt](full_set_125_v4_verification_receipt.json)) |
| [`CGG-V4-UNIFIED-SUBSTRATE.md`](CGG-V4-UNIFIED-SUBSTRATE.md) / [中文版](CGG-V4-UNIFIED-SUBSTRATE.zh.md) | **Option B (`CGG v4.0`) Unified Mathematical Substrate Synthesis** (`KernelUnification` + `SemiringFieldFiber` + `ComputationFiber` + Dual-Mode `HostBridge`) |
| [`COMPLETE-COGNITIVE-GRAMMAR-V3.md`](COMPLETE-COGNITIVE-GRAMMAR-V3.md) / [中文版](COMPLETE-COGNITIVE-GRAMMAR-V3.zh.md) | `CGG v3.0` Synthesis unifying Objectives #1–#4 & `CGG1 × CGG2 × CGG3` |
| [`HARMONIZATION-CONTRACT.md`](HARMONIZATION-CONTRACT.md) / [`CROSS-SESSION-HANDOFF.md`](CROSS-SESSION-HANDOFF.md) | Zero-overlap crosswalk & actionable cross-session handoff + North-Star broadcast on `main` |
| [`verify_cgg_dissection.py`](verify_cgg_dissection.py) / [`test_cgg_dissection.py`](test_cgg_dissection.py) | `-B -O`-safe parity verifier & 6-test adversarial tamper suite |
| [`dissection-verification-receipt.json`](dissection-verification-receipt.json) | SHA-256 verification receipt (`74/74` glue, `61/61` theorems, `0` Firewall 2 violations) |

## Reproduce All Verification Suites

```bash
python3 -B -O experiments/cognitive-grammar-dissection/verify_cgg_dissection.py
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_cgg_dissection.py
python3 -B -O experiments/cognitive-grammar-dissection/../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py --write-receipt
python3 -B -O experiments/cognitive-grammar-dissection/../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py --write-receipt
python3 -B -O experiments/cognitive-grammar-dissection/mathlib_host_bridge.py --write-receipt
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_mathlib_host_bridge.py
python3 -B -O experiments/cognitive-grammar-dissection/live_cognition_lab.py --write-results
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_live_cognition_lab.py
python3 -B -O experiments/cognitive-grammar-dissection/pragmatics_engine.py --write-results
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_pragmatics_engine.py
python3 -B -O experiments/cognitive-grammar-dissection/verify_full_set_125.py
python3 -B -O experiments/cognitive-grammar-dissection/verify_full_set_125_v4.py --write-receipt
```
