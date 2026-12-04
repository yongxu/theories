# `CGG2`: Cognitive Grammar Spec v1, 74-Glue Anatomy & 61-Theorem `DaoliNative` Dissection

**Owner Row:** [`_process/board/rows/CGG2.md`](../../_process/board/rows/CGG2.md) (`order: 149`, isolated branch `antigravity/cgg2-grammar-spec-dissection-20261204`)
**Directive:** [`sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-spec-and-61-theorem-dissection.md`](../../sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-spec-and-61-theorem-dissection.md)

## Deliverables (Strictly Disjoint From `CGG1`, `PRC1`, `PRC2`, `daoli-wasm`)

| Artifact | Purpose |
|---|---|
| [`SPEC-V1-SCHEMA.json`](SPEC-V1-SCHEMA.json) | Canonical machine-readable schema: 6 Sorts (`S0..S5`), 5 Combinators (`C1..C5`), 6 Obligations (`OBL_*`), 4 Glue Classes, Wall Taxonomy (`W1..W8`, `W_OTHER`) |
| [`COGNITIVE-GRAMMAR-SPEC-V1.md`](COGNITIVE-GRAMMAR-SPEC-V1.md) / [中文版](COGNITIVE-GRAMMAR-SPEC-V1.zh.md) | Complete formal Cognitive Grammar Spec v1 + §9 Spec v1.1 Empirical Back-Propagation Delta |
| [`glue_74_anatomy.json`](glue_74_anatomy.json) / [`GLUE-74-ANATOMY.zh.md`](GLUE-74-ANATOMY.zh.md) | Exhaustive `74/74` dissection of `daoli-glyph-dag.json["strict_glue"]` with live corpus frequencies (`Class_I=28`, `Class_II=10`, `Class_III=29`, `Class_IV=7`) |
| [`dissection_61_theorems.json`](dissection_61_theorems.json) / [`THEOREMS-61-DISSECTION-REPORT.zh.md`](THEOREMS-61-DISSECTION-REPORT.zh.md) | Exhaustive `61/61` empirical dissection of `DaoliNativeKernel.lean` (41), `DaoliNativePeriphery.lean` (10), and `DaoliNativeSynthesis.lean` (10), plus Spec v1.1 upgrades (`U1..U8`) |
| [`HARMONIZATION-CONTRACT.md`](HARMONIZATION-CONTRACT.md) | Zero-overlap crosswalk & Spec v1.1 handoff contract for `CGG1`, `PRC1`, `PRC2`, and `daoli-wasm` |
| [`verify_cgg_dissection.py`](verify_cgg_dissection.py) / [`test_cgg_dissection.py`](test_cgg_dissection.py) | `-B -O`-safe parity verifier & adversarial tamper test suite |
| [`dissection-verification-receipt.json`](dissection-verification-receipt.json) | SHA-256 verification receipt (`74/74` glue, `61/61` theorems, `0` Firewall 2 violations) |

## Reproduce Verification

```bash
python3 -B -O experiments/cognitive-grammar-dissection/verify_cgg_dissection.py --write-receipt
python3 -B -O -m unittest -v experiments/cognitive-grammar-dissection/test_cgg_dissection.py
```
