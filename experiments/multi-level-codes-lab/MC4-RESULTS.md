# MC4 — Pre-Registered Intervention & Real-World Cross-Domain Lab Results

- **Frozen Spec SHA-256 (`MC4-FREEZE-SPEC.json`):** `7303b5c27bb5994722778013278f95724822a0bac87dfb1204da86cd3c49353e`
- **Run UTC:** `2026-12-02T20:06:46Z`
- **Scoreboard:** **4 / 8 PASS**

## 1. Scoreboard

| Prediction | Verdict | Observed | Frozen Threshold |
|---|---|---|---|
| `P-B4` | **PASS** | `{"covered_comp_full_noise0": 1.0, "covered_injectivity_noise0": 1.0}` | `comp_full_covered(9, 0.0) > 0.95 and comp_injectivity_covered(9, 0.0) > 0.95` |
| `P-B5` | **FAIL** | `{"covered_comp_full_noise005": 0.1444, "gain_over_mc3": 0.0796}` | `comp_full_covered(9, 0.05) - 0.064815 > 0.50` |
| `P-C4` | **FAIL** | `{"probed_active_090": 7.6, "probed_mse_090": 0.027511}` | `probed_active(p_eff=0.90) >= 4.0 and probed_mse(p_eff=0.90) < 0.015` |
| `P-C5` | **PASS** | `{"trapped_active": 1.0, "escaped_active": 7.75, "escaped_mse": 0.027386}` | `trapped_active <= 1.1 and escaped_active >= 3.0` |
| `P-R1` | **FAIL** | `{"real_chemical_group_preservation": 0.5104, "null_mean_preservation": 0.4497, "preservation_percentile": 96.03}` | `preservation_percentile > 98.0` |
| `P-R2` | **PASS** | `{"unihan_codepoints": 16825, "unihan_quotient_classes": 7554, "variant_compression_ratio": 0.551, "living_lang_to_script_ratio": 31.07}` | `variant_compression_ratio > 0.15 and living_lang_to_script_ratio > 20.0` |
| `P-R3` | **PASS** | `{"comp_unseen_acc": 1.0, "flat_unseen_acc": 0.0, "unseen_gain": 1.0}` | `comp_unseen_acc - flat_unseen_acc > 0.40` |
| `P-R4` | **FAIL** | `{"unprobed_mse": 0.0625, "probed_mse": 0.051389, "mse_reduction": 0.011111}` | `unprobed_mse > 0.065 and (unprobed_mse - probed_mse) > 0.030` |

## 2. Exp B Intervention — Uncovered vs. Canonical Atomic Coverage (`cap = 9`)

| `noise` | MC3-Style Uncovered Full | Covered Full | Covered Injectivity |
|---|---|---|---|
| 0.0 | 0.1796 | 1.0000 | 1.0000 |
| 0.02 | 0.0944 | 0.4944 | 0.5500 |
| 0.05 | 0.0519 | 0.1444 | 0.4037 |
| 0.15 | 0.0426 | 0.0148 | 0.3222 |
| 0.3 | 0.0463 | 0.0722 | 0.3648 |

## 3. Exp C Probe Sweep Across `2b = 0.70` & Pooled Trap Escape (`bias = 0.35`)

| `p_eff` | `b_eff = b - p_eff/2` | Probed MSE | Probed Active |
|---|---|---|---|
| 0.00 | 0.350 | 0.083325 | 1.00 |
| 0.25 | 0.225 | 0.073725 | 2.00 |
| 0.50 | 0.100 | 0.050501 | 2.00 |
| 0.70 | 0.000 | 0.035052 | 7.25 |
| 0.90 | -0.100 | 0.027511 | 7.60 |
- Absorbing 1-message trap at `p_eff = 0.90`: pure BR `active = 1.00`, `mse = 0.083325`; exploratory `eps = 0.10` escapes to `active = 7.75`, `mse = 0.027386`.

## 4. Real-World Cross-Domain Anchors

- **Real-Bio (Standard IUPAC Genetic Code, 64 codons / 576 single-base transitions):** chemical-group preservation `0.5104` (synonymous `0.2396`) vs. 2,000 degeneracy-preserving nulls `0.4497 ± 0.0321` (percentile `96.03%`).
- **Real-Unicode-CJK (`Unihan_Variants.txt` + ISO 639-3 + ISO 15924):** `16825` variant codepoints across `20952` variant edges compress into `7554` equivalence classes (`compression = 0.5510`); `7021` living individual languages vs. `226` scripts (`ratio = 31.07x`).
- **Real-AI-RL (Compositional REINFORCE on `3x3` seen `6/9`):** compositional unseen `1.0000` vs. flat unseen `0.0000` (gain `+1.0000`).
- **Real-AI-RL (Biased Cheap-Talk REINFORCE, `b = 0.35`):** unprobed MSE `0.062500` (`active = 3.90`) -> probed (`p_eff = 0.90`) MSE `0.051389` (`active = 3.65`, reduction `0.011111`).
