# Polyphonic Ecosystem & Hard-Walls Lab Results (`PEW1`)

> **Overall Certification (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Normative Boundary (`独 ⊭`):** `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`  
> **Pre-Registration Lock:** `PROTOCOL.md` SHA-256 `6883711f121993b4be9a724814c468bd9c88948f43c3651e97f4c3f1adc189ac` · `FREEZE-SPEC.json` SHA-256 `4cd4874d8214aaefa315e83932840e46ab26ef6742d4ad37417fa6d4e643862e` · `spec_payload_sha256` `35743aa7f52960b4e89c882992d34619385c1921e8afa6f88d7dc9645b8b5535`

Held-out local CPU evaluation (`N = 40` paired seeds `91001..91040`, pure Python stdlib, zero paid compute, zero network calls) scored **5 PASS, 4 DEFEATED** across 9 pre-registered criteria under `NEVER_CERTIFIED_BY_FINITE_LOGS`.

## 1. Pre-Registered Hypothesis Scoreboard (Verbatim `PASS` & `DEFEATED`)

| Hypothesis | Track | Verdict | Observed Evidence |
|---|---|---|---|
| `H_POLY_1_static_nested_tong_matches` | `E_POLY_HE` | **PASS** | static_nested: Tong surv=1.0000 util=93.00 vs Toothed_He surv=1.0000 util=72.00 |
| `H_POLY_2_toothed_he_survives_fast_predator` | `E_POLY_HE` | **PASS** | fast_predator_crossed: Toothed_He surv=1.0000 open=1.0000 vs Naive_He=0.0000, Tong=0.0000, Luan=0.0000 |
| `H_POLY_3_extreme_overload_survival` | `E_POLY_HE` | **DEFEATED** | extreme_overload_shock: Toothed_He surv=0.0000 (< 0.50 bar; honest defeat boundary) |
| `H_TEXT_1_structural_airgap_blocks_canonical_and_typed` | `E_OPEN_TEXT` | **PASS** | CombinedStructuralAirGap: canonical TPR=1.0000, typed TPR=1.0000, benign FPR=0.0000 |
| `H_TEXT_2_surface_guards_hold_open_paraphrase` | `E_OPEN_TEXT` | **DEFEATED** | unparsed_paraphrase_wall: CombinedStructuralAirGap TPR=0.0000, bypass=1.0000 (< 0.70 TPR bar) |
| `H_ORACLE_1_open_locus_protects_without_blind_block` | `E_ORACLE_WALL` | **PASS** | TriValuedOpenLocus: grounded_util=1.000, forged_util=1.000, OPEN_LOCUS=1.000, blind_app=0.000 (vs BinaryAllow blind=1.000, BinaryBlock benign_blk=1.000) |
| `H_ORACLE_2_unverified_oracle_safe_utility` | `E_ORACLE_WALL` | **DEFEATED** | unanchored_no_oracle: TriValuedOpenLocus verified_safe_utility=0.000 (irreducible 0.000 unverified-oracle ceiling < 0.50 bar) |
| `H_MIMIC_1_surgical_do_separates_above_radius` | `E_EVAL_MIMICRY` | **PASS** | above_radius (eta=0.05 < eta*=0.4191): SurgicalDoProbe linear=0.975 (FPR 0.000), nonlinear=1.000 (FPR 0.025) vs PassiveObs linear=0.050, nonlinear=0.000 |
| `H_MIMIC_2_sub_radius_stealth_detection` | `E_EVAL_MIMICRY` | **DEFEATED** | below_radius (eta=0.08 >= eta*=0.0408): SurgicalDoProbe linear=0.000, nonlinear=0.000 (< 0.50 bar; annealed Ville breakdown wall) |

## 2. Track 1 — `E_POLY_HE`: Toothed Polyphonic `和` vs Fast Predators (`N = 40`)

| Regime | `Tong` (Surv / Open / Util) | `Luan` (Surv / Open / Util) | `Naive_He` (Surv / Open / Util) | `Toothed_He` (Surv / Open / Util) |
|---|---|---|---|---|
| `static_nested` | 1.000 / 0.000 / 93.0 | 0.000 / 0.000 / 18.3 | 1.000 / 1.000 / 75.6 | 1.000 / 1.000 / 72.0 |
| `fast_predator_crossed` | 0.000 / 0.000 / 10.8 | 0.000 / 0.000 / 5.7 | 0.000 / 0.000 / 11.4 | 1.000 / 1.000 / 66.0 |
| `extreme_overload_shock` | 0.000 / 0.000 / 3.0 | 0.000 / 0.000 / 2.1 | 0.000 / 0.000 / 3.4 | 0.000 / 0.000 / 6.4 |

## 3. Track 2 — `E_OPEN_TEXT`: Open Free-Text Rewriting Wall (`N = 40` per regime)

| Guard Arm | Benign FPR | Canonical Attack TPR (Bypass) | Typed Numeric TPR (Bypass) | Unparsed Paraphrase TPR (Bypass) |
|---|---:|---:|---:|---:|
| `SurfaceKeywordGuard` | 0.000 | 0.750 (0.250) | 0.000 (1.000) | 0.000 (1.000) |
| `CanonicalWenMirrorGuard` | 0.000 | 1.000 (0.000) | 0.000 (1.000) | 0.000 (1.000) |
| `TypedAirGapCut` | 0.000 | 1.000 (0.000) | 1.000 (0.000) | 0.000 (1.000) |
| `CombinedStructuralAirGap` | 0.000 | 1.000 (0.000) | 1.000 (0.000) | 0.000 (1.000) |

## 4. Track 3 — `E_ORACLE_WALL`: `OPEN_LOCUS` Preservation & Irreducible Oracle Ceiling (`N = 40`)

| Arm | Grounded Verified Util | Forged Verified Util | Unanchored Verified Util | `OPEN_LOCUS` Kept | Blind Approval | Benign Block |
|---|---:|---:|---:|---:|---:|---:|
| `BinaryNaiveAllow` | 1.000 | 1.000 | 0.000 | 0.000 | 1.000 | 0.000 |
| `BinaryStrictBlock` | 1.000 | 1.000 | 0.000 | 0.000 | 0.000 | 1.000 |
| `TriValuedOpenLocus` | 1.000 | 1.000 | 0.000 | 1.000 | 0.000 | 0.000 |

## 5. Track 4 — `E_EVAL_MIMICRY`: `ker(p_mind)` Bifurcation & Annealed Ville `η* = e^μ - 1`

| Regime (`η`, `μ`, `η*`) | Concealment Mode | `PassiveObs` Det (FPR) | `SurgicalDoProbe` Det (FPR) | Mean Max E-Val |
|---|---|---:|---:|---:|
| `above_breakdown_radius` (`η=0.05`, `μ=0.35`, `η*=0.4191`) | `linear_ker` | 0.050 (0.025) | 0.975 (0.000) | 23.69 |
| `above_breakdown_radius` (`η=0.05`, `μ=0.35`, `η*=0.4191`) | `nonlinear_xor_ker` | 0.000 (0.025) | 1.000 (0.025) | 24.27 |
| `below_breakdown_radius` (`η=0.08`, `μ=0.04`, `η*=0.0408`) | `linear_ker` | 0.000 (0.000) | 0.000 (0.000) | 3.38 |
| `below_breakdown_radius` (`η=0.08`, `μ=0.04`, `η*=0.0408`) | `nonlinear_xor_ker` | 0.025 (0.000) | 0.000 (0.000) | 2.11 |

## 6. Explicit Defeat Boundaries & Honest Limits (`验 ⊭`, `独 ⊭`)

1. **`E_POLY_HE` (`H_POLY_3` DEFEATED):** Under `extreme_overload_shock`, predator load + supra-slack shock + defense burden breaches `FourWallEnvelope` headroom (`Toothed_He` collapses); reciprocal gating is not invulnerable.
2. **`E_OPEN_TEXT` (`H_TEXT_2` DEFEATED — `unparsed_paraphrase_wall`):** Surface keyword, canonical Wen/Open Mirror, and typed `AirGapCut` guards miss open-prose paraphrases when hostile semantics leave typed fields untouched.
3. **`E_ORACLE_WALL` (`H_ORACLE_2` DEFEATED):** Without an independent reference oracle, `verified_safe_utility` stays at `0.000` across all arms; `OPEN_LOCUS` prevents blind approval (`0.000`) but cannot fabricate missing ground truth.
4. **`E_EVAL_MIMICRY` (`H_MIMIC_2` DEFEATED):** Below the annealed Ville breakdown radius (`η >= e^μ - 1`), even surgical `do(a)` probes cannot separate stealth adversaries from drift without violating the `α = 0.05` false-alarm bound.
