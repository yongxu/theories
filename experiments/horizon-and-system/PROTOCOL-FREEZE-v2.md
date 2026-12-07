# `EV19-v2` Stage 2 — Pre-Registered Real Biological Evolution Blind Protocol Freeze

> **Freeze Anchor (`FREEZE-SPEC-v2.json`):**
> - **SHA-256:** `524d57e03aefeec994842116225c656dbf28a9daeb21729d3caf08fbbeeaff17` (`5,120 B`)
> - **Status:** `frozen_awaiting_single_shot_heldout_score` (`data_opened: false`, zero outcome values inspected)
> - **External CC0-1.0 Dataset (`Zenodo 5165256` / Dryad `doi:10.5061/dryad.34tmpg4kw`):** Figueiredo, Wagner & Kümmerli (2021) *Molecular Ecology* 30(20):5157–5169 (`Figueiredo_etal_data.xlsx` SHA-256 `1509d97b97788905e0e344be6e36966920933694861340b63e84a0f91ebb3e42`, `701,238 B`; `Figueiredo_et_al_ReadMe.docx` SHA-256 `f3f25f5d858430729c67fd6134a8063e88a2c87d9d5770e1c54ae5a8bfcca088`, `16,084 B`)
> - **Authorization:** [`2026-12-07-ev19-v2-real-bio-authorization.md`](../../sources/15-codex-theory-conversations/2026-12-07-ev19-v2-real-bio-authorization.md)
> - **Boundary:** `overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `normative_boundary: PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)
> - **Preserved `v1` Artifacts:** [`PROTOCOL-FREEZE.md`](PROTOCOL-FREEZE.md) & [`STAGE3-DATA-AUDIT.md`](STAGE3-DATA-AUDIT.md) remain unmodified (`CONV1`/`CONV2` locks intact).

---

## 1. Premise Mapping & Out-of-Regime Split

- **Correspondence Map (`EV17` + `OCB2` + `LD3` + `SR3` + `I2891011 Item 9/10`):**
  - Shared condition: extracellular pyoverdine iron-scavenging public good pool.
  - Renewal: cooperator pyoverdine investment `PVD/OD`.
  - Exogenous replenishment shield (`I2891011 Item 10`): `Iron` ∈ `{Low: 0, Intermediate: 1, High: 2}`.
  - Conditions-apart spatial split (`EV17`): `Viscosity` ∈ `{Low: 0, Intermediate: 1, High: 2}`.
  - Independent third-party recipient support (`LD3` / `WhatLasts`): `Fig.5+TableS5` `change_OD` (siderophore-null mutant growth fed evolved clone supernatant relative to ancestral supernatant).
- **Out-of-Regime Transfer Split (Fixes `v1` Cross-Regime Lookup Bug & Avoids 5-Point Checkerboard Degeneracy):**
  - **Calibration stencil (`5` regimes covering all 3 Iron × 3 Viscosity levels):** `calibration_treatments = {1, 2, 5, 6, 9}` (`(Low,Low)`, `(Int,Low)`, `(Int,Int)`, `(High,Int)`, `(High,High)`).
  - **Unseen held-out regimes (`4` regimes covering all 3 Iron × 3 Viscosity levels):** `heldout_treatments = {3, 4, 7, 8}` (`(High,Low)`, `(Low,Int)`, `(Low,High)`, `(Int,High)`).
- **Family-wise Bonferroni threshold across `H1–H4`:** `alpha = 1/80 = 0.0125` (`n_permutations = 4,000`, seed `20261207`).

---

## 2. Pre-Registered Hypotheses (`H1–H4`) & Exact Defeat Rules

| ID | Pre-Registered Prediction | Equal-Budget / Zero-Param Competitors | Exact Pass & Defeat Rule (Kept Verbatim in `TESTS.md`) |
|---|---|---|---|
| **`H1`** | On held-out `{3,4,7,8}` joined strictly on `(Treatment, Clone)` between `Fig.3+4` and `Fig.5`, 1-scalar public-good investment `PVD/OD_rel` predicts external siderophore-null support (`mean_change_OD >= 1/2`) better than 1-scalar self-growth `OD_rel` | `M_H_PublicGoodSupport` (`PVD/OD_rel >= tau_pvd`, `k=1`) vs equally calibrated `R1_SelfGrowthScalar` (`OD_rel >= tau_od`, `k=1`), each threshold maximizing calibration `BalAcc` | **`PASS`** iff `BalAcc(M_H) - BalAcc(R1) >= 3/20` (`0.15`) AND one-sided McNemar `p < 1/80`; **`EQUIVALENT_NO_GAIN`** if `|BalAcc diff| < 3/20` and `p >= 1/80`; else **`DEFEATED`**. *(Secondary `Fig.2` `Round_1 -> Round_100` diagnostic reported separately.)* |
| **`H2`** | Trained strictly on `{1,2,5,6,9}` on identical inputs `(iron, visc)` and identical `k=3` OLS parameter budget, coupled interaction `M_H: w0 + w1*iron + w2*(2-iron)*visc` transfers better to unseen `{3,4,7,8}` than additive rival `R2: w0 + w1*iron + w2*visc` | `M_H_CoupledInteraction` (`k=3`) vs `R2_AdditiveEqualBudget` (`k=3`), plus 4-param `R3_Bilinear4Param` (`k=4`) logged as reference control | **`PASS`** iff (`RMSE(R2) - RMSE(M_H) >= 1/50` AND one-sided population-level sign test across 64 held-out populations `p < 1/80`) OR (`BalAcc(M_H) - BalAcc(R2) >= 1/20` AND McNemar `p < 1/80`); **`EQUIVALENT_NO_GAIN`** if within both bands; else **`DEFEATED`**. |
| **`H3`** | Zero-free-parameter population-level contrast (`n=16` populations/treatment): (3a) under `Low Iron`, `High Viscosity` (`T7`) preserves higher `PVD/OD_rel` and lower cheater share (`< 1/2`) than `Low Viscosity` (`T1`); (3b) `High Iron` decouples spatial protection (`|T7-T1| > |T9-T3|` and `DiD > 0`) | Direct nonparametric permutation contrast (`4,000` perms, seed `20261207`) across `n=16` independent populations per cell | **`PASS`** iff BOTH Clause 3a (`p < 1/80` + lower cheater share) and Clause 3b (`|T7-T1| > |T9-T3|` and `DiD > 0` at `p < 1/80`) hold; else **`DEFEATED`**. |
| **`H4`** | Among mean-safe regimes (`grand mean PVD/OD_rel >= 1/2`), at least `2` regimes exhibit stochastic tail-collapse / clonal bimodality split (`>= 2/16` populations `< 1/2` OR mean within-population IQR `>= 1/4` with `>= 1/5` clones `< 1/2`) | Coupled stochastic/risk-sensitive `SR3`/`IT12C` account vs deterministic mean-field sufficiency `R3_MeanField` | **`PASS`** iff `>= 2` mean-safe regimes split; else **`DEFEATED`**. |

---

## 3. Non-Tested Scope

- **`EV18` disjoint-donor plural loop is NOT tested here:** *P. aeruginosa* cooperator cells consume pyoverdine-scavenged iron from the same shared pool they secrete into; testing `EV18`'s disjoint-donor cross-feeding loop remains open for a separate obligate mutualism dataset.
