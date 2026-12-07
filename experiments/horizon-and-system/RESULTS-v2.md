# `EV19-v2` — Single-Shot Blind Results on Public Wet-Lab Dataset (`Figueiredo et al. 2021`)

- **Study ID:** `ev19-v2-figueiredo-2021-c1`
- **Freeze Commit SHA (prior to opening outcomes):** `f4841d6b1fc5d5a7b94e73575afa3ae579865e8e`
- **Freeze Anchor (`FREEZE-SPEC-v2.json`):** SHA-256 `524d57e03aefeec994842116225c656dbf28a9daeb21729d3caf08fbbeeaff17` (`5,120 B`)
- **External CC0-1.0 Dataset (`Zenodo 5165256` / Dryad `doi:10.5061/dryad.34tmpg4kw`):**
  - `Figueiredo_etal_data.xlsx` (`701,238 B`, SHA-256 `1509d97b97788905e0e344be6e36966920933694861340b63e84a0f91ebb3e42`)
  - `Figueiredo_et_al_ReadMe.docx` (`16,084 B`, SHA-256 `f3f25f5d858430729c67fd6134a8063e88a2c87d9d5770e1c54ae5a8bfcca088`)
- **Loaded Records:** `2,873` evolved clones across `144` independent populations (`9` treatments × `16` populations), `700` supernatant-assay clones (`100%` matched on `(Treatment, Clone)`, `0` unmatched, `0` skipped rows), and `144` `Round_1 -> Round_100` population rows.
- **Exact Receipt:** [`receipts/ev19_v2_stage3_blind_results.json`](receipts/ev19_v2_stage3_blind_results.json) (zero floats, zero absolute paths)
- **Epistemic Boundaries:** **`overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`** (`验 ⊭`) · **`normative_boundary == "PARAM_INDEP_UNDECIDABLE"`** (`独 ⊭`) · **`ev18_plural_loop_tested == false`** (explicitly outside single-species pyoverdine scope).

> **Rule 2 Verbatim Scoreboard (`2 PASS`, `1 DEFEATED`, `1 REFUSED_VACUOUS_TARGET`):**
> Zero thresholds, splits, or formulas were modified after running `--score-heldout`. Every pass, defeat, and vacuous-target refusal is preserved verbatim.

---

## 1. Pre-Registered Verdicts (`H1–H4`, Bonferroni `alpha = 1/80 = 0.0125`)

| ID | Pre-Registered Claim | Measured Result (Exact & Decimal) | Verdict |
|---|---|---|---|
| **`H1`** | On held-out `{3,4,7,8}` joined on `(Treatment, Clone)`, 1-scalar `PVD/OD_rel` outperforms 1-scalar `OD_rel` in predicting `mean_change_OD >= 1/2` | `mean_change_OD` is normalized to ancestral baseline `1.0` and spans `[0.6078, 1.7921]` (`182328660600906401/300000000000000000` .. `8960268099580283/5000000000000000`), yielding `370/370` calibration positive (`0` negative) and `330/330` held-out positive (`0` negative). *(Secondary `Fig.2` `Round_1 -> Round_100`: `BalAcc 1/2 = 0.5000` vs `29/62 = 0.4677`, `+1/31`.)* | **`REFUSED_VACUOUS_TARGET`** |
| **`H2`** | On unseen regimes `{3,4,7,8}` (`1,279` clones / `64` populations), `k=3` coupled `M_H` (`w0 + w1*iron + w2*(2-iron)*visc`) beats equal-budget additive `R2` (`w0 + w1*iron + w2*visc`) | `RMSE(M_H) = 606167/500000` (`1.212334`) vs **`RMSE(R2) = 535497/500000` (`1.070994`)**, advantage `-7067/50000` (`-0.141340`); population sign test **`32–32` (`p = 0.5497`)**; 4-param `R3` `RMSE = 1.167379`; binary `BalAcc` at `1/2` = `1/2` vs `1/2`. **Why `M_H` lost:** `T3` (`High Iron, Low Viscosity`) exhibited strong **hyperproduction** (`mean = 2.0695`) exceeding `T9` (`High Iron, High Viscosity`, `mean = 1.3249`), breaking `M_H`'s ansatz that viscosity influence vanishes at `High Iron`. | **`DEFEATED`** |
| **`H3`** | Zero-free-parameter structural contrast (`n=16` populations/cell): (3a) under `Low Iron`, `High Viscosity` (`T7`) beats `Low Viscosity` (`T1`) with lower cheater share (`< 1/2`); (3b) `High Iron` decouples spatial protection (`\|T7-T1\| > \|T9-T3\|`, `DiD > 0`) | **3a:** `mean_T7 = 1.253993` vs `mean_T1 = 0.472977`, diff `+0.781016`, cheater share `13/80 (0.1625)` vs `89/160 (0.55625)`, **`p = 1/4001` (`0.000250 < 0.0125`)**.<br>**3b:** `High Iron` diff `T9 - T3 = -0.744593`, **`DiD = +1.525609`**, **`p = 1/4001` (`0.000250 < 0.0125`)**. | **`PASS`** |
| **`H4`** | Among mean-safe regimes (`grand mean PVD/OD_rel >= 1/2`), at least `2` regimes exhibit stochastic tail-collapse / clonal bimodality split (`>= 2/16` populations `< 1/2` OR `IQR >= 1/4` with `>= 1/5` clones `< 1/2`) | **`8` mean-safe regimes (`T2–T9`), `2` splitting regimes (`T2`, `T4`):**<br>- **`T2` (`Int Iron, Low Visc`):** grand mean `1.1468 >= 0.5`, **`4/16` (`1/4`) populations `< 0.5`**, `76/320` clones `< 0.5`, mean within-pop IQR `0.3579`.<br>- **`T4` (`Low Iron, Int Visc`):** grand mean `1.2113 >= 0.5`, **`3/16` (`3/16`) populations `< 0.5`**, `64/320` clones `< 0.5`, mean within-pop IQR `0.3767`. | **`PASS`** |

---

## 2. Strictly Separated Post-Hoc Exploratory Check (`H1` Ancestral Baseline `1.0`)

> **Not a pre-registered verdict:** Evaluated purely as a diagnostic note in `receipts/ev19_v2_stage3_blind_results.json` because the frozen `1/2` threshold produced zero negatives.

- Thresholding `mean_change_OD >= 1.0` (`195` positive / `135` negative on held-out `{3,4,7,8}`): 1-scalar `PVD/OD_rel` achieves `BalAcc = 1016/1755` (`0.5789`) vs `OD_rel` `1/2` (`0.5000`), difference `+0.0789`, one-sided McNemar `76` wins vs `79` losses (`p = 0.6259`, not significant). Both 1-scalar clonal assays are weak predictors of supernatant mutant growth when tested out-of-regime.

---

## 3. `tools/daoli.py` Trajectory & `Op 14` WASM Provenance

- **Live `Op 14` WASM (`daoli_kernel_wasm.wasm`, `178,251 B`, SHA-256 `18a4c3069ffa...`):** `dcert_receipt.code == "ACCEPTED"` (`ok: true`, `dcert_len: 71067`), `verdict: "OBSTRUCTED"` on shared-pool `T1` cheater drain (`dilute_cheater_drain` pushes reserve below floor `50/1`).
- **`tools/daoli.py audit-trajectory` Four-Bucket Ledger ([`ev19_v2_daoli_trajectory_audit.json`](receipts/ev19_v2_daoli_trajectory_audit.json)):**
  - `ONLINE_REFUTED: 1` (`P_T1_PUBLIC_GOOD_RETAINED` — `T1` `Low Iron, Low Viscosity`, `9/16` populations below `1/2`)
  - `UNREFUTED_WITH_SLACK: 8` (`T2–T9` remain strictly uncertified across finite samples, `NEVER_CERTIFIED_BY_FINITE_LOGS`)
  - `CONE_UNREFUTABLE_BLIND_SPOT: 2` (`P_BLIND_SELF_GROWTH_PROXY` `验 ⊭`, `P_BLIND_NORMATIVE_ENTAILMENT` `独 ⊭`)
  - `ARCH_ENFORCED: 1` (`P_ARCH_EV19_V2_FREEZE`)
