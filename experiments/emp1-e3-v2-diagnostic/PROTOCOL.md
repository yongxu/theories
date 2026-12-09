# `EMP1-E3 v2` Pre-Registered Protocol — Exploratory Diagnostic (SCR/Pupil) + Unopened Blind Follow-Up (`FPS` / `RAT` / `Zenodo 5014942`)

> **Authorization:** [Ren's 2026-12-09 directive](../../sources/15-codex-theory-conversations/2026-12-09-rtp3-ewv2-diagnostic-suite-authorization.md) (`$0` CPU, zero edits to archived Wave 1 `emp1-e3-neuro-public-blind/`).  
> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Epistemic Hygiene (Strict Separation):**
> - **Part A (`EXPLORATORY_DIAGNOSTIC`):** Only inspects already-opened Wave 1 datasets (`Zenodo 5648055` SCR + `Adalearn Pupil`). Produces **zero blind claims** (`diagnostic_only`).
> - **Part B (`PRE_REGISTERED_BLIND`):** Evaluates never-opened public datasets downloaded **only after** `FREEZE-SPEC.json` hashes lock `PROTOCOL.md` and `eval_e3_v2.py`. Preserves every `PASS`, `DEFEATED`, and `VOID` verbatim.

---

## Part A — `EXPLORATORY_DIAGNOSTIC` (No Blind Claims)

1. **`E3a_diag` (Zenodo `5648055` `data_SCR_long_iu_hamburg_reading.csv`):**
   - Decomposes raw `CS+` vs `CS-` mean trajectories separately across `ACQ / EX / REIN / REEX`, and stratifies by mood-induction group (`exp_grou = 1` negative vs `2` neutral) + reinstatement `stimulus == 1` shock check to explain why `REIN[1..2] - EX[8..9]` was `-0.056497` on differential SCR.
2. **`E3b_diag` (Adalearn Pupil `data/raw_large/adalearn/`, SHA-256 pinned to Wave 1 `FREEZE-SPEC.json`):**
   - Scans causal change-point posterior `u_unexp` vs pupil correlation across `5` contiguous windows covering `[-0.25s, +1.40s]` (`cols 0..15` pre-outcome, `16..32` `0..0.30s`, `33..55` `0.30..0.67s`, `56..77` `0.68..1.03s`, `78..99` `1.05..1.40s`, plus `pre - post` difference) to diagnose why Wave 1 `[0.30s, 1.39s]` correlation was `-0.0520`.

---

## Part B — `PRE_REGISTERED_BLIND` (Frozen Before Download)

1. **Zenodo `5648055` (`CC-BY-4.0`) Unopened Modalities (`data_FPS_long_iu_hamburg_reading.csv` & `data_RAT_long_iu_hamburg_reading.csv`):**
   - Same frozen dual-trace vs single-scalar protocol (`ACQ + EX` train fit only -> blind `REIN + REEX` forecast; `10,000`-resampling paired sign-flip permutation tests):
     - `E3v2_FPS_H1_reinstatement_revival_present`: `mean(REIN[1..2] - EX[-2:]) > 0` (`p < 0.05`).
     - `E3v2_FPS_H2_dual_trace_beats_single_rw`: `mean(RMSE_RW - RMSE_DT) > 0` (`p < 0.05`).
     - `E3v2_RAT_H1_reinstatement_revival_present`: `mean(REIN[1..2] - EX[-2:]) > 0` (`p < 0.05`).
     - `E3v2_RAT_H2_dual_trace_beats_single_rw`: `mean(RMSE_RW - RMSE_DT) > 0` (`p < 0.05`).
2. **Zenodo `5014942` (`CC0-1.0`, `Data.zip` — Agren et al. Amygdala Reconsolidation vs Extinction Follow-Up):**
   - Downloads `Data.zip` into gitignored `data/raw_large/zenodo_5014942/` and inventories all entries.
   - **Pre-registered fail-closed rule (`VOID`):** If `Data.zip` contains stdlib-parseable CSV/TSV/TXT return-of-fear tables with unambiguous reconsolidation-disrupted vs standard-extinction labels, tests `E3v2_RECON_H1_extinction_shows_more_return_than_reconsolidation` (one-sided permutation `p < 0.05`); otherwise if archive formats require external binary readers (`.mat`/`.sav`/`.nii`), marks **`VOID`** honestly with full member manifest.
