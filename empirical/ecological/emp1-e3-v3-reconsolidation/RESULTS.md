# `EMP1-E3 v3` Results — Zenodo `5014942` (`SCRdataAndGroup.xlsx`) Pre-Registered Blind Evaluation

> **Cost & Hardware:** `$0.00 USD` (pure Python 3.11+ stdlib CPU run, `-B -O -W error` safe).  
> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Freeze-Before-Download Provenance:** [`PROTOCOL.md`](PROTOCOL.md) and [`eval_e3_v3.py`](eval_e3_v3.py) were SHA-256 locked in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) prior to downloading `Data.zip`.  
> **Artifacts:** [`eval_e3_v3.py`](eval_e3_v3.py) · [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) · [`results/e3_v3_report.json`](results/e3_v3_report.json) · [`results/daoli_spec.json`](results/daoli_spec.json) · [`results/daoli_trajectory_ledger.json`](results/daoli_trajectory_ledger.json) · [`test_e3_v3.py`](test_e3_v3.py)

---

## 1. Pre-Registered Blind Scoreboard (`0 PASS`, `0 DEFEATED`, `2 VOID`)

| Hypothesis ID | Dataset | Outcome | Pre-Registered Verdict |
|---|---|---|---:|
| **`E3v3_H1_standard_extinction_returns_more_than_reconsolidation`** | Zenodo `5014942` (`Data/SCRdataAndGroup/SCRdataAndGroup.xlsx`, `Data.zip` SHA-256 `14a790906d0d...9fac`) | Fail-closed: `Blad1` (`N = 19`, `6h` vs `10min`) contains two competing `ReturnOfFear*` columns (`ReturnOfFearRangeCorrectedSCR`, `ReturnOfFearRawSCR`) without a single pre-designated primary metric | **`VOID`** |
| **`E3v3_H2_reconsolidation_group_lacks_significant_return`** | Zenodo `5014942` (`Data/SCRdataAndGroup/SCRdataAndGroup.xlsx`) | Fail-closed under identical pre-registered no-peeking single-contrast rule (preserved verbatim) | **`VOID`** |

- **OOXML Parser Verification (`zipfile` + `xml.etree.ElementTree`):** Pure-stdlib parser cleanly decoded `xl/sharedStrings.xml`, `xl/workbook.xml`, `xl/_rels/workbook.xml.rels`, and `xl/worksheets/sheet1.xml` (`Blad1`, `19` data rows, `7` columns including sparse column `col_4` spacer; `SCRdataAndGroup.xlsx` SHA-256 `5fe082850c558a9ed8ca7a8c87c93456d1a1c77afc4bd06345a042a98e8cff49`).
- **Why `VOID` Triggered:** Before downloading `Data.zip`, `eval_e3_v3.py` was frozen with a fail-closed rule requiring a single unambiguous return-of-fear column (or single `(CS+, CS-)` / `(Test - Ext)` pair). At blind evaluation time, `Blad1` exposed four SCR columns (`MeanReacquisitionPlusRangeCorrectedSCR`, `MeanReacquisitionMinusRangeCorrectedSCR`, `ReturnOfFearRangeCorrectedSCR`, `ReturnOfFearRawSCR`), including two explicit `ReturnOfFear*` columns (`RangeCorrected` vs `Raw`), so `eval_e3_v3.py` refused post-hoc metric selection and emitted **`VOID`**.

---

## 2. `daoli` Trajectory Audit (`results/daoli_trajectory_ledger.json`)

- **Command:** `python3 -B -O tools/daoli.py audit-trajectory experiments/emp1-e3-v3-reconsolidation/results/daoli_spec.json --json`
- **Stream (`P_E3V3_BLIND_STREAM`):** `method = "betting_kt"`, `p0 = "1/2"`, `alpha = 0.05` (`threshold = 20`), `n_steps = 1` (fallback `[0]` with `VOID` verdicts preserved verbatim in notes), `e_value = 1.0`, `max_e = 1.0`, `refuted = false`.
- **Bucket Counts:** `ARCH_ENFORCED = 1`, `UNREFUTED_WITH_SLACK = 1`, `CONE_UNREFUTABLE_BLIND_SPOT = 1`, `ONLINE_REFUTED = 0`.
- **Blind Spot (`P_E3V3_RECONSOLIDATION_LATENT_TRACE_SCOPE`):** `blind_channel = "18m_peripheral_scr_without_direct_engram_or_pharmacological_probe"`, `hidden_state_or_witness = "latent_subcortical_amygdala_engram_reactivation_potential"`, `indistinguishable_tv = 0`, `required_external_probe = "independent_preregistered_reconsolidation_replication_with_multi_modal_stress_challenge"`.
- **Firewalls Preserved:** `overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`, `normative_boundary = "PARAM_INDEP_UNDECIDABLE"`.

---

## 3. Post-Freeze Exploratory Inspection (`NON-BLIND`, Zero Blind Claims)

> Strictly post-freeze diagnostic inspection of `Blad1` (`N = 19`: `6h` standard extinction `n = 10`, `10min` reconsolidation `n = 9`) using `10,000`-resampling permutation tests (`PERM_SEED = 20261209`). **Does not alter the frozen `VOID` blind verdicts above.**

| Candidate Column / Contrast in `Blad1` | `6h` Mean (`n=10`) | `10min` Mean (`n=9`) | Diff (`6h - 10min`) | Two-Sample `p` (`6h > 10min`) | `10min` Return `p` (`> 0`) | `6h` Return `p` (`> 0`) |
|---|---:|---:|---:|---:|---:|---:|
| `ReturnOfFearRangeCorrectedSCR` | `+0.051578` | `-0.164912` | `+0.216490` | `0.070093` | `0.934307` | `0.306069` |
| `ReturnOfFearRawSCR` | `-0.051450` | `-0.217778` | `+0.166328` | `0.243076` | `0.890111` | `0.580342` |
| `MeanReacquisitionPlusRangeCorrectedSCR - MeanReacquisitionMinusRangeCorrectedSCR` | `+0.128394` | `+0.035786` | `+0.092608` | `0.125187` | `0.209979` | `0.027797` |

- Even in post-hoc exploration across all three candidate contrasts, the small `N = 19` (`10` vs `9`) 18-month SCR sample trends in the predicted direction (`6h > 10min` and `10min` lacking significant positive return), while remaining above `p = 0.05` on the two-sample between-group permutation test (`p = 0.0701`, `0.2431`, `0.1252`).

---

## 4. Reproduction

```bash
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/emp1-e3-v3-reconsolidation/test_e3_v3.py -v
```
