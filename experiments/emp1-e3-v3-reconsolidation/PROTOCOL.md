# `EMP1-E3 v3` Pre-Registered Blind Protocol — Zenodo `5014942` (`SCRdataAndGroup.xlsx`)

> **Status:** `PRE-REGISTERED / NO-PEEKING BLIND EVALUATION`  
> **Cost & Hardware:** `$0.00 USD` (pure Python 3.11+ stdlib CPU run, `-B -O -W error` safe).  
> **Firewalls:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) · `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).  
> **Strict Freeze-Before-Download Policy:** `PROTOCOL.md` and `eval_e3_v3.py` are SHA-256 locked in `FREEZE-SPEC.json` (`--mode freeze`) **before** downloading `https://zenodo.org/api/records/5014942/files/Data.zip/content` into gitignored `data/raw_large/`. Every `PASS`, `DEFEATED`, and `VOID` verdict is preserved verbatim.

---

## 1. Dataset & Pure-Stdlib `.xlsx` Parser

1. **Source:** Zenodo Record `5014942` (`CC0-1.0`, Agren et al. 18-month human amygdala reconsolidation vs standard extinction follow-up, `Data.zip`), target member `Data/SCRdataAndGroup/SCRdataAndGroup.xlsx`.
2. **Parser (`zipfile` + `xml.etree.ElementTree`, pure stdlib):**
   - Reads `xl/sharedStrings.xml` (supporting `<si><t>` and rich-text `<si><r><t>` while skipping `<rPh>` phonetic runs), `xl/workbook.xml` + `xl/_rels/workbook.xml.rels` (with fallback to sorted `xl/worksheets/sheet*.xml`), and worksheet cells (`t="s"`, `t="inlineStr"`, `t="str"`, `t="e"`, `t="b"`, `t="n"`/numeric).
   - Resolves sparse cell column coordinates (`A1`, `AA12`, ...) and selects the first non-title header row (`>= 2` non-empty alphabetic cells).

---

## 2. Fail-Closed Blind Schema Resolution (`VOID` Policy)

Without inspecting `SCRdataAndGroup.xlsx` prior to freeze, sheets are evaluated sequentially under the following strict rules:

1. **Group Contrast (`extinction` vs `reconsolidation`):**
   - Locate an unambiguous group column (`group`, `cond`, `condition`, `arm`, `treatment`, `exp_grou`, `expgroup`).
   - Map text labels deterministically (`no/without + react/rem` or `ext/outside/6h/delay/control/standard/alone` -> `extinction`; `rec/recon/react/remind/within/10m/10min/paired` -> `reconsolidation`). Numeric group codes are accepted **only** if an explicit `code = label` legend exists in the workbook; otherwise fail closed as **`VOID`**.
   - Require `n_extinction >= 5` and `n_reconsolidation >= 5` unique subjects.
2. **Return-of-Fear SCR Contrast:**
   - Reject pseudo-replication: if a subject ID column repeats, require explicit `phase` + `stimulus` (`CS+`/`CS-`) columns to aggregate one score per subject; otherwise fail closed as **`VOID`**.
   - Accept only an unambiguous return-of-fear contrast:
     - **(a)** Single explicit return/reinstatement/renewal/recovery/follow-up differential contrast column (not an unpaired single-stimulus `CS+` or `CS-` column), OR
     - **(b)** Matched phase contrast `(Test/Reinst/Renewal/Followup diff) - (Extinction diff)`, OR
     - **(c)** Matched `Test/Reinst/Renewal/Followup` `(CS+ - CS-)` pair.
   - If columns lack a clear return-of-fear contrast or group contrast, fail closed as **`VOID`**.

---

## 3. Pre-Registered Hypotheses (`10,000`-Resampling Permutation Tests)

Fixed seed `PERM_SEED = 20261209`, `N_PERM = 10000`, threshold `alpha = 0.05`:

1. **`E3v3_H1_standard_extinction_returns_more_than_reconsolidation`:**
   - One-sided two-sample permutation test (`two_sample_perm_p_gt(ext_vals, rec_vals)`).
   - **`PASS`** iff `mean(ext_vals) - mean(rec_vals) > 0` and `p < 0.05`; **`DEFEATED`** if valid data evaluated and test fails; **`VOID`** if fail-closed triggered.
2. **`E3v3_H2_reconsolidation_group_lacks_significant_return`:**
   - One-sided paired sign-flip permutation test (`paired_perm_p_gt(rec_vals)`) against `H0: mean(rec_vals) <= 0` vs `H1: mean(rec_vals) > 0`.
   - **`PASS`** iff `n_reconsolidation >= 5` and `p_rec_gt_0 >= 0.05` (no significant positive return of fear in the reconsolidation group); **`DEFEATED`** if `p_rec_gt_0 < 0.05` (significant positive return observed); **`VOID`** if fail-closed triggered.

---

## 4. `daoli` Trajectory Audit & Firewalls

Run `tools/daoli.py audit-trajectory --json` with:
- Stream `method: "betting_kt"`, `p0: "1/2"`, `alpha: "1/20"`, encoding pre-registered blind `PASS`/`DEFEATED` outcomes (`[0]` fallback if all `VOID`).
- `blind_spot_premises` carrying `blind_channel`, `hidden_state_or_witness`, `indistinguishable_tv: 0`, and `required_external_probe`.
- Preserves `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`), and all `PASS`/`DEFEATED`/`VOID` verdicts verbatim.
