# `COMMONS-H1B-DECOMP-V1` — Results (Secondary Exploratory Reanalysis)

- **Experiment ID:** `COMMONS-H1B-DECOMP-V1` (`empirical/human/commons-h1b-decomp-v1/`)
- **Standing:** `external-world` — **secondary exploratory reanalysis** of published HTG (2008) data (NOT a confirmatory fresh-sample claim).
- **Primary 4-Way Verdict:** **`SUPPLY_LIMITED`** (`insufficient_balanced_societies` → `status.json`: `INCONCLUSIVE`)
- **Dataset Verified:** `65,880` total dyad rows, `33,600` `P-experiment` dyad rows, `30,240` round `2..10` transition dyads, `16` societies.
- **Freeze Manifest SHA-256:** `7f4ddd0847dc9a8c4242458b2a47b973ea7850338e8e302ff14de617fc5fed44`
- **Input Zip SHA-256:** `eb78d1128787355734ce05db8a9e0912a6eec5637adf00d278917f5a9dc4b2b0`
- **Exactness:** Pure `int`/`Fraction` arithmetic (zero floats, zero bare `assert`s, zero user-home paths).

---

## 1. Mandatory Synthetic Controls (Anti-Playhouse Check)

- **All synthetic controls passed:** **`True`**
- **Negative control** (constant prosocial slope `1`, flat antisocial floor `1`, shrinking denominator):
  - Naive `total / shortfall` ratio: **median `0.1980`** (`175/884`), spurious `p_gt0 = 1/1024`
  - Within-society exact `(dev, oc, period)`: prosocial median **`0/1`**, mean **`0/1`**, antisocial median **`0/1`**
  - Within-group exact `(dev, oc)`: prosocial median **`0/1`**, antisocial median **`0/1`**
  - Structural check (within-group exact `(dev, oc, period)`): **`0`** matches (impossible by construction)
- **Positive control (`+1` after high):** within-society `1/1` (`CONTRAST_VIGILANCE`), within-group `1/1` (`CONTRAST_VIGILANCE`)
- **Positive control (`-1` after high):** within-society `-1/1` (`MASKING_COMPLACENCY`), within-group `-1/1` (`MASKING_COMPLACENCY`)

---

## 2. Exact Reproduction & Bucket Decomposition of v1 Naive Ratios (All `16` Societies)

| Naive Estimator (v1 family) | Exact Median (`Fraction`) | Decimal | Exact `W+ / W-` | One-Sided `p_gt0` | One-Sided `p_lt0` |
|---|---:|---:|---:|---:|---:|
| Raw `total / subj` (v1 H1b primary) | `-1536715/3068544` | `-0.5008` | `43.0 / 93.0` | `29609/32768` (`0.903595`) | `433/4096` (`0.105713`) |
| Raw `pro_strict / subj` | `-11724697/21901440` | `-0.5353` | `19.0 / 117.0` | `32643/32768` (`0.996185`) | `301/65536` (`0.004593`) |
| Raw `anti_ge / subj` | `89/10400` | `0.0086` | `69.0 / 67.0` | `32111/65536` (`0.489975`) | `17369/32768` (`0.530060`) |
| **Naive `total / shortfall` (v1 reversal)** | `501210923369/2650671645696` | `0.1891` | `135.0 / 1.0` | `1/32768` (`0.000031`) | `65535/65536` (`0.999985`) |
| Naive `pro_strict / pro_dyads` | `10561001/25250724` | `0.4182` | `109.0 / 27.0` | `1099/65536` (`0.016769`) | `32293/32768` (`0.985504`) |
| `pro_strict / shortfall` | `2566070384/26270942607` | `0.0977` | `135.0 / 1.0` | `1/32768` (`0.000031`) | `65535/65536` (`0.999985`) |
| `anti_ge / shortfall` | `63673575439/898629583110` | `0.0709` | `133.0 / 3.0` | `5/65536` (`0.000076`) | `65533/65536` (`0.999954`) |
| `same_eq / shortfall` (`sc == oc`) | `199952007/5953577344` | `0.0336` | `130.0 / 6.0` | `7/32768` (`0.000214`) | `32763/32768` (`0.999847`) |
| `anti_strict / shortfall` (`sc < oc`) | `356712985/12249029868` | `0.0291` | `131.0 / 5.0` | `5/32768` (`0.000153`) | `65529/65536` (`0.999893`) |
| `anti_ge / anti_dyads` | `-1169244959/26018857368` | `-0.0449` | `55.0 / 81.0` | `24651/32768` (`0.752289`) | `17307/65536` (`0.264084`) |

---

## 3. Primary & Sensitivity Matched-Cell Results

- **Structural check — exact within-group `(dev, target_contrib, period)`:** **`0`** matched cells (identically zero because each `(city, groupid, period)` has only one prior round `t = period - 1`).
- **Pre-registered equivalence band:** `[-0.2000, +0.2000]` (`±1/5` pts/dyad), `alpha_one_sided = 1/20`, `>= 5` matched transitions/regime, `>= 6` balanced societies.

| Estimand | Balanced / Kept Soc | Matched Cells | Matched Dyads (H/L) | Median | HL Pseudo-Med | `p_gt0` / `p_lt0` | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| **PRIMARY: Within-soc exact `(dev, oc, per)` `pro_strict` (balanced)** | `4` | `71` | `181/127` | `0.5952` | `0.6096` | `0.125000` / `0.937500` | **`SUPPLY_LIMITED`** |
| DIAGNOSTIC: Within-group exact `(dev, oc)` `pro_strict` (balanced) | `0` | `26` | `56/52` | `—` | `—` | `1.000000` / `1.000000` | **`SUPPLY_LIMITED`** |
| Sens: Within-soc exact `(dev, oc, per)` `pro_strict` (full sample) | `11` | `71` | `181/127` | `0.5556` | `0.4705` | `0.103027` / `0.912598` | **`SUPPLY_LIMITED`** |
| Sens: Within-soc exact `(dev, oc, per)` `pro_strict` (`min_pair` wt) | `4` | `71` | `181/127` | `0.6290` | `0.6340` | `0.062500` / `1.000000` | **`SUPPLY_LIMITED`** |
| Sens: Within-soc exact `(dev, oc, per)` `anti_ge` (balanced) | `5` | `93` | `521/223` | `0.4284` | `0.1885` | `0.312500` / `0.781250` | **`SUPPLY_LIMITED`** |
| Sens: Within-soc exact `(dev, oc, per)` `same_eq` (balanced) | `1` | `22` | `340/96` | `0.9750` | `0.9750` | `0.500000` / `1.000000` | **`SUPPLY_LIMITED`** |
| Sens: Within-soc exact `(dev, oc, per)` `anti_strict` (balanced) | `4` | `71` | `181/127` | `0.1307` | `0.1469` | `0.437500` / `0.687500` | **`SUPPLY_LIMITED`** |
| Sens: Within-soc exact `(dev, oc, per)` `pro_ge` (balanced) | `5` | `93` | `521/223` | `0.1143` | `0.2134` | `0.312500` / `0.781250` | **`SUPPLY_LIMITED`** |
| Sens: Within-soc exact `(dev, oc, per)` `total` (balanced) | `5` | `164` | `702/350` | `0.3474` | `0.3124` | `0.093750` / `0.937500` | **`SUPPLY_LIMITED`** |
| Sens: Within-group exact `(dev, oc)` `pro_strict` (full sample) | `9` | `26` | `56/52` | `0.5000` | `0.5000` | `0.191406` / `0.843750` | **`SUPPLY_LIMITED`** |
| Sens: Within-group exact `(dev, oc)` `anti_ge` (balanced) | `0` | `34` | `152/88` | `—` | `—` | `1.000000` / `1.000000` | **`SUPPLY_LIMITED`** |
| EXPLORATORY coarsened: Within-grp `(d,t,p)` `pro_strict` (balanced) | `0` | `8` | `18/17` | `—` | `—` | `1.000000` / `1.000000` | **`SUPPLY_LIMITED`** |
| EXPLORATORY coarsened: Within-grp `(d,t,p)` `pro_strict` (full) | `6` | `8` | `18/17` | `0.9375` | `0.9583` | `0.109375` / `0.921875` | **`SUPPLY_LIMITED`** |
| EXPLORATORY coarsened: Within-soc `(d,t,p)` `pro_strict` (balanced) | `11` | `143` | `871/870` | `0.5913` | `0.8186` | `0.004883` / `0.996582` | **`CONTRAST_VIGILANCE`** |

### Coverage & Unmatched Drop Summary (Primary Estimand)
- Eligible `pro_strict` dyads: `2053` high, `3615` low (`3012` mid dropped).
- Matched `pro_strict` dyads: `181` high (`8.82%`), `127` low (`3.51%`).
- Unmatched `pro_strict` dyads dropped: `1872` high, `3488` low.
- Matched cells: `71` / `2907` (`2836` unmatched cells dropped).
- Dropped imbalanced societies (`< 5` matched transitions/regime): `['Copenhagen', "Dnipropetrovs'k", 'Istanbul', 'Nottingham', 'Seoul', 'St. Gallen', 'Zurich']`
- Dropped zero-match societies: `['Athens', 'Bonn', 'Boston', 'Melbourne', 'Riyadh']`

---

## 4. Per-Society Table (Primary Within-Society Exact `(dev, oc, per)` `pro_strict`)

| Society | Raw Trans (H/M/L) | Matched Cells | Matched Trans (H/L) | Matched Dyads (H/L) | Delta (H − L) | Included / Drop Reason |
|---|---:|---:|---:|---:|---:|---|
| Athens | `4/8/87` | `0` | `0/0` | `0/0` | `—` | DROPPED: `zero_matched_cells` |
| Bonn | `61/58/16` | `0` | `0/0` | `0/0` | `—` | DROPPED: `zero_matched_cells` |
| Boston | `109/10/7` | `0` | `0/0` | `0/0` | `—` | DROPPED: `zero_matched_cells` |
| Chengdu | `102/59/55` | `5` | `7/7` | `18/13` | `1.2867` | INCLUDED |
| Copenhagen | `131/10/12` | `2` | `2/1` | `7/3` | `1.0000` | DROPPED: `imbalanced_matched_trans(2_high_vs_1_low)` |
| Dnipropetrovs'k | `26/31/42` | `3` | `1/3` | `3/4` | `-0.8333` | DROPPED: `imbalanced_matched_trans(1_high_vs_3_low)` |
| Istanbul | `25/15/104` | `1` | `1/1` | `4/1` | `1.2500` | DROPPED: `imbalanced_matched_trans(1_high_vs_1_low)` |
| Melbourne | `39/32/19` | `0` | `0/0` | `0/0` | `—` | DROPPED: `zero_matched_cells` |
| Minsk | `63/49/41` | `15` | `12/14` | `30/31` | `-0.0389` | INCLUDED |
| Muscat | `17/43/57` | `8` | `5/6` | `13/13` | `0.2708` | INCLUDED |
| Nottingham | `71/29/26` | `3` | `6/3` | `18/3` | `0.2778` | DROPPED: `imbalanced_matched_trans(6_high_vs_3_low)` |
| Riyadh | `1/24/83` | `0` | `0/0` | `0/0` | `—` | DROPPED: `zero_matched_cells` |
| Samara | `101/116/125` | `28` | `32/29` | `78/50` | `0.9196` | INCLUDED |
| Seoul | `98/54/37` | `1` | `2/2` | `3/2` | `0.6667` | DROPPED: `imbalanced_matched_trans(2_high_vs_2_low)` |
| St. Gallen | `160/35/21` | `3` | `3/4` | `5/4` | `0.5556` | DROPPED: `imbalanced_matched_trans(3_high_vs_4_low)` |
| Zurich | `135/49/23` | `2` | `2/2` | `2/3` | `-3.2500` | DROPPED: `imbalanced_matched_trans(2_high_vs_2_low)` |

---

## 5. Limitations & Honest Interpretation

1. **Secondary exploratory reanalysis (`standing = external-world`):** HTG (2008) was already inspected in `COMMONS-OVERSIGHT-V1`. Any residual finding here requires independent fresh-sample confirmation before being cited as confirmatory.
2. **Within-society vs within-group identification trade-off:** Exact within-society `(dev, oc, period)` removes period trends and exact composition, **but does NOT remove between-group selection** inside a society. Exact within-group `(dev, oc)` removes group fixed effects, **but pools periods** (and exact within-group `(dev, oc, period)` has structurally `0` matches).
3. **Known-horizon laboratory game ≠ renewable open-ended commons.**
4. **Full machine-readable output:** [`RESULTS.json`](RESULTS.json) (deterministic replay via `python3 -B -O empirical/human/commons-h1b-decomp-v1/run_h1b_decomp.py --check`).
