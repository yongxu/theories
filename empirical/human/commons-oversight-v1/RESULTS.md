# `COMMONS-OVERSIGHT-V1` — Results (E2 Real Human Commons Data)

- **Experiment ID:** `COMMONS-OVERSIGHT-V1` (`empirical/human/commons-oversight-v1/`)
- **Standing:** `external-world` (`$0` published real human laboratory experimental microdata)
- **Overall Verdict:** **`MIXED`** (`G0 = PASS`, `H1a = PASS`, `H1b = DEFEATED`, `H2 = PASS`)
- **Renewable CPR Sub-Leg (`renewable_cpr_subleg`):** **`SUPPLY_LIMITED`** (one bounded check of GitHub, Dryad, OSF, and Zenodo APIs found no directly downloadable raw CSV of Janssen/Ostrom renewable CPR lab experiments; unrelated Zenodo CPR records `10.5281/zenodo.10818196` and `10.5281/zenodo.24341589` were not substituted).
- **Primary Dataset:** Herrmann, Thöni & Gächter (2008), *"Antisocial Punishment Across Societies"*, *Science* 319(5868), 1362–1367 (`doi:10.1126/science.1153808`; Dryad `doi:10.5061/dryad.87301`, CC0-1.0).
  - Archive source: official Zenodo Dryad mirror (`https://zenodo.org/api/records/4969858/files/HerrmannThoeniGaechter.zip/content`), used because Dryad's v2 API returned HTTP 401 (`Unauthorized, must have current bearer token`) and direct `file_stream` returned HTTP 403 / WAF challenge (never bypassed).
  - Bit-for-bit verified against Dryad API metadata:
    - `data/HerrmannThoeniGaechter.zip`: MD5 `0a5d62d02243b59d66896fd2b2b655cc`, SHA-256 `eb78d1128787355734ce05db8a9e0912a6eec5637adf00d278917f5a9dc4b2b0`
    - `data/README_for_HerrmannThoeniGaechter.rtf`: MD5 `c9992d3a38e713090bec5bd5f797b99e`
- **Two-Step Pre-Registration Freeze:**
  - `FREEZE-SPEC.json` SHA-256: `7ec8beb1171884da254c45048a874542fb5eee7f76fe9531420c719b4d5e6186`
  - Step A committed **before** any outcome computation; `run_commons_audit.py` run **once** with zero post-hoc threshold changes.
  - All verdict statistics use exact `int` / `Fraction` arithmetic (zero float literals, zero bare `assert`s, zero user-home paths).

---

## Summary Table

| Gate / Hypothesis | Pre-Registered Test | Exact Statistic (`Fraction`) | Decimal (display) | Exact One-Sided `p` | Exact Two-Sided `p` | Cutoff | Verdict |
|---|---|---:|---:|---:|---:|---:|---|
| **`G0` Supply** | `>=14` societies, `>=200` P groups, `10` periods, structural integrity | `16` societies, `280` P groups, `1,120` subjects, `65,880` dyad rows | — | — | — | all met | **`PASS`** |
| **`H1a` End-Game (K1)** | `P`: `mean(p10) - mean(p9)` across `16` societies (Wilcoxon DP, `delta < 0`) | median `-847/912`, `W- = 117/1`, `W+ = 19/1` | `-0.9287` tokens | `301/65536` (`0.004593`) | `301/32768` (`0.009186`) | `p < 1/20` | **`PASS`** |
| **`H1b` High-Buffer (K1)** | `P`: next-round pun/subj after `C>=15` minus `C<10` across `16` societies | median `-1536715/3068544`, `W- = 93/1`, `W+ = 43/1` | `-0.5008` pts/subj | `433/4096` (`0.105713`) | `433/2048` (`0.211426`) | `p < 1/20` | **`DEFEATED`** |
| **`H2` Antisocial vs Lift (K3)** | Spearman `rho(antisocial_share, P-N)` across `16` societies (`20,000` perms, seed `20261228`) | `rho = -241/340`, `rho^2 = -58081/115600` | `-0.7088` | `23/20001` (`0.001150`) | `55/20001` (`0.002750`) | `p < 1/20` | **`PASS`** |
| **`renewable_cpr_subleg`** | Janssen/Ostrom renewable CPR raw CSV | — | — | — | — | available | **`SUPPLY_LIMITED`** |

---

## Detailed Findings & Dumb-Baseline Checks

### 1. `H1a` — K1 End-Game Unraveling (`PASS`)
- Across the `16` societies in `P-experiment`, `13/16` societies reduced mean contributions from period 9 to period 10 (exact sign test: `p_one_sided_lt0 = 697/65536 = 0.010635`, `p_two_sided = 697/32768 = 0.021271`).
- Only three societies rose slightly from period 9 to period 10: Athens (`+1.5227`), Dnipropetrovs'k (`+0.3636`), and Seoul (`+0.2262`).
- **Context / non-gating diagnostics:**
  - In `N-experiment` (no punishment), end-game drop from period 9 to period 10 is **stronger**: `16/16` societies declined, median `-1.8526` tokens, mean `-2.0523`, `W- = 136/1`, `p_one_sided_lt0 = 1/65536` (`0.000015`). Thus, costly punishment attenuates but does not eliminate known-horizon unraveling.
  - Comparing period 10 against mean(periods 1–9) in `P-experiment` is *not* significant (`W- = 75/1`, `W+ = 61/1`, `p_one_sided_lt0 = 24365/65536 = 0.371780`), because contributions rise during rounds 1–9 before falling at round 10.
  - `secseq == 1` (`16` societies): `W- = 117/1`, `p_one_sided_lt0 = 301/65536` (`0.004593`); `secseq == 0` (`4` societies only): `W- = 10/1`, `p = 1/16` (`0.062500`).
  - Group-level sign test (`280` groups, **clustered caveat**): `120` negative / `78` positive / `82` tied, `p_one_sided_lt0 = 0.001733`.

### 2. `H1b` — K1 High-Buffer Procrastination (`DEFEATED`)
- All `16` societies observed both high-buffer (`C_{g,t} >= 15`) and low-buffer (`C_{g,t} < 10`) transitions.
- Primary contrast (`pun_per_subj(t+1)` after high minus low): median `-0.5008`, mean `-0.3184`, `10/16` negative (`6/16` positive: Dnipropetrovs'k `+0.1740`, Istanbul `+0.3618`, Melbourne `+0.3789`, Muscat `+3.0722`, Riyadh `+1.1024`, St. Gallen `+0.0986`).
- Exact Wilcoxon `W- = 93/1`, `W+ = 43/1`, **one-sided `p = 433/4096` (`0.105713`) >= `1/20`** → **`DEFEATED`** (exact sign test `p = 14893/65536 = 0.227249`).
- **Pre-registered dumb-baseline check (decisive!):**
  - Raw *prosocial* punishment drops after high-buffer rounds (`median -0.5353`, `W- = 117/1`, `p = 301/65536 = 0.004593`), while raw *antisocial* punishment shows zero shift (`median +0.0086`, `W+ = 69/1`, `W- = 67/1`, two-sided `p = 32111/32768 = 0.979950`).
  - However, after high-contribution rounds, **far fewer free-riding tokens remain to punish**. Normalizing by shortfall tokens (`sum(punishment) / sum(20 - otherscontribution)`) **reverses the sign strongly**: median delta **`+0.1891`**, `W+ = 135/1` vs `W- = 1/1`, **opposite direction `p = 1/32768` (`0.000031`)**!
  - Normalizing prosocial punishment by target dyads (`other < sender`) also **reverses the sign**: median delta **`+0.4182`**, `W+ = 109/1` vs `W- = 27/1`, **opposite direction `p = 1099/65536` (`0.016769`)**!
  - **Takeaway:** Human public-goods data do **not** support the "high-buffer slackening" hypothesis (`H1b`). When normalized by deviation opportunity, punishment intensity per defecting token is actually *higher* after high-contribution rounds. (A clustered within-group sign test over `48` groups visiting both regimes shows `30/47` negative on raw unnormalized punishment, `p = 0.039470`, which is pseudoreplicated across groups and still confounded by shortfall shrinkage.)

### 3. `H2` — K3 Antisocial Punishment Share vs `P − N` Lift (`PASS`)
- Across all `16` societies (no rank ties):
  - Exact Spearman `rho = -241/340` (`-0.7088`), signed `rho^2 = -58081/115600` (`-0.502431`).
  - Seeded permutation test (`seed = 20261228`, `20,000` permutations, Phipson–Smyth `+1`): `22/20000` permutations `<= cov_obs`, **one-sided `p = 23/20001` (`0.001150`)**, two-sided `p = 55/20001` (`0.002750`).
  - Exact Kendall tau-b: `31` concordant, `89` discordant, signed `tau_b^2 = -841/3600` (`-0.233611`).
- **Sensitivity checks (all non-gating, all corroborate negative correlation):**
  - Strict antisocial (`other > sender`): `rho = -53/68` (`-0.7794`), one-sided `p = 10/20001` (`0.000500`).
  - Paired `269` groups only (dropping 11 Zurich P-only groups): `rho = -241/340` (`-0.7088`), one-sided `p = 32/20001` (`0.001600`).
  - Relative lift `(P − N) / N`: `rho = -67/85` (`-0.7882`), one-sided `p = 5/20001` (`0.000250`).
- **Honest confound check (critical caveat!):**
  - `mean_total_pun_per_subj_per` vs `lift_PN`: `rho = -251/340` (`-0.7382`), one-sided `p = 5/6667` (`0.000750`).
  - `mean_antisocial_pun_volume` vs `lift_PN`: `rho = -66/85` (`-0.7765`), one-sided `p = 2/6667` (`0.000300`).
  - `mean_prosocial_pun_volume` vs `lift_PN`: `rho = -62/85` (`-0.7294`), one-sided `p = 6/6667` (`0.000900`).
  - **Interpretation boundary:** Cross-societal societies where `P − N` fails (`Athens`, `Riyadh`, `Muscat`) show high antisocial share *and* high total punishment volume (both prosocial and antisocial) in equilibrium. This observational correlation **cannot** causally separate antisocial *direction* from total *conflict volume* or underlying civic norms (`独 ⊭`).

---

## Per-Society Summary (`16` Societies)

| Society | `P10 − P9` | `H1b` Raw Delta (High − Low) | Antisocial Share (`>=`) | Mean `N` | Mean `P` | Lift `P − N` | Mean Total Pun/Subj-Per |
|---|---:|---:|---:|---:|---:|---:|---:|
| Athens | `+1.5227` | `-2.8269` | `0.6208` | `6.3568` | `5.7023` | `-0.6545` | `3.0386` |
| Bonn | `-1.3167` | `-0.2743` | `0.2268` | `9.1633` | `14.4867` | `+5.3233` | `1.1683` |
| Boston | `-1.3393` | `-0.1648` | `0.3027` | `9.3268` | `17.9804` | `+8.6536` | `0.7196` |
| Chengdu | `-1.0417` | `-1.0387` | `0.2857` | `7.9510` | `13.8760` | `+5.9250` | `1.1302` |
| Copenhagen | `-1.0588` | `-0.7273` | `0.3702` | `11.5338` | `17.7485` | `+6.2147` | `0.7588` |
| Dnipropetrovs'k | `+0.3636` | `+0.1740` | `0.3360` | `10.6091` | `10.8795` | `+0.2705` | `2.0091` |
| Istanbul | `-0.2188` | `+0.3618` | `0.3693` | `5.4281` | `7.1266` | `+1.6984` | `1.9672` |
| Melbourne | `-1.2500` | `+0.3789` | `0.3143` | `4.9325` | `14.1225` | `+9.1900` | `1.3600` |
| Minsk | `-0.7059` | `-0.8163` | `0.4527` | `10.5206` | `12.9235` | `+2.4029` | `2.0500` |
| Muscat | `-0.6154` | `+3.0722` | `0.5226` | `9.9846` | `9.8981` | `-0.0865` | `4.0365` |
| Nottingham | `-1.6071` | `-0.7514` | `0.1799` | `6.9500` | `15.0143` | `+8.0643` | `1.2411` |
| Riyadh | `-0.5000` | `+1.1024` | `0.4161` | `7.6292` | `6.9146` | `-0.7146` | `2.7438` |
| Samara | `-0.8158` | `-1.4757` | `0.4458` | `9.6605` | `11.7243` | `+2.0638` | `2.4809` |
| Seoul | `+0.2262` | `-1.1639` | `0.3182` | `7.9214` | `14.6512` | `+6.7298` | `1.2310` |
| St. Gallen | `-1.7292` | `+0.0986` | `0.3103` | `10.1156` | `16.7333` | `+6.6177` | `1.1583` |
| Zurich | `-1.1087` | `-1.0432` | `0.2561` | `9.3271` | `16.1511` | `+6.8240` | `1.1500` |

---

## Explicit Limitations & Scientific Standing

1. **Observational cross-societal correlation ≠ causal proof (`独 ⊭`).** Societies differ across civic norms, rule of law, and baseline punishment conflict volume; the dataset does not experimentally manipulate antisocial punishment independently of prosocial norms.
2. **Known-horizon laboratory game ≠ renewable open-ended commons.** HTG (2008) is a 10-round linear public goods game; `renewable_cpr_subleg` remains `SUPPLY_LIMITED`.
3. **Full machine-readable output:** [`RESULTS.json`](RESULTS.json) (deterministic offline replay via `python3 -B -O empirical/human/commons-oversight-v1/run_commons_audit.py --check`).
4. **Verification:** `python3 -B -O -m unittest empirical/human/commons-oversight-v1/test_commons_oversight.py -v` exited `0` (6/6 passed, including AST hygiene, SHA-256 tamper rejection, exact helper checks, and deterministic replay).
