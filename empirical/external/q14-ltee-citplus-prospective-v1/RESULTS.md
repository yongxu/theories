# Q14 Route A Results — Lenski LTEE `Ara-3` `Cit+` (`CAND-01`, Provenance-Frozen)

- **Experiment ID**: `Q14-LTEE-CITPLUS-PROSPECTIVE-V1`
- **Standing**: `external-world` (**provenance-frozen** `QOld` from pre-2008 published routine LTEE assay protocols — **NOT** epistemic-timeline prospective, because `Ara-3` `Cit+` and its replays were published in Blount, Borland & Lenski 2008 *PNAS*).
- **Primary Frozen-Rule Verdict**: **`SUPPLY_LIMITED`** (`empirical-verdict-manifest/v1` `overall_verdict = "INCONCLUSIVE"`).
- **`Q14` Positive Half**: **`open`** (`q14_positive_half_closed = false`).
- **Freeze Commit (Commit 1, prior to evaluation)**: `d90837619009d48dcb13fa0b0c742f85c712a15e` (`158/158` SHA-256 locks verified, `locked_files_git_clean = true`).
- **Exact Arithmetic**: `100%` exact `int` / `Fraction` arithmetic (zero floats in `FREEZE-SPEC.json`, `RESULTS.json`, and `status.json`; pure Python 3 stdlib).

---

## 1. Defeats, Supply Limits, and Honest Boundaries First

1. **Primary gate returned `SUPPLY_LIMITED` (`1/4` strict supply prerequisites passed; `3/4` failed).** Within-generation stratification was **not** relaxed across generations to manufacture a split:
   - **`S1_clone_level_qold` (`FAIL`)**: Verified public pre-2008 routine LTEE phenotype archives do **not** provide individual clone-level measurements for the `Ara-3` `20k–31.5k` replay clones. Wiser, Ribeck & Lenski (2013 *Science*, Dryad `doi:10.5061/dryad.0hc2m`, exact MD5 `295cae6114ea687b2b140935c71ccebc`) contains **population-level** competition assays only (`0` clone IDs; `1` identical `QOld` fitness value shared by every clone in a given `Ara-3` generation, and assays occur every `2,000` generations after `20k`, skipping `25k, 27k, 29k, 30.5k, 31k, 31.5k`). Grant et al. (2021 *J. Bacteriol.*, Dryad `doi:10.5061/dryad.7m0cfxpt2`) measures cell volume only at `0K, 2K, 10K, 50K` (`0` overlap with `20k–31.5k`).
   - **`S2_replay_rate_denominators` (`FAIL`)**: Blount et al. (2012 *Nature* `MOESM326_ESM.pdf` Supplementary Tables 11–12) lists all `270` `Cit-` replay clones and the `13` parent clones yielding `19` spontaneous `Cit+` mutants, but does **not** publish per-clone replay trial/plate denominators (`0/26` joined `20k–31.5k` clones have a published denominator), preventing exact binomial rate-difference tests (`k1/n1` vs `k2/n2`).
   - **`S3_within_gen_stratum_supply` (`FAIL`)**: Intersecting all `270` Blount replay clones with all `61` curated `Ara-3` `.gd` genomes (`barricklab/LTEE-Ecoli`, CC0-1.0, `doi:10.5281/zenodo.7447457`) yields `35` joined `Cit-` clones total (`7` pre-20k, `26` in `[20000, 31500]`, `2` at `32k–32.5k`) and only **`4`** within-generation mixed strata in `[20000, 31500]`: `20,000` (`2` pairs), `27,000` (`2` pairs), `30,500` (`1` pair), and `31,500` (`4` pairs) — total `9` discordant pairs across `12` clones (`0/4` strata reach the pre-registered `≥ 5` discordant pairs/stratum bar; strictly pre-`31,500`, only `3` strata and `5` pairs exist).
   - **`S4_non_contaminated_qold_audit` (`PASS`)**: Verified exclusion of Leon et al. (2018 *PLOS Genetics*, `doi:10.1371/journal.pgen.1007348`, CC-BY-4.0, `data/leon2018_s1_relative_fitness.csv`, `31` strains: `180` `ara` neutrality + `210` post-2008 engineered promoter-capture knock-in `cit` rows) from `QOld`.
2. **Even in the non-evidential diagnostic arm, task-agnostic whole-genome `.gd` refinement (`qNew`) fails to separate replay-positive from replay-negative clones within generation.** Without cherry-picking innovation/potentiation genes:
   - Across all `4` mixed strata (`12` clones): `OBS_QNEW` LOO 1-NN accuracy is **`1/3`** (`4/12`) vs `OBS_QOLD` / `OBS_MAJ` **`1/6`** (`2/12`), exact one-sided McNemar `b = 2, c = 0`, **`p = 1/4`**, exact complete 108-permutation within-generation **`p = 4/9`** (null mean `5/18`), and exact 54-permutation pairwise Jaccard distance margin **`p = 11/27`**.
   - At generation `31,500` (`4` clones: `ZDB25` [+], `ZDB27` [-], `ZDB199` [+], `ZDB200` [-]), the task-agnostic whole-genome distance margin is **negative** (`-18971878795/167354626296`) and `OBS_QNEW` LOO accuracy is **`0/1`** (`0/4`), because replay-positive clones came from distinct coexisting clades while a phylogenetically close sibling (`ZDB27`) produced `0` `Cit+` mutants in finite stochastic replays.
3. **Provenance limit**: This study is **provenance-frozen** (`G2` rests on pre-2008 literature timestamps), not epistemic-timeline prospective. And within-`Ara-3` `H3` (`gen < 20,000`, `n = 7` joined clones) is structurally one-class (`0/7` replay-positive, vacuous `0/1` gap), though `H3` union-of-observers is exercised non-vacuously on `NC3`.

---

## 2. Primary Supply Gate & Public External Data Join Summary

| Supply Gate | Result | Exact Measurement |
|---|---|---|
| `S1_clone_level_qold` | **`FAIL`** | `qold_granularity = population_level_only`; distinct `QOld` values per mixed stratum = `{20000: 1, 27000: 1, 30500: 1, 31500: 1}` |
| `S2_replay_rate_denominators` | **`FAIL`** | `0/26` joined `20k–31.5k` clones have published per-clone replay denominators |
| `S3_within_gen_stratum_supply` | **`FAIL`** | `0/4` mixed strata meet `≥ 5` discordant pairs/stratum (`20k: 2`, `27k: 2`, `30.5k: 1`, `31.5k: 4`; required `≥ 3` strata × `≥ 5` pairs) |
| `S4_non_contaminated_qold_audit` | **`PASS`** | Leon 2018 S1 (`180` `ara` + `210` `cit`, `31` strains) verified excluded from `QOld` |

**Refinement Invariant (`qNew ⊇ QOld`)**: Checked across all `595` clone pairs (`C(35, 2)`); `0` violations (`qnew_refines_qold = true`).

---

## 3. Diagnostic Arm (Non-Evidential for `G4` Closure due to `S1`–`S3`)

Executed **once** under the frozen `158`-file SHA-256 lock on real downloaded `.gd` files and Blount et al. (2012) replay tables.

### 3.1 Pooled Within-Generation Results

| Window | Mixed Strata | Clones | Discordant Pairs | `OBS_MAJ` | `OBS_QOLD` | `OBS_QNEW` | Exact McNemar (`b, c, p`) | Exact Perm LOO Acc (`p`, `N`) | Exact Perm Dist Margin (`p`, `N`) |
|---|---:|---:|---:|---:|---:|---:|---|---|---|
| All `[20k, 31.5k]` | `4` (`20k, 27k, 30.5k, 31.5k`) | `12` | `9` | `1/6` | `1/6` | `1/3` | `b=2, c=0, p=1/4` | `48/108 = 4/9` (null `5/18`) | `22/54 = 11/27` (margin `184771249227395/9100409868723888`) |
| Strictly `< 31.5k` | `3` (`20k, 27k, 30.5k`) | `8` | `5` | `1/4` | `1/4` | `1/2` | `b=2, c=0, p=1/4` | `2/18 = 1/9` (null `1/4`) | `1/9` (margin `174445/1305072`) |

### 3.2 Per-Stratum Breakdown (`Ara-3` Mixed Generations)

| Generation | Clones (`+` / `-`) | Discordant Pairs | Distinct `QOld` / `qNew` | `OBS_MAJ` | `OBS_QOLD` | `OBS_QNEW` | `d_gd` Margin (`disc − conc`) |
|---:|---|---:|---:|---:|---:|---:|---:|
| `20,000` | `ZDB464` (`+`, 2 mutants); `ZDB458`, `ZDB467` (`-`) | `2` | `1` / `3` | `2/3` | `2/3` | `2/3` | `+245/2544` |
| `27,000` | `ZDB309`, `ZDB310` (`+`, 1 each); `ZDB317` (`-`) | `2` | `1` / `3` | `0/1` | `0/1` | `2/3` | `+115/3078` |
| `30,500` | `ZDB20` (`+`, 1); `ZDB19` (`-`) | `1` | `1` / `2` | `0/1` | `0/1` | `0/1` | `n/a` (`0` concordant pairs) |
| `31,500` | `ZDB25`, `ZDB199` (`+`, 1 each); `ZDB27`, `ZDB200` (`-`) | `4` | `1` / `4` | `0/1` | `0/1` | `0/1` | `-18971878795/167354626296` |

*(Non-mixed joined `Ara-3` strata in `[20k, 31.5k]`: `25k` `0/5`, `28k` `0/2`, `29k` `0/2`, `30k` `0/4`, `31k` `0/1`.)*

---

## 4. Negative Controls (`NC1`–`NC3`) and `H3` Union-of-Observers

| Control / Check | Outcome | Exact Numbers & Interpretation |
|---|---|---|
| **`NC1` (11 non-`Cit+` LTEE populations)** | **`CLEAN` (`false_alarm = false`)** | `88` curated `.gd` clones across all `11` non-`Cit+` populations (`10k, 15k, 20k, 30k`); `0/88` `Cit+` positives, `0` split pairs. Mean within-population-generation `.gd` Jaccard distances are strictly positive (`10k`: `86074099543921399/219463651533763800`, `15k`: `8390587107571112/33936908234454225`, `20k`: `6523444815186383303/24295954480021480410`, `30k`: `8716892283567985167413857/23439028002767611145820480`), confirming `.gd` distance is non-degenerate. |
| **`NC2` (Within-gen exact label permutation)** | **`NULL` (no signal over chance)** | Complete exact enumeration: `p = 48/108 = 4/9` (4 strata LOO acc), `p = 22/54 = 11/27` (3 concordant strata distance margin), `p = 2/18 = 1/9` (3 pre-31.5k strata). |
| **`NC3` (Gen-0 Population-ID Reading-B trap)** | **`CAUGHT` (`reading_b_guard_effective = true`)** | Pooling all `12` populations at matched generations (`10k`: `4` Ara-3 vs `22` others; `15k`/`20k`: `3` vs `22`; `30k`: `4` vs `22`), `OBS_POP_ID`, `OBS_QNEW`, and population-level `OBS_QOLD` all achieve `1/1` accuracy (bal acc `1/1` vs `OBS_MAJ` `1/2`). `OBS_UNION` already flags the pre-existing Gen-0 distinction at `10k` (raw gap `2/13 > 1/8`, bal gap `1/2 > 1/8`) and `15k` (bal gap `1/2 > 1/8`, raw gap `3/25` bounded by `3/25` class imbalance). Also exposes why population-level `QOld` leaks Population ID when pooled across populations. |
| **`H3` (Union-of-observers on pre-20k `Ara-3`)** | **`VACUOUS_PASS` (`one_class_vacuous = true`)** | On `7` joined pre-20k `Ara-3` replay clones (`0, 5k, 10k, 15k`), `0/7` are replay-positive, so `acc_union = acc_maj = 1/1` (`gap = 0/1 <= 1/8`). Non-vacuous `H3` power is demonstrated on `NC3` at `10k/15k`. |

---

## 5. What This Changes About the Original Question (`Q14`)

- `T1-09` judged `CAND-01` (`3/4` gates, failing `G4`) by literature audit alone. Executing Route A on the real downloaded archives sharpens that judgment into two concrete external-world walls:
  1. **Public data granularity wall (`S1`–`S3`)**: Existing public LTEE archives do not supply individual clone-level pre-2008 routine phenotypes (`QOld`) or per-clone replay denominators for the sequenced `Ara-3` `20k–31.5k` clones, and only `12` sequenced clones fall into `4` within-generation mixed strata (`0/4` reaching `≥ 5` discordant pairs).
  2. **Task-agnostic representation wall (diagnostic arm)**: Even setting `S1`–`S3` aside, a genuinely task-agnostic whole-genome `.gd` refinement (`qNew`, zero gene-name selection) does **not** significantly separate within-generation replay-positive from replay-negative `Ara-3` clones (`p = 4/9` exact permutation, `p = 1/4` McNemar, negative distance margin at `31.5k`).
- `Q14`'s positive half remains **`open`** (`q14_positive_half_closed = false`). Closing `CAND-01` would require new clone-level pre-2008-protocol phenotype assays plus denser within-generation clone sequencing and per-clone replay denominators; alternatively, Route B (a true epistemic-timeline prospective freeze before a third-party open-ended run) remains the cleaner path to test `Q14` without retrospective constraints.
