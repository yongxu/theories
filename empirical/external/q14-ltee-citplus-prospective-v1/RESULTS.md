# Q14 Route A Results — Lenski LTEE `Ara-3` `Cit+` (`CAND-01`, Provenance-Frozen)

- **Experiment ID**: `Q14-LTEE-CITPLUS-PROSPECTIVE-V1`
- **Standing**: `external-world` (**provenance-frozen** `QOld` from pre-2008 published routine LTEE assay protocols — **NOT** epistemic-timeline prospective, because `Ara-3` `Cit+` and its replays were published in Blount, Borland & Lenski 2008 *PNAS*).
- **Primary Frozen-Rule Verdict**: **`SUPPLY_LIMITED`** (`empirical-verdict-manifest/v1` `overall_verdict = "INCONCLUSIVE"`).
- **`Q14` Positive Half**: **`open`** (`q14_positive_half_closed = false`).
- **Freeze Commit (Commit 1, prior to evaluation)**: `d90837619009d48dcb13fa0b0c742f85c712a15e` (`158/158` SHA-256 locks verified, `locked_files_git_clean = true`). That commit is on no branch; `main` has it as `03a6b089c6`, with identical folder contents.
- **Known before the freeze** *(added after the results, §5.1)*: the supply counts, including replay-positive and replay-negative clones per generation, were already tabulated in the frozen `PROTOCOL.md`. `SUPPLY_LIMITED` was therefore known in advance; the freeze protects only the diagnostic arm.
- **Exact Arithmetic**: `100%` exact `int` / `Fraction` arithmetic (zero floats in `FREEZE-SPEC.json`, `RESULTS.json`, and `status.json`; pure Python 3 stdlib).

---

## 1. Defeats, Supply Limits, and Honest Boundaries First

1. **Primary gate returned `SUPPLY_LIMITED` (`1/4` strict supply prerequisites passed; `3/4` failed).** Within-generation stratification was **not** relaxed across generations to manufacture a split:
   - **`S1_clone_level_qold` (`FAIL`)**: The two public phenotype archives examined here, which use pre-2008 routine assay protocols, do **not** provide individual clone-level measurements for the `Ara-3` `20k–31.5k` replay clones. Wiser, Ribeck & Lenski (2013 *Science*, Dryad `doi:10.5061/dryad.0hc2m`, exact MD5 `295cae6114ea687b2b140935c71ccebc`) contains **population-level** competition assays only (`0` clone IDs; `1` identical `QOld` fitness value shared by every clone in a given `Ara-3` generation, and assays occur every `2,000` generations after `20k`, skipping `25k, 27k, 29k, 30.5k, 31k, 31.5k`). Grant et al. (2021 *J. Bacteriol.*, Dryad `doi:10.5061/dryad.7m0cfxpt2`) measures cell volume only at `0K, 2K, 10K, 50K` (`0` overlap with `20k–31.5k`).
   - **`S2_replay_rate_denominators` (`FAIL`)**: Blount et al. (2012 *Nature* `MOESM326_ESM.pdf` Supplementary Tables 11–12) lists all `270` `Cit-` replay clones and the `13` parent clones yielding `19` spontaneous `Cit+` mutants, but does **not** publish per-clone replay trial/plate denominators (`0/26` joined `20k–31.5k` clones have a published denominator), preventing exact binomial rate-difference tests (`k1/n1` vs `k2/n2`).
   - **`S3_within_gen_stratum_supply` (`FAIL`)**: Intersecting all `270` Blount replay clones with all `61` curated `Ara-3` `.gd` genomes (`barricklab/LTEE-Ecoli`, CC0-1.0, `doi:10.5281/zenodo.7447457`) yields `35` joined `Cit-` clones total (`7` pre-20k, `26` in `[20000, 31500]`, `2` at `32k–32.5k`) and only **`4`** within-generation mixed strata in `[20000, 31500]`: `20,000` (`2` pairs), `27,000` (`2` pairs), `30,500` (`1` pair), and `31,500` (`4` pairs) — total `9` discordant pairs across `12` clones (`0/4` strata reach the pre-registered `≥ 5` discordant pairs/stratum bar; strictly pre-`31,500`, only `3` strata and `5` pairs exist).
   - **`S4_non_contaminated_qold_audit` (`PASS`)**: Verified exclusion of Leon et al. (2018 *PLOS Genetics*, `doi:10.1371/journal.pgen.1007348`, CC-BY-4.0, `data/leon2018_s1_relative_fitness.csv`, `31` strains: `180` `ara` neutrality + `210` post-2008 engineered promoter-capture knock-in `cit` rows) from `QOld`.
2. **The non-evidential diagnostic arm had very low power, and task-agnostic whole-genome `.gd` refinement (`qNew`) did not significantly separate replay-positive from replay-negative clones within generation** *(reworded after the results, §5.1)*. Without cherry-picking innovation/potentiation genes:
   - Across all `4` mixed strata (`12` clones): `OBS_QNEW` LOO 1-NN accuracy is **`1/3`** (`4/12`) vs `OBS_QOLD` / `OBS_MAJ` **`1/6`** (`2/12`), exact one-sided McNemar `b = 2, c = 0`, **`p = 1/4`**, exact complete 108-permutation within-generation **`p = 4/9`** (null mean `5/18`), and exact 54-permutation pairwise Jaccard distance margin **`p = 11/27`**.
   - At generation `31,500` (`4` clones: `ZDB25` [+], `ZDB27` [-], `ZDB199` [+], `ZDB200` [-]), the task-agnostic whole-genome distance margin is **negative** (`-18971878795/167354626296`) and `OBS_QNEW` LOO accuracy is **`0/1`** (`0/4`), because replay-positive clones came from distinct coexisting clades while a phylogenetically close sibling (`ZDB27`) produced `0` `Cit+` mutants in finite stochastic replays.
3. **Provenance & control limits**: This study is **provenance-frozen** (`G2` rests on pre-2008 literature timestamps), not epistemic-timeline prospective. Within-`Ara-3` `H3` (`gen < 20,000`, `n = 7` joined clones) is structurally one-class (`0/7` replay-positive, vacuous `0/1` gap). And `NC3` caught cross-population Gen-0 leakage at `10k` (`15k` raw gap `3/25 <= 1/8` missed), **but did NOT test a `QOld`-hidden Reading-B trap** (`Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md` §3.4 #2), because population-level `QOld` itself already leaked Population ID (`1/1`, `McNemar p = 1/1`) across all four generations.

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
| **`NC1` (11 non-`Cit+` LTEE populations)** | **`CLEAN` (`false_alarm = false`)**, *forced by construction: it could not have raised an alarm (§5.1)* | `88` curated `.gd` clones across all `11` non-`Cit+` populations (`10k, 15k, 20k, 30k`); `0/88` `Cit+` positives, `0` split pairs. Mean within-population-generation `.gd` Jaccard distances are strictly positive (`10k`: `86074099543921399/219463651533763800`, `15k`: `8390587107571112/33936908234454225`, `20k`: `6523444815186383303/24295954480021480410`, `30k`: `8716892283567985167413857/23439028002767611145820480`), confirming `.gd` distance is non-degenerate. |
| **`NC2` (Within-gen exact label permutation)** | **`NULL`** *(not significant, with very low power, §5.1)* | Complete exact enumeration: `p = 48/108 = 4/9` (4 strata LOO acc), `p = 22/54 = 11/27` (3 concordant strata distance margin), `p = 2/18 = 1/9` (3 pre-31.5k strata). |
| **`NC3` (Gen-0 Population-ID Reading-B trap)** | **`PARTIAL` (cross-pop Gen-0 caught at `10k`; `QOld`-hidden Reading B `UNTESTED`)** | Pooling all `12` populations at matched generations (`10k`: `4` Ara-3 vs `22` others; `15k`/`20k`: `3` vs `22`; `30k`: `4` vs `22`), `OBS_POP_ID`, `OBS_QNEW`, and population-level `OBS_QOLD` all achieve `1/1` accuracy (bal acc `1/1` vs `OBS_MAJ` `1/2`, `McNemar qNew vs QOld p = 1/1`). `OBS_UNION` flags the cross-population Gen-0 distinction at `10k` (raw gap `2/13 > 1/8`, bal gap `1/2 > 1/8`), whereas at `15k` raw gap `3/25 <= 1/8` fails (`h3_reading_b_caught_raw_gap = false`, triggered via `any()` at `10k`; bal gap `1/2 > 1/8`). **Crucial limit (§3.4 #2)**: because Wiser 2013's 9-digit population means are `12/12` unique across populations (`Ara+6` falls back to its unique `4k` value), `OBS_QOLD` itself is not blind to Population ID — repeating the same `QOld`-not-blind limitation as the Allee pilot (§2.3 #3) and leaving a `QOld`-hidden Reading-B trap untested here. |
| **`H3` (Union-of-observers on pre-20k `Ara-3`)** | **`VACUOUS_PASS` (`one_class_vacuous = true`)** | On `7` joined pre-20k `Ara-3` replay clones (`0, 5k, 10k, 15k`), `0/7` are replay-positive, so `acc_union = acc_maj = 1/1` (`gap = 0/1 <= 1/8`). Cross-population `H3` detection at `10k` (`NC3`) checks Gen-0 population leakage, not a `QOld`-hidden Reading-B trap. |

---

## 5. Post-Freeze Review Notes & Implementation Errata (2026-12-23, Commit-1 Lock Preserved)

The Commit-1 frozen files (`d908376190`) and `RESULTS.json` remain byte-untouched. Independent read-only review identified the following implementation limits in the frozen script that do not alter the `SUPPLY_LIMITED` verdict or `RESULTS.json` numbers, documented here to prevent misuse on future datasets:

1. **Unexecuted `else` branch spec-vs-code omission (`run_ltee_route_a.py` lines 1044–1065)**: `PROTOCOL.md` §3.3 and `FREEZE-SPEC.json` state that when `S1`–`S4` pass, `decide_verdict` enforces `H1` (`Ker(QOld)` colliding discordant pairs `≥ 5`/stratum in `≥ 3` strata) and exact binomial rate-difference comparisons (`k1/n1` vs `k2/n2`). In the frozen script, that dead `else` branch checks `S3` (total discordant pairs, not `Ker(QOld)` colliding pairs) and binary `0/1` flags only, omitting `H1` and binomial rate tests. Because `S1`, `S2`, and `S3` all failed on the public archives, the `else` branch never executed; however, `run_ltee_route_a.py` must **not** be reused verbatim on future clone-level data without implementing `H1` and binomial rate tests in a new versioned protocol.
2. **`NC3` `QOld`-hidden Reading-B gap (`run_ltee_route_a.py` line 710)**: `NC3` checks `OBS_QNEW > OBS_MAJ` rather than `OBS_QNEW > OBS_QOLD`, and population-level `OBS_QOLD` already hits `1/1` (`McNemar p = 1/1`), so `NC3` verifies cross-population Gen-0 leakage detection at `10k` but does not exercise §3.4 #2's `QOld`-hidden Reading-B check.
3. **Minor accounting notes**: `data/count.LTEE.masked.csv` (`182,433 B`) is archived and SHA-locked as contextual Barricklab clone-count metadata and is not read by `run_ltee_route_a.py`. For `REL606` (`gen = 0`), `run_ltee_route_a.py` looks up `QOld` under `"Ara-3"` (`4030440293/4000000000`) while tagging `population = "Anc-"` (which would yield `1/1`); this affects only the vacuous 7-clone `0..15k` pre-20k `H3` check.

### 5.1 Corrections made after the results (2026-12-23, second read-only review)

Written after the results were known. No frozen file and no number in `RESULTS.json` changed, and the verdict stands.

1. **The supply verdict was known before the freeze.** `PROTOCOL.md` line 32 lists the replay-positive and replay-negative counts for the four mixed generations, which give `2`, `2`, `1` and `4` pairs against the required `5`, and it already says fitness is population-level and replay denominators are not published per clone. The frozen script carries "`0/4` strata" as fixed text. The Stage 0 note in `PROTOCOL.md` §4 and `FREEZE-SPEC.json`, that ONLY schemas, clone IDs, generation counts and join keys were inspected, is inaccurate on this point.
2. **The genome arm had very low power.** With all four generations, only `4` of the `108` labellings reach McNemar `p ≤ 1/20`, and each needs `7` of `12` correct, the highest score possible; the genome reader got `4`. In the window before `31,500` its `4` of `8` was already the highest possible score, and `p` could not go below `1/9` (permutation) or `1/4` (McNemar). Always answering "no" scores `6/12`, above both the genome reader (`4/12`) and leave-one-out majority (`2/12`), which is always wrong when classes are balanced. In `[20000, 31500]`, `6` of `7` replay-positive clones have genomes, against `20` of `162` replay-negative ones.
3. **`NC1` could not fail.** The script gives every control clone the outcome `0` and raises an alarm only if two clones have different outcomes. No observer runs on these clones. What it does show is that the genome distances are not all zero.
4. **All replay clones come from one population, `Ara-3`,** and share ancestry. The pairs counted in `S3` are not independent origins of the ability.

---

## 6. What This Changes About the Original Question (`Q14`)

- `T1-09` judged `CAND-01` (`3/4` gates, failing `G4`) by literature audit alone. Executing Route A on the real downloaded archives sharpens that judgment into two concrete external-world walls:
  1. **Public data granularity wall (`S1`–`S3`)**: The two phenotype archives and the two 2012 replay tables examined here do not supply individual clone-level routine phenotypes under pre-2008 protocols (`QOld`) or per-clone replay denominators (whether the 2008 paper's own replay tables were checked is not recorded) for the sequenced `Ara-3` `20k–31.5k` clones, and only `12` sequenced clones fall into `4` within-generation mixed strata (`0/4` reaching `≥ 5` discordant pairs).
  2. **Task-agnostic global metric limit (diagnostic arm)**: Even setting `S1`–`S3` aside, an unweighted whole-genome `.gd` Jaccard 1-NN (`qNew`, zero gene-name selection) does **not** significantly separate within-generation replay-positive from replay-negative `Ara-3` clones (`p = 4/9` exact permutation, `p = 1/4` McNemar, negative distance margin at `31.5k`), in a test with very low power (§5.1). Note the symmetric limit of this diagnostic null: over ~`70` mostly hitchhiking mutations (where `ZDB25`/`ZDB27` share clade background while `ZDB199` sits in another clade), an unweighted global metric can bury sparse epistatic potentiation in neutral clade noise. With `12` clones it shows neither that this naive global metric fails in general nor that potentiation is unreadable without cheating.
- `Q14`'s positive half remains **`open`** (`q14_positive_half_closed = false`). Closing `CAND-01` would require new clone-level pre-2008-protocol phenotype assays, denser within-generation clone sequencing, per-clone replay denominators, and a true `QOld`-hidden Reading-B control — and even then a retrospective study of a 2008 event remains provenance-frozen rather than epistemic-timeline prospective. Route B (a true epistemic-timeline prospective freeze before a third-party open-ended run) remains the cleaner path to test `Q14` without retrospective constraints.
