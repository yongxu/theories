# PROTOCOL — `Q14-LTEE-CITPLUS-PROSPECTIVE-V1` (Route A)

- **Standing**: `external-world` (real bacterial evolution trajectories, whole-genome variant calls, routine competitive fitness measurements, and evolutionary replay outcomes from Richard Lenski's Long-Term Evolution Experiment with *Escherichia coli*, population `Ara-3` and the 11 matched non-`Cit+` populations).
- **Provenance Mode (Explicit Boundary)**: **Provenance-frozen, NOT epistemic-timeline prospective.** Because the `Ara-3` aerobic citrate utilization (`Cit+`) innovation and its historical replay experiments were published in Blount, Borland & Lenski (2008 *PNAS*), no test written today can claim epistemic-timeline prospectivity for `CAND-01`. Instead, `G2` rests strictly on **historical provenance**: `QOld` is restricted to routine LTEE assay protocols published **before 2008** (competitive fitness relative to the ancestor in DM25 per Lenski et al. 1991 *Am. Nat.* & Lenski & Travisano 1994 *PNAS*, measured across generations in Wiser, Ribeck & Lenski 2013 *Science*; and cell volume per Grant et al. 2021 *J. Bacteriol.*). Post-2008 engineered assays (such as the Leon et al. 2018 *PLOS Genetics* engineered promoter-capture knock-in fitness dataset) are explicitly audited and excluded from `QOld`.
- **Original Question (`Q14` / `docs/LOOP.md` `L11`)**: Does a verified, non-author `external-world` archive supply a provenance-frozen pre-innovation readout `QOld` together with within-generation colliding clone pairs that diverge in post-innovation evolutionary replay fate, such that all fixed-`QOld` selectors fail while a task-agnostic refinement `qNew ⊇ QOld` separates them without retrospective contamination or Reading-B confounds?

---

## 1. Two Rival Readings We Must Separate

1. **Reading A (Emergent Potentiation Distinction)**: Between generation `0` and the `20,000–31,500` generation window in `Ara-3`, evolutionary dynamics created a new fate-relevant distinction among coexisting `Cit-` clones (potentiation for evolving `Cit+` in replays) that is invisible to pre-2008 routine LTEE readouts (`QOld`) yet becomes readable from a task-agnostic whole-genome refinement `qNew ⊇ QOld` within the same generation.
2. **Reading B (Confound / Pre-Existing Distinction)**: Apparent separation could arise without new distinction genesis if:
   - clones are pooled across sampling generations (letting generation number masquerade as potentiation), OR
   - clones are pooled across the 12 LTEE populations (letting Generation-0 population identity / `Ara` marker masquerade as potentiation, since only `Ara-3` evolved `Cit+`), OR
   - `QOld` is only available at whole-population granularity, causing same-generation clones to collide trivially by missing measurement rather than measured indistinguishability.

---

## 2. Public External Data Sources & Stage-0 Schema Audit (`PROVENANCE.json`)

All raw external data files are downloaded from verified public archives and SHA-256 locked in `PROVENANCE.json` and `FREEZE-SPEC.json` prior to any evaluation run:

1. **Whole-Genome Variant Calls (`barricklab/LTEE-Ecoli`, CC0-1.0, `doi:10.5281/zenodo.7447457`, commit `2307710381e66f9ee9b651bb850fdb15b2002a53`)**:
   - All `61` curated `Ara-3` GenomeDiff (`.gd`) files + `2` ancestral `.gd` files (`REL606`, `REL607`) in `data/barrick_gd_ara3/`.
   - `88` matched-generation (`10,000`, `15,000`, `20,000`, `30,000`) curated `.gd` files across all `11` non-`Cit+` control LTEE populations in `data/barrick_gd_controls/`.
   - `data/count.LTEE.masked.csv` (`303` evolved clones across all `12` populations).
2. **Pre-2008 Routine LTEE Competitive Fitness (`Wiser, Ribeck & Lenski 2013 Science`, Dryad `doi:10.5061/dryad.0hc2m`, CC0-1.0)**:
   - `data/Concatenated.LTEE.data.all.csv` (`928` competition rows across all `12` populations; verified exact Dryad MD5 `295cae6114ea687b2b140935c71ccebc`).
   - **Schema audit**: Measurements are **population-level** (`Ara - 3` whole population vs ancestor), with zero individual clone IDs; after generation `20,000`, `Ara-3` is assayed every `2,000` generations (`20k, 22k, 24k, 26k, 28k, 30k, 32k`).
3. **Clone-Level Replay Outcomes (`Blount et al. 2008 PNAS` `doi:10.1073/pnas.0803151105` & `Blount et al. 2012 Nature` `doi:10.1038/nature11514`)**:
   - `data/blount2012_replay_tables_s11_s12.csv`: factual transcription of all `270` `Cit-` replay clones from Blount et al. (2012) `MOESM326_ESM.pdf` Supplementary Table 11 (pp. 18–26) and the `13` `Cit-` replay parent clones yielding `19` spontaneous `Cit+` mutants from Supplementary Table 12 (p. 27), with source PDF SHA-256 recorded in `PROVENANCE.json`. Post-hoc phylogenetic clade labels are deliberately omitted to prevent leakage.
   - **Schema audit**: Per-clone replay replicate/plate denominators are not published per clone in Supplementary Tables 11–12 (`replay_trials_denominator = NOT_PUBLISHED_PER_CLONE`). Intersecting the `270` replay clones with the `61` curated `Ara-3` `.gd` genomes yields `35` joined `Cit-` clones across generations `0..32,500`, including `4` within-generation mixed strata in `[20000, 31500]` (`gen 20000`: 1 pos / 2 neg; `gen 27000`: 2 pos / 1 neg; `gen 30500`: 1 pos / 1 neg; `gen 31500`: 2 pos / 2 neg).
4. **Explicitly Excluded External Archives (Documented in `PROVENANCE.json`)**:
   - **Grant et al. (2021 *J. Bacteriol.*, Dryad `doi:10.5061/dryad.7m0cfxpt2`)**: Audited repository (`NkrumahG/LTEE-cell-size-shape` commit `d20572359e904f9b13db1e0bf3890036f828035a`) covers only generations `0K`, `2K`, `10K`, `50K` (`0` overlap with `20K–32.5K` `Ara-3` replay clones).
   - **Leon et al. (2018 *PLOS Genetics*, `doi:10.1371/journal.pgen.1007348`, CC-BY-4.0)**: `data/leon2018_s1_relative_fitness.csv` is archived strictly for exclusion verification. Its two competition types measure post-2008 engineered promoter-capture knock-in fitness (`cit`) and isogenic `Ara-/Ara+` marker neutrality (`ara`), NOT routine pre-2008 fitness vs ancestor; using it as `QOld` would violate `G2`.

---

## 3. Hard Constraints (`Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md` §3.1 & §3.4)

### 3.1 Strict Refinement `qNew ⊇ QOld` (Task-Agnostic, Zero Gene-Name Cherry-Picking)
- **`QOld(clone)`**: Exact `Fraction` mean competitive fitness from Wiser et al. (2013) for `(population, g_causal)` where `g_causal = max { g' ≤ generation : (population, g') assayed in Wiser 2013 }` (strictly causal: never reads future generations).
- **Task-Agnostic Genome Representation `M(clone)`**: Set of ALL mutation records in the clone's `.gd` file across the 8 standard `GENOME_DIFF 1.0` mutation types (`SNP`, `SUB`, `DEL`, `INS`, `MOB`, `AMP`, `CON`, `INV`), represented purely by structural core fields `(record_type, seq_id, position, non_kv_payload)`. Every `key=value` annotation column (gene names, products, functional categories) is discarded at parse time. Zero gene-name lists, zero locus coordinate filters, and zero `Ara-3`-specific branches exist anywhere in `run_ltee_route_a.py` (enforced by AST and source checks in `test_ltee_route_a.py`).
- **Exact Whole-Genome Distance**: `d_gd(a, b) = Fraction(|M(a) Δ M(b)|, |M(a) ∪ M(b)|)` (`0/1` if both sets are empty).
- **`qNew(clone) = (QOld(clone), M(clone))`**: Strictly refines `QOld` (`qNew(a) = qNew(b) ⇒ QOld(a) = QOld(b)`). Composite exact `Fraction` distance `d_qnew(a, b) = |QOld(a) - QOld(b)| + d_gd(a, b)`.

### 3.2 Within-Generation Stratification & Exact Arithmetic
- Clones are compared and evaluated **strictly within the same sampling generation** (never pooled across generations for `Ara-3` potentiation testing).
- All statistics use exact `int` / `Fraction` arithmetic (zero floats in `status.json`, `FREEZE-SPEC.json`, or `RESULTS.json`).
- **Exact Observers (Within-Stratum Leave-One-Out 1-NN, deterministic tie-breaking to fold majority, tie → `0`)**:
  - `OBS_MAJ`: training-fold majority constant.
  - `OBS_QOLD`: LOO 1-NN on `|QOld(a) - QOld(b)|`.
  - `OBS_QNEW`: LOO 1-NN on `d_qnew(a, b) = |QOld(a) - QOld(b)| + d_gd(a, b)`.
  - `OBS_UNION`: oracle-envelope maximum accuracy across all evaluated observers on the same stratum (used for `H3` so no observer's blindspot can mask a pre-existing distinction).

### 3.3 Pre-Registered Strict Supply Thresholds & Frozen Decision Rule
Before evaluating `G4`, the primary gate verifies four strict supply requirements (`S1`–`S4`):

1. **`S1_clone_level_qold`**: At least `1` pre-2008 routine LTEE `QOld` channel measured at **individual clone granularity** (not population-broadcast constants with zero within-generation clone variance) for the joined `Ara-3` `20k–31.5k` replay clones.
2. **`S2_replay_rate_denominators`**: Per-clone replay trial counts (`n_trials > 0` per clone) published for the joined clones so exact binomial rate comparisons (`k1/n1` vs `k2/n2`, per §3.1) can replace bare `0/1` flags.
3. **`S3_within_gen_stratum_supply`**: At least **`3`** within-generation mixed `Ara-3` strata in `[20000, 31500]`, EACH containing **`≥ 5`** within-generation discordant clone pairs (`n_pos * n_neg >= 5` per stratum, per §3.1).
4. **`S4_non_contaminated_qold_audit`**: Verified exclusion of `data/leon2018_s1_relative_fitness.csv` (`cit`/`ara`) from `QOld`.

**Frozen Primary Verdict Rule (`decide_verdict`):**
1. If ANY of `S1`, `S2`, `S3`, or `S4` fails → **`SUPPLY_LIMITED`** (mapped to `overall_verdict = "INCONCLUSIVE"` in `empirical-verdict-manifest/v1`). Do NOT relax within-generation stratification or fabricate clone-level `QOld`.
2. Else evaluate `H1` (within-generation `Ker(QOld)` split supply ≥ `3` strata with ≥ `5` colliding discordant pairs each), `H2` (exact one-sided McNemar `OBS_QNEW` vs `OBS_QOLD` `p ≤ 1/20` AND exact stratified within-generation permutation `p ≤ 1/20` AND `acc(OBS_QNEW) > acc(OBS_MAJ)`), `H3` (pre-20k union-of-observers gap `acc(OBS_UNION) - acc(OBS_MAJ) ≤ 1/8`), and negative controls `NC1–NC3`:
   - `DEFEATED` if `H2` fails;
   - `PASS` if `H1 ∧ H2 ∧ H3` and `NC1` has zero false alarms and `NC3` is caught by `H3` union-of-observers;
   - `MIXED` otherwise.
3. Under `SUPPLY_LIMITED`, `DEFEATED`, `INCONCLUSIVE`, or `MIXED`: `q14_positive_half_closed = False`.

### 3.4 Frozen Diagnostic Suite & All 4 Negative Controls + `H3`
Even when `S1`–`S3` trigger `SUPPLY_LIMITED` at the primary gate, `run_ltee_route_a.py` executes the full frozen **diagnostic arm** (explicitly marked non-evidential for `G4` closure) on the real downloaded data so every empirical quantity is measured once under lock:
- **Diagnostic Within-Generation `Ara-3` Replay Evaluation**:
  - All `4` mixed strata (`{20000, 27000, 30500, 31500}`, `12` clones, `9` discordant pairs) AND the `3` strictly pre-innovation mixed strata (`gen < 31,500`: `{20000, 27000, 30500}`, `8` clones, `5` discordant pairs).
  - Exact LOO 1-NN accuracies for `OBS_MAJ`, `OBS_QOLD`, `OBS_QNEW`, exact one-sided McNemar `Fraction` p-value, and exact pairwise within-generation Jaccard distance separation (`mean d_gd(discordant) - mean d_gd(concordant)` across strata with ≥1 concordant pair `{20000, 27000, 31500}`).
- **Negative Control 1 (`NC1_non_citplus_11_populations`)**: All `88` matched-generation `.gd` clones across the `11` non-`Cit+` LTEE populations (`10k, 15k, 20k, 30k`). Verifies `0/88` `Cit+` splits (`false_alarm = False`) while reporting exact mean within-population-generation whole-genome Jaccard distances to verify non-degeneracy of the `.gd` distance metric.
- **Negative Control 2 (`NC2_within_gen_permutation_control`)**: Complete exact enumeration of ALL `C(3,1) × C(3,2) × C(2,1) × C(4,2) = 108` within-generation label permutations across `{20000, 27000, 30500, 31500}` (and all `18` exact permutations across strictly pre-31.5k `{20000, 27000, 30500}`, plus all `54` exact permutations for pairwise distance margin on `{20000, 27000, 31500}`), yielding exact `Fraction` null means and exact `Fraction` p-values with zero Monte Carlo randomness.
- **Negative Control 3 (`NC3_preexisting_reading_b_control`)**: Cross-population Gen-0 distinction trap pooling all `12` LTEE populations at each matched generation `{10000, 15000, 20000, 30000}` with target label `is_ara3_cit_lineage` (`1` iff population is `Ara-3`, a distinction fixed at generation `0`). Evaluates `OBS_MAJ`, `OBS_QOLD`, `OBS_ARA_MARKER`, `OBS_POP_ID`, `OBS_QNEW`, and `OBS_UNION` to test (a) whether naïve cross-population pooling produces a Reading-B false signal at `20k/30k` and (b) whether `H3` union-of-observers catches that pre-existing distinction already at pre-20k (`10k/15k`).
- **`H3_union_of_observers_pre20k`**: Evaluates `OBS_UNION = max(OBS_MAJ, OBS_QOLD, OBS_QNEW)` on pre-20,000-generation `Ara-3` joined replay clones (`gens 0, 5000, 10000, 15000`, `n = 7`, `0/7` positive), explicitly flagging one-class vacuity on `Ara-3` pre-20k alongside the non-vacuous Reading-B detection on `NC3` pre-20k.

---

## 4. Two-Stage Freeze & Single-Shot Execution Procedure

1. **Stage 0 (Complete)**: Acquired public archives and inspected ONLY schemas, clone IDs, generation counts, and join keys. Zero `.gd` mutation comparisons or outcome-vs-feature metrics were computed before freezing.
2. **Stage 1 (Freeze Commit — Commit 1)**: `python3 -B run_ltee_route_a.py --write-freeze` writes `FREEZE-SPEC.json` locking SHA-256 digests of `PROTOCOL.md`, `PROVENANCE.json`, `run_ltee_route_a.py`, and all `155` files in `data/`. Commit 1 is recorded in git **before** any evaluation run.
3. **Stage 2 (Single-Shot Evaluation — Commit 2)**: `python3 -B run_ltee_route_a.py --run` verifies all `158` SHA-256 locks (refusing to run on any mismatch), executes once, writes `RESULTS.json` (zero floats), and never overwrites an existing `RESULTS.json` except to verify bit-exact reproducibility. `RESULTS.md`, `status.json`, and `test_ltee_route_a.py` are added in Commit 2 without modifying any locked file.
4. **What Would Change the Answer**: Only genuinely new **clone-level** pre-innovation routine phenotype measurements (e.g. archived or newly measured individual-clone fitness/cell-volume assays under pre-2008 DM25 protocols for `≥ 3` same-generation `Ara-3` strata with `≥ 5` discordant replay pairs each and per-clone replay denominators), or a true epistemic-timeline prospective run on an external non-author open-ended substrate (Route B), can move `CAND-01` / `Q14` beyond the supply boundary documented here.
