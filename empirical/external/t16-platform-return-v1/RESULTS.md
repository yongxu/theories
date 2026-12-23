# `T16-PLATFORM-RETURN-V1` Gate 0 Results (`SUPPLY_LIMITED` Hard Stop — Stage 2 Not Executed)

> **Corrected on 2026-12-23: read [`ERRATUM.md`](ERRATUM.md) first.** The verdict (stopped at Gate 0, `INCONCLUSIVE`) stays. Five events, not two, lack a valid announcement; without them all five hard gates fail. `G0_DIFF` passes on one coder's codes and fails on the other's, and `D1 < 4` rests on missing accounts entered as 0. All coding was done by AI runs, and the adjudicator was coder A. The cohort gate `G0_OBS_ii` was not established. The counts below are what the program computed.

- **Experiment ID**: `T16-PLATFORM-RETURN-V1`
- **Standing**: **`external-world`** (`pre-analysis registration on retrospective public data`, NOT prospective)
- **Gate 0 Verdict**: **`SUPPLY_LIMITED`** (hard stop per [`PROTOCOL.md`](PROTOCOL.md) §§4.3, 5.2)
- **Overall Verdict (`status.json`)**: **`INCONCLUSIVE`** (`stage2_executed = false`)
- **Stage 2 Execution**: **ZERO** Stage 2 outcome snapshots were fetched, coded, or scored (`FREEZE-SPEC.json` intentionally NOT created). **Post-`t0` exposure disclosure**: while Stage 2 was never run, frozen Stage 1 artifacts contain post-`t0` information (two examples here, counts in `ERRATUM.md` §6: `rosters/sec_companyfacts/CIK0001370637_etsy_facts.json:580-589` includes FY2020 revenue filed in 2021 past Etsy's `2020-02-26` `t0`, and `stage1_dual_coding_audit.json:1784` mentions a subsequent fork), so strict zero post-`t0` exposure is **not** claimed.
- **Stage 1 Enrollment Deviations Known at Freeze (Preserved Verbatim in Frozen Record; three more, Adobe 2024, Twitter 2023 and Warcraft III 2020, in `ERRATUM.md` §1)**:
  - `PayPal` (`events_index.json:823-824`): admitted as Oct 2022 `TRIG-5`, though `stage1_dual_coding_audit.json:1220` identifies a Sep 2021 policy already in force.
  - `Etsy` (`TRIG-2`): lacks the quantitative evidence required by `PROTOCOL.md:57,60` (`stage1_dual_coding_audit.json:1936`).
  - Neither deviation was retroactively edited after freeze; both reinforce halting at Gate 0 rather than running Stage 2.
- **Failed Hard Gates & Root Causes (3 of 5)**:
  1. **`G0_OBS_i_A_Pre` (`FAIL`: `20/27 = 74.07% < 3/4`)** — 7 privately held S2 open-core vendors have no audited `<= t0` SEC financials or verbatim `<= t0` active-user baseline in primary public sources.
  2. **`G0_DIFF` (`FAIL`: `D1 = 3 < 4`, `D3 = 5 < 6`)** — on the adjudicated codes, which enter missing accounts as 0 (`ERRATUM.md` §§2-3), `D1 ∪ D2 = 12` (`D1 = 3`, `D2 = 9`), `D_R1_disagree = 19`, `D3_disagree = 24`, `D3 = 5`.
  3. **`G0_IRR` (`FAIL`: exact 6-bit vector `19/27 = 70.37% < 9/10`)** — although all 6/6 individual primitives cleared `>= 17/20` (cell-level `152/162 = 76/81 = 93.83%`) and 3-way regime counts were 100% invariant (`LOW=12 / INT=1 / HIGH=14`), 8/27 primary events differed on 1–2 bits (concentrated in `B3a_institutional_recourse` and `B2a_has_runnable_alt`).
- **Non-Borrowing Declaration (`DE-14` / `DE-31`)**: This empirical study halts honestly at Gate 0 with **zero** post-`t0` empirical support for `H_RP_PRED`, `H_SC`, or `H_PB`. Conditional Lean 4 theorems and offline rational engines are strictly **decoupled** mathematical/algorithmic boundaries and **never** borrow empirical prestige from, nor compensate for, this `SUPPLY_LIMITED` empirical stop.
- **Frozen Stage 1 Artifacts**: [`FREEZE-SPEC-STAGE1.json`](FREEZE-SPEC-STAGE1.json) (`118/118` verified via `mirror.freeze_locks.verify_freeze_spec`) and [`results/gate0_supply_audit.json`](results/gate0_supply_audit.json) (`SHA-256`: `38f6295fd722bbd3befa766936a155a90f76a540c522d8684ccfb0e1f70dd94e`).

---

## 1. Gate 0 Hard-Gate Matrix

| Gate | Protocol Threshold | Observed (Adjudicated Primary `N = 27`) | Status |
|---|---|---|---|
| **`G0_N`** (sample & strata) | `N >= 24`, parents `>= 16`, each stratum `>= 4` | `N_val_primary = 27`, `23` distinct parents (`S1=11`, `S2=10`, `S3=6`; `+2` conglomerate sensitivity excluded from primary `N`) | **`PASS`** |
| **`G0_VAR`** (regime balance) | `LOW_RECOURSE_LOCKED >= 8`, `HIGH_RECOURSE_CONTESTABLE >= 8` | `LOW = 12`, `INTERMEDIATE = 1`, `HIGH = 14` | **`PASS`** |
| **`G0_DIFF`** (rival distinguishability) | `|D1 ∪ D2| >= 12`, `|D1| >= 4`, `|D2| >= 4`, `|D3_disagree| >= 12`, `|D3| >= 6` | `D1 ∪ D2 = 12`, **`D1 = 3 < 4`**, `D2 = 9`, `D_R1_disagree = 19`, `D3_disagree = 24`, **`D3 = 5 < 6`** | **`FAIL`** |
| **`G0_OBS_i_A_Pre`** (baseline `<= t0` A-Pre) | `>= 3/4` (`75%`) | **`20/27` (`74.07% < 3/4`)** | **`FAIL`** |
| **`G0_IRR`** (cold-start dual coding, primary 27) | Exact 6-bit vector `>= 9/10` AND every primitive `>= 17/20` | Exact vector **`19/27` (`70.37% < 9/10`)**; cell matrix `152/162` (`76/81 = 93.83%`); 6/6 primitives `>= 17/20` | **`FAIL`** |
| **`G0_OBS_ii`** (public `u_pre`, non-halting cap) | `>= 10` events with valid `u_pre` | `10/27` (all S2; would permit `H_SC`/`PR-2` only if hard gates passed); the tracing rate was entered as `1/1`, not measured | **`PASS` as computed; not established** (`ERRATUM.md` §8) |

---

## 2. Per-Stratum Sampling Attrition & Step 1D Symmetric Completeness Audit

Full deterministic accounting locked in [`data/heldout_validation/stage1_exante/sampling_attrition_log.json`](data/heldout_validation/stage1_exante/sampling_attrition_log.json) and [`data/heldout_validation/stage1_exante/exogenous_opening_log.json`](data/heldout_validation/stage1_exante/exogenous_opening_log.json) (roster cutoff `2017-12-31T23:59:59Z`):

| Stratum | Roster Entities | Scanned | Tightening Matched | Excl. Discovery Quarantine | Excl. Unverifiable `<= t0` / Cutoff | Excl. 730d Dedup | Excl. Conglomerate Sens. | Exogenous Openings Logged | Admitted Primary |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **S1** (Commercial API / Dev Platforms) | 26 | 19 | 16 | 0 | 3 | 0 | 2 | 0 | **11** |
| **S2** (Open-Core GitHub Repos `>= 5,000★`) | 3,731 | 3,477 | 27 | 0 | 15 | 2 | 0 | 21 | **10** |
| **S3** (Two-Sided Marketplaces / App Stores) | 15 | 11 | 9 | 0 | 3 | 0 | 0 | 0 | **6** |
| **Total** | **3,772** | **3,507** | **52** | **0** | **21** | **2** | **2** | **21** | **27** (`23` parents) |

### 2.1 S2 Part 2 (Eliminating 2026 Current-License Outcome-Conditioned Filtering Bias)
- Complement scan of all `2,748` remaining currently-OSI org repositories from [`rosters/s2_github_created2017_stars5k_meta.json`](data/heldout_validation/stage1_exante/rosters/s2_github_created2017_stars5k_meta.json) is archived in [`rosters/s2_license_commits_scan_osi_part2.json`](data/heldout_validation/stage1_exante/rosters/s2_license_commits_scan_osi_part2.json):
  - **`2,681/2,748`** repositories with root license files scanned via GitHub REST with **`0` REST errors** (`100%` of the top `1,800` repos `>= 7,635★`, `890/939 = 94.8%` of the `5,000..7,634★` tail; `49` tail repos skipped by 5 transient GraphQL timeouts; `18` had no root license file).
  - `1,359` repos had in-window license commits and `66` matched keyword triggers; diff inspection identified **2 genuine commercial tightenings that later returned to OSI** (`fingerprintjs/fingerprintjs` `2023-07-26 MIT -> BSL-1.1`, 2017 Wayback `Valve/fingerprintjs2` `4,302★ < 5,000`; `apex/up` `2020-10-07 MIT -> commercial subscription`, 2017 Wayback `4,057★ < 5,000`) plus 1 non-commercial transitive dependency shift (`future-architect/vuls` `GPL-3.0 -> AGPL-3.0`, `4,581★ < 5,000`). All 3 were symmetrically excluded by the pre-specified `<= 2017-12-31 >= 5,000★` cutoff.
  - `17` additional exogenous openings were logged in Part 2 (`21` total in `exogenous_opening_log.json`).
- **Combined S2 accounting**: `3,731` roster repos -> `3,477` scanned -> `27` matched -> `15` below `2017-12-31 5,000★` proof -> `2` HashiCorp same-day siblings deduped (`vault`, `consul`) -> **`10` primary S2 events**.

### 2.2 Option A Symmetric Re-Audit of 6 Excluded Public S1/S3 Candidates (`0/6` Admitted)
Recorded verbatim in [`rosters/s1_s3_option_a_audit.json`](data/heldout_validation/stage1_exante/rosters/s1_s3_option_a_audit.json) (`<= t0` primary sources only: SEC EDGAR `8-K/6-K Ex 99.1/40-F`, official GitHub docs, Wayback retry):
- **S1 (`0/3`)**: `VMware 2023-12-11` (Broadcom `2023-12-07` 8-K Ex 99.1 contains Q4 earnings guidance only, no perpetual-license termination; Wayback 503/timeout); `SAP 2018-04-10` (`2018-04-12` 6-K AGM / `04-25` Q1 only, no Indirect/Digital Access notice; Wayback 503); `Microsoft Bing API 2023-02` (`MicrosoftDocs/bing-docs` 9 commits contain no price hike; Wayback pricing page is a `1,020B` bot-interstitial).
- **S3 (`0/3`)**: `Shopify Checkout` (`2023-02-15` 6-K Ex 99.1 is 22 days post-`t0` with no quantitative rate/checkout.liquid terms; `40-F` 0 hits; `02-10` Wayback lacks deprecation notice); `Zillow Bridge API` (`2021-08-03` Wayback predates deprecation, later CDX 0 hits); `Yelp Fusion API` (`Yelp/yelp-fusion` has no pricing change; Wayback 403/503).

### 2.3 Transparent `TRIG-3` Scope Breakdown (10 Admitted S2 Events)
- **Non-OSI / source-available (`7`)**: `S2_MONGODB_SSPL_2018`, `S2_COCKROACHDB_BSL_2019`, `S2_SENTRY_BSL_2019`, `S2_ELASTIC_SSPL_2021`, `S2_AKKA_BSL_2022`, `S2_HASHICORP_TERRAFORM_BSL_2023`, `S2_REDIS_RSAL_SSPL_2024`.
- **Permissive OSI -> `AGPL-3.0` (`3`)**: `S2_GRAFANA_AGPL_2021`, `S2_MINIO_AGPL_2021`, `S2_TELEPORT_AGPL_2023`.

---

## 3. Cold-Start Dual-Coding Audit (`G0-IRR`)

The two raw codings, by two AI runs [`coder_a_exante.json`](data/heldout_validation/stage1_exante/coder_a_exante.json) and [`coder_b_exante.json`](data/heldout_validation/stage1_exante/coder_b_exante.json) (coder B worked in a separate session and did not open coder A's file; coder A chose the material and later adjudicated, see `ERRATUM.md` §4; only `coder_b_exante.json`'s top-level list key `"events"` was normalized to `"entries"` with identical inner canonical SHA-256 `a6c13d0fd535d1cfa363d382dba11af643bf0bf7498be7a5d58c73a2d8098813`) were adjudicated strictly against `<= t0` snapshots in [`stage1_dual_coding_audit.json`](data/heldout_validation/stage1_exante/stage1_dual_coding_audit.json) (`83` total field disagreements logged across all 29 events: `11` on core Block B 6 primitives, `72` on auxiliary/A-Pre/rival fields).

| Block B Primitive (Primary `N = 27`) | Exact Agreement | Reduced Rate | Protocol Floor (`>= 17/20`) |
|---|---:|---:|---|
| `B1a_no_open_bulk_export` | `26 / 27` | `26/27` (`96.30%`) | `PASS` |
| `B1b_workflow_contract_lock` | `27 / 27` | `1/1` (`100.00%`) | `PASS` |
| `B2a_has_runnable_alt` | `24 / 27` | `8/9` (`88.89%`) | `PASS` |
| `B2b_irrevocable_open_spec` | `27 / 27` | `1/1` (`100.00%`) | `PASS` |
| `B2c_independent_dist_rail` | `25 / 27` | `25/27` (`92.59%`) | `PASS` |
| `B3a_institutional_recourse` | `23 / 27` | `23/27` (`85.19%`) | `PASS` |
| **Cell Matrix Total** | **`152 / 162`** | **`76/81` (`93.83%`)** | — |
| **Full 6-Bit Vector Exact Match (`G0_IRR`)** | **`19 / 27`** | **`19/27` (`70.37%`)** | **`FAIL` (`< 9/10`)** |

Across all 27 primary events, the induced 3-regime classification was 100% invariant across Coder A, Coder B, and Adjudicated (`LOW = 12`, `INTERMEDIATE = 1`, `HIGH = 14`).

---

## 4. Layer 1 Discovery Quarantine (`weight = 0/1`)

All 4 archive discovery cases (`L1_REDDIT_APOLLO_NARWHAL_2023`, `L1_DND_OGL_CC_2023`, `L1_GOOGLE_ADTECH_UPR_2019`, `L1_LIBREOFFICE_TDF_FORK_2010`) are isolated in [`data/discovery_calibration/manifest.json`](data/discovery_calibration/manifest.json) and verified by [`results/discovery_calibration_report.json`](results/discovery_calibration_report.json) (`21` entity slugs, `22` parent CIKs/IDs, `13` domains, `22` archive SHA-256 digests; `parameters_exported_to_layer2 = {}`; zero overlap across the **`27` primary events** — note the `2` excluded conglomerate-sensitivity events, Alphabet and Oracle, overlap explicitly per `events_index.json:851-858,875-882`).

---

## 5. Permanent Firewalls & Formal/Engine Boundaries

- **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)**: Local passing prefixes never certify future survival or absence of hidden splits (`Dao.Core.Kernel.FiniteLog.splitPassesBad`, [`PlatformReturn.lean`](../../../formal/Dao/Alignment/Theory/PlatformReturn.lean), [`PlatformReturnDynamics.lean`](../../../formal/Dao/Alignment/Theory/PlatformReturnDynamics.lean)).
- **`独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`)**: Tightening/survival dynamics alone never entail normative obligations across rival stances (`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`, [`PlatformReturn.lean`](../../../formal/Dao/Alignment/Theory/PlatformReturn.lean), [`PlatformReturnDynamics.lean`](../../../formal/Dao/Alignment/Theory/PlatformReturnDynamics.lean)).
- **Module Boundaries (No Prestige Borrowing)**:
  - [`formal/Dao/Alignment/Theory/PlatformReturn.lean`](../../../formal/Dao/Alignment/Theory/PlatformReturn.lean) formalizes static protocol-level boundaries (retracted weak-target non-identifiability, `A5` quotient blindspot, 6-bit recourse thresholds, selective-exit identity, confounder non-identifiability, and `独 ⊭`).
  - The 4 T1-16 extension modules ([`PlatformReturnDynamics.lean`](../../../formal/Dao/Alignment/Theory/PlatformReturnDynamics.lean), [`ExitObligationAndEscape.lean`](../../../formal/Dao/Alignment/Theory/ExitObligationAndEscape.lean), [`DiscreteSupportObstruction.lean`](../../../formal/Dao/Alignment/Theory/DiscreteSupportObstruction.lean), [`MarketRegimeDynamics.lean`](../../../formal/Dao/Alignment/Quantitative/MarketRegimeDynamics.lean)) and 4 zero-float engines (`split_detector`, `selection_inversion`, `return_adjudicator`, `reversibility_solver`) prove or compute conditional statements only; the Lean files were first written after a check on coder A's codes had failed a hard gate and before the dual-coded result (`ERRATUM.md` §9). Summarized in [`docs/design/T16-PLATFORM-RETURN-INTEGRATION.zh.md`](../../../docs/design/T16-PLATFORM-RETURN-INTEGRATION.zh.md).
- **Conditions for Any Future Restart**: No `v2` threshold-lowering or retrospective re-coding on this dataset is permitted. Any future empirical test must either (i) run as a **prospective** real-time registration freezing predictions on announcement day, or (ii) open a freshly pre-registered protocol with sharpened primary-source operationalizations for `B3a`/`B2a` and expanded public-financial supply clearing `G0_OBS(i) >= 3/4`, `D1 >= 4`, `D3 >= 6`, and `G0_IRR >= 9/10` prior to viewing outcomes.

---

## 6. Files kept out of the repository

35 of the 118 locked Stage 1 files are not in this repository: contributor lists, licence-commit records with personal addresses, and whole third-party pages. [`WITHHELD-FILES.json`](WITHHELD-FILES.json) lists each one with its size and SHA-256 and, where recorded, its address and capture time. The freeze file was not changed, so its 118 hashes still stand; 83 can be checked here and 35 only against the private copies. The files were removed from the unpublished commits before the first push, so 85 commits have new ids: [`COMMIT-ID-MAP.tsv`](COMMIT-ID-MAP.tsv). Counts and verdicts are unchanged.
