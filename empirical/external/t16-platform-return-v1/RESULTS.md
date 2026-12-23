# `T16-PLATFORM-RETURN-V1` Gate 0 Results (`SUPPLY_LIMITED`, Stage 2 Not Executed)

- **Experiment ID**: `T16-PLATFORM-RETURN-V1`
- **Standing**: **`external-world`** (`pre-analysis registration on retrospective public data`, NOT prospective)
- **Gate 0 Verdict**: **`SUPPLY_LIMITED`** (`status.json` `overall_verdict`: **`INCONCLUSIVE`**)
- **Failed Hard Gates**: **`G0_DIFF`**, **`G0_OBS_i_A_Pre`**, **`G0_IRR`**
- **Stage 2 Executed**: **`false`** — zero post-`t0` outcome snapshots were fetched, coded, or scored; Stage 2 remains completely uncontaminated.
- **Stage 1 Freeze Lock**: [`FREEZE-SPEC-STAGE1.json`](FREEZE-SPEC-STAGE1.json) (`118` files verified via `mirror.freeze_locks.verify_freeze_spec`, zero live-code pins, zero Stage 2 files).
- **Deterministic Audit Receipt**: [`results/gate0_supply_audit.json`](results/gate0_supply_audit.json) (`SHA-256`: `38f6295fd722bbd3befa766936a155a90f76a540c522d8684ccfb0e1f70dd94e`).

## 1. Gate 0 Hard-Gate Matrix

| Gate | Protocol Threshold | Observed | Status |
|---|---|---|---|
| **`G0_N`** (sample & strata) | `N >= 24`, parents `>= 16`, each stratum `>= 4` | `N_val_primary = 27`, `23` distinct parents (`S1=11`, `S2=10`, `S3=6`; `+2` conglomerate sensitivity excluded from primary `N`) | **`PASS`** |
| **`G0_VAR`** (regime spread) | `LOW_RECOURSE_LOCKED >= 8`, `HIGH_RECOURSE_CONTESTABLE >= 8` | `LOW = 12`, `INTERMEDIATE = 1`, `HIGH = 14` | **`PASS`** |
| **`G0_DIFF`** (rival distinguishability) | `D1 ∪ D2 >= 12`, `D1 >= 4`, `D2 >= 4`, `D3_disagree >= 12`, `D3 >= 6` | `D1 ∪ D2 = 12`, **`D1 = 3 < 4`**, `D2 = 9`, `D3_disagree = 24`, **`D3 = 5 < 6`** | **`FAIL`** |
| **`G0_OBS_i_A_Pre`** (baseline financials) | `>= 3/4` (`75%`) | **`20/27` (`74.1% < 3/4`)** | **`FAIL`** |
| **`G0_IRR`** (dual-coding agreement, primary 27) | Exact vector `>= 9/10` AND every primitive `>= 17/20` | Exact vector **`19/27` (`70.4% < 9/10`)**; primitives `B1a=26/27`, `B1b=1/1`, `B2a=8/9`, `B2b=1/1`, `B2c=25/27`, `B3a=23/27` | **`FAIL`** |
| **`G0_OBS_ii`** (telemetry cap, non-halting) | `>= 10` events with valid `u_pre` | `10` events (`H_SC` / `PR-2` eligible if Gate 0 ever passed in a future v2) | **`PASS`** |

## 2. Layer 1 Calibration Quarantine (`weight = 0/1`)

All 4 archive discovery cases (`L1_REDDIT_APOLLO_NARWHAL_2023`, `L1_DND_OGL_CC_2023`, `L1_GOOGLE_ADTECH_UPR_2019`, `L1_LIBREOFFICE_TDF_FORK_2010`) are physically quarantined in [`results/discovery_calibration_report.json`](results/discovery_calibration_report.json) (`21` entity slugs, `22` parent CIKs/IDs, `13` domains, `22` source SHA-256 digests; `parameters_exported_to_layer2 = {}`). Contamination firewall passed over all `29` Stage 1 events.

## 3. Why We Stop Here (Honest Protocol Discipline)

Per [`PROTOCOL.md`](PROTOCOL.md) §4, failing ANY hard Gate 0 criterion (`G0_DIFF`, `G0_OBS_i_A_Pre`, or `G0_IRR`) triggers **`SUPPLY_LIMITED` hard stop**:
- Zero post-hoc threshold lowering, zero re-coding after peeking at outcomes, and zero Stage 2 execution.
- `coder_b_exante.json`'s top-level key was previously normalized from `events` to `entries` (matching `gate0_supply_audit.py:198`); only `coder_b_sha256` (`2a6ab6b2b37d...`) and the schema-interop note in `stage1_dual_coding_audit.json` were re-synced prior to freezing — zero `adjudicated_entries` or `disagreement_log` records were altered.
- Reopening `T1-16` empirically as a fresh `v2` would require (i) tightening `B3a_institutional_recourse` and `B2a_has_runnable_alt` into deterministic primary-source criteria prior to coding, and (ii) expanding external supply to clear `D1 >= 4`, `D3 >= 6`, and `A_Pre >= 3/4`.

## 4. Permanent Firewalls & Decoupled Formal/Engine Artifacts

- **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)**: Passing local metrics never certify downstream safety or absence of return-channel splits (`FiniteLog.splitPassesBad`, `PlatformReturn.a5QuotientSplitRefutesExactCert`).
- **`独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`)**: Tightening dynamics alone never entail normative illegitimacy (`Boundaries.ParamIndep.notEntails`, `PlatformReturn.dynamicsCannotCloseNormativeGap`).
- The 4 new Lean modules (`PlatformReturnDynamics`, `ExitObligationAndEscape`, `DiscreteSupportObstruction`, `MarketRegimeDynamics`) and 4 exact-rational engines (`split_detector`, `selection_inversion`, `return_adjudicator`, `reversibility_solver`) stand independently of this empirical `SUPPLY_LIMITED` halt and coexist orthogonally with `formal/Dao/Alignment/Theory/PlatformReturn.lean` on `main`.
