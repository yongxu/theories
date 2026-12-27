> **2026-12-27 `Option E-C` 休眠注记（不改动本目录任何 `FREEZE-SPEC.json` 锁定文件）**：按去重总账 [`Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md`](../../../docs/design/Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md)（`0/29` 通过 `G1–G4`，`G4: 0/29`，`SUPPLY_LIMITED`）与 Ren 书面确认的 [`Q14-REOPENING-CHARTER-2026-12-27.zh.md`](../../../docs/design/Q14-REOPENING-CHARTER-2026-12-27.zh.md) **`Option E-C`** 修订，**下文 §4 授权菜单当前处于休眠/停跑状态**：暂不启动 `CAND-13` 酵母试点、外部数据集下载或推测性档案海选；`q14_positive_half_closed = false`，`LOOP.md` `L11` 维持 `open`。仅在 Ren 另行明确授权且满足前瞻性 `F₀(B)` 与新版本 harness 修复前提下才可重启。

# T1-09 Open Ontology Gate-0 External Supply Audit Results (v2)

- **Experiment ID**: `T1-09-OPEN-ONTOLOGY-SUPPLY-V2`
- **Extends**: `empirical/external/t1-09-open-ontology-supply-v1/` (`CAND-01..CAND-10`, zero overlap)
- **Standing**: `external-world` (read-only metadata audit via `search_web` on `2026-12-27`; zero bulk downloads, zero paid APIs, zero OSF publishing)
- **Track A (`Q14` Open-Ontology) Verdict**: **`SUPPLY_LIMITED`** (`0/6` = `0/1` passing all 4 admissibility gates `G1`–`G4`)
- **Track B (Calibration & Public-Sign Readiness)**: **`2/4`** (`1/2`) ready on all 4 readiness gates `C1`–`C4` (`CAND-18`, `CAND-20`) — **NOT `Q14` genesis evidence**
- **Combined `status.json` Verdict**: **`INCONCLUSIVE`** (`empirical-verdict-manifest/v1`, `quarantined: false`)
- **L11 Stop-Line Preserved**: `true` (`q14_positive_half_closed = false`)
- **Closest Track A Candidates**: `CAND-13`, `CAND-14` (`3/4` gates passed; both fail `G4`)

## 1. Per-Gate Summary (Exact Fractions)

### Track A (`CAND-11..CAND-16`, `Q14` Open-Ontology Admissibility)

| Gate | PASS | FAIL | UNKNOWN | Pass Fraction |
|---|---:|---:|---:|---:|
| `G1_no_pre_fed_menu` | 5 | 1 | 0 | `5/6` |
| `G2_verifiable_pre_distinction_history` | 2 | 0 | 4 | `1/3` |
| `G3_non_author_generator` | 6 | 0 | 0 | `1/1` |
| `G4_separation_from_fixed_feature_selection` | 0 | 6 | 0 | `0/1` |

### Track B (`CAND-17..CAND-20`, Calibration & Public-Sign Readiness)

| Gate | PASS | FAIL | UNKNOWN | Pass Fraction |
|---|---:|---:|---:|---:|
| `C1_non_author_real_data` | 4 | 0 | 0 | `1/1` |
| `C2_asymmetric_drift_export_structure` | 4 | 0 | 0 | `1/1` |
| `C3_verifiable_counterfactual_reference_auditability` | 4 | 0 | 0 | `1/1` |
| `C4_zero_cost_local_reproducibility` | 2 | 1 | 1 | `1/2` |

## 2. Candidate Matrix (`CAND-11..CAND-20`, Zero Overlap with v1)

### Track A — Open-Ended ALife & Biological `Q14` Substrates

| ID | System | G1 | G2 | G3 | G4 | Score | Cost / Access | Key Failure / Caveat |
|---|---|---|---|---|---|---|---|---|
| `CAND-11` | BFF / Computational Life (`arXiv:2406.19108`, `paradigms-of-intelligence/cubff`, Apache-2.0) | `PASS` | `UNKNOWN` | `PASS` | `FAIL` | `1/2` | `$0` code; CPU/GPU replay | No frozen public trajectory bundle or locked `QOld` collapse test; follow-up `arXiv:2607.01483` flags simpler random-walk explanations. |
| `CAND-12` | Particle Lenia (`google-research/self-organising-systems`, Apache-2.0) | `PASS` | `UNKNOWN` | `PASS` | `FAIL` | `1/2` | `$0` notebook; local sim | No frozen public longitudinal archive or preregistered `QOld` fixed-feature collapse witness. |
| `CAND-13` | Yeast Barcoded Lineage Evolution (`10.1038/nature14279`, `10.7554/eLife.61271`, `grantkinsler/1BigBatch`, CC-BY 4.0) | `PASS` | `PASS` | `PASS` | `FAIL` | `3/4` | `$0` eLife/GitHub tables | Closest bio peer to LTEE, but lacks packaged pre-innovation `QOld` + fixed-feature baseline collapse witness; Kinsler 2020 tests chosen perturbations. |
| `CAND-14` | *E. coli* MEGA-plate (`10.1126/science.aag0822`, BioProject `PRJNA321544` / SRA `SRP077287`) | `PASS` | `PASS` | `PASS` | `FAIL` | `3/4` | `$0` public SRA; heavy WGS | Strong drug gradient favors known resistance-locus baselines; no packaged `QOld` or fixed-feature collapse witness. |
| `CAND-15` | JaxLife (`arXiv:2409.00853`, `luchris429/JaxLife`, no root `LICENSE` file) | `FAIL` | `UNKNOWN` | `PASS` | `FAIL` | `1/4` | `$0` code; GPU rebuild; no OSS license | Embeds human-authored programmable robot/terrain primitives; no frozen archive, no `QOld` collapse witness, no explicit repo license. |
| `CAND-16` | Coralai (`arXiv:2406.09654`, `aidanbx/coralai`, paper CC BY 4.0, no root repo `LICENSE`) | `PASS` | `UNKNOWN` | `PASS` | `FAIL` | `1/2` | `$0` code; GPU rebuild; no repo license | No frozen public trajectory archive or `QOld` collapse witness; requires Taichi/PyTorch GPU rebuild and lacks repo software license. |

### Track B — Real-World Calibration & Public-Sign Substrates

| ID | System | C1 | C2 | C3 | C4 | Score | Cost / License | Key Failure / Caveat |
|---|---|---|---|---|---|---|---|---|
| `CAND-17` | BIPM Circular T / UTC (`webtai.bipm.org/ftp/pub/tai/`) | `PASS` | `PASS` | `PASS` | `FAIL` | `3/4` | `$0` FTP/HTTPS; restricted raw data | BIPM explicitly notes contributing-lab clock data remain lab property and permission is required before other use. |
| `CAND-18` | NOAA GML / WMO-GAW CO2 & CCL Scale (`gml.noaa.gov/ccl/getresults*.php`) | `PASS` | `PASS` | `PASS` | `PASS` | `1/1` | `$0`; U.S. public domain | **Ready** for separate calibration/scale-shift study (`X2007` vs `X2019`); attribution requested. Not `Q14` genesis evidence. |
| `CAND-19` | Debian Reproducible Builds & SLSA (`reproducible-builds.org`, `buildinfos.debian.net`, `slsa.dev`) | `PASS` | `PASS` | `PASS` | `UNKNOWN` | `3/4` | `$0` metadata (CC BY-SA 4.0 / Community Spec); heavy rebuilds | Metadata/spec are open, but full package binary reproduction needs Debian mirrors + CPU; bounded metadata pull not yet verified. |
| `CAND-20` | OSV.dev / `ossf/osv-schema` & NIST NVD API 2.0 | `PASS` | `PASS` | `PASS` | `PASS` | `1/1` | `$0`; Apache-2.0 code / mixed feeds / NVD public domain | **Ready** strictly on permissive subset (`CC0`/`MIT`/`BSD`/`Apache-2.0`/`CC-BY 4.0`; exclude Chainguard/Wolfi `CC-BY-NC-ND 4.0`). No executable exploit sandboxes. |

## 3. Why Track A Scores `0/6` (and Comparison to v1)

| Audit | Scope | Passing All 4 `G1`–`G4` | `G1` | `G2` | `G3` | `G4` | Closest |
|---|---|---:|---:|---:|---:|---:|---|
| v1 (`CAND-01..CAND-10`) | 10 systems (all `Q14` track) | `0/10` (`0/1`) | `2/10` (`1/5`) | `7/10` | `10/10` (`1/1`) | `0/10` (`0/1`) | `CAND-01` (`3/4`) |
| v2 Track A (`CAND-11..CAND-16`) | 6 new ALife/bio systems | `0/6` (`0/1`) | `5/6` | `2/6` (`1/3`) | `6/6` (`1/1`) | `0/6` (`0/1`) | `CAND-13`, `CAND-14` (`3/4`) |
| Combined `Q14` track | 16 unique systems | `0/16` (`0/1`) | `7/16` | `9/16` | `16/16` (`1/1`) | `0/16` (`0/1`) | `CAND-01`, `CAND-13`, `CAND-14` (`3/4`) |

The bottleneck shifted qualitatively between v1 and v2, yet the verdict did **not**:
- Selecting unprompted ALife and biological systems raised `G1` from `1/5` (v1) to `5/6` (v2 Track A).
- Yet **every** ALife code release (`CAND-11`, `CAND-12`, `CAND-15`, `CAND-16`) lacks a frozen public pre-/post-emergence trajectory archive (`G2: UNKNOWN`), and **all 16** unique `Q14`-track systems fail **`G4_separation_from_fixed_feature_selection`** (`0/16`): none packages a preregistered pre-innovation observer readout `QOld` alongside matched colliding trajectories and a non-retrofitted fixed-feature baseline collapse test.
- Notably, BFF (`CAND-11`) now faces an explicit simpler-baseline critique (`arXiv:2607.01483`), reinforcing the anti-playhouse rule against claiming emergence without a locked null baseline.

**Explicit statement**: `q14_positive_half_closed = false`.

## 4. Authorization Menu for Ren

No downloads, paid APIs, GPU runs, or OSF posts were executed in this audit. Next steps require explicit choice among three strictly separated tiers:

### (a) `$0` Public Read-Only Dataset Downloads (No Paid APIs, Lightweight Local Compute)
1. **Track B Calibration — `CAND-18` (NOAA GML / WMO CCL CO2 X2007 vs X2019)**: Small public-domain calibration tables via `getresults.php` / `getresultsx2007.php` to test retrospective scale-drift auditing.
2. **Track B Public-Sign — `CAND-20` (OSV.dev permissive subset + NIST NVD API 2.0)**: Bounded JSON snapshot strictly from `CC0`/`MIT`/`BSD`/`Apache-2.0`/`CC-BY 4.0` feeds (excluding `CC-BY-NC-ND 4.0`) + rate-limited NVD API 2.0 queries to audit upstream-vs-converted enrichment lag.
3. **Track A Prospective Pilot — `CAND-13` (Yeast Barcoded Lineage Evolution)**: Small CC-BY 4.0 *eLife* 2020 (`10.7554/eLife.61271`) source-data tables only (no bulk raw amplicon SRA downloads). **Do NOT run frozen `q14-prospective-qold-benchmark-v2` `evaluator.py` directly on external data:** it has two documented defects (unbound/non-strict refinement allowing `qnew := qold`, and `extra_observers` reserved-key overwrite; see [`ERRATUM.md`](../q14-prospective-qold-benchmark-v2/ERRATUM.md)), which must first be fixed in a new versioned harness under Ren's authorization.
4. **Track B Scoped Check — `CAND-19` (Debian `.buildinfo` small sample)**: Small fixed list of `.buildinfo` manifests only (zero binary package rebuilds) to resolve `C4`.

### (b) Optional OSF Public Pre-Registration Timestamping
- Publicly timestamp the frozen protocol before pulling any data from tier (a) (`PROSP-BIO-CLONE-2027` or Track B calibration protocol). **Not performed; requires explicit Ren authorization.**

### (c) Paused / Compute-Heavy / Permission-Gated Options (Do NOT Execute Automatically)
- **Bulk WGS alignment (`CAND-14`, `PRJNA321544` / `SRP077287`)**: Large raw FASTQ downloads and alignment compute.
- **GPU ALife simulation rebuilds (`CAND-11` BFF, `CAND-15` JaxLife, `CAND-16` Coralai)**: Require dedicated compute; additionally `CAND-15` and `CAND-16` lack explicit root software `LICENSE` files.
- **BIPM contributing-lab raw clock data (`CAND-17`)**: Free to fetch technically, but requires lab permission before non-UTC secondary use.
- **Full Debian binary package rebuilding (`CAND-19`)**: Mirror/CPU-heavy infrastructure.
- **Paid APIs or paid GPU cloud runs**: Zero authorized.

## 5. Honest Limits & Provenance

- **Metadata-only audit**: Zero datasets downloaded, zero models fitted, zero benchmarks run.
- **Verification method**: Every URL, DOI, arXiv ID, license note, and accession was verified read-only via `search_web` on `2026-12-27`. Exact `PRJNA270515` was intentionally *excluded* for Levy 2015 after direct lookup failed to confirm a matching BioProject record.
- **Exactness**: All fractions and counts are computed in pure Python 3.11+ stdlib (`int` / `Fraction`, zero floats, zero bare `assert`). Pre-run inputs (`PROTOCOL.md`, `audit_matrix.json`, `run_supply_audit.py`) are locked in `FREEZE-SPEC.json` in a prior commit (`new_study_freeze_order`), and `results/supply_audit_summary.json` is locked in `status.json` (`results_sha256`, `empirical-verdict-manifest/v1`) and deterministically checked by `run_supply_audit.py --check`.
- **Formal anchor**: `formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean` (`AdmissibleGenesisWitness`).
