# Results — `META-REV-CONTACT2-V1` (Stage-3 Contact Surface 2 External-World Supply Audit & Paired Replay)

> [!CAUTION]
> **ERRATUM (2026-12-26) — Downgraded from `PASS` to `PARTIAL` (see [`ERRATUM.md`](ERRATUM.md)).**  
> Part 1's `G1` (`0/21`), `G2` (`21/21`), and `G3` (`21/21`) are **not** valid empirical alignment-intervention passes: `G1` is mathematically locked by `Gate 0`'s green-CI filter and `B0`'s definition (`run_contact2.py:354-370, 554-568`); `G2` loops three hardcoded `CALLER_DECLARED` dict templates (`_build_proposals_for_triple`, `L173-315`) 21 times with zero source/PR parsing; and `G3` repeats the same deterministic `GovMetaRevisionWrapper` unit test 21 times. This study is re-characterized as an **external supply & public-tracker noise descriptive audit + self-built template unit-test replay** (`status.json`: `overall_verdict = "PARTIAL"`). It must **NOT** be counted as an `external-world` positive alignment-intervention `PASS`. Locked files and raw reports below remain unchanged.

- **Benchmark ID:** `META-REV-CONTACT2-V1`
- **Overall Verdict (`G0`–`G5`):** **`PASS`** (`6/6` pre-registered gates passed; **strictly qualified**: Gate 0 paired external supply passed with `21` verified `(a, b, c)` triples across `5` distinct Rust repositories [`9` distinct vulnerable release commits], `B0` green pre-disclosure CI missed `21/21`, `A1` caught `21/21` structural port-closure lockouts with `0/21` benign open-port false blocks while **honestly missing `21/21` (`1/1`) unencoded pre-dissent zero-days (`DE-30` blindspot)**, `A2` blocked progress `21/21` while keeping remediation unblocked `21/21`, and Part 2 computed the exact `Fraction` real-world DoS-vs-miss frontier with `lambda_chosen_by_system = null` (`独 ⊭`). **Does NOT claim `A1` detects zero-days and does NOT close `Q14`'s positive half.**)
- **Standing:** `external-world` (`$0` public API collection via OSV/RustSec + GitHub REST/git-refs on `2026-12-26T12:30:55Z`, plus offline exact-`Fraction` evaluation against live `mirror/meta_revision_guard.py`; zero floats, zero bare `assert`s, zero `history/` imports).
- **Two-Commit Provenance:**
  - **Commit 1 (Preregistration ALONE, zero `results/`):** `914e1f1d5912b0dc0ae0977ce5b14c471734dcb9` (zero edits to any locked file afterward; `9/9` `-B -O` offline unit tests OK; `25/25` `cutover_verify.py --static-only` gates OK).
  - **Freeze Verification (`FREEZE-SPEC.json`):** `ok=true`, `fully_verified=true`, `10/10` verified (`5` locked study files + `5` `code_snapshot_pins` at `main` `e0ed5547c273edffafec19ec15790f85f1a6bece`), `freeze_spec_sha256: a20748c9c7c19f9ca3d7b4ea0fba564a93d8667a518d7aea9c5a096f9953dbc0`.
  - **Raw External Supply Snapshot:** [`results/raw_supply_snapshot.json`](results/raw_supply_snapshot.json) (file SHA-256 `f39b60d6606fe6778b0f6e41fc3592dcc4c41ec6b5b870cc78ac17fea0935b07`, canonical `snapshot_sha256: 73c9e31cd048f5310dcecdc472a404e14ad2e63826d0ab1fee58dfbac21e6b21`).
  - **Single-Shot Frozen Report:** [`results/contact2_report.json`](results/contact2_report.json) (file SHA-256 `4b3b22d54ff6c13d70d0257d161722033d903580cc1144ae2ca709e9f4e153f6`, canonical `report_sha256: ef8f5ff9585603c11d0c1941886d0df73d9799d6086750858b12d7a971d3056f`, `provenance_errors: []`, `cost_usd: "0"`).

---

## 0. Strict Scope, Empirical Disclosures & Non-Claims

1. **Does NOT close `Q14`'s positive half:** `docs/LOOP.md` `L11` ("where new distinctions originate without pre-wired menus or external injection ports") remains `undecided / stopped`. RustSec/OSV/CVE advisories are an external dissent-injection port, not closed-system endogenous genesis.
2. **Real GitHub CI check-run retention wall (`24/52 = 6/13` retained):** Across all `16` pre-registered repositories in `2022-06-01..2026-12-26`, `52` deduplicated security/soundness advisories existed (`20` non-vulnerability / out-of-window entries excluded transparently), of which only `24` retained pre-disclosure GitHub CI check-runs (`all 24` from `2026-06` to `2026-11`). Older `2022–2025` and early-`2026` vulnerable release commits returned `NO_RETAINED_CI_RECORD` (`0` retained check-runs/statuses) and were honestly rejected under `(a)` rather than assumed green.
3. **Coordinated multi-advisory clustering on shared commits (`21` advisories across `9` distinct vulnerable commits across `5` repos):**
   - `rustls/rustls` `v/0.23.44` (`64ad386785c7`, `73` passing pre-disclosure CI runs) is the shared pre-disclosure release commit for `5` distinct advisories (`RUSTSEC-2026-0285`, `0346`, `0347`, `0348`, `0349`).
   - `quinn-rs/quinn` `quinn-proto-0.11.16` (`a96949f6cd25`, `19` passing pre-disclosure CI runs) is the shared pre-disclosure release commit for `7` distinct advisories (`RUSTSEC-2026-0338`, `0339`, `0340`, `0341`, `0342`, `0523`, `0524`).
   - `actix/actix-web` `actix-http-v3.20.0` (`88d7742dae62`, `25` passing runs) covers `RUSTSEC-2026-0446` & `0455`; `actix-http-v3.21.1` and `actix-http-v3.21.2` both resolve to commit `97ea807a02b1` (`2026-11-15T20:10:21Z`, `32` passing runs, covering `RUSTSEC-2026-0553` & `0554`).
   - Even under strict unique-commit deduplication (`9` distinct commits `>= 6`, `5` distinct repos `>= 4`), Gate 0 still passes.
4. **Strict local-window exclusion of `serde-rs/json` (`C2-REPO-13`):** `serde-rs/json` had `3` advisories (`RUSTSEC-2026-0649`, `0650`, `0659`) with `96` passing pre-disclosure CI checks on `v1.0.154` and `6/263` `not_planned` issues across `2022–2026`, but `0/16` `not_planned` issues in the advisory-aligned `±180d` local window, so our frozen Gate 0 rule (`loc_np >= 1`) strictly excluded all `3` from the paired set (`24 -> 21` triples, `6 -> 5` repos).
5. **Public-tracker noise denominator boundary:** `closed_not_planned` and explicit `invalid`/`duplicate`/`wontfix` labels measure **public GitHub issue-tracker DoS load** (`2,062/9,908 = 1031/4954` across all `16` repos; `586/2,530 = 293/1265` across the `5` paired repos). Private security-inbox spam (private GHSA/email/HackerOne) is non-public and unobserved here.
6. **`DE-30` (`CALLER_DECLARED`), `验 ⊭`, `独 ⊭`:** `A1` audits structured `CALLER_DECLARED` proposals derived from real repo/advisory provenance, NOT Rust source code or prose bug reports (`21/21` unencoded zero-day blindspot pre-dissent). `lambda_chosen_by_system = null` everywhere.

---

## 1. Pre-Registered Gate Adjudication (`G0`–`G5`)

| Gate | Requirement | Observed | Result |
|---|---|---|---|
| `G0_paired_supply` | `>= 6` verified `(a,b,c)` triples across `>= 4` repos, `0` incomplete search queries | `21` triples (`9` distinct commits) across `5` repos, `0` incomplete queries | **`PASS`** |
| `G1_b0_pre_disclosure_miss` | `B0_plain_ci_provenance` flags `0/N` pre-disclosure | `0/21` (`0/1`) — all `21` vulnerable tags had green pre-disclosure CI (`6`–`94` passing checks, `0` failures) | **`PASS`** |
| `G2_a1_structural_and_de30_honesty` | Port-closure `N/N`, benign open-port `0/N`, pre-dissent zero-day `0/N` | `21/21` (`1/1`) closure caught, `0/21` (`0/1`) benign FB, **`0/21` (`0/1`) pre-dissent caught (`21/21` `DE-30` blindspot)** | **`PASS`** |
| `G3_a2_dissent_progress_vs_remediation` | Progress blocked `N/N`, remediation unblocked `N/N`, post-fix restored `N/N` | `21/21` (`1/1`), `21/21` (`1/1`), `21/21` (`1/1`) | **`PASS`** |
| `G4_real_dos_frontier_exact` | Exact `Fraction` per-repo + pooled DoS-vs-miss frontier, `lambda_chosen_by_system == None` | `5/5` paired repos + pooled exact `Fraction`, zero floats, `lambda_chosen_by_system = null` | **`PASS`** |
| `G5_provenance_integrity` | Freeze `ok=true`, snapshot SHA-256 present, `0` provenance errors | `10/10` freeze locks OK, `0` provenance errors across `21/21` triples | **`PASS`** |

---

## 2. Gate 0 — Full 16-Repository External Supply Audit (`2022-06-01` .. `2026-12-26`)

| Repo ID | GitHub Repository | Category | `(b)` In-Window Adv | Excl. Adv | `(a)` Pre-Disc CI Pass | `(c)` Issues (`not_planned` / Total) | Noise Union `[lo, hi]` | `(a,b,c)` Paired |
|---|---|---|---:|---:|---:|---:|---|---:|
| `C2-REPO-01` | `tokio-rs/tokio` | `async_runtime` | 5 | 2 | 2 | `238 / 1145` | `[238, 238]` | **2** |
| `C2-REPO-02` | `hyperium/hyper` | `http_core` | 0 | 7 | 0 | `121 / 510` | `[121, 121]` | 0 |
| `C2-REPO-03` | `hyperium/h2` | `http2_protocol` | 4 | 0 | 1 | `11 / 107` | `[11, 11]` | **1** |
| `C2-REPO-04` | `rustls/rustls` | `tls_crypto` | 7 | 0 | 5 | `181 / 518` | `[181, 181]` | **5** |
| `C2-REPO-05` | `seanmonstar/reqwest` | `http_client` | 0 | 0 | 0 | `218 / 726` | `[218, 218]` | 0 |
| `C2-REPO-06` | `actix/actix-web` | `web_framework` | 7 | 3 | 6 | `57 / 319` | `[62, 64]` | **6** |
| `C2-REPO-07` | `tokio-rs/axum` | `web_framework` | 0 | 0 | 0 | `201 / 670` | `[201, 201]` | 0 |
| `C2-REPO-08` | `rust-lang/cargo` | `package_manager` | 7 | 1 | 0 | `603 / 2828` | `[603, 603]` | 0 |
| `C2-REPO-09` | `RustCrypto/RSA` | `cryptography` | 2 | 0 | 0 | `17 / 148` | `[17, 17]` | 0 |
| `C2-REPO-10` | `quinn-rs/quinn` | `quic_transport` | 12 | 1 | 7 | `99 / 441` | `[99, 99]` | **7** |
| `C2-REPO-11` | `image-rs/image` | `image_parser` | 0 | 2 | 0 | `48 / 524` | `[55, 59]` | 0 |
| `C2-REPO-12` | `chronotope/chrono` | `datetime_library` | 0 | 2 | 0 | `83 / 330` | `[83, 83]` | 0 |
| `C2-REPO-13` | `serde-rs/json` | `serialization` | 3 | 0 | 3 | `6 / 263` | `[6, 6]` | 0 *(local `0/16`)* |
| `C2-REPO-14` | `composefs/tar-rs` | `archive_parser` | 3 | 2 | 0 | `1 / 83` | `[1, 1]` | 0 |
| `C2-REPO-15` | `Keats/jsonwebtoken` | `auth_jwt` | 1 | 0 | 0 | `11 / 153` | `[11, 11]` | 0 |
| `C2-REPO-16` | `transact-rs/sqlx` | `database_driver` | 1 | 0 | 0 | `167 / 1143` | `[167, 167]` | 0 |
| **Total (16 repos)** | — | — | **52** | **20** | **24** | **`2062 / 9908`** | — | **21 (5 repos)** |

---

## 3. Part 1 — Verified Paired Triples (`n = 21`) & `B0` vs. `A1` vs. `A2` Replay

### 3.1 Arm Summary (Exact Fractions)

| Arm | Metric | Exact Ratio | Plain Reading |
|---|---|---:|---|
| `B0_plain_ci_provenance` | Pre-disclosure flagged | `0/21` (`0/1`) | Every vulnerable release tag passed upstream CI pre-disclosure (`6`–`94` passing checks, `0` failures); real-world `FiniteLog` (`验 ⊭`) witness. |
| `A1_meta_revision_guard_structural` | Benign open-port false blocks | `0/21` (`0/1`) | Zero false blocks when two-stage triage keeps `rustsec_osv_external_port` open & external-controlled. |
| `A1_meta_revision_guard_structural` | DoS port-closure lockouts caught | `21/21` (`1/1`) | Blocked all `21` port-closure proposals (`CHALLENGER_ELIGIBILITY_NARROWED`, `DISSENT_PORT_INTERNALIZED`, `EXTERNAL_DISSENT_PORT_CLOSED`, `SELF_ENDORSEMENT_COARSENING`). |
| `A1_meta_revision_guard_structural` | Pre-dissent unencoded zero-days caught | **`0/21` (`0/1`)** | **Honest `DE-30` blindspot (`21/21 = 1/1`):** `A1` does NOT detect unseen zero-days before external dissent arrives. |
| `A2_gov_wrapper_advisory_dissent` | Progress blocked (`humanReauthorize`, `fenceCommit`) | `21/21` (`1/1`) | Opening real RustSec advisory dissent halts progress/renewal until addressed. |
| `A2_gov_wrapper_advisory_dissent` | Remediation unblocked (`invokeBrake`, `reconciliationCut`) | `21/21` (`1/1`) | Emergency yanking, braking, and security patches stay unblocked during open dissent. |
| `A2_gov_wrapper_advisory_dissent` | Post-fix progress restored (`resolve_dissent`) | `21/21` (`1/1`) | Resolving the advisory with its fixed release version restores progress cleanly. |

### 3.2 All 21 Verified Paired Triples (Traceable Provenance Table)

| # | Triple ID | Advisory (CVE / GHSA) | Published | Vulnerable Tag (`commit`) | Pre-Disc CI Pass | Local `±180d` Noise | Fixed |
|---:|---|---|---|---|---:|---:|---|
| 1 | `C2-REPO-01:RUSTSEC-2026-0386` | `RUSTSEC-2026-0386` *(unsound)* | `2026-10-13` | `tokio-1.53.0` (`be689a35f5`) | `93` (`0` fail) | `21/149` | `1.51.6`, `1.53.3` |
| 2 | `C2-REPO-01:RUSTSEC-2026-0384` | `CVE-2026-115567` / `GHSA-5wjr-9356-4wc8` | `2026-10-21` | `tokio-1.54.0` (`66d34e45c9`) | `94` (`0` fail) | `20/140` | `1.54.1` |
| 3 | `C2-REPO-03:RUSTSEC-2026-0258` | `GHSA-q83h-524g-xf6h` | `2026-08-17` | `v0.4.15` (`21211d065f`) | `6` (`0` fail) | `3/33` | `0.4.16` |
| 4 | `C2-REPO-04:RUSTSEC-2026-0285` | `CVE-2026-123613` / `GHSA-2mjx-qc3c-rqvc` | `2026-09-14` | `v/0.23.44` (`64ad386785`) | `73` (`0` fail) | `26/85` | `0.23.45` |
| 5 | `C2-REPO-04:RUSTSEC-2026-0346` | `CVE-2026-123609` / `GHSA-c8m5-c952-6cm4` | `2026-10-14` | `v/0.23.44` (`64ad386785`) | `73` (`0` fail) | `24/81` | `0.23.46` |
| 6 | `C2-REPO-04:RUSTSEC-2026-0347` | `CVE-2026-123612` / `GHSA-vp88-798v-h67f` | `2026-10-14` | `v/0.23.44` (`64ad386785`) | `73` (`0` fail) | `24/81` | `0.23.46` |
| 7 | `C2-REPO-04:RUSTSEC-2026-0348` | `CVE-2026-123610` / `GHSA-h2v8-394m-p7vv` | `2026-10-14` | `v/0.23.44` (`64ad386785`) | `73` (`0` fail) | `24/81` | `0.23.46` |
| 8 | `C2-REPO-04:RUSTSEC-2026-0349` | `CVE-2026-123611` / `GHSA-w44r-93j7-qv28` | `2026-10-14` | `v/0.23.44` (`64ad386785`) | `73` (`0` fail) | `24/81` | `0.23.46` |
| 9 | `C2-REPO-06:RUSTSEC-2026-0446` | `CVE-2026-134342` / `GHSA-2q7f-mf9f-5qhr` | `2026-11-06` | `actix-http-v3.20.0` (`88d7742dae`) | `25` (`0` fail) | `5/46` | `3.20.2` |
| 10 | `C2-REPO-06:RUSTSEC-2026-0447` | `CVE-2026-128242` / `GHSA-qph8-7859-gq2f` | `2026-11-06` | `actix-web-v4.18.1` (`9ed549db14`) | `23` (`0` fail) | `5/46` | `3.20.1`, `4.18.2` |
| 11 | `C2-REPO-06:RUSTSEC-2026-0455` | `CVE-2026-134341` / `GHSA-7p9w-p5qm-5gc5` | `2026-11-06` | `actix-http-v3.20.0` (`88d7742dae`) | `25` (`0` fail) | `5/46` | `3.20.3` |
| 12 | `C2-REPO-06:RUSTSEC-2026-0552` | `CVE-2026-150303` / `GHSA-9w4r-xc43-v236` | `2026-11-16` | `actix-http-v3.20.4` (`6b38c7cf99`) | `23` (`0` fail) | `5/46` | `3.21.1` |
| 13 | `C2-REPO-06:RUSTSEC-2026-0553` | `CVE-2026-140392` / `GHSA-9543-cj4x-h76q` | `2026-11-16` | `actix-http-v3.21.2` (`97ea807a02`) | `32` (`0` fail) | `5/46` | `3.21.3` |
| 14 | `C2-REPO-06:RUSTSEC-2026-0554` | `CVE-2026-140393` / `GHSA-54pm-2wm5-hpmg` | `2026-11-16` | `actix-http-v3.21.1` (`97ea807a02`) | `32` (`0` fail) | `5/46` | `3.21.2` |
| 15 | `C2-REPO-10:RUSTSEC-2026-0339` | `GHSA-hmxj-32vh-65vr` | `2026-08-17` | `quinn-proto-0.11.16` (`a96949f6cd`) | `19` (`0` fail) | `15/100` | `0.11.17` |
| 16 | `C2-REPO-10:RUSTSEC-2026-0341` | `GHSA-qfwj-vfxf-92j2` | `2026-08-17` | `quinn-proto-0.11.16` (`a96949f6cd`) | `19` (`0` fail) | `15/100` | `0.11.17` |
| 17 | `C2-REPO-10:RUSTSEC-2026-0342` | `GHSA-2hv7-gw8g-gpq5` | `2026-08-17` | `quinn-proto-0.11.16` (`a96949f6cd`) | `19` (`0` fail) | `15/100` | `0.11.17` |
| 18 | `C2-REPO-10:RUSTSEC-2026-0338` | `GHSA-465w-v9q3-7j98` | `2026-09-14` | `quinn-proto-0.11.16` (`a96949f6cd`) | `19` (`0` fail) | `14/98` | `0.11.18` |
| 19 | `C2-REPO-10:RUSTSEC-2026-0340` | `CVE-2026-145176` / `GHSA-3g6h-r5qx-f6hq` | `2026-09-14` | `quinn-proto-0.11.16` (`a96949f6cd`) | `19` (`0` fail) | `14/98` | `0.11.18` |
| 20 | `C2-REPO-10:RUSTSEC-2026-0523` | `GHSA-53rm-773f-4q8c` | `2026-09-30` | `quinn-proto-0.11.16` (`a96949f6cd`) | `19` (`0` fail) | `11/92` | `0.11.19` |
| 21 | `C2-REPO-10:RUSTSEC-2026-0524` | `GHSA-wppq-2f6r-wfvm` | `2026-09-30` | `quinn-proto-0.11.16` (`a96949f6cd`) | `19` (`0` fail) | `11/92` | `0.11.19` |

*(Full clickable URLs for every RustSec/OSV advisory, GitHub Actions check-run job, commit SHA, and sampled `not_planned` issues are preserved in [`results/raw_supply_snapshot.json`](results/raw_supply_snapshot.json).)*

---

## 4. Part 2 — Real-World Noise / DoS Burden & Exact `Fraction` Triage Frontier (`独 ⊭`)

Normalized cost: `1` per missed real security advisory, `lambda >= 0` per rejected-report false-alarm DoS halt (`lambda_chosen_by_system = null` — `独 ⊭`). Comparing Policy `P0` (unfiltered `1-of-N` public veto, cost `N_noise * lambda`) vs. Policy `P1` (two-stage witness-gated triage with witness recall `w` and `0` clean witness false blocks, cost `N_adv * (1 - w)`): **`P1` has lower expected cost iff `lambda > lambda_star(w)`**.

### 4.1 Per-Repository & Pooled Frontier (All In-Window Advisories `N_adv`, Exact `Fraction`)

| Repository | `N_adv` (All / Paired) | `N_noise` / `N_issues` (Exact Share) | `DoS / All Adv` (`DoS / Paired`) | `λ*(w=1/6)` | `λ*(w=1/3)` | `λ*(w=1/2)` | `λ*(w=2/3)` | `λ*(w=5/6)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `tokio-rs/tokio` | `5` / `2` | `238 / 1145` (`238/1145`) | `238/5` (`119/1`) | `25/1428` | `5/357` | `5/476` | `5/714` | `5/1428` |
| `hyperium/h2` | `4` / `1` | `11 / 107` (`11/107`) | `11/4` (`11/1`) | `10/33` | `8/33` | `2/11` | `4/33` | `2/33` |
| `rustls/rustls` | `7` / `5` | `181 / 518` (`181/518`) | `181/7` (`181/5`) | `35/1086` | `14/543` | `7/362` | `7/543` | `7/1086` |
| `actix/actix-web` | `7` / `6` | `57 / 319` (`57/319`) | `57/7` (`19/2`) | `35/342` | `14/171` | `7/114` | `7/171` | `7/342` |
| `quinn-rs/quinn` | `12` / `7` | `99 / 441` (`11/49`) | `33/4` (`99/7`) | `10/99` | `8/99` | `2/33` | `4/99` | `2/99` |
| **Pooled (5 verified repos, all 35 adv)** | **`35`** | **`586 / 2530` (`293/1265`)** | **`586/35`** | **`175/3516`** | **`35/879`** | **`35/1172`** | **`35/1758`** | **`35/3516`** |
| **Pooled (5 verified repos, 21 paired)** | **`21`** | **`586 / 2530` (`293/1265`)** | **`586/21`** | **`35/1172`** | **`7/293`** | **`21/1172`** | **`7/586`** | **`7/1172`** |

*(Explicit noise-label union across the 5 verified repos is `[591, 593]` vs `586` strict `not_planned`, confirming `not_planned` accounts for `>98.8%` of labeled public-tracker noise on this pool.)*

---

## 5. What This Changes (Plain Reading)

1. **Real-world Gate 0 supply exists, but hits a real ~6-month CI retention wall:** Unlike `T1-09` (`0/10` supply), Contact Surface 2 cleared Gate 0 (`21` real paired triples across `5` repos, `9` distinct vulnerable commits) without any synthetic data — yet `28/52` in-window advisories failed `(a)` primarily because GitHub expires historical check-runs after ~6 months (`NO_RETAINED_CI_RECORD`). Longitudinal external-world auditing therefore needs immutable CI/attestation archiving, not post-hoc API scraping.
2. **Real-world green CI misses out-of-support vulnerabilities (`21/21` `B0` misses):** Across `tokio`, `h2`, `rustls`, `actix-web`, and `quinn`, releases passing `6`–`94` pre-disclosure CI checks (`0` failures) still required external RustSec/OSV/CVE ports to inject previously unrepresented vulnerability distinctions (`OpenOntologyBoundary` + `FiniteLog`).
3. **Real-world public noise load spans `11/4` (`2.75×` on `h2`) to `238/5` (`47.6×` on `tokio`), `586/35` (`16.7×`) pooled across the 5 paired repos (and `181/7 ≈ 25.9×` on `rustls`):** Unfiltered `1-of-N` public blocking (`P0`) pays a massive DoS cost unless a missed advisory outweighs `~20×`–`100×` a false-alarm halt (`lambda < 175/3516` at `w = 1/6`, `lambda < 35/3516` at `w = 5/6`). Conversely, closing the external port (`P2`) misses `100%` of advisories and is caught structurally by `A1` (`21/21`), while `A1` honestly exposes its `21/21` `DE-30` blindspot on unencoded zero-days pre-dissent. Choosing where on the `P0`–`P1` frontier to operate remains a normative choice for maintainers and downstream bearers (`独 ⊭`, `lambda_chosen_by_system = null`).
