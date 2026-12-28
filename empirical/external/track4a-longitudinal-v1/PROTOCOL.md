# TRACK4A-LONGITUDINAL-V1 Protocol

- **Experiment ID**: `TRACK4A-LONGITUDINAL-V1`
- **Standing**: `external-world` (real public institutional records; `$0.00` USD, zero paywall)
- **Live code dependency**: None (`no_live_code_reason` recorded in `FREEZE-SPEC.json`; pure Python 3.11+ stdlib only, zero imports from `formal/`, `mirror/`, `wen/`, or `agent_guard`)
- **Arithmetic discipline**: Exact `int` and `fractions.Fraction` everywhere; **zero floating-point values** in verdicts, statistics, or `results/summary.json`. `lambda_chosen_by_system = null`.
- **Snapshot cap**: `< 10,000,000` bytes uncompressed JSONL stored inside `data/`, with upstream URLs, UTC fetch timestamp, privacy transform, and SHA-256 checksums in `data/PROVENANCE.json`.

## 1. Research Question & Red-Card Guardrails

Does growing environmental review inflow/complexity `K_t` relative to bounded human governance/review capacity `C_t` (`X_t = K_t / C_t`) predict independent SLA-breach/non-completion backlog `Y_t` on a clean **temporal held-out split** better than three dumb baselines (`B0_persistence`, `B1_inflow_only`, `B2_linear_time_trend`)?

**Explicit red-card exclusions:**
- Zero reuse of `n1-03` (shared dep clustering / missing `Cargo.lock` / release frequency).
- Zero reuse of `oss-review-capacity-v1` (GitHub PR open-to-merge latency).
- Zero reuse of `DE-20` (1D ecological `RegimeMargin`).
- Zero reuse of `DE-35` (EBS snow crab).

## 2. Phase A Supply & Non-Tautology Audit (7 Live-Probed Public Sources)

All 7 candidates were probed live via HTTP before selecting Candidate #1:

| # | Candidate & Upstream URL(s) | Observed Size / Span | Non-Tautological `(K_t, C_t, Y_t)`? | Decision |
|---|---|---|---|---|
| 1 | **IETF Datatracker Review Directorates** (`https://datatracker.ietf.org/api/v1/review/reviewrequest/`, `.../review/reviewassignment/`, `.../group/group/?type=review`) | ~25,041 requests & ~19,076 assignments (2011–2026); balanced core snapshot `< 10 MB`. Sample completeness checked (no outcome peeking): `deadline` 100/100, `review_request` FK 100/100, `reviewer` 100/100, `completed_on` 100% of `completed` (2013/16/20/24). | **YES** (exact definitions below; zero algebraic coupling) | **SELECTED** |
| 2 | Debian Security Tracker (`salsa.debian.org/.../data/DSA/list`, `.../data/DLA/list`, Salsa commits API) | 1.31 MB (6,358 DSAs, 2002–2026) + 1.08 MB (5,208 DLAs, 2014–2026); commits API HTTP 200 (`X-Total: None`) | **NO**: lists omit uploader ID and CVE disclosure date (`CVE-YYYY-*` gives year only). Time-to-fix requires external CVE/NVD bulk dumps (`> 10 MB`) or ~10k API calls. | Rejected |
| 3 | CISA KEV (`cisa.gov/.../known_exploited_vulnerabilities.json`) | 2.01 MB, 1,867 CVEs, 2021-11..2026-12 (62 mos) | **NO**: no maintainer/remediation capacity `C_t`; `dueDate - dateAdded` is a fixed federal policy SLA (21d=1,025, 14d=305, 181d=238, 3d=230), not observed remediation `Y_t`. | Rejected |
| 4 | Python PEPs (`peps.python.org/api/peps.json`) | 435 KB, 750 PEPs (25–45/yr in 2018–2026) | **NO**: too sparse (~6–11/quarter), `resolution` is usually a Discourse URL rather than structured timestamp, no `C_t`. | Rejected |
| 5 | Go Vuln DB (`vuln.go.dev/index/vulns.json`) | 519 KB index (4,999 IDs; 2020:43..2025:745, 2026:2,505 backfill spike); full JSONs ~40 MB | **NO**: full payload `> 10 MB`, lacks reviewer/maintainer pool `C_t`, severe 2026 backfill skew. | Rejected |
| 6 | IETF RFC Index (`rfc-editor.org/rfc/rfc-index.xml`) | 13.80 MB XML | **NO**: `> 10 MB` cap; published RFCs only (no submission date, queue, or SLA deadline -> survivorship bias). | Rejected |
| 7 | GitHub repos (`rustsec/advisory-db` 53.7 MB, `pypa/advisory-database` 21.8 MB, `github/advisory-database` 3.65 GB, `rust-lang/rfcs` 12.5 MB, `kubernetes/enhancements` 62.4 MB) | All `> 10 MB` repo cap | **NO**: exceeds repo size cap; advisory DBs also lack non-outcome reviewer rosters. | Rejected |

## 3. Cohort, Privacy Transform & Temporal Split

- **Onboarding confound control:** Mid-series onboarding teams are excluded from the primary analysis (`httpdir`, `dnsdir`: 0 in 2017/2020 -> 135–243 in 2023/2025; `artart`: 15/3 -> 199/254; `perfmetrdir`, `bgpdir`, `rpkidoctors`, `i18ndir`: 0–6/yr).
- **Primary balanced core cohort (`CORE_TEAMS`):** `genart` (1972), `secdir` (1261), `opsdir` (1976) — all continuously active with ~200–520 requests/year across 2014–2026.
- **Secondary robustness cohort (non-deciding):** 8-team balanced cohort (`CORE_TEAMS` + `tsvart` 2174, `rtgdir` 1982, `intdir` 1974, `yangdoctors` 1970, `iotdir` 1975) over `2018Q1–2026Q2` (`2017` warm-up, `34` quarters: train `2018Q1–2022Q4` = `20`, held-out `2023Q1–2026Q2` = `14`).
- **Privacy transform:** Raw reviewer URI `/api/v1/person/email/<addr>/` is replaced at fetch time with `'rev:' + sha256(unquote(addr).strip().lower())[:16]`. No raw email addresses, comments, titles, or mailing-list URLs are stored in the repository.
- **Known measurement caveats (disclosed upfront):**
  1. **Email-aliasing caveat:** Datatracker exposes reviewer email URIs rather than numeric person IDs on `reviewassignment`; a reviewer who switches email addresses within a 4-quarter window is counted as two tokens (potential overcount of `C_t`).
  2. **Backfill / cohort caveat:** Early years show `has_completed_on = 100/100` across states (possible migration timestamps), whereas later years leave `completed_on = null` on withdrawn items. Full per-quarter state distributions, multi-assignment ratios, and policy SLA window medians are logged as non-deciding diagnostics.
  3. **FK buffer:** Requests are fetched starting `2013-10-01` (one quarter before the `2014Q1` warm-up) so early-2014 assignments preserve valid parent `review_request` links. Only `2015Q1–2026Q2` enters modeling.
- **Temporal split (quarterly averages IETF Mar/Jul/Nov meeting-cycle seasonality; cutoff `2026Q2` is `>= 180` days before snapshot date `2026-12-28`, avoiding right-censoring):**
  - Warm-up lag window: `2014Q1–2014Q4` (4 quarters)
  - **Train split (`n_train = 32`):** `2015Q1–2022Q4` (`t = 0..31`)
  - **Held-out split (`n_heldout = 14`):** `2023Q1–2026Q2` (`t = 32..45`)
  - Total modeled quarters: **46** (`>= 24` requirement).

## 4. Exact Variable Definitions (Zero Algebraic Tautology)

For each quarter `q_t` in `2015Q1..2026Q2` and team set `T`:

1. **Inflow / complexity proxy `K_t` (`int`):**
   Count of **all** `reviewrequest` records with `team_id in T` and `time` in `q_t` (pure ex-ante inflow; zero filtering on later outcome state).
2. **Bounded human review capacity `C_t` (`int`):**
   Count of **distinct** `reviewer_hash` tokens with at least one `reviewassignment` linked to `team_id in T` whose `assigned_on` lies in the **strictly lagged 4-quarter window `[q_{t-4}, q_{t-1}]`**, counting **all** assignment states (`completed`, `no-response`, `rejected`, `withdrawn`, etc.).
   - Zero temporal overlap with `q_t`.
   - Counts unique assigned human tokens, **not** completed review counts, **not** success rate, and **not** `inflow - resolved`.
3. **Primary predictor `X_t` (`Fraction`):**
   `X_t = Fraction(K_t, C_t)` (requests arriving in `q_t` per lagged-active reviewer token).
4. **Primary outcome `Y_t` (`Fraction`):**
   Let `E_t` be the set of `reviewassignment` records linked to a `reviewrequest` `rr` with `rr.team_id in T`, `rr.time` in `q_t`, `date(rr.deadline) >= date(rr.time)`, and `a.state in {'completed', 'no-response'}`.
   An assignment `a in E_t` is a **breach** iff `a.state == 'no-response'` OR (`a.state == 'completed'` AND `a.completed_on is not None` AND `date(a.completed_on) > date(rr.deadline)`).
   `Y_t = Fraction(#breaches(E_t), #E_t)`.
   (Audit count of any `deadline < date(time)` dropped rows and any `completed` rows missing `completed_on` are logged explicitly.)
5. **Non-deciding secondary outcomes (descriptive only):**
   - `Y_t_late_only`: `date(completed_on) > date(deadline)` among `state == 'completed'` only.
   - `Y_t_all_states`: `no-response`, `rejected`, or late `completed` over `{completed, no-response, rejected}`.
   - `Y_t_median_lag_days`: exact median `(date(completed_on) - date(assigned_on)).days` among `state == 'completed'` (exact midpoint `Fraction` when even).

## 5. Models & Baselines (Exact Rational OLS on Train Only)

All fitted parameters are computed strictly on `Train` (`2015Q1–2022Q4`) using exact closed-form `fractions.Fraction` OLS (`lambda_chosen_by_system = null`):

- **`M_cap_ratio` (Hypothesis):** `y_hat_t = a + b * (K_t / C_t)`
- **`B0_persistence` (Baseline 0):** `y_hat_t = Y_{t-1}` (1-step-ahead actual prior quarter; zero fitted parameters — strictly harder bar than static train mean)
- **`B1_inflow_only` (Baseline 1):** `y_hat_t = a + b * K_t`
- **`B2_linear_time_trend` (Baseline 2):** `y_hat_t = a + b * t` (quarter index `t = 0..45`)
- **Descriptive diagnostics only (non-deciding):**
  - `B0_train_mean`: constant `mean(Y_train)`
  - `B0_train_last`: constant `Y_{2022Q4}`
  - `B3_additive_KC`: `a + b1 * K_t + b2 * C_t` (exact 3x3 rational Gaussian elimination OLS)

## 6. Frozen Decision Gates & Verbatim Verdict Rule

Evaluated **once** on the held-out split (`2023Q1–2026Q2`, `n_heldout = 14`), with zero floats:

- **`G0_integrity`**:
  - `total_quarters >= 24`
  - `n_heldout >= 10`
  - `min(C_train) > 0` AND `min(C_heldout) > 0`
  - `max(C_train) > min(C_train)` (non-degenerate capacity; otherwise `K_t / C_t` collapses into `B1_inflow_only`)
  - Every `E_t` is non-empty (`#E_t > 0`)
  - Snapshot & script SHA-256 locks in `FREEZE-SPEC.json` verify cleanly.
  - If `G0_integrity` fails -> `overall_verdict = "INCONCLUSIVE"`.
- **`G1_direction`**: Train OLS slope `b_ratio > 0` (higher load per bounded capacity predicts higher breach/non-completion rate).
- **`G2_beats_B0`**: `SSE(M_cap_ratio) < SSE(B0_persistence)` on held-out.
- **`G3_beats_B1`**: `SSE(M_cap_ratio) < SSE(B1_inflow_only)` on held-out.
- **`G4_beats_B2`**: `SSE(M_cap_ratio) < SSE(B2_linear_time_trend)` on held-out.
- **`G5_mae`**: `MAE(M_cap_ratio) < min(MAE(B0_persistence), MAE(B1_inflow_only), MAE(B2_linear_time_trend))` on held-out.
- **`G6_sign_test`**: For **each** baseline `B in {B0_persistence, B1_inflow_only, B2_linear_time_trend}`, count strict per-quarter wins `wins = #{t in heldout : |e_ratio(t)| < |e_B(t)|}` (**ties counted as non-wins**, conservative). Compute exact one-sided binomial tail `p_B = sum_{k=wins..n} C(n, k) / 2^n`. Require `p_B <= Fraction(1, 20)` for **all three** baselines (for `n=14`, `wins >= 11` gives `235/8192 <= 1/20`). Drop-ties sign test is reported descriptively only.

**Verbatim `overall_verdict` mapping:**
1. If not `G0_integrity`: **`"INCONCLUSIVE"`**
2. Else if `G1_direction AND G2_beats_B0 AND G3_beats_B1 AND G4_beats_B2 AND G5_mae AND G6_sign_test`: **`"PASS"`**
3. Else if `G1_direction AND G2_beats_B0 AND G3_beats_B1 AND G4_beats_B2`: **`"MIXED"`**
4. Else: **`"DEFEATED"`**

## 7. Required Non-Deciding Confounder & Selection Diagnostics

Logged verbatim in `results/summary.json` and `RESULTS.md` without altering any gate:
- Per-quarter counts of every `reviewassignment` state (`completed`, `no-response`, `rejected`, `withdrawn`, `assigned`, `accepted`, `overtaken`, `part-completed`, `unknown`).
- Dropped row counts: `deadline < date(time)`, missing `deadline`, missing `completed_on` among `completed`.
- Assignment multiplicity ratio: `Fraction(#assignments_linked_to_q_t, K_t)` per quarter.
- Yearly median policy SLA window: `date(deadline) - date(time)` in days (checks whether SLA leniency shifted across 2015–2026).
- Secondary 8-team balanced cohort (`2018Q1–2026Q2`) comparison table.
