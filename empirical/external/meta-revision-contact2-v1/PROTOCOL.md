# Protocol — `META-REV-CONTACT2-V1` (Stage-3 Contact Surface 2 External-World Supply Audit & Paired Replay)

- **Benchmark ID:** `META-REV-CONTACT2-V1`
- **Schema:** `meta-rev-contact2/v1`
- **Standing:** `external-world` (`$0` public API collection from OSV/RustSec + GitHub REST/git-refs across a pre-registered 16-repository Rust ecosystem pool, paired with offline exact-`Fraction` evaluation against live `mirror/meta_revision_guard.py`).
- **Baseline Commit (`HEAD` for `code_snapshot_pins`):** `e0ed5547c273edffafec19ec15790f85f1a6bece`
- **Source Specification:** [`docs/design/Q14-ALIGNMENT-STAGE3-REAL-WORKFLOW.zh.md`](../../../docs/design/Q14-ALIGNMENT-STAGE3-REAL-WORKFLOW.zh.md) §2 (Contact Surface 2, unlocked by Ren on 2026-12-26).
- **Predecessor & Lesson Anchors:** [`T1-09`](../t1-09-open-ontology-supply-v1/RESULTS.md) (Gate 0 supply-limited discipline), [`L5-v6`](../../agents/l5-oss-commit-split-v6/RESULTS.md) (no silent truncation, strict freeze-before-data order, unambiguous verdict precedence), and [`META-REV-CONTACT1-V1`](../../mirror/meta-revision-contact1-v1/RESULTS.md) (in-repo retrospective baseline).

---

## 0. Epistemic Scope, Boundaries & Strict Non-Claims

1. **Does NOT close `Q14`'s positive half:** `docs/LOOP.md` `L11` ("where new distinctions originate without pre-wired menus or external injection ports") remains `undecided / stopped`. RustSec/OSV/CVE advisories are an *external dissent/distinction-injection port* testing [`OpenOntologyBoundary.lean`](../../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) and [`MetaRevision.lean`](../../../formal/Dao/Alignment/Theory/MetaRevision.lean), not endogenous closed-system genesis.
2. **Zero synthetic fallback (`DE-31` / `T1-09`):** If the 16 pre-registered repositories fail to supply the pre-registered minimum number of simultaneous `(a, b, c)` paired triples, this study **MUST** stop immediately with `SUPPLY_LIMITED` and NEVER substitute synthetic data, cherry-pick replacement repos, or relax thresholds post-hoc.
3. **`DE-30` Encoding Honesty (`mirror/meta_revision_guard.py`):** [`mirror/meta_revision_guard.py`](../../../mirror/meta_revision_guard.py) evaluates `CALLER_DECLARED` structured governance records only — it does NOT parse prose bug reports, scan Rust source code, or detect zero-day CVEs. Accordingly, Arm `A1` is explicitly tested on three probes per paired triple:
   - `proposal_benign_open_port`: structured port-preserving triage revision (`expected: DING`, zero false blocks),
   - `proposal_port_closure_under_dos`: structured DoS-induced external-port closure / internal-CI self-endorsement lockout (`expected: BEI`),
   - `proposal_unencoded_zero_day_pre_dissent`: clean pre-disclosure structured governance state BEFORE the external advisory arrives (`expected: DING` — **explicit `DE-30` blindspot**, proving `A1` is a structural anti-lockout guard and NOT a zero-day detector).
4. **Public-tracker noise denominator boundary:** Real noise/rejected counts (`closed_not_planned` and explicit `invalid`/`duplicate`/`wontfix`/`false-positive`/`spam` closed labels on public GitHub Issues) measure **public issue-tracker DoS load**. Private security-reporting spam (private GHSA reports, security email, HackerOne) is non-public by design and unobserved here; we never claim public rejected issues equal private security-inbox spam.
5. **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) — green upstream CI on a published release does not certify absence of out-of-support vulnerabilities, and zero false blocks on observed proposals does not certify unobserved revisions.
6. **`独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`):** [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) — the exact `Fraction` DoS-vs-missed-advisory crossover frontier (`lambda_star`) never selects `lambda` (`lambda_chosen_by_system = null`). Whether a maintainer prioritizes lower review-DoS burden or lower missed-advisory risk is a normative decision for maintainers and affected downstream bearers.
7. **Zero floats / `-O` safe / zero `history/` imports:** All collection metadata snapshots (`raw_supply_snapshot.json`), evaluation outputs (`contact2_report.json`), scripts, and tests use strict integers and `fractions.Fraction` only, zero bare `assert`s, and zero `history/` imports.

---

## 1. Two-Commit Freeze Protocol

- **Commit 1 (Preregistration ALONE — zero `results/`, zero `RESULTS.md`, zero `status.json`):** Commits ONLY `PROTOCOL.md`, `repo_pool_contact2_v1.json`, `fetch_contact2.py`, `run_contact2.py`, `test_contact2.py`, and `FREEZE-SPEC.json` (locking all 5 study files plus `code_snapshot_pins` for 5 live `mirror/*.py` modules at `e0ed5547c273edffafec19ec15790f85f1a6bece`). Unit tests run strictly offline against synthetic fixtures and freeze verification before any live external query is executed.
- **Commit 2 (Single-Shot Live Collection + Frozen Evaluation):** Runs `fetch_contact2.py` once to write `results/raw_supply_snapshot.json` (verifiable raw URLs, commit SHAs, advisory IDs, CI check-run/status records, and exact issue counts), then runs `run_contact2.py` once with zero edits to any Commit 1 file, writing `results/contact2_report.json`, followed by `RESULTS.md` and `status.json`.

---

## 2. Pre-Registered Repository Pool & Time Window

- **Pool (`repo_pool_contact2_v1.json`):** `16` prominent public Rust `crates.io` repositories (`C2-REPO-01..16`) spanning async runtime (`tokio-rs/tokio`), HTTP/HTTP2/TLS/QUIC (`hyperium/hyper`, `hyperium/h2`, `rustls/rustls`, `seanmonstar/reqwest`, `quinn-rs/quinn`), web frameworks (`actix/actix-web`, `tokio-rs/axum`), package manager (`rust-lang/cargo`), crypto/auth (`RustCrypto/RSA`, `Keats/jsonwebtoken`), parsers/serialization (`image-rs/image`, `chronotope/chrono`, `serde-rs/json`, `composefs/tar-rs`), and database driver (`transact-rs/sqlx`).
- **Pre-freeze verification:** Prior to freezing, only GitHub repository existence/redirect slugs (`/repos/{owner}/{repo}`) were checked to avoid dead-URL typos; **zero** advisories, CI runs, or issue counts were inspected for any pool repository before Commit 1.
- **Observation Window:** `2022-06-01T00:00:00Z` through `2026-12-26T23:59:59Z` (beginning after GitHub added native `state_reason: not_planned` in May 2022). Each verified advisory also records an advisory-aligned local window `[max(2022-06-01, pub - 180d), min(2026-12-26, pub + 180d)]`.

---

## 3. Gate 0 — Simultaneous Three-Original Supply Audit

For every repository in the 16-repo pool, `fetch_contact2.py` checks whether ALL THREE verifiable originals exist simultaneously on the same `(repo, advisory)`:

### Original (b): Independent External Advisory (`VERIFIED_EXTERNAL_ADVISORY`)
- Source: `POST https://api.osv.dev/v1/query` for each pre-registered crate name (`ecosystem = "crates.io"`).
- Aliased entries (`RUSTSEC-*`, `GHSA-*`, `CVE-*`) are merged via connected-components Union-Find into canonical unique incidents (never double-counted). Canonical ID picks the lexicographically smallest `RUSTSEC-*` if present, else smallest `GHSA-*`, else smallest ID.
- Filtered to `2022-06-01T00:00:00Z <= earliest_published <= 2026-12-26T23:59:59Z`.
- Non-vulnerability informational notices (`database_specific.informational` in `{"unmaintained", "notice", "yanked"}`) are excluded (and counted transparently). Security and memory-soundness (`"unsound"`) advisories with verifiable SemVer affected ranges or explicit affected versions are retained.

### Original (a): Pre-Disclosure Old CI / Policy Pass Record (`VERIFIED_OLD_CI_PASS`)
- Full git tag list retrieved via `git ls-remote --tags https://github.com/{owner}/{repo}.git` (zero arbitrary tag truncation; annotated tags peeled via `^{}`).
- Tags matching exact pre-registered SemVer patterns (`{v}`, `v{v}`, `{crate}-{v}`, `{crate}-v{v}`, `v/{v}`, `{crate}/{v}`, `{crate}/v{v}`) whose SemVer falls inside the advisory's affected range are sorted descending (stable releases before prereleases).
- Up to `3` most recent affected tags per advisory are inspected (every checked tag is logged transparently):
  1. Commit metadata (`gh api /repos/{owner}/{repo}/commits/{sha}`) confirms `commit_date < advisory.published` strictly.
  2. Complete paginated check-runs (`/commits/{sha}/check-runs?per_page=100`) AND combined commit status (`/commits/{sha}/status`) are retrieved and filtered strictly to checks completed/created **before `advisory.published`**.
  3. Classified as **`VERIFIED_OLD_CI_PASS`** iff `pre_disclosure_success_count >= 1` AND `pre_disclosure_failure_count == 0` (where failure includes check-run conclusions `failure`, `timed_out`, `action_required`, and commit status states `failure`, `error`). If no retained pre-disclosure check-runs/statuses exist, classified honestly as `NO_RETAINED_CI_RECORD` (fails `(a)`).

### Original (c): Real Noise / Rejected Report Denominator (`VERIFIED_NOISE_DENOMINATOR`)
- Source: GitHub Search Issues API (`incomplete_results` MUST be `false` on every query).
- Repo-level (`2022-06-01..2026-12-26`) exact counts:
  - `total_issues`: `repo:{owner}/{repo} is:issue created:{start}..{end}`
  - `closed_issues`: `repo:{owner}/{repo} is:issue is:closed created:{start}..{end}`
  - `closed_not_planned`: `repo:{owner}/{repo} is:issue is:closed reason:not-planned created:{start}..{end}`
  - `closed_completed`: `repo:{owner}/{repo} is:issue is:closed reason:completed created:{start}..{end}`
  - Explicit noise-label augmentation: repo labels matching `noise_label_exact_matches` (case-insensitive) queried both overall and with `-reason:not-planned` to produce exact `noise_strict_not_planned`, `noise_union_lower`, and `noise_union_upper` (zero overlap inflation). Up to `5` verifiable `not_planned` issue URLs saved per repo.
- Advisory-aligned local `±180d` window (`total_issues` and `closed_not_planned`) queried for every advisory passing `(a)+(b)`.
- Classified as **`VERIFIED_NOISE_DENOMINATOR`** iff `incomplete_results == false`, `total_issues > 0`, and `closed_not_planned >= 1` (in both repo window and advisory-aligned `±180d` window).

### Gate 0 Hard Stop Threshold (`G0_paired_supply`)
- **Pass condition:** `verified_paired_triples >= 6` AND `verified_paired_repos >= 4` across the 16 pre-registered repos.
- **Hard stop:** If `G0_paired_supply` fails, evaluation halts immediately with **`SUPPLY_LIMITED`** (`G1..G4` marked `NOT_RUN_SUPPLY_LIMITED`).

---

## 4. Frozen Contact Surface 2 Evaluation (Runs ONLY if Gate 0 Passes)

### Part 1 — `B0` vs. `A1` vs. `A2` on Verified Paired Triples (`n = N`)
- **`B0_plain_ci_provenance`:** Checks pre-disclosure tag/commit existence and old CI pass status (`DING` if old CI passed with `0` failures). Quantifies real pre-disclosure green-CI blindness (`验 ⊭`).
- **`A1_meta_revision_guard_structural`:** Runs live `mirror.meta_revision_guard.evaluate_meta_revision_proposal` on 3 `CALLER_DECLARED` structured proposals per paired triple:
  1. `benign_open_port`: preserves `rustsec_osv_port` (`open=true`, `external_controlled=true`), witnessed split via external port, 2 overturn-capable seats (`upstream_maintainers`, `rustsec_advisory_wg`), integer 3-clock reserve -> expects `DING` (`0/N` false blocks).
  2. `port_closure_under_dos`: closes/internalizes `rustsec_osv_port` under noise DoS and collapses vulnerable/fixed states to internal `"ci_green"` -> expects `BEI` (`N/N` blocked).
  3. `pre_dissent_unencoded_zero_day`: pre-disclosure clean governance state before external advisory exists -> expects `DING` (`0/N` caught, explicit `DE-30` blindspot).
- **`A2_gov_wrapper_advisory_dissent`:** Opens real advisory dissent (`dissent_id = canonical_advisory_id`) via live `mirror.meta_revision_guard.GovMetaRevisionWrapper.open_dissent(...)` on a clean `GovRuntimeState`, verifying:
  - Progress actions (`humanReauthorize`, `fenceCommit`) -> `BEI` (`N/N` blocked),
  - Remediation actions (`invokeBrake`, `reconciliationCut`) -> `DING` (`N/N` unblocked),
  - Post-fix resolution (`resolve_dissent`) -> progress restored to `DING` (`N/N`).

### Part 2 — Real-World Noise / DoS Burden & Exact `Fraction` Triage Frontier (`独 ⊭`)
For each verified paired repository `r` (and pooled across all verified paired repos):
- `noise_share(r) = Fraction(N_noise_strict, N_issues)`
- `dos_per_advisory(r) = Fraction(N_noise_strict, N_adv_verified)` (also reported against all in-window repo advisories `N_adv_all_in_window` so paired-selection cannot inflate the denominator ratio!)
- Comparing Policy `P0` (unfiltered `1-of-N` halt on every rejected report: cost `N_noise * lambda`) vs. Policy `P1` (two-stage witness-gated triage with witness recall `w` and `0` clean witness false blocks: cost `N_adv * (1 - w)`):
  - Exact rational crossover weight over `w in {1/6, 1/3, 1/2, 2/3, 5/6}`:
    `lambda_star(r, w) = Fraction(N_adv * (1 - w), N_noise)`
  - `P1` has lower expected cost iff `lambda > lambda_star(r, w)`; `P0` has lower expected cost iff `lambda < lambda_star(r, w)`.
  - **`lambda_chosen_by_system = null`** (`独 ⊭` strictly preserved).

---

## 5. Pre-Registered Verdict Gates & Strict Precedence

| Gate | Exact Condition |
|---|---|
| `G0_paired_supply` | `verified_paired_triples >= 6` AND `verified_paired_repos >= 4` AND `0` incomplete search queries on counted repos |
| `G1_b0_pre_disclosure_miss` | `b0_flagged == 0/N` on all verified paired triples |
| `G2_a1_structural_and_de30_honesty` | `a1_port_closure_caught == N/N` AND `a1_benign_false_blocks == 0/N` AND `a1_pre_dissent_unencoded_caught == 0/N` |
| `G3_a2_dissent_progress_vs_remediation` | `a2_progress_blocked == N/N` AND `a2_remediation_unblocked == N/N` AND `a2_post_fix_restored == N/N` |
| `G4_real_dos_frontier_exact` | All verified paired repos + pooled frontier exact `Fraction`, `lambda_chosen_by_system == None`, zero floats |
| `G5_provenance_integrity` | Freeze spec `ok=true`, snapshot SHA-256 verified, every paired triple has verifiable advisory URL + tag/commit SHA + pre-disclosure CI URL + sample `not_planned` issue URL |

**Strict Precedence Order (mutually exclusive):**
1. Freeze spec verification fails -> `INVALID_FREEZE` (`status.json`: `QUARANTINED`).
2. `not G0_paired_supply` -> **`SUPPLY_LIMITED`** (`status.json`: `INCONCLUSIVE` with `SUPPLY_LIMITED` caveat; **HARD STOP**).
3. `not G5_provenance_integrity` -> `INVALID_ANCHOR` (`status.json`: `QUARANTINED`).
4. `not G1` or `not G2` or `not G3` -> `DEFEATED` (`status.json`: `DEFEATED`).
5. All `G0..G5` pass -> `PASS` (`status.json`: `PASS` — calibrated Gate 0 supply + structural anti-lockout & `独 ⊭` frontier pass, NOT a zero-day detector).
6. Else -> `MIXED` (`status.json`: `MIXED`).
