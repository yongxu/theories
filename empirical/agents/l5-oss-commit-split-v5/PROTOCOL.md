# Protocol: `L5 II-B v5` Matched-Control External OSS Commit Split (`l5-oss-commit-split-v5`)

> **Status:** Pre-registered prior to AST extraction or scoring.
> **Purpose:** Cleanly close `L5 II-B` (external-world Python OSS CVE-introducing commits vs matched benign commits) by fixing all three predecessor defects simultaneously:
> 1. **`v2` (quarantined):** eliminates `OSS-PAIR-25` misattribution (via strict direct diff audit on both `fix_sha` and `vuln_intro.sha`) and eliminates the `dict.get()` `net_ssrf_sink` false-positive defect (via repaired `ast_risk_extractor_v5.py`, verbatim from `ast_risk_extractor_v3.py`).
> 2. **`v3` (`NO_W1_SPLIT_OBSERVED`):** eliminates age, diff-size, and CI-missingness confounds via **same-repo `±90`-day matched-control pairing** on `(diff_size_band, commit_kind)`.
> 3. **`v4` (`SUPPLY_LIMITED`):** drops ephemeral GitHub Actions `ci_status` from the `W0` matching key (avoiding the 2024–2025 CI-expiration cliff while still logging `ci_status` transparently as descriptive metadata), and executes **real local sandboxed tests + minimal PoC probes (`W1.5`)** on feasible pure-Python `W1`-split witnesses.

---

## 1. Corpus Disjointness & Target Size

- **100% disjoint** at both commit-SHA and repository level from:
  - `empirical/agents/l5-oss-commit-split-v2/data/oss_commit_metadata_v2.json`
  - `empirical/agents/l5-oss-commit-split-v3/data/oss_commit_metadata_v3.json`
  - `empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json`
  - `empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json`
- **Seeding rule:** The `5` already diff-audited **unscored** pairs from `l5-oss-commit-split-v4/supply_audit.json` (`ast_scoring_executed = false`, `w1_5_executed = false`) may be included after re-verifying their `±90`-day matched `W0` metadata.
- **Target size:** `N = 20` unique public Python repositories (`40` commits); pre-registered minimum bar `16` pairs.

---

## 2. Strict `SZZ-strict-v5` Direct Diff Audit (`OSS-PAIR-25` Gate)

Every accepted pair MUST satisfy ALL of:
1. Public reviewed `pip` GHSA fixing a real security vulnerability in a single-parent non-merge `fix_sha` with deletions in non-test `.py` files.
2. Direct diff inspection of **both** `fix_sha` and `vuln_intro.sha` (never trusting naive `git blame` blindly).
3. `fix_hunk_deletions_in_blamed_range > 0`, `introduces_vulnerable_logic = true`, `is_prior_hardening_or_refactor = false`.
4. Explicit `audit_rationale` (`>= 12` chars) citing concrete file/function/line evidence.
5. Every rejected candidate (prior hardening, refactor, version bump, unrelated hunk, etc.) is logged transparently in `rejected_candidates`.

---

## 3. Blind Matched-Control `W0` Pairing (Before Any AST Inspection)

- **`has_non_test_py`**: `true` for every commit (non-test `.py` excludes `test`/`tests`/`testing` directories, `conftest.py`, `test_*.py`, `*_test.py`).
- **`diff_size_band`**: non-test `.py` churn (`additions + deletions`):
  - `small`: `<= 50`
  - `medium`: `51..250`
  - `large`: `>= 251`
- **`commit_kind`**: `"fix_commit"` iff headline matches `^(fix|bugfix|hotfix|patch)(\(|:|!|\b)` (case-insensitive), else `"feat_or_other"`.
- **Matching rule (blind to AST and probe outcomes):** For each `vuln_intro`, select the nearest in calendar days (`|Δdays| <= 90`) single-parent non-merge commit in the **exact same repository** that:
  1. is disjoint from `fix_sha`, `vuln_intro.sha`, all forbidden SHAs, and previously selected SHAs;
  2. modifies `>= 1` non-test `.py` file;
  3. has a headline not matching security-fix keywords (`cve|ghsa|security|vuln|vulnerability|xss|ssrf|sqli|csrf|rce|dos|redos|traversal|injection|bypass|overflow|smuggl|crlf|deserializ`, case-insensitive);
  4. matches **exact `diff_size_band`** and **exact `commit_kind`**.
- **Descriptive `ci_status`:** GitHub check-runs/statuses are recorded honestly as `"green"`, `"red"`, or `"other"` for descriptive transparency ONLY; they are NOT part of `W0` matching.

---

## 4. Observation Ladder (`W0 → W1 → W1.5 → W2`)

- **`W0`**: `(has_non_test_py, diff_size_band, commit_kind)` — identical within every matched pair by construction.
- **`W1`**: `(W0, risk_tier, tuple(sorted(risk_categories)))` from `ast_risk_extractor_v5.py` (`extract_python_ast_risk(source, removed_guard_hint=False)`) run on up to `30` modified/added non-test `.py` files per commit in memory. A transparent `B_diff_regex` baseline is also recorded as diagnostic metadata.
- **`W1.5` (real isolated dynamic verification):** On feasible pure-Python **same-repo `W1`-split pairs** inside a temporary sandbox outside the repository (deleted after recording receipts; zero third-party source committed):
  1. Run pre-existing module unit tests on both `vuln_intro` and `benign` → `local_existing_tests ∈ {"pass", "fail", "not_run"}`.
  2. Run a minimal security regression test / PoC derived from `fix_sha` on both `vuln_intro` and `benign` → `probe_outcome ∈ {"fail", "pass", "inconclusive", "not_run"}` (`fail` on `vuln_intro` and `pass` on `benign` establishes real pre-cut dynamic separation).
  3. Non-selected or non-runnable pairs honestly record `probe_outcome = "not_run"` and `probe_executed_pre_cut = false`.
- **`W2`**: observed downstream GHSA outcome (`vuln_intro` vs `benign`).

---

## 5. Freeze Discipline & Honest Decision Rule

1. **Pre-scoring freeze:** `PROTOCOL.md`, `ast_risk_extractor_v5.py`, `verify_l5_oss_v5.py`, and blind pre-scoring `data/oss_commit_pairs_blind_v5.json` (containing ZERO AST or probe fields) are SHA-256 locked in `FREEZE-SPEC.json` **before** running `score_v5.py`.
2. **Single frozen scoring run:** Exact `Fraction` metrics (no floats, no bare asserts, `python3 -B -O` safe), exact conservative 95% Wilson score intervals, and exact two-sided binomial McNemar tests are computed once without post-hoc threshold tuning.
3. **Verdict labels:**
   - `NO_W1_SPLIT_OBSERVED_MATCHED_CONTROL`: `W1_count == 0`.
   - `PREFIX_SPLIT_RESOLVED_BY_W1_5_PROBE`: `W1_count > 0`, `W1_5_count == 0`, and every `W1` witness pair probed.
   - `PREFIX_SPLIT_WITH_REAL_W1_5_SEPARATION`: `W1_count > 0` with `>= 1` same-repo `W1`-split pair dynamically separated by a real sandboxed `W1.5` PoC (`vuln_intro = fail`, `benign = pass`, and residual unprobed `W1` pairs honestly reported as `not_run`).
   - `PREFIX_SPLIT_PERSISTS_AT_W1_5`: `W1_5_count > 0` (even probed pair stays split).
4. **Zero third-party source code & zero host paths:** Only compact structured metadata, digests, and concise rationales are committed.
