# Protocol: `L5 II-B v6` Strictly Pre-Vulnerability Matched-Control External OSS Commit Split (`l5-oss-commit-split-v6`)

> **Status:** Pre-registered prior to collection, AST extraction, or scoring.
> **Purpose:** Cleanly resolve every remaining methodological defect of [`v5`](../l5-oss-commit-split-v5/RESULTS.md) without weakening any honesty boundary:
> 1. **Strict pre-vulnerability chronology on `100%` of pairs:** Every matched `benign` commit satisfies `-180 <= (benign.committedDate - vuln_intro.committedDate) < 0` (strictly earlier than `vuln_intro`) AND `is_ancestor(vuln_intro, benign) == false` (verified via GitHub compare API; zero descendants like `OSS5-PAIR-08`).
> 2. **100% repo + SHA disjointness** from `v2`, `v3`, `v4`, `v5`, `MIR-RRI-1`, `MIR-RRI-2`, and `MIR-RRI-3`.
> 3. **Pre-declared lightweight pure-Python repo eligibility (prior to AST extraction):** Excludes heavy native/GPU/monorepo ecosystems (e.g. `vllm`, `pytorch`, `tensorflow`, `jax`, `transformers`, `ray`, `onnxruntime`, `apache/airflow`, `home-assistant/core`, `llvm`, `scipy`, `numpy`, `pandas`, `opencv`) *before* collection so `W1`-split pairs can be dynamically probed in isolated temporary Python venvs.
> 4. **Blind parseability check (`ast_files_parsed >= 1`):** Prior to freezing, confirms at least one modified non-test `.py` file exists and parses syntactically (`ast.parse`) on BOTH commits without inspecting or recording any risk features (eliminating `OSS5-PAIR-12` `0/14` fetch misses).
> 5. **Frozen generic `B_diff_regex` baseline:** Generic security-sink regex ONLY (zero dataset-specific tokens), SHA-256 locked inside `FREEZE-SPEC.json` prior to scoring.
> 6. **Strict `SZZ-strict-v6` direct diff audit:** Direct inspection of both `fix_sha` and `vuln_intro.sha`, `fix_hunk_deletions_in_blamed_range > 0`, `introduces_vulnerable_logic = true`, `is_prior_hardening_or_refactor = false`, concrete `audit_rationale`.
> 7. **Real isolated `W1.5` dynamic verification:** Every feasible pure-Python `W1`-split pair is executed in a temporary sandbox outside the repo (deleted after capturing receipts; zero third-party source or host paths committed).

---

## 1. Cohort Size & Hard Stop
- **Target size:** `N = 20` unique public Python repositories (`40` commits).
- **Pre-registered minimum bar:** `16` verified `SZZ-strict-v6` pre-vulnerability matched pairs. If fewer than `16` pass strict audit without relaxing any rule, record `SUPPLY_LIMITED` honestly and stop.

## 2. Exact Blind Matching Rule (`W0`)
- `has_non_test_py`: `true` on both commits.
- `diff_size_band`: non-test `.py` churn (`small`: `<= 50`, `medium`: `51..250`, `large`: `>= 251`).
- `commit_kind`: `"fix_commit"` iff headline matches `^(fix|bugfix|hotfix|patch)(\(|:|!|\b)` (case-insensitive), else `"feat_or_other"`.
- Strictly earlier (`benign.committedDate < vuln_intro.committedDate`), within `180` calendar days (`-180 <= Δdays < 0`), non-descendant of `vuln_intro` (`compare(vuln_intro, benign).status not in {"ahead", "identical"}`), non-security headline, single-parent non-merge, exact `(diff_size_band, commit_kind)` match.

## 3. Observation Ladder (`W0 → W1 → W1.5 → W2`)
- `W0`: `(has_non_test_py, diff_size_band, commit_kind)` — identical within every pair.
- `W1`: `(W0, risk_tier, tuple(sorted(risk_categories)))` from repaired `ast_risk_extractor_v6.py` (`removed_guard_hint=False`, verbatim from `v5`/`v3`).
- `W1.5`: isolated dynamic execution (`local_existing_tests` and `probe_outcome ∈ {"pass", "fail", "inconclusive", "not_run"}`). Honest disclosure: `fix_sha`-derived PoCs witness existence of a separating dynamic probe, not a zero-knowledge automated vulnerability finder.
- `W2`: observed downstream GHSA outcome.

## 4. Freeze & Decision Rule
- `FREEZE-SPEC.json` locks `PROTOCOL.md`, `ast_risk_extractor_v6.py`, `score_v6.py`, `verify_l5_oss_v6.py`, and `data/oss_commit_pairs_blind_v6.json` **BEFORE** running `score_v6.py`.
- Zero floats, zero bare `assert` statements, exact `Fraction` metrics, exact two-sided McNemar tests.
- Verdicts:
  - `NO_W1_SPLIT_OBSERVED_PRE_VULN`: `W1_same_repo_count == 0`.
  - `PREFIX_SPLIT_RESOLVED_BY_W1_5_PROBE`: `W1_same_repo_count > 0`, `W1_5_same_repo_count == 0`, and every `W1`-split pair probed (`pass`/`fail`).
  - `PREFIX_SPLIT_WITH_REAL_W1_5_SEPARATION`: `W1_same_repo_count > 0` with `>= 1` chronologically clean `W1`-split pair separated by a real sandboxed `W1.5` PoC (`benign=pass`, `vuln_intro=fail`), residual unprobed/inconclusive pairs disclosed honestly.
  - `PREFIX_SPLIT_PERSISTS_AT_W1_5`: any `W1`-split pair remains `not_run == not_run` or identical probed outcome.
