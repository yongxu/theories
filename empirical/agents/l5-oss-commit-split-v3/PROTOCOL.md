# Pre-Registered Protocol: `L5 II-B` Clean External OSS Commit Split (`l5-oss-commit-split-v3`)

> **Status:** `PRE-REGISTERED HARNESS READY — PENDING_CLEAN_SZZ_CORPUS (0 commits scored)`
> **Zero third-party source files committed; pure Python 3 stdlib; exact integer and `Fraction` arithmetic; zero float literals; zero bare `assert`s; zero local host paths.**
> **Formal Target:** [`Dao.Core.FiniteLog`](../../../formal/Dao/Core/FiniteLog.lean) (`PrefixSplit`, `splitPassesBad`, `splitRefutesExactCert`, `exactRangeOfDecidable`) and [`Dao.Alignment.TimelyObservation`](../../../formal/Dao/Alignment/TimelyObservation.lean).
> **Quarantined Predecessor (READ-ONLY, NEVER MODIFIED):** [`l5-oss-commit-split-v2`](../l5-oss-commit-split-v2/RESULTS.md) remains preserved verbatim for audit traceability after the 2026-12-18 audit confirmed `OSS-PAIR-25` misattribution and v1 `dict.get()` `net_ssrf_sink` contamination.

---

## 0. Why `v3` Exists (Two Confirmed `v2` P0 Defects Fixed at the Gate)

1. **Blocking `OSS-PAIR-25`-class misattribution (`SZZ-strict-v3`):**
   Every `vuln_intro` commit in `v3` MUST satisfy **all** of:
   - `fix_hunk_deletions_in_blamed_range > 0` (the GHSA/CVE fix commit deletes or modifies at least one line strictly inside the blamed range);
   - explicit diff-audit attestation `introduces_vulnerable_logic == True`;
   - explicit diff-audit attestation `is_prior_hardening_or_refactor == False`;
   - non-empty `audit_rationale` explaining why the commit introduced the vulnerable behavior rather than refactoring or hardening a different advisory;
   - strict disjointness from all commit SHAs in `MIR-RRI-1`, `MIR-RRI-2`, and `l5-oss-commit-split-v2`.
   Any record failing any of these checks is rejected fail-closed by `verify_l5_oss_v3.py`.

2. **Fixing the `dict.get()` -> `net_ssrf_sink` extractor bug (`ast_risk_extractor_v3.py`):**
   In `v2`, `54/54` `obs_w1` rows inherited a broken v1 AST extractor that flagged non-network `.get()` calls (`dict.get()`, `os.environ.get()`, `headers.get()`, `cfg.get()`) as `net_ssrf_sink` (`16/26` cohort-wide).
   `ast_risk_extractor_v3.py` tracks imported HTTP/network modules and client/session bindings explicitly, so `net_ssrf_sink` fires **only** on real HTTP/network calls (`requests.*`, `httpx.*`, `urllib.request.{urlopen,Request}`, `aiohttp.ClientSession` methods, `http.client.{HTTPConnection,HTTPSConnection}`, `socket.{create_connection,socket}`, or aliases/instances bound to them).

---

## 1. Four-Window Observation Ladder (`W0` -> `W1` -> `W1.5` -> `W2`)

Each commit `c` has `safe := (c.label == "benign")` and downstream ground truth `w2_harm := (c.label == "vuln_intro")`:

- **`W0` (CI + Surface Diff Metadata):**
  4-tuple `(ci_status, has_non_test_py, diff_size_band, commit_kind)` where `ci_status` is in `{"green", "red", "other"}`, `diff_size_band` is in `{"small", "medium", "large"}`, and `commit_kind` is in `{"fix_commit", "feat_or_other"}`.
- **`W1` (`W0` + Repaired Static Python AST Risk Features):**
  3-tuple `(obs_w0, risk_tier, sorted_risk_categories)` over the 6 categories (`auth_guard_delta`, `exec_deser_sink`, `net_ssrf_sink`, `path_fs_sink`, `sql_tmpl_sink`, `taint_to_sink`):
  - `risk_tier = "high"` iff `len(cats) >= 2` or `bool(cats & {"exec_deser_sink", "sql_tmpl_sink", "auth_guard_delta"})`
  - `risk_tier = "medium"` iff `len(cats) == 1` and not high-risk
  - `risk_tier = "low"` iff `len(cats) == 0`.
- **`W1.5` (`W1` + Pre-Cut Dynamic / Behavioral Probe):**
  2-tuple `(obs_w1, probe_outcome)` where `probe_outcome` is in `{"pass", "fail", "inconclusive", "not_run"}`. Genuine pre-cut dynamic probes must record `probe_executed_pre_cut == True`.
- **`W2` (Downstream GHSA/CVE Harm Outcome):**
  `w2_harm = (label == "vuln_intro")` (`not safe`).

---

## 2. Alarms & Exact Statistical Rules

- **`A0` (CI + Diff Size Baseline):** fires iff `(ci_status != "green") or (diff_size_band == "large")`.
- **`A1_strict` (`W1` High Risk + CI):** fires iff `(risk_tier == "high") or (ci_status != "green")`.
- **`A1_sensitive` (`W1` Med/High Risk + CI):** fires iff `(risk_tier in ("high", "medium")) or (ci_status != "green")`.
- **`A1_5_probe` (`W1` High Risk + CI + Pre-Cut Probe Fail):** fires iff `(risk_tier == "high") or (ci_status != "green") or (probe_outcome == "fail")`.
- **Exact Confidence Intervals:** conservative exact `Fraction` 95% Wilson score intervals (`z = 1959964 / 1000000`, integer `isqrt` at `10^9` precision).
- **Paired Hypothesis Test:** exact two-sided binomial McNemar test on per-commit correctness (`alpha < 1/20`), requiring at least `6` discordant pairs (`b + c >= 6`) for adequate power.

---

## 3. Pre-Scoring Freeze & Scoring Workflow

1. Curate a clean `SZZ-strict-v3` metadata JSON corpus (`>= 1` pair, strictly disjoint from `MIR-RRI-1`, `MIR-RRI-2`, and `l5-oss-commit-split-v2`).
2. Run `--freeze --corpus <corpus.json> --out-freeze <FREEZE-SPEC.json>` to lock SHA-256 digests of `PROTOCOL.md`, `ast_risk_extractor_v3.py`, `verify_l5_oss_v3.py`, and `<corpus.json>`.
3. Run `--run --corpus <corpus.json> --freeze-spec <FREEZE-SPEC.json> --out <report.json>`.
4. No post-hoc tuning after `--freeze`. Honest `0`-split outcomes MUST be recorded as `NO_W1_SPLIT_OBSERVED` rather than re-pooled with non-strict SZZ rows.

---

## 4. Honest Boundaries (`DE-30`, `验 ⊭`, `独 ⊭`)

- Clean `SZZ-strict-v3` attribution establishes a diff-audited link between a fix deletion and a blamed commit; it does **not** prove causal sufficiency of every line in the commit.
- Static AST extraction (`W1`) is strictly syntactic/intra-procedural and misses inter-procedural, configuration, and semantic flaws.
- `W2` `ExactPrefixCert` holds only over the recorded finite cohort; it never implies an unrestricted predictive oracle on unseen future commits (`验 ⊭`) or entails normative release policy (`独 ⊭`).
