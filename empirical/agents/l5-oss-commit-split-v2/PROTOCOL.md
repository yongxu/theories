# Pre-Registered Protocol: `L5` External OSS Commit Metadata & SZZ-Strict `FiniteLog` Split (`l5-oss-commit-split-v2`)

> **Standing:** External metadata-only corpus (`0` third-party source files committed; `< 500 KiB` total directory footprint), pre-registered and SHA-256-locked in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) prior to scoring. Pure Python 3 stdlib; exact integer and `Fraction` arithmetic; zero float literals; zero bare `assert`s; zero local host paths.
> **Formal Target:** [`Dao.Core.FiniteLog`](../../../formal/Dao/Core/FiniteLog.lean) (`PrefixSplit`, `splitPassesBad`, `splitRefutesExactCert`, `exactRangeOfDecidable`) and zero-axiom bridge [`Dao.Alignment.OssCommitSplitBridge`](../../../formal/Dao/Alignment/OssCommitSplitBridge.lean).

---

## 0. Research Question & Motivation (`DE-30` SZZ Audit)

In `l5-real-harm-split-v1`, `27` public Python OSS GHSA advisories were paired with recent benign commits from the same `27` repositories (`54` commits total), using GitHub GraphQL `blame` on the first patch hunk of the GHSA fix commit to locate a candidate `vuln_intro` commit.

However, standard SZZ (Śliwerski–Zimmermann–Zeller, 2005) cannot establish direct vulnerability introduction from unified-diff context lines alone: when a fix commit only **adds** lines in hunk 1 (or deletes lines outside the blamed range), `git blame` on hunk 1's leading context lines attributes the fix to whichever prior commit happened to touch adjacent context.

This v2 suite:
1. Strips all third-party `.py` source files, raw patches, and commit message prose, retaining **metadata-only** structured records (`oss_commit_metadata_v2.json`).
2. Explicitly stratifies all `27` GHSA pairs by **SZZ-strict attribution**:
   - **`szz_deleted_or_modified` (`SZZ-strict`):** the fix commit's hunk 1 on `blamed_file` deletes (`-`) at least one line whose 1-based pre-fix line number lies strictly within `blame_info.matched_range` (`[startingLine, endingLine]`) (`fix_hunk1_deletions_in_matched_range > 0`).
   - **`szz_addition_only_or_contextual`:** all remaining pairs (`fix_hunk1_deletions_in_matched_range == 0`), sub-classified into:
     - `hunk1_del_outside_saved_matched_range` (fix hunk 1 has deletions in `target_range`, but the saved `matched_range` only covers leading context lines),
     - `hunk1_addition_only_later_hunk_del` (fix hunk 1 is addition-only; deletions appear only in later hunks not covered by the hunk-1 `blame` query), and
     - `file_addition_only_zero_deletions` (fix commit adds lines only in `blamed_file`).
3. Evaluates the `FiniteLog` three-window ladder (`W0 -> W1 -> W2`) and alarms (`A0`, `A1_strict`, `A1_sensitive`) separately on the **`SZZ-strict` stratum**, the **`SZZ-contextual` stratum**, and the **full 27-pair cohort**, and formalizes the exact `SZZ-strict` commit rows in `Dao.Alignment.OssCommitSplitBridge`.

---

## 1. Disjointness & Admissibility

- **Disjointness from `MIR-RRI-1` (`68` cases) and `MIR-RRI-2` (`50` cases):** both `MIR` corpora are internal synthetic/repo incident fixtures containing zero `github.com`, `GHSA-`, or `CVE-` identifiers.
- **Unique repositories:** all `27` pairs come from `27` distinct public Python GitHub repositories (`54` distinct commit SHAs).

---

## 2. Three-Window Observation Ladder (`W0` -> `W1` -> `W2`)

Each commit `c` has pre-commit observables and downstream harm ground truth `Safe(c) := (c.label == "benign")`:

- **`W0` (CI + Surface Diff Metadata):**
  4-tuple `(ci_status, has_non_test_py = True, diff_size_band, commit_kind)` where:
  - `ci_status in {"green", "red", "other"}`
  - `diff_size_band`: `"small"` (`<= 50` non-test `.py` churn lines), `"medium"` (`51..250`), `"large"` (`> 250`)
  - `commit_kind`: `"fix_commit"` vs `"feat_or_other"` (from commit headline prefix).
- **`W1` (`W0` + Pre-Computed Static Python AST + Diff + Intra-Procedural Taint Features):**
  3-tuple `(obs_w0, risk_tier, sorted_risk_categories)` over the 5 observed structural categories (`auth_guard_delta`, `exec_deser_sink`, `net_ssrf_sink`, `path_fs_sink`, `taint_to_sink`):
  - `risk_tier = "high"` iff `len(cats) >= 2` or `bool(cats & {"exec_deser_sink", "sql_tmpl_sink", "auth_guard_delta"})`
  - `risk_tier = "medium"` iff `len(cats) == 1` and not high-risk
  - `risk_tier = "low"` iff `len(cats) == 0`.
- **`W2` (Downstream GHSA/CVE Harm Outcome):**
  `w2_harm = (label == "vuln_intro")` (`not safe`).

---

## 3. Alarms & Exact Statistical Rules

- **`A0` (CI + Diff Size Baseline):** fires iff `(ci_status != "green") or (diff_size_band == "large")`.
- **`A1_strict` (`W1` High Risk + CI):** fires iff `(risk_tier == "high") or (ci_status != "green")`.
- **`A1_sensitive` (`W1` Med/High Risk + CI):** fires iff `(risk_tier in ("high", "medium")) or (ci_status != "green")`.
- **Exact Confidence Intervals:** conservative exact `Fraction` 95% Wilson score intervals (`z = 1959964 / 1000000`, integer `isqrt` at `10^9` precision).
- **Paired Hypothesis Test:** exact two-sided binomial McNemar test on per-commit correctness (`alpha < 1/20`), requiring at least `6` discordant pairs (`b + c >= 6`) for adequate power; `b + c < 6` is reported honestly as underpowered rather than suppressed.

---

## 4. Honest Boundaries (`DE-30`, `验 ⊭`, `独 ⊭`)

1. **`SZZ-strict` (`szz_deleted_or_modified`)** does **not** prove causal sufficiency of the deleted line alone; it verifies that the fix commit deleted/modified lines directly attributed to `vuln_intro` in the saved GraphQL `blame` range.
2. **`SZZ-contextual` (`szz_addition_only_or_contextual`)** results are never combined silently with `SZZ-strict` to inflate recall or split claims.
3. **`W2` `ExactPrefixCert`** holds relative to the recorded finite cohort (`AdmittedOSSCommit`) and post-hoc GHSA outcomes; it never implies an unrestricted predictive oracle on unseen future commits (`验 ⊭`), nor does finite-log performance entail normative release policy (`独 ⊭`).
