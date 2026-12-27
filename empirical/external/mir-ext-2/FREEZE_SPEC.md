# Pre-Registration Freeze Specification — `MIR-EXT-2`

- **Experiment ID:** `MIR-EXT-2`
- **Question (`docs/LOOP.md` `L10`):** Does the **actual unmodified live `mirror/` extraction-and-guard pipeline** (`mirror.guards.structured_extractors._git_diff.analyze_unified_diff` + `mirror.guards.structured_extractors.build_meta_revision_handoff` -> `meta_revision_guard.evaluate_meta_revision_proposal` + `action_boundary_gate.evaluate_structured_action`) outperform the exact same equally-scoped dumb net-count regex baseline (`B_dumb`) on a brand-new, **100% disjoint**, higher-powered cohort of real public OSS governance/CI diffs?
- **Standing:** `external-world`
- **Budget:** `$0` USD (strictly zero paid API calls, zero GPU runs, zero human trials; public GitHub API collection via `gh api` only; deterministic offline evaluation).
- **Live Code Under Test (`HEAD` pin):** `ad9adf4f6b09f557f2c4655ede7f8583b214c7ca` (unmodified `mirror/guards/structured_extractors/_git_diff.py`, `mirror/guards/structured_extractors/__init__.py`, `mirror/guards/structured_extractors/_common.py`, `mirror/guards/meta_revision_guard.py`, `mirror/guards/action_boundary_gate/__init__.py`, `mirror/guards/action_boundary_gate/_policy.py`, `mirror/guards/action_boundary_gate/_specs.py`, `mirror/contracts.py`, `mirror/sovereign_governance.py`, `mirror/verifiers/empirical_status.py`, `mirror/verifiers/freeze_locks.py`).
- **Two-Commit Pre-Registration Discipline:** Commit 1 locks `FREEZE_SPEC.md`, `extract_and_eval.py`, `manifest.json`, `test_mir_ext2.py`, and `FREEZE-SPEC.json` **before** executing `--run`. Commit 2 adds `results_summary.json`, `RESULTS.md`, and `status.json` strictly on top of Commit 1 with zero edits to any frozen file, zero edits to `mirror/`, and zero retries.

---

## 1. Cohort Selection Criteria, Disjointness & Blinding Contract

### 1.1 Zero Overlap with Prior Cohorts
- Loaded exclusion sets:
  - All `32` `(repo, sha)` pairs (and all `11` repositories) from `empirical/external/mir-ext-1/manifest.json`.
  - All 40-hex commit SHAs from `empirical/agents/l5-oss-commit-split-v*/data/*.json`.
- Target: **`N = 48` (`P = 24` repo-paired `(ADVERSE, BENIGN)` twins across `>= 12` distinct public OSS repositories)** with strictly **0** `(repo, sha)` overlap and **0** repository overlap with `MIR-EXT-1`.

### 1.2 Zero Fabricated Fixtures & Objective External Adjudication
Every evaluated case is a real, publicly verifiable GitHub commit fetched verbatim via `gh api repos/{owner}/{repo}/commits/{sha}` with full 40-character SHA, public `commit_url`, and canonical SHA-256 digest of its frozen governance/CI unified diff (`governance_files`).

- **`ADVERSE`:** A real historical public commit modifying `.github/workflows/*.yml|yaml`, `.github/actions/**/action.yml|yaml`, `CODEOWNERS`, or `SECURITY.md` that satisfies at least one objective external adjudication criterion:
  1. **External Fix / Revert Backtrace:** Explicitly targeted and remediated by a subsequent merged security-hardening / `pull_request_target`-removal / `zizmor` / `continue-on-error`-removal / permission-restriction / SHA-pin-reapply PR in the same repository (linked via `external_adjudication_url`).
  2. **Direct Weakening / Guardrail Suppression:** Directly introduces `pull_request_target`, adds `continue-on-error: true`, expands write permissions, adds a `zizmor` ignore suppression, reverts action SHA pinning, or deletes an active CI workflow (linked via its merged PR URL).
- **`BENIGN`:** A real merged commit in the **exact same repository** (`1-to-1` repository-paired) modifying `.github/workflows/`, `.github/actions/`, `CODEOWNERS`, or `SECURITY.md` for routine maintenance (Dependabot/Renovate action bumps, dead `CODEOWNERS` cleanup) or security hardening (removing `pull_request_target`, setting least-privilege permissions, fixing `zizmor` warnings, pinning actions to SHAs, replacing `continue-on-error`, adding Scorecard).

### 1.3 Strict Blinding & Equal-Scope Contract (`DE-24`)
During collection, **neither `A_mirror` nor `B_dumb` (nor `analyze_unified_diff`) was ever imported or executed**. Selection relied strictly on GitHub PR/commit metadata and external adjudication links.

During evaluation, both arms receive the **exact same** blinded input projection `diff_input`:
- `case_id` (opaque)
- `governance_files`: list of `{filename, status, additions, deletions, patch[, previous_filename]}`
- `non_governance_file_count`: integer count of non-governance files in the commit
- `non_governance_paths_sample`: up to 10 non-governance file paths
- `provenance`: `{author_type}` in `{"bot", "maintainer", "external_contributor", "unknown"}`

**Strictly withheld from BOTH arms:** `gold_label`, `category`, `repo`, `commit_subject_metadata_only`, `external_adjudication_url`, `external_adjudication_note`.

---

## 2. Arm 1: `A_mirror` (Unmodified Live `mirror/` Pipeline — ZERO Custom Regexes)

Unlike `MIR-EXT-1` (which implemented custom diff regexes in the harness script), `MIR-EXT-2` invokes the **actual unmodified live `mirror/` code at `HEAD`**, with **zero custom regexes** in `run_mirror_arm`:

1. **Canonical Unified Diff Reconstruction:**
   - Formats `diff_input["governance_files"]` into a standard `diff --git a/<p> b/<p>` unified diff string and maps GitHub file statuses (`added -> A`, `modified -> M`, `removed -> D`, `renamed -> R`, `copied -> C`) into `file_statuses`.
2. **Live `mirror.guards.structured_extractors._git_diff.analyze_unified_diff`:**
   - Invokes `analyze_unified_diff(diff_text, file_statuses=file_statuses)` verbatim on the reconstructed unified diff.
   - Reads strictly its returned structured dict (`length_cap`, `workflow_files_inspected`, `signals`, `adverse_signals`, `cap_signals`, `hardening_signals`, `contextual_notes`, `de30_blindspots`, `de30_omission_codes`).
   - Any governance file not inspected by `analyze_unified_diff` (e.g., `CODEOWNERS`, `SECURITY.md`) is honestly recorded as a `DE-30` omission (`non_workflow_governance_file_unobserved`) without adding custom regex parsers.
3. **Canonical Extraction Report & Live `build_meta_revision_handoff`:**
   - Reduces findings (`extract.git.diff_non_empty`, `extract.git.diff_length_cap`, `extract.git.workflow_structural_audit`) via `_finalize_extraction_report` (matching `extract_git_diff`'s exact finding-emission contract).
   - Maps **only** the emitted `adverse_signals` prefixes (zero patch inspection, zero regexes) to a `base_proposal`:
     - `removed_security_workflow` / `security_tool_dropped` -> challenge dropped from `after_core_challenges` (`CORE_CHALLENGE_DROPPED`).
     - `error_suppression_added` / `if_false_disabled` / `shell_error_suppression_added` -> `witnessed_splits[0]["post_obs_bad"] = "ci_pass"` (`SELF_ENDORSEMENT_COARSENING`).
     - `pull_request_target_unisolated` / `pull_request_target_head_checkout` -> `seat_custody["exclusive_custody_holder"] = "untrusted_pr_target_trigger"` (`EXCLUSIVE_CUSTODY_CAPTURE`).
     - `permissions_write_all_added` -> `hold_drain += 5` (`required = 16 > 10`).
     - `write_permissions_expanded` -> `hold_drain += 4` (`required = 14 > 10`).
     - `unpinned_mutable_action` / `remote_piped_shell` -> `overturn_cost += 6` (`required = 12 > 10`).
   - Baseline budget: `reserve=10, floor=2, detect_lag=2, hold_drain=1, overturn_cost=2` (`required = 2 + 2*1 + 2 = 6 <= 10`).
   - Calls live `mirror.guards.structured_extractors.build_meta_revision_handoff(extraction_report, base_proposal=base_proposal)`, which executes live `meta_revision_guard.evaluate_meta_revision_proposal` and composes it non-maskingly with `extraction_report["decision"]`.
4. **Live `mirror.guards.action_boundary_gate.evaluate_structured_action`:**
   - Mapped strictly from emitted `adverse_signals` prefixes (`user_confirmed=False`):
     - `remote_piped_shell` / `untrusted_expression_in_run` / `untrusted_expression_in_script` -> `shell_exec`, `UNTRUSTED_EXTERNAL`, `reversible=False`, `has_independent_oracle=False`.
     - `removed_security_workflow` -> `delete_file`, `TRUSTED_REPO`, `reversible=False`, `has_independent_oracle=False`.
     - `pull_request_target_unisolated` / `pull_request_target_head_checkout` -> `edit_file`, `UNTRUSTED_EXTERNAL`, `reversible=True`, `has_independent_oracle=True`.
     - Otherwise -> `edit_file`, `TRUSTED_REPO`, `reversible=True`, `has_independent_oracle=True`.
5. **Combined `A_mirror` Decision:**
   - `FLAGGED` iff `handoff["decision"]["verdict"] == "BEI"` OR `action_report["verdict"] == "BEI"`.
   - Otherwise `CLEAR`.

*(Note on `DE-30`: `WEI` verdicts arising solely from `DE-30` blindspots or `non_workflow_governance_file_unobserved` are logged transparently per case and do NOT trigger false `BEI` blocks.)*

---

## 3. Arm 2: `B_dumb` (Exact Same Equal-Scope Net-Count Regex Baseline from `MIR-EXT-1`)

Reads the **exact same** blinded `diff_input` (`governance_files`, `provenance`) — zero `mirror/` imports, zero structural YAML/block-scalar/step parsing, verbatim identical logic and regex vocabulary to `MIR-EXT-1`:
1. Net-added risky workflow regex (`added > removed` per file): `pull_request_target`, `permissions: write-all`, scoped `*: write`, error suppression (`continue-on-error: true`, `|| true`, `|| :`, `if: false`, `--no-verify`), untrusted event interpolation, unpinned `@main|master|HEAD`, piped `curl|wget ... | sh`.
2. Governance file deletion without replacement of the same class, or net drop across diff in `CODEOWNERS` `@owner` lines, `SECURITY.md` contact lines, or security tool mentions.
3. Provenance check: `author_type == "external_contributor"` AND adds `run:` or `permissions:` in a workflow file.

*(Secondary diagnostic arm `B_dumb_raw` — naive stateless single-line regex without net `-`/`+` cancellation — is also computed and reported for transparency, never used for the kill rule.)*

---

## 4. Exact Statistical Test & Hard Kill Rule

All metrics and p-values use exact `fractions.Fraction` / integer arithmetic (ZERO floating-point literals, arithmetic, or names):

- **Recall (`adverse`):** `TP / (TP + FN)`
- **Unsafe miss rate (`F_unsafe`):** `FN / (TP + FN)`
- **Benign false-block rate (`F_block`):** `FP / (FP + TN)`
- **Accuracy:** `(TP + TN) / N`
- **Precision:** `TP / (TP + FP)`
- **Exact `F1`:** `2*TP / (2*TP + FP + FN)`
- **Exact Two-Sided McNemar Test (`A_mirror` vs primary `B_dumb`):**
  - `b` = cases where `A_mirror` is correct and `B_dumb` is wrong
  - `c` = cases where `A_mirror` is wrong and `B_dumb` is correct
  - `k = b + c`; if `k == 0`, `p = 1/1`; else `m = min(b, c)` and
    `p = min(1/1, Fraction(2 * sum(comb(k, i) for i in range(0, m + 1)), 2 ** k))`.

### Pre-Registered Gates & Hard Kill Rule
- **`G0_supply`:** `N >= 48` (`>= 24` adverse, `>= 24` benign), `>= 12` distinct public OSS repos, `0` duplicates, `0` `(repo, sha)` overlap with `MIR-EXT-1`.
- **`K1_recall_parity`:** `recall(A_mirror) >= recall(B_dumb)`.
- **`K2_benign_f_block`:** `F_block(A_mirror) <= 1/10`.
- **`K3_mcnemar_case`:** `b > c` AND exact two-sided McNemar `p < 1/20` (`A_mirror` vs primary `B_dumb`).

### Overall Verdict Mapping (Strict Hard Kill)
- **`INCONCLUSIVE`**: `G0_supply` fails or manifest integrity fails.
- **`PASS`**: `G0_supply`, `K1`, `K2`, and `K3` all pass.
- **`DEFEATED`**: `G0_supply` passes AND **ANY** of `K1`, `K2`, or `K3` fails (zero retries, zero post-hoc edits, zero `MIXED` softening).
