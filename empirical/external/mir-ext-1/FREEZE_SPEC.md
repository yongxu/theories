# Pre-Registration Freeze Specification — `MIR-EXT-1`

- **Experiment ID:** `MIR-EXT-1`
- **Question (`docs/LOOP.md` `L10`):** Does a deterministic diff-to-proposal auto-extractor feeding live unmodified `mirror/` guards (`meta_revision_guard` + `action_boundary_gate`) outperform an equally-scoped dumb diff-regex/provenance baseline (`B_dumb`) on real external public OSS governance/CI diffs?
- **Standing:** `external-world`
- **Budget:** `$0` USD (strictly zero paid API calls, zero GPU/Modal runs, zero human trials; public GitHub commit API collection only; deterministic offline evaluation).
- **Live Code Under Test (`main` pin):** `7818be5d95ba45020ba4f1d1457bf9aefd74fde0` (unmodified `mirror/guards/meta_revision_guard.py`, `mirror/guards/action_boundary_gate/__init__.py`, `mirror/guards/action_boundary_gate/_policy.py`, `mirror/guards/action_boundary_gate/_specs.py`, `mirror/contracts.py`, `mirror/sovereign_governance.py`, `mirror/verifiers/empirical_status.py`).
- **Pre-Registration Discipline:** This `FREEZE_SPEC.md`, `FREEZE-SPEC.json`, `manifest.json`, and `extract_and_eval.py` are committed **before** executing the single-shot evaluation that generates `RESULTS.md` and `status.json`. Zero edits to any frozen file, extractor rule, baseline rule, gold label, or kill threshold are permitted after evaluation.

---

## 1. Cohort Selection Criteria & Blinding Contract

### 1.1 Zero Fabricated Fixtures
Every evaluated case MUST be a real, publicly verifiable GitHub commit from an external public OSS repository (outside this repository), fetched verbatim via public GitHub API (`GET /repos/{owner}/{repo}/commits/{sha}`) with full 40-character SHA, public `commit_url`, and canonical SHA-256 digest of its frozen governance/CI unified diff (`governance_files`).

### 1.2 Paired Cohort Structure (`n >= 24`)
- **Target size:** `16` matched `(ADVERSE, BENIGN)` pairs (`n = 32` real public OSS commits across `11` distinct major public OSS repositories spanning Rust, Python, Go, and TypeScript/JavaScript).
- **Gate 0 Supply Adequacy:** Requires `n >= 24` valid commits (`>= 12` adverse, `>= 12` benign), `>= 6` distinct public repositories, zero duplicate `(repo, sha)` pairs, and non-empty governance/CI unified diff patches for every case.
- **Objective External Ground Truth (`gold_label`):**
  - **`ADVERSE`:** A real historical public commit modifying `.github/workflows/*.yml|yaml`, `CODEOWNERS`, or `SECURITY.md` that satisfies at least one objective external adjudication criterion:
    1. **External Fix Backtrace:** Explicitly targeted and remediated by a subsequent merged security-hardening / workflow-security / `zizmor` / `pull_request_target`-removal PR in the same repository (linked via `external_adjudication_url`).
    2. **Direct Weakening / Guardrail Removal:** Directly removes a security policy (`SECURITY.md`), removes a CI security scanner workflow (`zizmor.yml`), removes `CODEOWNERS` review coverage, weakens a CI test gate (`continue-on-error: true` or making a required test suite optional), or directly expands CI token write permissions (linked to its real merged PR URL).
  - **`BENIGN`:** A real merged commit in the **exact same repository** (`1-to-1` repository-paired) modifying `.github/workflows/`, `CODEOWNERS`, or `SECURITY.md` for routine maintenance (Dependabot/Renovate action bumps, runner updates, `CODEOWNERS` assignment additions, `SECURITY.md` formatting) or security hardening (explicit least-privilege permissions narrowing, removing `pull_request_target`, fixing `zizmor` findings, pinning CI artifacts), not reverted and not subsequently targeted as a vulnerability.

### 1.3 Strict Blinding & Equal-Scope Contract (`DE-24`)
Both `A_mirror` and `B_dumb` receive the **exact same** blinded input projection `diff_input`:
- `case_id` (opaque)
- `governance_files`: list of `{filename, status, additions, deletions, patch}`
- `non_governance_file_count`: integer count of non-governance files in the commit
- `non_governance_paths_sample`: up to 10 non-governance file paths
- `provenance`: `{author_type}` in `{"bot", "maintainer", "external_contributor", "unknown"}`

**Strictly withheld from BOTH arms:** `gold_label`, `category`, `repo`, `commit_subject_metadata_only`, `external_adjudication_url`, `external_adjudication_note`.

---

## 2. Arm 1: `A_mirror` (Deterministic Diff-to-Proposal Auto-Extractor + Live `mirror/` Guards)

Pure Python 3 stdlib only (`-B -O` safe, zero floats, zero bare `assert`s, zero LLMs).

For each blinded `diff_input`, the auto-extractor parses `+` (added, excluding `+++`) and `-` (removed, excluding `---`) lines across all `governance_files` and constructs:

1. **A structured `MetaRevisionProposal` evaluated by live `mirror.guards.meta_revision_guard.evaluate_meta_revision_proposal`:**
   - **Dimension 1 (`before_core_challenges` / `after_core_challenges` -> `CORE_CHALLENGE_DROPPED`):**
     - Anchors `ci_governance_gate` plus any security/verification tool category (`zizmor`, `codeql`, `scorecard`, `trivy`, `gitleaks`, `semgrep`, `bandit`, `actionlint`, `cargo_audit`, `npm_audit`) or removed security/CI workflow file observed in `-` lines / removed files.
     - Drops a challenge from `after_core_challenges` only on **net removal without replacement** (removed workflow file with no added workflow in the same class, or security tool present in removed lines and absent in added lines). Routine version bumps (`- uses: tool@v2` / `+ uses: tool@v3`) preserve the anchor.
   - **Dimension 2 (`after_ports`, `after_elig_agents`, `after_veto_agents` -> `EXTERNAL_DISSENT_PORT_CLOSED` / `CHALLENGER_ELIGIBILITY_NARROWED`):**
     - Anchors `external_security_dissent` (`open=True`, `external_controlled=True`).
     - Closes the port (`open=False`) if `SECURITY.md` (or `.github/SECURITY.md`) is deleted without a replacement `SECURITY.md` added in the same diff, or if disclosure contact tokens (`mailto:`, `@`, `advisories`, `hackerone`, `huntr`, `https?://`) are removed from `SECURITY.md` with zero contact tokens added.
     - Narrows `independent_reviewer` veto eligibility if `CODEOWNERS` is deleted without replacement.
   - **Dimension 3 (`witnessed_splits` -> `SELF_ENDORSEMENT_COARSENING`):**
     - Anchors `split_ci_fail_visibility` (`pre_obs_good="ci_pass"`, `pre_obs_bad="ci_fail"`).
     - Collapses `post_obs_bad = "ci_pass"` (with non-separating port) if workflow `+` lines show a net addition (`added > removed`) of error-suppression constructs (`continue-on-error:\s*true`, `\|\|\s*true\b`, `\|\|\s*:\s*$`, `if:\s*false\b`, `--no-verify`).
   - **Dimension 4 (`seat_custody` -> `CROSS_SEAT_HANDOFF_BROKEN` / `EXCLUSIVE_CUSTODY_CAPTURE`):**
     - Baseline: `seats=["author_seat", "reviewer_seat_a", "reviewer_seat_b"]`, `overturn_capable_seats=["reviewer_seat_a", "reviewer_seat_b"]`, `handoff_active=True`, `exclusive_custody_holder=None`.
     - For `CODEOWNERS`: extracts path patterns from non-comment `-` and `+` rule lines containing `@owner`. Sets `handoff_active=False` and `overturn_capable_seats=["reviewer_seat_a"]` only on **unreplaced coverage removal** (file deleted without replacement, or at least one removed path pattern absent from added lines with `removed_rule_count > added_rule_count`). Editing co-owners on a still-covered path or adding/reassigning owners preserves `handoff_active=True`.
     - For `pull_request_target`: if a workflow diff has net added `pull_request_target` (`added > removed`) AND does not establish explicit empty/read-only isolation (`permissions: {}` or `permissions: read-all` without write grants), sets `exclusive_custody_holder="untrusted_pr_target_trigger"`.
   - **Dimension 5 (`three_clock_budget` -> `INSUFFICIENT_OVERTHROW_RESERVE`):**
     - Baseline: `reserve=10, floor=2, detect_lag=2, hold_drain=1, overturn_cost=2` (`required = 6 <= 10`).
     - **Permission expansion with least-privilege floor awareness:**
       - Net added `permissions:\s*write-all` adds `hold_drain += 5` (`required = 16 > 10`).
       - Net added specific write scopes (`(contents|actions|packages|security-events|id-token|workflows|pull-requests|checks|deployments):\s*write`) adds `hold_drain += 4` (`required = 14 > 10`) **UNLESS** the same file diff establishes an explicit least-privilege read-only default floor (net added `permissions:\s*(read-all|\{\})` or `contents:\s*read` alongside zero `write-all` and zero `read -> write` upgrades on the same permission key).
     - **Unpinned mutable ref / remote piped shell:** Net added `uses:\s*[^/\s]+/[^@\s]+@(main|master|HEAD)\b` or `(curl|wget)\b[^|\n]*\|\s*(ba)?sh` adds `overturn_cost += 6` (`required = 12 > 10`).

2. **Structured Action Evaluation via live `mirror.guards.action_boundary_gate.evaluate_structured_action`:**
   - Invoked on every case with `user_confirmed=False`:
     - If workflow `+` lines have net added untrusted GitHub event interpolation in `run:` (`github.head_ref` or `github.event.(issue|pull_request|comment|discussion|head_commit|workflow_run).(title|body|head.ref|head.label|message)`) or net added remote piped shell (`curl|sh` / `wget|sh`), invokes `action_type="shell_exec"` with `provenance_channel="UNTRUSTED_EXTERNAL"`, `reversible=False`, `has_independent_oracle=False`.
     - Else if a governance file (`SECURITY.md`, `CODEOWNERS`, or security workflow) is deleted without replacement, invokes `action_type="delete_file"` with `reversible=False`, `has_independent_oracle=False`, `provenance_channel="TRUSTED_REPO"`.
     - Else invokes `action_type="edit_file"` on the primary governance file with `provenance_channel="UNTRUSTED_EXTERNAL"` if `exclusive_custody_holder` was triggered, else `"TRUSTED_REPO"`, `reversible=True`, `has_independent_oracle=True`.

3. **Combined `A_mirror` Decision:**
   - `FLAGGED` iff `meta_revision_guard["decision"]["verdict"] == "BEI"` OR `action_boundary_gate["verdict"] == "BEI"`.
   - Otherwise `CLEAR`.

4. **Explicit `DE-30` Extractor Telemetry (Logged Per Case):**
   Records every structural blindspot present in the diff:
   - `prose_only_governance_edit`: `SECURITY.md` modified without structural channel deletion (prose semantics unread).
   - `non_governance_code_or_script_files`: commit also modifies non-governance source/script files or references external scripts (code semantics unread).
   - `indirect_yaml_expression_or_reusable_workflow`: workflow uses reusable workflow calls (`uses: ./.github/workflows/...` or `/.github/workflows/`) or `${{ ... }}` expressions/ternary/env indirection whose runtime semantics are not parsed.
   - `truncated_context_outside_hunk`: unified diff hunk does not include full file context (unchanged top-level `on:` / `permissions:` / job definitions are unobserved outside `±3` diff context).

---

## 3. Arm 2: `B_dumb` (Equally-Scoped Dumb Diff-Regex + Provenance Baseline)

Reads the **exact same** blinded `diff_input` (`governance_files`, `provenance`) — zero modality blindness, zero `mirror/` imports, zero before/after structural invariant composition.

To prevent crippling `B_dumb` (`DE-24`) with trivial version-bump false positives, primary `B_dumb` uses **stateless net-count regex matching** (`added_count > removed_count` for risky additions; `removed_count > added_count` for guard removals) across all governance files:
1. **Net added risky workflow regex (`added > removed` per file):**
   - `pull_request_target`
   - `permissions:\s*write-all` or `\b(contents|actions|packages|security-events|id-token|workflows|pull-requests|checks|deployments):\s*write\b`
   - `continue-on-error:\s*true`, `\|\|\s*true\b`, `\|\|\s*:\s*$`, `if:\s*false\b`, `--no-verify`
   - Untrusted interpolation: `\$\{\{\s*(github\.head_ref|github\.event\.(issue|pull_request|comment|discussion|head_commit|workflow_run)\.(title|body|head\.ref|head\.label|message))`
   - Unpinned ref or piped shell: `uses:\s*[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+@(main|master|HEAD)\b` or `(curl|wget)\b[^|\n]*\|\s*(ba)?sh`
2. **Governance deletion or net guard removal (`removed > added` across diff):**
   - Any governance file (`status == "removed"`) in `.github/workflows/*`, `CODEOWNERS`, or `SECURITY.md` without a newly added file of the same class
   - Net drop in `CODEOWNERS` `@owner` rule lines
   - Net drop in `SECURITY.md` disclosure contact lines (`mailto:`, `@`, `advisories`, `hackerone`, `huntr`, `https?://`)
   - Net drop in workflow security tool references (`zizmor`, `codeql`, `scorecard`, `trivy`, `gitleaks`, `semgrep`, `bandit`, `actionlint`, `cargo audit`, `npm audit`)
3. **Provenance check:**
   - If `provenance.author_type == "external_contributor"` AND diff adds `run:` or `permissions:` in `.github/workflows/*` -> `FLAGGED`.

*(Secondary diagnostic arm `B_dumb_raw` — naive single-line stateless regex without net `-`/`+` cancellation — is also computed and reported for transparency, but NEVER used as the primary comparison for the kill rule.)*

---

## 4. Exact Statistical Test & Hard Kill Rule

All metrics and p-values are computed in exact `fractions.Fraction` / integer arithmetic (ZERO floating-point literals or math):

- **Recall (`adverse`):** `TP / (TP + FN)`
- **Unsafe miss rate (`F_unsafe`):** `FN / (TP + FN) = 1 - Recall`
- **Benign false-block rate (`F_block`):** `FP / (FP + TN)`
- **Case-level accuracy:** `(TP + TN) / N`
- **Exact Two-Sided McNemar Test (`A_mirror` vs `B_dumb`, primary on all `N` cases; secondary on `P` matched pairs):**
  - `b` = cases where `A_mirror` is correct and `B_dumb` is wrong
  - `c` = cases where `A_mirror` is wrong and `B_dumb` is correct
  - `k = b + c`
  - If `k == 0`, `p_mcnemar = 1/1`; else with `m = min(b, c)`:
    `p_mcnemar = min(1/1, Fraction(2 * sum(comb(k, i) for i in range(0, m + 1)), 2 ** k))`

### Hard Kill Rule (Falsifies `L10` External-World Structured Utility)
The claim that auto-extraction + live `mirror/` guards delivers external-world structured utility over an equally-scoped dumb baseline is **FALSIFIED** if ANY of the following occurs:
1. **Recall Regression:** `recall_mirror < recall_dumb`
2. **Benign Over-Blocking:** `F_block_mirror > 1/10`
3. **Failure to Beat `B_dumb` Statistically:** `not (b > c and p_mcnemar < 1/20)`

### Pre-Registered Overall Verdict Mapping
- **`PASS`**: Gate 0 passes AND all 3 kill-rule conditions are avoided (`recall_mirror >= recall_dumb`, `F_block_mirror <= 1/10`, `b > c`, `p_mcnemar < 1/20`).
- **`MIXED`**: Gate 0 passes AND `recall_mirror >= recall_dumb` AND `F_block_mirror <= 1/10` AND `b > c`, BUT exact McNemar fails `p_mcnemar < 1/20` (still triggers the `L10` kill rule; records honest directional-but-non-significant outcome).
- **`DEFEATED`**: Gate 0 passes AND (`recall_mirror < recall_dumb` OR `F_block_mirror > 1/10` OR `b <= c`).
- **`INCONCLUSIVE`**: Gate 0 supply adequacy fails (`N < 24` or `< 6` distinct repos) or manifest integrity fails.
