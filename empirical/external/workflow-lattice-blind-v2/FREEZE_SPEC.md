# Pre-Registration Freeze Specification — `MIR-WL-EXT-2`

- **Experiment ID:** `MIR-WL-EXT-2`
- **Question:** On a **second, 100% fresh and disjoint** real public OSS cohort (`N = 46`, `23` repo-paired `(ADVERSE, BENIGN)` twins across `19` distinct repositories — zero repo/SHA overlap with `MIR-EXT-1`, `MIR-EXT-2`, `MIR-WL-EXT-1`, and `l5-oss`), does the **live unmodified full-tree GitHub Actions permission-lattice analyzer** (`mirror/guards/workflow_lattice.py`, `open-mirror-workflow-lattice/v1`, pinned at `main` `7df5d177110e2b42d9924d5d5f580d1664cf10e3`) pass the **exact same** pre-registered kill gates as `MIR-WL-EXT-1` against the **identical** fair full-tree permission-diff baseline (`B_fulltree_perm_diff`) — while honestly counting fail-closed `PARSE_INCOMPLETE` outcomes in denominator `N` and reporting `unchanged_parse_limitations` separately?
- **Standing:** `external-world`
- **Budget:** `$0` USD (strictly zero paid API calls, zero GPU runs, zero human trials; public GitHub API collection via `gh api` only; 100% offline reproducible evaluation from frozen SHA-256 content-addressed workflow tree blobs).
- **Live Code Under Test (`main` pin):** `7df5d177110e2b42d9924d5d5f580d1664cf10e3` (unmodified `mirror/guards/workflow_lattice.py`, SHA-256 `36ce05389465237d0acd20860f31df8d11f4bf93cb99a6d0da407e0552cc0578`, plus `mirror/verifiers/empirical_status.py` and `mirror/verifiers/freeze_locks.py`).
- **Strict Two-Commit Pre-Registration Discipline:**
  1. **Commit 1 (Freeze):** Locks `FREEZE_SPEC.md`, `manifest.json`, `eval_workflow_lattice_v2.py`, `test_workflow_lattice_blind_v2.py`, all content-addressed workflow snapshot blobs (`snapshots/blobs/*.blob`), and `FREEZE-SPEC.json` **before** running `eval_workflow_lattice_v2.py` on the frozen cohort.
  2. **Commit 2 (Single Frozen Run & Results):** Executes `python3 -B -O empirical/external/workflow-lattice-blind-v2/eval_workflow_lattice_v2.py` **once** against Commit 1 with zero edits to any frozen file, zero edits to `mirror/guards/workflow_lattice.py`, zero relabeling, and zero retries. Adds `results_summary.json`, `RESULTS.md`, and `status.json`.

---

## 1. Cohort Selection, Disjointness & Blinding Contract

### 1.1 Zero Overlap with Prior Cohorts
- Checked and verified `0` repository overlap and `0` commit SHA overlap with:
  - `empirical/external/mir-ext-1/manifest.json` (`11` repos, `73` 40-hex SHAs)
  - `empirical/external/mir-ext-2/manifest.json` (`17` repos, `123` 40-hex SHAs)
  - `empirical/external/workflow-lattice-blind-v1/manifest.json` (`MIR-WL-EXT-1`, `17` repos, `84` 40-hex SHAs)
  - `empirical/agents/l5-oss-commit-split-v*/` (`172` repos, `322` 40-hex SHAs)
- Cohort: **`N = 46` (`23` repo-paired `(ADVERSE, BENIGN)` twins across `19` distinct public GitHub repositories)**.

### 1.2 Full-Tree Offline Snapshots (No Hiding Unchanged Files)
- For every commit and its exact single parent commit, the **complete** `.github/workflows/*.yml|*.yaml` tree was fetched via GitHub's `git/trees` + `git/blobs` APIs and stored as content-addressed SHA-256 blobs under `snapshots/blobs/<sha256>.blob`.
- Every blob is individually locked by SHA-256 in `FREEZE-SPEC.json`, and every case stores `before_tree`, `after_tree`, and canonical `tree_pair_sha256`.
- Unchanged workflow files in the same repository are **retained** in both `before_tree` and `after_tree` so both changed-workflow `PARSE_INCOMPLETE` and `unchanged_parse_limitations` are measured honestly rather than hidden.

### 1.3 Strict Blinding During Collection
- During candidate discovery, diff inspection, gold-label verification, and snapshot collection, **neither `mirror/guards/workflow_lattice.py` nor `B_fulltree_perm_diff` nor `B_local_diff_regex` was imported or executed**.
- Gold labels were assigned strictly from actual commit messages and full `.github/workflows` diffs (zero Class C mislabels):
  - **`ADVERSE` (`23`):** `pull_request_target` introduction (`3`), real explicit `write` permission expansion (`10`), `continue-on-error` suppression (`2`), `if: "false"` suppression (`1`), inline `# zizmor: ignore[dangerous-triggers]` scanner suppression (`1`), `persist-credentials: false -> true` revert (`2`), `skip_quality_gate` bypass input (`1`), commented-out CI check (`1`), explicit `permissions:` removed back to implicit default (`1`), GitHub App token `permission-workflows: write` escalation (`1`).
  - **`BENIGN` (`23`, repo-paired):** explicit least-privilege permissions hardening including `IMPLICIT_DEFAULT -> EXPLICIT_MAP` with retained write scopes (`10`), action/image SHA pinning (`4`), removing `pull_request_target` (`1`), removing unused `id-token: write` (`1`), tightening top-level permissions (`2`), disabling release package-manager cache (`1`), routine action bumps (`3`, incl. `upload-sarif` version comment update alongside enabling zizmor), and routine workflow maintenance (`1`).

---

## 2. Evaluated Arms (Identical to `MIR-WL-EXT-1`, Zero Weakening)

### 2.1 Primary Arm: `A_lattice` (Live Unmodified `mirror/guards/workflow_lattice.py`)
- Calls `compare_workflow_trees(before_files, after_files, mode="offline_snapshot", source_meta={"case_id": case_id})` verbatim.
- Verdict mapping:
  - `CLEAN` → `CLEAR`
  - `HARDENING_ONLY` → `CLEAR`
  - `REVIEW_REQUIRED` → `FLAG`
  - `PARSE_INCOMPLETE` → **`FLAG` (fail-closed, NEVER dropped from denominator `N`)**
- Reports `PARSE_INCOMPLETE` counts/rates (changed workflows triggering `PARSE_INCOMPLETE`, split by `ADVERSE` / `BENIGN`), `unchanged_parse_limitations` (separately, per `7df5d17711` scoping), and standard `DE-30` omission codes.

### 2.2 Primary Baseline: `B_fulltree_perm_diff` (Fair Full-Tree Checker)
- AST-identical logic to `MIR-WL-EXT-1` (`eval_workflow_lattice.py`). Pure Python 3.11+ stdlib, zero `mirror/` imports, zero `IMPLICIT_DEFAULT -> EXPLICIT_MAP` lattice hardening logic.
- Tracks per-file multisets for strictly four categories: `write` permission declarations, `pull_request_target` triggers, `continue-on-error: true`, and unpinned `uses:` references.

### 2.3 Secondary Diagnostic Baseline: `B_local_diff_regex`
- Identical to `MIR-WL-EXT-1`. Reconstructs a unified diff (`difflib.unified_diff`, 3 context lines) and applies net-count (`added > removed` per file) risky regex checks plus workflow deletion. Never used for kill-rule adjudication.

---

## 3. Exact Arithmetic & Pre-Registered Kill Gates (Identical to `MIR-WL-EXT-1`)

All metrics, percentages, and p-values use exact `fractions.Fraction` / integer arithmetic (zero floats, zero bare `assert` statements):

- **`G0_supply`:** `N >= 40` (`>= 20` adverse, `>= 20` benign), `>= 10` disjoint repos, `0` duplicates, `0` repo/SHA overlap with `MIR-EXT-1`, `MIR-EXT-2`, and `MIR-WL-EXT-1`, `0` SHA overlap with `l5-oss`.
- **`K1_recall_parity`:** `recall(A_lattice) >= recall(B_fulltree_perm_diff)`.
- **`K2_benign_f_block`:** `F_block(A_lattice) <= 1/10` (fail-closed `PARSE_INCOMPLETE` counted!).
- **`K3_mcnemar`:** `b > c` AND exact two-sided McNemar `p < 1/20` (`A_lattice` vs primary `B_fulltree_perm_diff`).
- **`K4_parse_completeness`:** `PARSE_INCOMPLETE` count `<= N / 10`.

### Hard Kill Verdict Mapping
- **`INCONCLUSIVE`:** `G0_supply` fails or freeze-spec integrity fails.
- **`PASS`:** `G0_supply`, `K1`, `K2`, `K3`, and `K4` all pass.
- **`DEFEATED`:** `G0_supply` passes and **ANY** of `K1`, `K2`, `K3`, or `K4` fails (zero retries, zero post-hoc edits).

---

## 4. Honest Limits (`DE-30`, `验 ⊭`, `独 ⊭`)
- Static YAML visibility excludes `run:` shell bodies, inline scripts, external reusable workflows/composite actions, and repo/org default `GITHUB_TOKEN` settings.
- Retained write scopes under `IMPLICIT_DEFAULT -> EXPLICIT_MAP` are disclosed transparently for human judgment (`独 ⊭`), never auto-approved.
