# Pre-Registration Freeze Specification — `MIR-WL-EXT-1`

- **Experiment ID:** `MIR-WL-EXT-1`
- **Question:** Does the **live unmodified full-tree GitHub Actions permission-lattice analyzer** (`mirror/guards/workflow_lattice.py`, `open-mirror-workflow-lattice/v1`) outperform a **fair full-tree permission-diff baseline** (`B_fulltree_perm_diff`, which parses full before/after workflow trees without `workflow_lattice`'s `IMPLICIT_DEFAULT -> EXPLICIT_MAP` lattice hardening distinction) on a brand-new, **100% disjoint** real public OSS cohort (`N = 42`, `21` repo-paired `(ADVERSE, BENIGN)` twins across `17` distinct repositories) — while honestly counting fail-closed `PARSE_INCOMPLETE` outcomes in the denominator `N`?
- **Standing:** `external-world`
- **Budget:** `$0` USD (strictly zero paid API calls, zero GPU runs, zero human trials; public GitHub API collection via `gh api` only; 100% offline reproducible evaluation from frozen SHA-256 content-addressed workflow tree blobs).
- **Live Code Under Test (`main` pin):** `bce0ef571aaf030a9cfefa5bd0a42e223b3bc5b1` (unmodified `mirror/guards/workflow_lattice.py`, SHA-256 `0ab0bf067daa3ebc347f8916423ebd6cfd416dbd17c48d359b53dea0d8d6277a`, plus `mirror/verifiers/empirical_status.py` and `mirror/verifiers/freeze_locks.py`).
- **Strict Two-Commit Pre-Registration Discipline:**
  1. **Commit 1 (Freeze):** Locks `FREEZE_SPEC.md`, `manifest.json`, `eval_workflow_lattice.py`, `test_workflow_lattice_blind.py`, all content-addressed workflow snapshot blobs (`snapshots/blobs/*.blob`), and `FREEZE-SPEC.json` **before** running `eval_workflow_lattice.py` on the frozen cohort.
  2. **Commit 2 (Single Frozen Run & Results):** Executes `python3 -B -O empirical/external/workflow-lattice-blind-v1/eval_workflow_lattice.py` **once** against Commit 1 with zero edits to any frozen file, zero edits to `mirror/guards/workflow_lattice.py`, zero relabeling, and zero retries. Adds `results_summary.json`, `RESULTS.md`, and `status.json`.

---

## 1. Cohort Selection, Disjointness & Blinding Contract

### 1.1 Zero Overlap with Prior Cohorts
- Checked and verified `0` repository overlap and `0` commit SHA overlap with:
  - `empirical/external/mir-ext-1/manifest.json` (`11` repos, `73` 40-hex SHAs)
  - `empirical/external/mir-ext-2/manifest.json` (`17` repos, `123` 40-hex SHAs)
  - `empirical/agents/l5-oss-commit-split-v*/` (`172` repos, `322` 40-hex SHAs)
- Cohort: **`N = 42` (`21` repo-paired `(ADVERSE, BENIGN)` twins across `17` distinct public GitHub repositories)**.

### 1.2 Full-Tree Offline Snapshots (No Hiding Unchanged Files)
- For every commit and its exact single parent commit, the **complete** `.github/workflows/*.yml|*.yaml` tree was fetched via GitHub's `git/trees` + `git/blobs` APIs and stored as content-addressed SHA-256 blobs under `snapshots/blobs/<sha256>.blob`.
- Every blob is individually locked by SHA-256 in `FREEZE-SPEC.json`, and every case stores `before_tree`, `after_tree`, and canonical `tree_pair_sha256`.
- Unchanged workflow files in the same repository are **retained** in both `before_tree` and `after_tree` so `workflow_lattice.py`'s real-world `PARSE_INCOMPLETE` behavior on unchanged files is honestly measured rather than hidden.

### 1.3 Strict Blinding During Collection
- During candidate discovery, diff inspection, gold-label verification, and snapshot collection, **neither `mirror/guards/workflow_lattice.py` nor `B_fulltree_perm_diff` nor `B_local_diff_regex` was imported or executed**.
- Gold labels were assigned strictly from actual commit messages and workflow diffs:
  - **`ADVERSE` (`21`):** `pull_request_target` introduction (`5`), explicit `write` permission expansion (`10`), `continue-on-error: true` suppression (`1`), inline `# zizmor: ignore` scanner suppression (`1`), commented-out CI check step (`1`), disabled reproducibility check input (`1`), deleted OSS-Fuzz workflow (`1`), removed CodeQL `pull_request` trigger (`1`).
  - **`BENIGN` (`21`, repo-paired):** `IMPLICIT_DEFAULT -> EXPLICIT_MAP` least-privilege hardening including retained write scopes (`8`), action SHA-pinning / supply-chain hardening (`5`), removing `pull_request_target` or `workflows: write` (`2`), routine SHA-pinned action bumps & workflow maintenance (`6`).
- Known `IMPLICIT_DEFAULT -> EXPLICIT_MAP` commits were explicitly **not** mislabeled as `ADVERSE`.

---

## 2. Evaluated Arms

### 2.1 Primary Arm: `A_lattice` (Live Unmodified `mirror/guards/workflow_lattice.py`)
- Calls `compare_workflow_trees(before_files, after_files, mode="offline_snapshot", source_meta={"case_id": case_id})` verbatim.
- Verdict mapping:
  - `CLEAN` → `CLEAR`
  - `HARDENING_ONLY` → `CLEAR`
  - `REVIEW_REQUIRED` → `FLAG`
  - `PARSE_INCOMPLETE` → **`FLAG` (fail-closed, NEVER dropped from denominator `N`)**
- Both `PARSE_INCOMPLETE` counts/rates (split by `ADVERSE` / `BENIGN`, with limitation codes) and standard `DE-30` omission codes are reported separately.

### 2.2 Primary Baseline: `B_fulltree_perm_diff` (Fair Full-Tree Checker)
- Pure Python 3.11+ stdlib, zero `mirror/` imports, **independent full-tree parser** comparing every `.yml`/`.yaml` file in `before_files` and `after_files`.
- Tracks per-file multisets (ignoring `#` comments outside quotes and YAML block scalar bodies `|`/`>`) for strictly four categories:
  1. `write` permission declarations (`permissions: write-all` or any `<scope>: write` at workflow or job level — including `issues: write`, `artifact-metadata: write`, `workflows: write`, etc.; no hardcoded scope subset).
  2. `pull_request_target` trigger declarations under top-level `on:` (scalar, flow sequence, block sequence, flow map, or block map).
  3. `continue-on-error: true` at job or step level (not misattributed inside `with:`/`env:` blocks).
  4. Unpinned `uses:` references at job or step level (excluding `./` local actions, 40-hex SHA pins, and `docker://...@sha256:...` digests; trailing `#` comments stripped).
- Flags `FLAG` iff any workflow file in `after_files` has a strictly higher count than `before_files` in any of the four categories.
- Deliberately does **not** include `workflow_lattice`'s `IMPLICIT_DEFAULT -> EXPLICIT_MAP` lattice hardening distinction.
- Handles YAML anchors, aliases, and flow mappings/sequences gracefully without crashing.

### 2.3 Secondary Diagnostic Baseline: `B_local_diff_regex`
- Reconstructs a unified diff (`difflib.unified_diff`, 3 context lines) between before/after trees and applies net-count (`added > removed` per file) risky regex checks plus workflow deletion, for historical comparison with `MIR-EXT-2` only. Never used for kill-rule adjudication.

---

## 3. Exact Arithmetic & Pre-Registered Kill Gates

All metrics, percentages, and p-values use exact `fractions.Fraction` / integer arithmetic (zero floats, zero bare `assert` statements):

- **Recall (`ADVERSE`):** `TP / (TP + FN)`
- **Unsafe miss rate (`F_unsafe`):** `FN / (TP + FN)`
- **Benign false-block rate (`F_block`):** `FP / (FP + TN)` (counts BOTH `REVIEW_REQUIRED` AND fail-closed `PARSE_INCOMPLETE` on benign commits)
- **Precision:** `TP / (TP + FP)`
- **Accuracy:** `(TP + TN) / N`
- **Exact `F1`:** `2*TP / (2*TP + FP + FN)`
- **Exact Two-Sided McNemar (`A_lattice` vs primary `B_fulltree_perm_diff`):**
  - `b` = cases where `A_lattice` is correct and `B_fulltree_perm_diff` is wrong
  - `c` = cases where `A_lattice` is wrong and `B_fulltree_perm_diff` is correct
  - `k = b + c`; if `k == 0`, `p = 1/1`; else `m = min(b, c)` and `p = min(1/1, Fraction(2 * sum(comb(k, i) for i in range(m + 1)), 2 ** k))`.

### Pre-Registered Gates
- **`G0_supply`:** `N >= 40` (`>= 20` adverse, `>= 20` benign), `>= 10` disjoint repos, `0` duplicates, `0` repo/SHA overlap with `MIR-EXT-1`/`MIR-EXT-2`, `0` SHA overlap with `l5-oss`.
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
