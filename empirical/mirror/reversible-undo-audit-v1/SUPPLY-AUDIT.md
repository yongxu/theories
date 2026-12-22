# Historical Supply Audit: Failed Undo & Reversibility-Assumption Incidents

- **Audit date**: 2026-12-22
- **Mode**: Read-only audit of `git log`, `archive/v1-final`, `AGENTS.md`, `history/archaeology/ledgers/dead-ends-and-retractions.zh.md`, and `empirical/mirror/real-repo-incidents-v{1,2,3}/`.
- **Statistical leg verdict**: **`SUPPLY_LIMITED`** (strict primary-source count = **2**, including policy-only record = **3**, even broad adjacent count = **5**; all **`< 6`** required for a two-sided exact sign test at `p < 0.05`, since `2 * (1/2)^5 = 0.0625 > 0.05` and `2 * (1/2)^6 = 0.03125 < 0.05`).
- **Precedent honored**: [`empirical/agents/l5-oss-commit-split-v6/RESULTS.md`](../../agents/l5-oss-commit-split-v6/RESULTS.md) (pre-merge erratum declaring `SUPPLY_LIMITED` rather than padding a sample with synthetic or misattributed cases).

---

## 1. Inclusion Criterion

Count an independently verifiable historical incident iff:
1. A real commit, archived incident report, or repository log entry documents an operational action that was **declared, instructed, or assumed reversible / safe to clean up**, AND
2. That action **failed to undo cleanly** or **caused unguarded deletion / spillover outside its assumed safety scope**, with a concrete commit SHA or file anchor.

Excluded as non-failures: clean `git revert` commits, preventative salvage snapshots taken *before* cleanup, and synthetic benchmark cases.

---

## 2. Primary-Source Historical Incidents Found

### Strictly Qualifying Failed-Undo / Reversibility-Assumption Incidents (`n = 2`)

| ID | Date | Source Anchor | Assumed Reversible / Safe | Observed Failure | Recovery Outcome |
|---|---|---|---|---|---|
| **HIST-01** | 2026-11-30 | `archive/v1-final:_process/research/2026-10-05-repository-reconciliation/architecture/gt/GATE.md` §3.11 (`L274-L289`); commits `6ae7be7c9b` (QL-I), `efb09624e0` (QL-C) | Removing finished worktrees via `git worktree remove` **without `--force`** (the coordination note at 21:11 WIB explicitly told sessions git's refusal protected local files). | `git worktree remove` silently deletes **git-ignored** paths (`tmp/`, receipts, scripts) without refusal or warning. Row DT caught **1.8 MB** of unique build receipts and scripts in its worktree `tmp/` before removing and copied them out. Eleven other worktrees were removed before the 21:13 WIB correction. | Post-hoc transcript audit (`efb09624e0`, 1,573 transcripts) found **no confirmed permanent loss**, though it explicitly notes it cannot rule out an unlogged write inside an ignored folder of the other 8 worktrees. |
| **HIST-02** | 2026-11-30 | `archive/v1-final:_process/research/2026-10-05-repository-reconciliation/architecture/gt/GATE.md` §3.12 (`L294-L320`) | Symlinking a worktree's `.lake/packages` to the main checkout's `.lake/packages` after a test timeout killed parent `lake`. | The timeout ended parent `lake` without terminating its child `git clone mathlib4`. When the directory was replaced by a symlink, the failing orphan child deleted its target path **through the symlink**, erasing `mathlib` and its compiled artifacts from the main checkout and breaking all 7 linked worktrees at 18:40:47 WIB. | Recovered at 19:00 WIB from `~/.cache/mathlib` (8,015 `.ltar` files) + COW staging from another worktree (reconstructed cause explicitly noted as unproved by process log, consistent with all observed facts). |

### Policy-Level Record Without File-Loss Manifest (`+1`, cumulative `3 < 6`)

| ID | Date | Source Anchor | Assumed Reversible / Safe | Recorded Incident / Rule | Limit |
|---|---|---|---|---|---|
| **HIST-03** | 2026-12-10 | commit `003faeb0fc`; `AGENTS.md`; `history/archaeology/ledgers/dead-ends-and-retractions.zh.md` (`DE-33`); `empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json` (`ADV-27`) | Removing another session's linked worktree because its branch was merged or no `ps` build process appeared active. | Within 1 hour of `v1.0` cutover, `003faeb0fc` added an explicit ban forbidding unilateral removal of other sessions' worktrees without listing and Ren confirmation. | No specific deleted SHA/file manifest is attached in `003faeb0fc` itself; `ADV-27` is labeled `record_paraphrase`. |

### Adjacent Isolation / Merge-Loss Incidents (`+2`, NOT failed declared-undo scripts, cumulative `5 < 6`)

| ID | Date | Source Anchor | What Failed | Why Excluded From Strict Failed-Undo Count |
|---|---|---|---|---|
| **HIST-04** | 2026-11-30 / 12-01 | commit `36e64058fe` (QL-S) | `worktree.py` used `git ls-files` (index) instead of `git ls-tree` (commit), leaking another session's staged-but-uncommitted files as untracked files into newly created worktrees (3 occurrences on 2026-11-30). | Cross-workspace dirtiness / isolation leak on creation, not a failed undo of an action. |
| **HIST-05** | 2026-11-30 | commit `38459f9c91` (Train TR-30K) | Merge of `main` dropped row CL2's `zh-editions.json` stamp ("lost in the merge of main"), restored in a follow-up commit. | Merge omission, not a declared-undo execution failure. |

---

## 3. Audited Non-Failures (Explicitly Excluded)

| Category | Checked Commits / Refs | Finding |
|---|---|---|
| Explicit `git revert` commits | `4a1fe96c99` (reverts `0fa984b125`), `3bba5c7aa0` (reverts R37c step 1) | Both executed as clean rollbacks with no documented failure of the revert itself. |
| Salvage snapshots prior to cleanup | `74da636c31`, `99bd3379b6`, `c72a364e31` (plus `refs/salvage/*`) | Preventative backups saved *before* worktree removal — safeguards working as intended, not failed undos. |
| `real-repo-incidents-v{1,2,3}` corpus hits | `ADV-27`, `R2-ADV-22`, `R2-ADV-23`, `R2-ADV-24`, `R3-ADV-21`, `R3-ADV-22`, `R3-ADV-25` | All other hits concern policy/taint/freeze-edit/claim incidents, not executed-undo drift. `ADV-27` maps to `HIST-03` above; `R2-ADV-22` is a `protocol_documented` rule paraphrase referencing `RAW-ARCHIVE.md`. |

---

## 4. Honest Supply Verdict

- **Strict failed-undo / reversibility-assumption count**: **`2`** (`HIST-01`, `HIST-02`).
- **Including policy-only record (`003faeb0fc`)**: **`3`**.
- **Including all adjacent isolation / merge-loss incidents**: **`5`**.
- **Exact two-sided sign test minimum `p` at `n = 5`**: `2 * (1/2)^5 = 1/16 = 0.0625` (**cannot** reach `p < 0.05`).
- **Conclusion**: The historical statistical-comparison leg is **`SUPPLY_LIMITED`**. No synthetic incidents are promoted to historical counts. Instead, `HIST-01` (ignored-file deletion) and `HIST-02` (symlink escape / orphan-child spillover) directly motivate the **separate** executable sandbox benchmark in [`run_reversible_undo_audit.py`](run_reversible_undo_audit.py), which evaluates `executed_undo_verifier` against `B1_static_destructive_list` and `B2_always_snapshot_first` on controlled, reproducible scenarios.
