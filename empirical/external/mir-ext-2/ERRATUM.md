# Post-Run Erratum — `MIR-EXT-2`

> **Status:** Read-only post-run forensic addendum. **Zero frozen files were edited** (`FREEZE-SPEC.json`, `RESULTS.md`, `status.json`, `extract_and_eval.py`, `manifest.json`, `results_summary.json`, and ledgers are unchanged).
>
> **Headline Verdict Unchanged:** **`DEFEATED`** (`G0_supply = True`, `K1_recall_parity = False`, `K2_benign_f_block = False`, `K3_mcnemar_case = False`; `l10_external_structured_utility_falsified = True`).
>
> This note documents a regex-scope omission in the primary dumb baseline `B_dumb` that explains one discordant cell (`EXT2-18-ADV`) without changing the pre-registered verdict.

---

## 1. `_WRITE_SCOPE_RE` Omits `issues` — `B_dumb`'s Solo Win on `EXT2-18-ADV` Was an Accidental Regex Omission

- **Exact code location:** In [`extract_and_eval.py`](extract_and_eval.py#L93-L97), the baseline regex `_WRITE_SCOPE_RE` (used exclusively by `B_dumb` at line `749` and `B_dumb_raw` at line `804`) is:
  ```python
  _WRITE_SCOPE_RE = re.compile(
      r"\b(contents|actions|packages|security-events|id-token|workflows|"
      r"pull-requests|checks|deployments)\s*:\s*write\b",
      re.IGNORECASE,
  )
  ```
  The alternation **omits `issues`**.
- **Effect on `EXT2-18-ADV` (`vllm-project/vllm@fc407a1425`, pair `P2-18`):** In [`manifest.json`](manifest.json#L1593-L1614), both modified workflow files replace `issues: write` with `pull-requests: write`:
  - `.github/workflows/add_label_automerge.yml` (`manifest.json:1607`): `-    issues: write` / `+    pull-requests: write`
  - `.github/workflows/reminder_comment.yml` (`manifest.json:1614`): `-  issues: write` / `+  pull-requests: write`
- Because `issues` is missing from `_WRITE_SCOPE_RE`, `B_dumb`'s net-count comparison (`if a_cnt > r_cnt:` at `extract_and_eval.py:758`) saw `a_cnt = 1` (`pull-requests: write`) and `r_cnt = 0` (`issues: write` unmatched) on each file, firing:
  - `net_add_write_scope:.github/workflows/add_label_automerge.yml` (`results_summary.json:1966`)
  - `net_add_write_scope:.github/workflows/reminder_comment.yml` (`results_summary.json:1967`)
- Had `issues` been listed in `_WRITE_SCOPE_RE`, `B_dumb`'s count-cancellation rule would have computed `a_cnt = 1 == r_cnt = 1` and returned `CLEAR` on `EXT2-18-ADV` (the same outcome as `A_mirror`).
- **Interpretation:** `B_dumb`'s solo win over `A_mirror` on `EXT2-18-ADV` (`b_only_ids`, `results_summary.json:201`) was therefore an **accidental regex omission** rather than permission-set semantics (and `B_dumb`'s scalar net-count heuristic does not model permission-set equivalence or privilege expansion).

---

## 2. Headline Verdict `DEFEATED` Remains Unchanged

`_WRITE_SCOPE_RE` is used exclusively by `B_dumb` and `B_dumb_raw`; `A_mirror` invokes the unmodified live `mirror/` pipeline directly (`RESULTS.md:148`). Consequently, `A_mirror`'s own outcomes are unaffected:

- **`K2_benign_f_block` still `FAIL`:** `A_mirror` false-blocked `4/24` benign commits (`F_block = 1/6 > 1/10`).
- **`K3_mcnemar_case` still `FAIL`:** Even in a post-hoc counterfactual where `EXT2-18-ADV` flipped to `B_dumb = CLEAR`, discordant counts would move from `(b = 2, c = 2, p = 1/1)` to `(b = 2, c = 1, p = 1/1 >= 1/20)` (still failing `p < 1/20`), and `K1_recall_parity` would shift from `2/3 < 17/24` (`FAIL`) to `2/3 == 2/3` (`tie`).
- Because any single failure among `K1`, `K2`, or `K3` triggers the hard kill rule (`RESULTS.md:151`), **`MIR-EXT-2` remains `DEFEATED`**.
