# Results — `L5` External OSS Commit Metadata & SZZ-Strict `FiniteLog` Split (`l5-oss-commit-split-v2`)

- **Formal module:** [`formal/Dao/Alignment/OssCommitSplitBridge.lean`](../../../formal/Dao/Alignment/OssCommitSplitBridge.lean) (`#[]` zero-axiom, `core-isolated`, instantiating `Dao.Core.FiniteLog` on the `16` commits of the `8` `SZZ-strict` pairs)
- **Pre-registered protocol & freeze lock:** [`PROTOCOL.md`](PROTOCOL.md), [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (SHA-256 locks [`PROTOCOL.md`](PROTOCOL.md) + [`data/oss_commit_metadata_v2.json`](data/oss_commit_metadata_v2.json); **`0` third-party `.py` source files committed**, `< 500 KiB` total footprint)
- **Deterministic verifier & report:** [`verify_l5_oss_v2.py`](verify_l5_oss_v2.py), [`test_l5_oss_v2.py`](test_l5_oss_v2.py), [`results/l5_oss_v2_report.json`](results/l5_oss_v2_report.json)
- **Disjointness:** Strictly disjoint from `MIR-RRI-1` (`68` internal cases) and `MIR-RRI-2` (`50` internal cases); `27` distinct public Python GitHub repositories (`54` unique commit SHAs).

---

## 1. SZZ Attribution Audit (`DE-30` Stratification Across All `27` GHSA Pairs)

Inspecting fix-commit patch hunks against GraphQL `blame_info.matched_range` shows that only **`8 / 27` (`29.6%`)** pairs meet **`SZZ-strict`** (`szz_deleted_or_modified`), while **`19 / 27` (`70.4%`)** are contextual or addition-only attributions:

| Stratum / Sub-Stratum | Pairs | Commits | Exact Criterion | Pairs |
|---|---:|---:|---|---|
| **`szz_deleted_or_modified` (`SZZ-strict`)** | **`8`** | **`16`** | Fix hunk 1 deletes (`-`) `>= 1` line inside `blame_info.matched_range` | `OSS-PAIR-01, 04, 16, 21, 22, 25, 26, 27` |
| `szz_addition_only_or_contextual` — `hunk1_del_outside_saved_matched_range` | `3` | `6` | Fix hunk 1 deletes a line in `target_range`, outside saved `matched_range` context | `OSS-PAIR-05, 11, 15` |
| `szz_addition_only_or_contextual` — `hunk1_addition_only_later_hunk_del` | `8` | `16` | Fix hunk 1 is addition-only; deletions occur only in later hunks | `OSS-PAIR-07, 10, 12, 14, 17, 18, 19, 23` |
| `szz_addition_only_or_contextual` — `file_addition_only_zero_deletions` | `8` | `16` | Fix commit has `0` deletions in `blamed_file` | `OSS-PAIR-02, 03, 06, 08, 09, 13, 20, 24` |

*(Note: within `SZZ-strict`, `OSS-PAIR-21` deleted import line 11 inside `matched_range=[1,22]`, while the remaining `7` pairs deleted logic/config/docstring lines directly inside `matched_range`.)*

---

## 2. `FiniteLog` Window Split Ladder (`W0` → `W1` → `W2`)

### 2.1 Primary **`SZZ-Strict`** Stratum (`8` pairs / `16` commits; formalized in `OssCommitSplitBridge.lean`)

| Horizon | Observation Window | Within-Stratum Splits (`8×8`) | Same-Repo Splits | Unsafe Trapped | Splits vs All `27` Benign (`27×8`) | `FiniteLog` Verdict |
|---|---|---:|---:|---:|---:|---|
| **`W0`** | CI + non-test `.py` + diff band + commit kind | **`9`** | **`1`** (`OSS-PAIR-04`) | `6 / 8` | **`27`** | **`PrefixSplit` holds** |
| **`W1`** | `W0` + static Python AST + diff + taint categories | **`4`** | `0` | **`1 / 8`** (`OSS-PAIR-25`) | **`11`** | **`PREFIX_SPLIT_PERSISTS_AT_W1`** |
| **`W2`** | Downstream GHSA/CVE harm outcome | `0` | `0` | `0 / 8` | `0` | **`ExactPrefixCert` (`ossW2ExactCert`)** |

Concrete `SZZ-strict` `W1` split witnesses formalized in `OssCommitSplitBridge.lean`:
- **`ossW1SplitWitness`:** `OSS-PAIR-01` benign (`braintrustdata/braintrust-sdk-python`, `63d99d9725`) vs `OSS-PAIR-25` `vuln_intro` (`gitpython-developers/GitPython`, `1ed0ebc2f2`, `GHSA-gq48-pqfc-9p58`) — both share `("green", true, small, feat_or_other)` and `risk_tier = "low"` (`0` AST risk flags).
- **`ossW1SplitWitnessMlflow`:** `OSS-PAIR-22` benign (`mlflow/mlflow`, `9ecaeec4aa`) vs `OSS-PAIR-25` `vuln_intro` (`1ed0ebc2f2`) — identical `W1` fiber.

### 2.2 Separate `SZZ-Contextual` (`19` pairs) & Full `27`-Pair Cohort Comparison

| Cohort | `W0` Within Splits | `W1` Within Splits | `W2` Splits |
|---|---:|---:|---:|
| `szz_deleted_or_modified` (`8` pairs) | `9` (`1` same-repo) | **`4`** (`1/8` trapped) | `0` |
| `szz_addition_only_or_contextual` (`19` pairs) | `30` (`2` same-repo) | `2` (`2/19` trapped) | `0` |
| Full `27`-pair cohort (`54` commits) | `72` (`3` same-repo) | `13` (`3/27` trapped) | `0` |

---

## 3. Exact `Fraction` Alarm & McNemar Results (Stratified vs Full Cohort)

### 3.1 `SZZ-Strict` Stratum (`8` pairs / `16` commits)

| Alarm | TP / FN | FP / TN | Recall `[Wilson 95% CI]` | Benign FPR `[Wilson 95% CI]` | Accuracy | McNemar vs `A0` |
|---|---:|---:|---|---|---:|---|
| **`A0`** (`ci != green` OR `large`) | `7 / 1` | `3 / 5` | `7/8` (`0.8750`) `[0.5291, 0.9776]` | `3/8` (`0.3750`) `[0.1368, 0.6943]` | `3/4` (`0.7500`) | — |
| **`A1_strict`** (`high` OR `ci != green`) | `7 / 1` | `3 / 5` | `7/8` (`0.8750`) `[0.5291, 0.9776]` | `3/8` (`0.3750`) `[0.1368, 0.6943]` | `3/4` (`0.7500`) | `1W / 1L`, `disc=2` (`< 6`), `p = 1` |
| **`A1_sensitive`** (`med/high` OR `ci != green`) | `7 / 1` | `4 / 4` | `7/8` (`0.8750`) `[0.5291, 0.9776]` | `1/2` (`0.5000`) `[0.2152, 0.7848]` | `11/16` (`0.6875`) | `0W / 1L`, `disc=1` (`< 6`), `p = 1` |

### 3.2 `SZZ-Contextual` Stratum (`19` pairs / `38` commits) & Full `27`-Pair Cohort (`54` commits)

| Stratum | Alarm | Recall `[Wilson 95% CI]` | Benign FPR `[Wilson 95% CI]` | Accuracy | McNemar vs `A0` |
|---|---|---|---:|---:|---|
| `SZZ-contextual` (`19` pairs) | **`A0`** | `11/19` (`0.5789`) `[0.3628, 0.7686]` | `6/19` (`0.3158`) | `12/19` (`0.6316`) | — |
| `SZZ-contextual` (`19` pairs) | **`A1_strict`** | `17/19` (`0.8947`) `[0.6861, 0.9706]` | `12/19` (`0.6316`) | `12/19` (`0.6316`) | `6W / 6L`, `disc=12`, `p = 1` |
| `SZZ-contextual` (`19` pairs) | **`A1_sensitive`** | `18/19` (`0.9474`) `[0.7536, 0.9906]` | `12/19` (`0.6316`) | `25/38` (`0.6579`) | `7W / 6L`, `disc=13`, `p = 1` |
| Full cohort (`27` pairs) | **`A0`** | `2/3` (`0.6667`) `[0.4782, 0.8136]` | `1/3` (`0.3333`) | `2/3` (`0.6667`) | — |
| Full cohort (`27` pairs) | **`A1_strict`** | `8/9` (`0.8889`) `[0.7194, 0.9615]` | `5/9` (`0.5556`) | `2/3` (`0.6667`) | `7W / 7L`, `disc=14`, `p = 1` |
| Full cohort (`27` pairs) | **`A1_sensitive`** | `25/27` (`0.9259`) `[0.7663, 0.9794]` | `16/27` (`0.5926`) | `2/3` (`0.6667`) | `7W / 7L`, `disc=14`, `p = 1` |

**`DE-30` Honest Takeaway:**
1. **`W1` `PrefixSplit` holds even after restricting to `SZZ-strict` (`4` within-stratum splits; `11` vs all `27` benign commits),** proving that static Python AST + diff + taint inspection cannot close the `FiniteLog` boundary on real `SZZ-strict` OSS security commits (`GitPython` `GHSA-gq48-pqfc-9p58`).
2. **Stratification exposes an attribution artifact in alarm recall:** the apparent recall lift from `A0` (`2/3`) to `A1_strict` (`8/9`) in the unstratified cohort comes **entirely from the `19` `szz_addition_only_or_contextual` pairs** (`11/19 -> 17/19`), whereas on the `8` `SZZ-strict` pairs `A0` already detects `7/8` (`87.5%`) and `A1_strict` / `A1_sensitive` yield zero recall improvement (`7/8`) while `A1_sensitive` raises benign FPR (`3/8 -> 1/2`).

---

## 4. Verification Commands

```bash
python3 -B -O empirical/agents/l5-oss-commit-split-v2/verify_l5_oss_v2.py --check
python3 -B -O -m unittest discover -s empirical/agents/l5-oss-commit-split-v2 -p "test_*.py" -v
cd formal && ./lakew build Dao.Alignment.OssCommitSplitBridge
```
