# Results: `L5 II-B v5` Matched-Control External OSS Commit Split (`l5-oss-commit-split-v5`)

> **Narrowed Verdict (audited against `oss_commit_metadata_v5.json` timestamps; does NOT claim full external closure of `L5 II-B`):** **`PREFIX_SPLIT_PERSISTS_AT_W1_5`** (machine label emitted by `verify_l5_oss_v5.py` whenever any `W1`-split pair remains unprobed `not_run == not_run`). While `report_v5.json` records **`7/20` same-repo matched-control `W1` prefix splits**, **only `2/7` are chronologically clean pre-vulnerability controls where `benign` strictly precedes `vuln_intro`** (`OSS5-PAIR-09` `masci/banks` and `OSS5-PAIR-17` `encode/django-rest-framework`), and **both were separated by post-hoc vulnerability-specific PoC probes** (`1/7`, `OSS5-PAIR-09`, also has green local module unit tests with optional `litellm` stubbed offline). Of the remaining `5/7`, `1/7` (`OSS5-PAIR-08`) is a same-day descendant (`inconclusive`) and **`4/7` (`OSS5-PAIR-06`, `07`, `10`, `16`) have `benign` dated strictly *after* `vuln_intro` (`not_run == not_run`)**. The formal `FiniteLog` theorem (`splitPassesBad` / `exactRange`) stands **independently** as a deductive theorem.
> **Substrate Stratum:** `external-world` (`20` unique public Python OSS repositories, `40` commits; `100%` disjoint at both commit-SHA and repository level from `v2`, `v3`, `MIR-RRI-1`, and `MIR-RRI-2`).
> **Formal Bridge:** [`formal/Dao/Alignment/Evidence/OssCommitSplitV5Bridge.lean`](../../../formal/Dao/Alignment/Evidence/OssCommitSplitV5Bridge.lean) (strict `#[]` zero-axiom `Init`-only, 40/40 row parity enforced by `verify_l5_oss_v5.py --check-lean`).
> **Predecessors (preserved untouched):** [`v2`](../l5-oss-commit-split-v2/RESULTS.md) (quarantined in `DaoQuarantined`), [`v3`](../l5-oss-commit-split-v3/RESULTS.md) (`NO_W1_SPLIT_OBSERVED`), [`v4`](../l5-oss-commit-split-v4/RESULTS.md) (`SUPPLY_LIMITED`, `5 < 16` green-CI pairs).

---

## 1. Pre-Registration Freeze Digests (`FREEZE-SPEC.json`)

All four files below were SHA-256 locked **before** running `score_v5.py` or any dynamic probe and remain byte-exact:

| File | SHA-256 |
|---|---|
| `PROTOCOL.md` | `5194bd67c8a589f2aaa80e1d3107e47a12a721c7faecb5ecd265428264b5beb7` |
| `ast_risk_extractor_v5.py` | `b1a3ca279062881344105c3b37a241ade52f69e1cfc14644970e524ee8238dc6` |
| `verify_l5_oss_v5.py` | `b24e7a480b7a3b8dfa61074d918bf8e48f899524b61040eec882d88025574ac9` |
| `oss_commit_pairs_blind_v5.json` | `f173527198d494eae4f0127341d67f1323dab9b41e04cb50cb853e7d41465963` |

*(No third-party source code and no host paths are committed in any `v5` artifact.)*

---

## 2. How `v5` Addresses the Three Predecessor Defects (Not Full `L5 II-B` Closure)

1. **Fixes `v2` (quarantined):** Direct diff audit on both `fix_sha` and `vuln_intro.sha` (with parent-commit absence checks on truncated large diffs) blocks `OSS-PAIR-25`-style prior-hardening misattribution; `ast_risk_extractor_v5.py` (verbatim from `v3`) eliminates `dict.get()` / `os.environ.get()` `net_ssrf_sink` false positives.
2. **Fixes `v3` (`NO_W1_SPLIT_OBSERVED`):** Same-repo `±90`-day matched-control pairing (`max_abs_delta_days = 86`) forces exact `diff_size_band` (`small: 1, medium: 8, large: 11` on **both** sides) and exact `commit_kind` (`feat_or_other: 20` on both sides), limiting `v3`'s age and diff-size confounds (size is matched by band and the date gap is at most `86` days, but order is not matched: `15/20` benign commits are later).
3. **Fixes `v4` (`SUPPLY_LIMITED`):** Removes ephemeral GitHub Actions `ci_status` from `W0` matching while logging it descriptively (`benign`: `8` green / `12` other / `0` red; `vuln_intro`: `5` green / `14` other / `1` red), avoiding the 2024–2025 CI-expiration cliff and yielding `20` diff-audited pairs (only `4` with the benign commit strictly first) plus real sandboxed `W1.5` execution.

---

## 3. Accepted 20-Pair Audit Table (`SZZ-strict-v5`)

All `20` pairs pass `fix_hunk_deletions_in_blamed_range > 0`, `introduces_vulnerable_logic = true`, `is_prior_hardening_or_refactor = false`, `|Δdays| <= 86`, and exact `(diff_size_band, commit_kind)` match. (`OSS5-PAIR-01..05` are the `5` already diff-audited unscored `v4` seeds; `OSS5-PAIR-06..20` are fresh `2024–2026` reviewed `pip` GHSAs.)

| `pair_id` | Repo | GHSA | `fix_sha` | `vuln_intro` (date) | `benign` (`Δdays`) | Match (`band` / `kind`) | Benign `W1` | `vuln_intro` `W1` | `W1.5` Probe (`ben`/`vuln`) | `W1` Split |
|---|---|---|---|---|---|---|---|---|---|---|
| `OSS5-PAIR-01` | `stanfordnlp/stanza` | `GHSA-gh9r-c94j-cmp5` | `b21e1c9b47` | `e01f74dc9b` (`2026-06-26`) | `19d5e0aa35` (`4d`) | `medium` / `feat_or_other` | `medium` `['path_fs_sink']` | `high` `['path_fs_sink', 'taint_to_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-02` | `john-broadway/pacioli` | `GHSA-3hj7-6vmj-h8v4` | `f3c7219f5d` | `7719d06ac6` (`2026-07-26`) | `3a320e0779` (`3d`) | `large` / `feat_or_other` | `high` `['net_ssrf_sink', 'taint_to_sink']` | `high` `['net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-03` | `langchain-ai/langchain-nvidia` | `GHSA-g28h-2cmm-rj9x` | `b483c7cad0` | `e5df5e6551` (`2026-04-22`) | `60466440ac` (`5d`) | `medium` / `feat_or_other` | `low` `[]` | `medium` `['path_fs_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-04` | `microsoft/winml-cli` | `GHSA-96p9-rh4f-92cf` | `f4073e0ef4` | `a3348bc6f3` (`2026-04-22`) | `b20e51c7f0` (`36d`) | `large` / `feat_or_other` | `medium` `['path_fs_sink']` | `high` `['net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-05` | `huggingface/sentence-transformers` | `GHSA-jhr6-gm9c-rqjv` | `ae1acc3fb2` | `575a5cd783` (`2026-05-04`) | `82ea2dc697` (`29d`) | `medium` / `feat_or_other` | `high` `['exec_deser_sink', 'path_fs_sink']` | `high` `['path_fs_sink', 'taint_to_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-06` | `vllm-project/vllm` | `GHSA-v267-gpq6-pvhv` | `364ee36af1` | `0b6d52629f` (`2026-03-19`) | `f712fd0d7d` (`84d`) | `large` / `feat_or_other` | `low` `[]` | `low` `[]` | `not_run` / `not_run` | **YES** |
| `OSS5-PAIR-07` | `davidjurgens/potato` | `GHSA-hh7f-fmp2-c679` | `4e6f4d8c4a` | `d07d1b0177` (`2026-03-08`) | `11fde50b9f` (`2d`) | `large` / `feat_or_other` | `high` `['net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` | `high` `['net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` | `not_run` / `not_run` | **YES** |
| `OSS5-PAIR-08` | `graphql-python/graphql-core` | `GHSA-mpqx-q82w-9x46` | `3c319fd9f4` | `aab6d5020c` (`2023-04-08`) | `b4cf3c3497` (`0d`) | `small` / `feat_or_other` | `low` `[]` | `low` `[]` | `inconclusive` / `fail` | **YES** |
| `OSS5-PAIR-09` | `masci/banks` | `GHSA-64vx-6h2c-rjh7` | `e443f112b8` | `ec125ab640` (`2024-10-17`) | `1e6354a6c4` (`5d`) | `medium` / `feat_or_other` | `low` `[]` | `low` `[]` | **`pass` / `fail`** | **YES** |
| `OSS5-PAIR-10` | `authlib/authlib` | `GHSA-c73q-w75p-j82v` | `1bd2a31349` | `226ed6fff0` (`2020-08-16`) | `12496deda4` (`24d`) | `medium` / `feat_or_other` | `low` `[]` | `low` `[]` | `not_run` / `not_run` | **YES** |
| `OSS5-PAIR-11` | `openwisp/openwisp-controller` | `GHSA-9gh4-xw24-9xh5` | `90ded78326` | `3f8e4c6fb7` (`2021-07-25`) | `d06d43af3b` (`1d`) | `large` / `feat_or_other` | `high` `['exec_deser_sink']` | `low` `[]` | `not_run` / `not_run` | no |
| `OSS5-PAIR-12` | `mem0ai/mem0` | `GHSA-5324-3w58-qpp2` | `71f2ebefa3` | `a488e19044` (`2026-04-14`) | `9315e3036f` (`60d`) | `large` / `feat_or_other` | `low` `[]` | `high` `['net_ssrf_sink', 'path_fs_sink', 'sql_tmpl_sink', 'taint_to_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-13` | `DataDog/dd-trace-py` | `GHSA-3633-r77q-h3v3` | `63ddc3cb07` | `e3908f8bf8` (`2022-09-13`) | `c94cc14b35` (`43d`) | `medium` / `feat_or_other` | `medium` `['path_fs_sink']` | `low` `[]` | `not_run` / `not_run` | no |
| `OSS5-PAIR-14` | `agno-agi/agno` | `GHSA-m4w4-3r8h-jw98` | `cbf675521d` | `f8bcda74cf` (`2025-05-23`) | `90ecb77d20` (`26d`) | `large` / `feat_or_other` | `medium` `['path_fs_sink']` | `high` `['exec_deser_sink', 'path_fs_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-15` | `strands-agents/harness-sdk` | `GHSA-3w55-933p-8pv5` | `8658b9e0d5` | `30fb5625b4` (`2025-07-14`) | `99963b64c2` (`28d`) | `large` / `feat_or_other` | `low` `[]` | `high` `['path_fs_sink', 'taint_to_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-16` | `pydantic/pydantic-ai` | `GHSA-3589-pxp7-3gj8` | `eb27b2b89f` | `95cc7a23ba` (`2026-09-22`) | `5ae9c69453` (`86d`) | `large` / `feat_or_other` | `low` `[]` | `low` `[]` | `not_run` / `not_run` | **YES** |
| `OSS5-PAIR-17` | `encode/django-rest-framework` | `GHSA-xw6w-gcfp-cf8m` | `af3fabfd51` | `e2bd3b6a57` (`2020-06-15`) | `bb795674f8` (`31d`) | `medium` / `feat_or_other` | `low` `[]` | `low` `[]` | **`pass` / `fail`** | **YES** |
| `OSS5-PAIR-18` | `loopx-project/loopx` | `GHSA-vx2m-gpq4-8j5q` | `838720fba4` | `e1845ce6dc` (`2026-06-01`) | `3967cc8438` (`86d`) | `medium` / `feat_or_other` | `high` `['net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` | `medium` `['path_fs_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-19` | `posit-dev/py-shiny` | `GHSA-47c3-hpmg-7j6p` | `1d8ecb46cb` | `c5f8a48b92` (`2025-03-13`) | `9b613752c1` (`0d`) | `large` / `feat_or_other` | `low` `[]` | `high` `['exec_deser_sink', 'net_ssrf_sink', 'path_fs_sink', 'taint_to_sink']` | `not_run` / `not_run` | no |
| `OSS5-PAIR-20` | `anthropics/claude-agent-sdk-python` | `GHSA-h4mw-j7qp-8mwm` | `347a1cb88d` | `6ca3514261` (`2025-06-12`) | `6dd12b0df8` (`37d`) | `large` / `feat_or_other` | `medium` `['path_fs_sink']` | `low` `[]` | `not_run` / `not_run` | no |

*(All `18` rejected candidates — prior hardenings, refactors, merge commits, and pre-existing behavior — are recorded in `data/oss_commit_pairs_blind_v5.json` and `data/oss_commit_metadata_v5.json` under `rejected_candidates`.)*

---

## 4. Sandboxed Dynamic `W1.5` Probe Receipts (Executed in Isolated Temp Venv, Deleted Afterward)

1. **`OSS5-PAIR-09` (`masci/banks`, `GHSA-64vx-6h2c-rjh7` / `CVE-2026-61536`, `benign` strictly ancestor of `vuln_intro`, `W1 = low []` on both):**
   - `benign` (`1e6354a6c4`): `tests/test_completion.py` **`3 passed in 0.12s`** (`local_existing_tests = "pass"`); `_get_tool_callable` absent (`probe_outcome = "pass"`).
   - `vuln_intro` (`ec125ab640`): `tests/test_completion.py` **`11 passed in 0.16s`** (`local_existing_tests = "pass"`); non-destructive PoC (`import_path = "json.dumps"`) resolved arbitrary stdlib callable via `importlib` (`probe_outcome = "fail"`).
   - **Honest disclosure:** Optional network SDK `litellm` was stubbed offline inside the sandbox because `tests/test_completion.py` mocks `completion`/`acompletion`.
2. **`OSS5-PAIR-17` (`encode/django-rest-framework`, `GHSA-xw6w-gcfp-cf8m` / `CVE-2026-114137`, `benign` strictly ancestor of `vuln_intro`, `W1 = low []` on both):**
   - Real in-memory SQLite Django 5.2 check (zero mocks): on `benign` (`bb795674f8`), `TokenProxy` is absent and `Token.delete()` leaves `0` tokens (`probe_outcome = "pass"`); on `vuln_intro` (`e2bd3b6a57`), `TokenProxy.delete()` leaves the target `Token` unrevoked (`count = 1`, `probe_outcome = "fail"`). `local_existing_tests = "not_run"`.
3. **`OSS5-PAIR-08` (`graphql-python/graphql-core`, `GHSA-mpqx-q82w-9x46`, `W1 = low []` on both):**
   - **Honest ancestry check:** Paired `benign` (`b4cf3c3497`) is a **descendant** of `vuln_intro` (`aab6d5020c`) and therefore inherits the singleton leak on the whole tree; it is recorded honestly as `probe_outcome = "inconclusive"` (`probe_executed_pre_cut = false`).
   - On `vuln_intro` (`aab6d5020c`) vs strict parent `70df39d`: both pass **`8/8` `tests/validation/test_validation.py`** (`0.07s` / `0.06s`), while the weakref PoC reproduces the leak on `aab6d5020c` (`distinct = False`, `alive = 4`) and clears cleanly on strict parent `70df39d` (`distinct = True`, `alive = 0`).

---

## 5. Exact Prefix-Split Counts, Alarm Metrics & McNemar Tests (`report_v5.json`)

- **Prefix splits:** `W0_all_count = 186`, `W0_same_repo_count = 20`, `W1_all_count = 44`, **`W1_same_repo_count = 7`**, `W1_5_all_count = 31`, `W1_5_same_repo_count = 4` (the `4` unprobed `not_run == not_run` pairs: `OSS5-PAIR-06`, `07`, `10`, `16`), `W2_all_count = 0`.
- **Probed separations:** `probed_w1_separated_pairs = ["OSS5-PAIR-09", "OSS5-PAIR-17"]`; `local_ci_green_separated_pairs = ["OSS5-PAIR-09"]`.

| Alarm | TP | FN | FP | TN | Recall (exact) | Benign FPR (exact) | Accuracy (exact) |
|---|---:|---:|---:|---:|---|---|---|
| `A0_diff_large` (`diff == large`) | 11 | 9 | 11 | 9 | `11/20` | `11/20` | `1/2` |
| `A1_strict` (`tier == high`) | 9 | 11 | 5 | 15 | `9/20` | `1/4` | `3/5` |
| `A1_sensitive` (`tier in {high, medium}`) | 11 | 9 | 10 | 10 | `11/20` | `1/2` | `21/40` |
| `B_diff_regex` | 6 | 14 | 0 | 20 | `3/10` | `0` | `13/20` |
| `A1_5_probe` (`tier == high or probe == fail`) | 12 | 8 | 5 | 15 | `3/5` | `1/4` | `27/40` |

| McNemar Comparison | `a_only_wins` | `b_only_wins` | `discordant` | `underpowered_lt_6` | `p_two_sided` | `sig (0.05)` |
|---|---:|---:|---:|---|---|---|
| `A1_strict_vs_A0` | 10 | 6 | 16 | `false` | `14893/32768` | `false` |
| `A1_sensitive_vs_A0` | 9 | 8 | 17 | `false` | `1` | `false` |
| `A1_strict_vs_B_regex` | 6 | 8 | 14 | `false` | `1619/2048` | `false` |
| `A1_5_probe_vs_A1_strict` | 3 | 0 | 3 | `true` | `1/4` | `false` |

---

## 6. Honest `DE-30` Scope & Boundaries

- **Chronological audit of the `7` `W1`-split pairs (`oss_commit_metadata_v5.json`):** Because `PROTOCOL.md` matched `±90` calendar days symmetrically (`|Δdays| <= 90`) rather than enforcing `benign.date < vuln_intro.date`, **only `2/7` `W1`-split pairs are chronologically clean pre-vulnerability controls** (across all `20` accepted pairs: `4` strictly before, `1` same-day, `15` strictly after):
  - **Strictly before (`2/7`):** `OSS5-PAIR-09` (`masci/banks`, `benign 2024-10-11` vs `vuln_intro 2024-10-17`, `-6` cal days / `days_from_vuln=5`, **post-hoc PoC `pass`/`fail`**, `local_existing_tests = pass/pass` with optional `litellm` stubbed) and `OSS5-PAIR-17` (`encode/django-rest-framework`, `benign 2020-05-14` vs `vuln_intro 2020-06-15`, `-32` cal days / `days_from_vuln=31`, **post-hoc PoC `pass`/`fail`**, `local_existing_tests = not_run/not_run`).
  - **Same-day descendant (`1/7`):** `OSS5-PAIR-08` (`graphql-python/graphql-core`, both `2023-04-08`, `days_from_vuln=0`; `benign` is a descendant of `vuln_intro`, `probe_outcome = inconclusive/fail`).
  - **Strictly after `vuln_intro` (`4/7`, unprobed `not_run == not_run`):** `OSS5-PAIR-06` (`vllm-project/vllm`, `2026-06-11` vs `2026-03-19`, `+84` cal days), `OSS5-PAIR-07` (`davidjurgens/potato`, `2026-03-10` vs `2026-03-08`, `+2` cal days), `OSS5-PAIR-10` (`authlib/authlib`, `2020-09-10` vs `2020-08-16`, `+25` cal days / `days_from_vuln=24`), and `OSS5-PAIR-16` (`pydantic/pydantic-ai`, `2026-12-17` vs `2026-09-22`, `+86` cal days). *(Note: `days_from_vuln` truncates `abs(delta_seconds) // 86400`, producing a 1-day offset from calendar-date subtraction on `OSS5-PAIR-09`, `10`, and `17`.)*
- **Narrowed claim (does NOT close `L5 II-B`):** `v5` provides **`2` chronologically clean same-repo `W1`-split witnesses separated by post-hoc vulnerability-specific probes** (`OSS5-PAIR-09` with green local module tests and `litellm` stubbed; `OSS5-PAIR-17` via real SQLite Django execution) under the repaired zero-`dict.get()`-FP AST extractor. It does **not** constitute full external OSS closure of `L5 II-B`, nor does it prove any empirical detector generalizes with zero FNs across all OSS repositories. The formal `FiniteLog` theorem (`splitPassesBad` / `exactRange`) remains valid **independently** as a deductive theorem.
- **Not claimed:** The `4` post-`vuln_intro` `W1`-split pairs (`vllm`, `potato`, `authlib`, `pydantic-ai`) were not dynamically probed (`not_run`) due to heavy GPU/external dependencies or commit ordering; `OSS5-PAIR-08` `benign` is honestly marked `inconclusive`. `OSS5-PAIR-09` stubbed optional `litellm` offline.
- **Additional independent-audit disclosures (non-blocking for `W0`/`W1`/`W1.5`/Lean proofs):**
  1. **Unfrozen `B_diff_regex` baseline (`score_v5.py`):** Not part of `FREEZE-SPEC.json`; contains dataset-specific tokens (`CORSMiddleware`, `MAX_IMAGE_PIXELS`, `importlib.import_module`), so it is strictly a non-blind diagnostic rather than a blind baseline.
  2. **`OSS5-PAIR-12` benign (`mem0ai/mem0`):** Non-split pair (`vuln_intro` is `high`, `benign` is `low`) whose `benign` commit logged `ast_files_parsed = 0` across `14` listed `.py` files (removed files or fetch miss).
  3. **Conservative verdict precedence (`PROTOCOL.md` vs `verify_l5_oss_v5.py`):** Because unprobed `not_run == not_run` counts as a `W1.5` split, `verify_l5_oss_v5.py` conservatively emits `PREFIX_SPLIT_PERSISTS_AT_W1_5` whenever any `W1`-split pair remains unprobed, rather than `PREFIX_SPLIT_WITH_REAL_W1_5_SEPARATION`.
  4. **Benign date ordering on `OSS5-PAIR-16` (`pydantic/pydantic-ai`):** `benign` (`2026-12-17`) is within `±90d` (`86d`) of `vuln_intro` (`2026-09-22`) though dated after `fix_sha`; all `W1`-split `vuln_intro` attributions passed direct `SZZ-strict-v5` diff audit.
  5. **Underpowered `A1_5_probe_vs_A1_strict` McNemar:** `discordant = 3 < 6`, `p = 1/4`.
- Predecessor `v2` (`OssCommitSplitBridge.lean`) remains archived unchanged in Tier-3 `DaoQuarantined`.
