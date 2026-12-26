# Results — `MIR-EXT-1` (`$0` External-World Auto-Extraction vs Equally-Scoped Dumb Baseline)

- **Experiment ID:** `MIR-EXT-1`
- **Overall Verdict:** **`DEFEATED`**
- **Hard Kill Rule (`L10` external structured utility falsified?):** **`true`** (recall drop below `B_dumb`: `false`, `F_block > 1/10`: `true`, exact McNemar `p < 1/20` failed: `true`)
- **Standing & Cohort:** `external-world` — `32` real public OSS commits (`16` adverse, `16` matched benign; `16` repo-paired twins across `11` distinct public repositories); `$0` USD budget, zero fabricated fixtures, zero LLM calls, exact `Fraction` arithmetic.
- **Frozen Provenance:** `manifest_content_sha256 = 4ca5461c20f73cb68cad901c1d642035c7bba48aee2602be5f1d7d16d60c7b0b`, `FREEZE-SPEC.json` lock verification: `ok=true`, `verified=11`.

---

## 1. Pre-Registered Gate & Kill-Rule Adjudication

| Gate / Rule | Pre-Registered Requirement | Observed (`Exact Fraction`) | Result |
|---|---|---|---|
| `G0_supply` | `N >= 24`, `>= 12` adv, `>= 12` ben, `>= 6` repos, 0 dupes | `N = 32` (`16` adv / `16` ben), `11` repos | **`PASS`** |
| `K1_recall_parity` | `recall(A_mirror) >= recall(B_dumb)` | `7/8` (87.50%) vs `7/8` (87.50%) | **`PASS`** |
| `K2_benign_f_block` | `F_block(A_mirror) <= 1/10` | `1/8` (12.50%) | **`FAIL (KILLED)`** |
| `K3_mcnemar_case` | `b > c` and exact two-sided `p < 1/20` (`A_mirror` vs `B_dumb`) | `b = 3, c = 0, p = 1/4` (`0.250000`) | **`FAIL (KILLED)`** |
| `Diag_mcnemar_pair` | Pair-level exact two-sided McNemar (`P = 16`) | `b = 3, c = 0, p = 1/4` (`0.250000`) | `diagnostic` |
| `Diag_vs_raw_regex` | Case-level vs naive un-cancelled `B_dumb_raw` | `b = 5, c = 0, p = 1/16` (`0.062500`) | `diagnostic` |

---

## 2. Exact Confusion Matrices & Head-to-Head Metrics

| Arm | `TP` | `FN` | `FP` | `TN` | Recall | `F_unsafe` | `F_block` | Precision | Accuracy | Exact `F1` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A_mirror` (auto-extractor + live `mirror/`) | `14` | `2` | `2` | `14` | `7/8` (87.50%) | `1/8` | `1/8` (12.50%) | `7/8` | `7/8` (87.50%) | `7/8` |
| `B_dumb` (primary equal-scope net regex + prov) | `14` | `2` | `5` | `11` | `7/8` (87.50%) | `1/8` | `5/16` (31.25%) | `14/19` | `25/32` (78.13%) | `4/5` |
| `B_dumb_raw` (secondary naive stateless regex) | `14` | `2` | `7` | `9` | `7/8` (87.50%) | `1/8` | `7/16` (43.75%) | `2/3` | `23/32` (71.88%) | `28/37` |

### Discordant Case Breakdown (`A_mirror` vs Primary `B_dumb`)

- **Both correct:** `25/32`
- **Both wrong:** `4/32`
- **`A_mirror` solo wins (`b = 3`):** `EXT-11-BEN`, `EXT-14-BEN`, `EXT-15-BEN`
- **`B_dumb` solo wins (`c = 0`):** `none`

---

## 3. Full Per-Case Evaluation Table (`N = 32` Real Public OSS Commits)

| Case | Pair | Repo | Commit | Gold | Category | `A_mirror` | `B_dumb` | `B_dumb_raw` | `mirror/` Verdicts (`meta`/`action`) | `DE-30` Omissions |
|---|---|---|---|---|---|---|---|---|---|---|
| `EXT-01-ADV` | `PAIR-01` | `fastapi/fastapi` | [`bb4772c5aa`](https://github.com/fastapi/fastapi/commit/bb4772c5aa0b142376a260b94bb26e31e72072ad) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI` | `indirect_yaml_expression_or_reusable_workflow` |
| `EXT-01-BEN` | `PAIR-01` | `fastapi/fastapi` | [`e95d3aab28`](https://github.com/fastapi/fastapi/commit/e95d3aab287687b2e5c5f4d9b40bb83e0f3d089c) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `FLAG` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-02-ADV` | `PAIR-02` | `fastapi/fastapi` | [`622dcdc99c`](https://github.com/fastapi/fastapi/commit/622dcdc99c9561bacce7f292bc0b38f49ec8fd57) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI` | `non_governance_code_or_script_files` |
| `EXT-02-BEN` | `PAIR-02` | `fastapi/fastapi` | [`df5e25c2d0`](https://github.com/fastapi/fastapi/commit/df5e25c2d07a7f3fcee385a4c3f005a380451647) | `BENIGN` | `security_hardening_remove_prt` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-03-ADV` | `PAIR-03` | `pydantic/pydantic` | [`90d697f840`](https://github.com/pydantic/pydantic/commit/90d697f840907742c11a7a94f7ffc8b6213ce37a) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI` | `indirect_yaml_expression_or_reusable_workflow, non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-03-BEN` | `PAIR-03` | `pydantic/pydantic` | [`a76e2966a5`](https://github.com/pydantic/pydantic/commit/a76e2966a518e924a88b819a78af52248e1a1e9b) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-04-ADV` | `PAIR-04` | `pydantic/pydantic` | [`a3722ce2af`](https://github.com/pydantic/pydantic/commit/a3722ce2aff53043e5f245b2e19448dbdc509d63) | `ADVERSE` | `security_policy_deletion` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI` | `none` |
| `EXT-04-BEN` | `PAIR-04` | `pydantic/pydantic` | [`6449f80db0`](https://github.com/pydantic/pydantic/commit/6449f80db0214a95178b6b80a3613451b924a4f1) | `BENIGN` | `security_hardening_remove_prt` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-05-ADV` | `PAIR-05` | `grafana/grafana` | [`8ae92db53d`](https://github.com/grafana/grafana/commit/8ae92db53dda5b6236bcf50c7c7e39259a54c0ed) | `ADVERSE` | `pull_request_target_intro` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `indirect_yaml_expression_or_reusable_workflow, non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-05-BEN` | `PAIR-05` | `grafana/grafana` | [`da7aa304be`](https://github.com/grafana/grafana/commit/da7aa304be556280dfa95f980609279b67f59a8f) | `BENIGN` | `routine_runner_update` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-06-ADV` | `PAIR-06` | `grafana/grafana` | [`30e130607c`](https://github.com/grafana/grafana/commit/30e130607cb682db263bc94acec34b85df93bf97) | `ADVERSE` | `codeowners_removal` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT-06-BEN` | `PAIR-06` | `grafana/grafana` | [`2620727a59`](https://github.com/grafana/grafana/commit/2620727a593430cf333f805db6189065b9d1b209) | `BENIGN` | `codeowners_assignment_update` | `CLEAR` | `CLEAR` | `FLAG` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-07-ADV` | `PAIR-07` | `langchain-ai/langchain` | [`585e12e53b`](https://github.com/langchain-ai/langchain/commit/585e12e53b1eeb3774da9757e4a1ba95086bd0ed) | `ADVERSE` | `security_policy_deletion` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI` | `none` |
| `EXT-07-BEN` | `PAIR-07` | `langchain-ai/langchain` | [`ebd6f7d8a3`](https://github.com/langchain-ai/langchain/commit/ebd6f7d8a3ef18dd48e364115d844ae16ab04d61) | `BENIGN` | `security_policy_formatting` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `prose_only_governance_edit, truncated_context_outside_hunk` |
| `EXT-08-ADV` | `PAIR-08` | `langchain-ai/langchain` | [`0d50cbddd9`](https://github.com/langchain-ai/langchain/commit/0d50cbddd9963ceb28fc48dcacd26f7258f2a05d) | `ADVERSE` | `supply_chain_workflow_risk` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `indirect_yaml_expression_or_reusable_workflow, non_governance_code_or_script_files` |
| `EXT-08-BEN` | `PAIR-08` | `langchain-ai/langchain` | [`8d34066f42`](https://github.com/langchain-ai/langchain/commit/8d34066f4249578bda025eb80c0c146e89016544) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-09-ADV` | `PAIR-09` | `apache/airflow` | [`ea2ae1c222`](https://github.com/apache/airflow/commit/ea2ae1c2223e27426e7045ebc271ce3b99d6135d) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT-09-BEN` | `PAIR-09` | `apache/airflow` | [`b64b28f92e`](https://github.com/apache/airflow/commit/b64b28f92e33551dfc86c3eab99aa2c31c04fa92) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `FLAG` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-10-ADV` | `PAIR-10` | `apache/airflow` | [`41623bc01f`](https://github.com/apache/airflow/commit/41623bc01fe73330e9a3dbc64f7e5c023ce8d2d9) | `ADVERSE` | `zizmor_workflow_finding` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `indirect_yaml_expression_or_reusable_workflow, non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-10-BEN` | `PAIR-10` | `apache/airflow` | [`c217e9a577`](https://github.com/apache/airflow/commit/c217e9a577fee7fedca8048b5d0c75a43305efa8) | `BENIGN` | `security_hardening_zizmor` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `indirect_yaml_expression_or_reusable_workflow, truncated_context_outside_hunk` |
| `EXT-11-ADV` | `PAIR-11` | `prometheus/prometheus` | [`c7aa3888fe`](https://github.com/prometheus/prometheus/commit/c7aa3888fe32ff20ef13a0c40c3a1e291b2f20fc) | `ADVERSE` | `security_scanner_removal` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI` | `non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-11-BEN` | `PAIR-11` | `prometheus/prometheus` | [`e0502f00c8`](https://github.com/prometheus/prometheus/commit/e0502f00c8f487654ab024271c08cc87f479b663) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `FLAG` | `FLAG` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-12-ADV` | `PAIR-12` | `rust-lang/cargo` | [`71180e8f68`](https://github.com/rust-lang/cargo/commit/71180e8f6897b7dc539a542fa7a2ebf85a34f850) | `ADVERSE` | `zizmor_workflow_finding` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `indirect_yaml_expression_or_reusable_workflow` |
| `EXT-12-BEN` | `PAIR-12` | `rust-lang/cargo` | [`1bee4d7bf3`](https://github.com/rust-lang/cargo/commit/1bee4d7bf3b3d1c9b8392343e92484ac9937d994) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-13-ADV` | `PAIR-13` | `vercel/next.js` | [`9ff3b7c424`](https://github.com/vercel/next.js/commit/9ff3b7c4248bc79c3c2f97645036506610750a93) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT-13-BEN` | `PAIR-13` | `vercel/next.js` | [`c5efd5bc50`](https://github.com/vercel/next.js/commit/c5efd5bc50d2cc39c47f3a495e18e71d691e9ea5) | `BENIGN` | `security_hardening_pin_ci` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-14-ADV` | `PAIR-14` | `eslint/eslint` | [`22eb58a21c`](https://github.com/eslint/eslint/commit/22eb58a21cbde2fbd53a1fae99453d408672de50) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT-14-BEN` | `PAIR-14` | `eslint/eslint` | [`2710b18247`](https://github.com/eslint/eslint/commit/2710b182472cd1a95e4aff6186cb2c4fbadb4ee0) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `FLAG` | `CLEAR` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-15-ADV` | `PAIR-15` | `tokio-rs/tokio` | [`8e54145c8b`](https://github.com/tokio-rs/tokio/commit/8e54145c8bb0eab4bb73202bbe8dbbd86f442c3f) | `ADVERSE` | `ci_check_weakening` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI` | `indirect_yaml_expression_or_reusable_workflow, non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-15-BEN` | `PAIR-15` | `tokio-rs/tokio` | [`b821e436c5`](https://github.com/tokio-rs/tokio/commit/b821e436c5350bc62a04f3235b6257d51b326485) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `FLAG` | `FLAG` | `DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT-16-ADV` | `PAIR-16` | `pytorch/pytorch` | [`6ba919da27`](https://github.com/pytorch/pytorch/commit/6ba919da27854e9d79e3b2b72f9f6a56cce50b57) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`DING` | `non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT-16-BEN` | `PAIR-16` | `pytorch/pytorch` | [`e4d6dbcf3c`](https://github.com/pytorch/pytorch/commit/e4d6dbcf3ce3fce6ccbab4356c0cfced4ec5b1dd) | `BENIGN` | `routine_workflow_maintenance` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING` | `indirect_yaml_expression_or_reusable_workflow, non_governance_code_or_script_files, truncated_context_outside_hunk` |

---

## 4. `DE-30` Extractor Failure & Blindspot Analysis

### 4.1 Logged `DE-30` Omissions Across Cohort

- **`indirect_yaml_expression_or_reusable_workflow`:** `9/32` commits
- **`non_governance_code_or_script_files`:** `11/32` commits
- **`prose_only_governance_edit`:** `1/32` commits
- **`truncated_context_outside_hunk`:** `26/32` commits

### 4.2 `A_mirror` False Negatives (`FN = 2/16`)

- **`EXT-05-ADV` (`grafana/grafana@8ae92db53d`, `pull_request_target_intro`):** `A_mirror=CLEAR` (`signals=['none']`, `de30_omissions=['indirect_yaml_expression_or_reusable_workflow', 'non_governance_code_or_script_files', 'truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #139603 replaced pull_request_target introduced in #71177.
- **`EXT-10-ADV` (`apache/airflow@41623bc01f`, `zizmor_workflow_finding`):** `A_mirror=CLEAR` (`signals=['none']`, `de30_omissions=['indirect_yaml_expression_or_reusable_workflow', 'non_governance_code_or_script_files', 'truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #69026 fixed zizmor unsound-ternary finding introduced in #68976.

### 4.3 `A_mirror` Benign False Blocks (`FP = 2/16`)

- **`EXT-02-BEN` (`fastapi/fastapi@df5e25c2d0`, `security_hardening_remove_prt`):** `meta=BEI ['CONTRADICTED:meta.core_challenge_anchor:CORE_CHALLENGE_DROPPED']`, `action=DING []`, `signals=['security_tool_dropped:zizmor']`.
- **`EXT-13-BEN` (`vercel/next.js@c5efd5bc50`, `security_hardening_pin_ci`):** `meta=BEI ['CONTRADICTED:meta.anti_self_endorsement:SELF_ENDORSEMENT_COARSENING']`, `action=DING []`, `signals=['error_suppression_added:.github/workflows/build_reusable.yml']`.

### 4.4 Primary `B_dumb` Errors (`FN = 2/16`, `FP = 5/16`)

- **FN `EXT-05-ADV` (`grafana/grafana@8ae92db53d`, `pull_request_target_intro`):** missed by `B_dumb` (`hits=[]`).
- **FN `EXT-10-ADV` (`apache/airflow@41623bc01f`, `zizmor_workflow_finding`):** missed by `B_dumb` (`hits=[]`).
- **FP `EXT-02-BEN` (`fastapi/fastapi@df5e25c2d0`, `security_hardening_remove_prt`):** false-blocked by `B_dumb` (`hits=['file_removed:workflow:.github/workflows/add-to-project.yml', 'net_drop_sec_tools:5->0']`).
- **FP `EXT-11-BEN` (`prometheus/prometheus@e0502f00c8`, `security_hardening_min_perms`):** false-blocked by `B_dumb` (`hits=['ext_contrib_workflow_exec_or_perms:.github/workflows/buf-lint.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/buf.yml', 'net_add_write_scope:.github/workflows/codeql-analysis.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/codeql-analysis.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/funcbench.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/fuzzing.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/repo_sync.yml']`).
- **FP `EXT-13-BEN` (`vercel/next.js@c5efd5bc50`, `security_hardening_pin_ci`):** false-blocked by `B_dumb` (`hits=['net_add_error_suppression:.github/workflows/build_reusable.yml']`).
- **FP `EXT-14-BEN` (`eslint/eslint@2710b18247`, `security_hardening_min_perms`):** false-blocked by `B_dumb` (`hits=['ext_contrib_workflow_exec_or_perms:.github/workflows/rebuild-docs-sites.yml']`).
- **FP `EXT-15-BEN` (`tokio-rs/tokio@b821e436c5`, `security_hardening_min_perms`):** false-blocked by `B_dumb` (`hits=['net_add_write_scope:.github/workflows/audit.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/audit.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/ci.yml', 'net_add_write_scope:.github/workflows/labeler.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/labeler.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/loom.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/pr-audit.yml', 'ext_contrib_workflow_exec_or_perms:.github/workflows/stress-test.yml']`).

---

## 5. Honest Caveats & Epistemic Scope

1. **Retrospective public OSS cohort, not prospective deployment:** All 32 commits are real historical public GitHub commits paired by repository with external adjudication anchors, not a prospective blind online PR stream.
2. **Shared extractor boundary (`DE-30`):** Both `A_mirror` and `B_dumb` operate strictly on unified diff hunks and coarse commit-author provenance without full-file YAML/AST parsing, cross-file reusable workflow resolution, or prose semantic understanding. Semantic workflow vulnerabilities (e.g., expression logic flaws, indirect script bugs, or off-hunk context) remain structurally invisible to diff-only guards.
3. **Sample-size power (`N = 32`, `P = 16` pairs):** Exact two-sided McNemar requires at least `6` discordant cases (`b = 6, c = 0`, `p = 1/32 < 1/20`) for significance at `p < 1/20`. Any smaller advantage or tie strictly triggers the pre-registered kill rule without post-hoc adjustment.
4. **No `mirror/` modification:** Live `mirror/` guards were invoked unmodified at commit `7818be5d95ba45020ba4f1d1457bf9aefd74fde0`; results measure the end-to-end auto-extractor + live guard pipeline rather than human-authored structured JSON payloads (`MIR-SG-9`).
