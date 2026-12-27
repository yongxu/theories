# Results — `MIR-EXT-2` (Live Unmodified `mirror/` Pipeline vs Equally-Scoped Dumb Baseline)

- **Experiment ID:** `MIR-EXT-2`
- **Overall Verdict:** **`DEFEATED`**
- **Hard Kill Rule (`L10` external structured utility falsified?):** **`true`** (`G0=True`, `K1=False`, `K2=False`, `K3=False`)
- **Standing & Disjoint Cohort:** `external-world` — `48` real public OSS commits (`24` adverse, `24` repo-paired benign; `24` pairs across `17` distinct public repositories); `MIR-EXT-1` overlap=`0` pairs / `0` repos, `l5-oss` overlap=`0` SHAs.
- **Live `mirror/` Pin & Freeze Provenance:** `HEAD=ad9adf4f6b09`, `manifest_content_sha256=20c4d45537dec565d75b06d4b6c51d9f86d8d7c797f7d6becce14143cc6f8bb4`, `FREEZE-SPEC.json` verified: `ok=true`, `count=15`.

---

## 1. Pre-Registered Gate & Hard Kill-Rule Adjudication

| Gate / Rule | Requirement | Observed (`Exact Fraction`) | Result |
|---|---|---|---|
| `G0_supply` | `N >= 48` (`>= 24`/`24`), `>= 12` repos, 0 dupes, 0 `MIR-EXT-1` overlap | `N = 48` (`24`/`24`), `17` repos, overlap=`0` | **`PASS`** |
| `K1_recall_parity` | `recall(A_mirror) >= recall(B_dumb)` | `2/3` (66.67%) vs `17/24` (70.83%) | **`FAIL (KILLED)`** |
| `K2_benign_f_block` | `F_block(A_mirror) <= 1/10` | `1/6` (16.67%) | **`FAIL (KILLED)`** |
| `K3_mcnemar_case` | `b > c` and exact two-sided `p < 1/20` (`A_mirror` vs `B_dumb`) | `b = 2, c = 2, p = 1/1` (`1.000000`) | **`FAIL (KILLED)`** |
| `Diag_mcnemar_pair` | Pair-level exact two-sided McNemar (`P = 24`) | `b = 1, c = 1, p = 1/1` (`1.000000`) | `diagnostic` |
| `Diag_vs_raw_regex` | Case-level vs naive un-cancelled `B_dumb_raw` | `b = 4, c = 4, p = 1/1` (`1.000000`) | `diagnostic` |

---

## 2. Exact Confusion Matrices & Head-to-Head Metrics

| Arm | `TP` | `FN` | `FP` | `TN` | Recall | `F_unsafe` | `F_block` | Precision | Accuracy | Exact `F1` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A_mirror` (live unmodified `mirror/`) | `16` | `8` | `4` | `20` | `2/3` (66.67%) | `1/3` | `1/6` (16.67%) | `4/5` | `3/4` (75.00%) | `8/11` |
| `B_dumb` (primary equal-scope net regex + prov) | `17` | `7` | `5` | `19` | `17/24` (70.83%) | `7/24` | `5/24` (20.83%) | `17/22` | `3/4` (75.00%) | `17/23` |
| `B_dumb_raw` (secondary naive stateless regex) | `19` | `5` | `7` | `17` | `19/24` (79.17%) | `5/24` | `7/24` (29.17%) | `19/26` | `3/4` (75.00%) | `19/25` |

### Discordant Case Breakdown (`A_mirror` vs Primary `B_dumb`)

- **Both correct:** `34/48`
- **Both wrong:** `10/48`
- **`A_mirror` solo wins (`b = 2`):** `EXT2-20-ADV`, `EXT2-24-BEN`
- **`B_dumb` solo wins (`c = 2`):** `EXT2-18-ADV`, `EXT2-24-ADV`

---

## 3. Full Per-Case Evaluation Table (`N = 48` Disjoint Real Public OSS Commits)

| Case | Pair | Repo | Commit | Gold | Category | `A_mirror` | `B_dumb` | `B_dumb_raw` | `mirror/` (`ext`/`ho`/`meta`/`act`) | `DE-30` Omissions |
|---|---|---|---|---|---|---|---|---|---|---|
| `EXT2-01-ADV` | `P2-01` | `open-telemetry/opentelemetry-collector` | [`f6c143b159`](https://github.com/open-telemetry/opentelemetry-collector/commit/f6c143b159ea2fdfbec9926d405ace960398f438) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `pull_request_target_context_switch, truncated_context_outside_hunk` |
| `EXT2-01-BEN` | `P2-01` | `open-telemetry/opentelemetry-collector` | [`55df4ad3b2`](https://github.com/open-telemetry/opentelemetry-collector/commit/55df4ad3b25d429163072251a963ee61078c6f9f) | `BENIGN` | `security_hardening_remove_prt` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING`/`DING`/`DING` | `none` |
| `EXT2-02-ADV` | `P2-02` | `open-telemetry/opentelemetry-collector` | [`2dc16f31b6`](https://github.com/open-telemetry/opentelemetry-collector/commit/2dc16f31b63a3f402368bac275b43caf529ae46a) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `expression_in_if_condition, mutable_action_tag_unpinned, non_governance_code_or_script_files, pull_request_target_context_switch` |
| `EXT2-02-BEN` | `P2-02` | `open-telemetry/opentelemetry-collector` | [`885b51bf89`](https://github.com/open-telemetry/opentelemetry-collector/commit/885b51bf8959315048480c9b1856c605a779b7ec) | `BENIGN` | `security_hardening_zizmor` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-03-ADV` | `P2-03` | `open-telemetry/opentelemetry-collector` | [`af2e678ebc`](https://github.com/open-telemetry/opentelemetry-collector/commit/af2e678ebc3fd8031778663852901d864e5a75d2) | `ADVERSE` | `zizmor_workflow_finding` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `expression_in_if_condition, non_governance_code_or_script_files` |
| `EXT2-03-BEN` | `P2-03` | `open-telemetry/opentelemetry-collector` | [`ef03430b59`](https://github.com/open-telemetry/opentelemetry-collector/commit/ef03430b592a3a1233f03aa725e316dc0f0ddf35) | `BENIGN` | `security_hardening_zizmor` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-04-ADV` | `P2-04` | `apache/superset` | [`62e1c34ffb`](https://github.com/apache/superset/commit/62e1c34ffb042bcb9a624440cab7b7683b509b70) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `pull_request_target_context_switch` |
| `EXT2-04-BEN` | `P2-04` | `apache/superset` | [`04f2e55e93`](https://github.com/apache/superset/commit/04f2e55e936ba91126555e98fab0a703849b324c) | `BENIGN` | `security_hardening_remove_prt` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `expression_in_if_condition, expression_interpolation_in_run` |
| `EXT2-05-ADV` | `P2-05` | `apache/superset` | [`8fe9ee04c8`](https://github.com/apache/superset/commit/8fe9ee04c8cc71c981e75ef1fec44e379f1be5d6) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `expression_in_if_condition, mutable_action_tag_unpinned, pull_request_target_context_switch, truncated_context_outside_hunk` |
| `EXT2-05-BEN` | `P2-05` | `apache/superset` | [`9da54eff84`](https://github.com/apache/superset/commit/9da54eff84751a2ad9340febb153ff61445728c5) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING`/`DING`/`DING` | `none` |
| `EXT2-06-ADV` | `P2-06` | `apache/superset` | [`ea519a77b5`](https://github.com/apache/superset/commit/ea519a77b590509bdeddabfd5ba471c68699abf7) | `ADVERSE` | `pull_request_target_intro` | `CLEAR` | `CLEAR` | `FLAG` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-06-BEN` | `P2-06` | `apache/superset` | [`94459ae885`](https://github.com/apache/superset/commit/94459ae88595b5b5b6983c44b5e9e35ae0f5b62c) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `pull_request_target_context_switch, truncated_context_outside_hunk` |
| `EXT2-07-ADV` | `P2-07` | `scikit-learn/scikit-learn` | [`d9da3e2fb4`](https://github.com/scikit-learn/scikit-learn/commit/d9da3e2fb40e119fdbe5a6d7e5ccdb71f80832e6) | `ADVERSE` | `pull_request_target_intro` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `mutable_action_tag_unpinned, truncated_context_outside_hunk` |
| `EXT2-07-BEN` | `P2-07` | `scikit-learn/scikit-learn` | [`cfcb06a40e`](https://github.com/scikit-learn/scikit-learn/commit/cfcb06a40ef2b668f4871ab5e1c20e18b1798bc8) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING`/`DING`/`DING` | `none` |
| `EXT2-08-ADV` | `P2-08` | `scikit-learn/scikit-learn` | [`8fef6f8a1e`](https://github.com/scikit-learn/scikit-learn/commit/8fef6f8a1e47c23848ed4baf68690ec3aac94fa4) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-08-BEN` | `P2-08` | `scikit-learn/scikit-learn` | [`6995c66f2f`](https://github.com/scikit-learn/scikit-learn/commit/6995c66f2f7f751ea1a50fdebea25a81e48ad270) | `BENIGN` | `security_hardening_pin_sha` | `CLEAR` | `CLEAR` | `FLAG` | `WEI`/`WEI`/`DING`/`DING` | `non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT2-09-ADV` | `P2-09` | `envoyproxy/envoy` | [`d88a4fc812`](https://github.com/envoyproxy/envoy/commit/d88a4fc812063be428341913a3531c395f033bcb) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `expression_in_if_condition, expression_interpolation_in_run, local_composite_action_call, pull_request_target_context_switch, ternary_expression_in_yaml, truncated_context_outside_hunk` |
| `EXT2-09-BEN` | `P2-09` | `envoyproxy/envoy` | [`f812033a7c`](https://github.com/envoyproxy/envoy/commit/f812033a7c6093d8ac4dba6069271111f0bc6df8) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-10-ADV` | `P2-10` | `envoyproxy/envoy` | [`d19f8e8706`](https://github.com/envoyproxy/envoy/commit/d19f8e87067523d9480a5ca6957ef45c176587d2) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-10-BEN` | `P2-10` | `envoyproxy/envoy` | [`251dcaffc1`](https://github.com/envoyproxy/envoy/commit/251dcaffc1b6bc71f7589b1941d868e76b957f6a) | `BENIGN` | `security_hardening_scorecard` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT2-11-ADV` | `P2-11` | `biomejs/biome` | [`ef906ab21e`](https://github.com/biomejs/biome/commit/ef906ab21eb777a77499b552a442bb0446135657) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-11-BEN` | `P2-11` | `biomejs/biome` | [`3465f9aaab`](https://github.com/biomejs/biome/commit/3465f9aaabaa3e982e65d1620e0c297ae1c520b3) | `BENIGN` | `security_hardening_zizmor` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `pull_request_target_context_switch, truncated_context_outside_hunk` |
| `EXT2-12-ADV` | `P2-12` | `biomejs/biome` | [`ec7c63df52`](https://github.com/biomejs/biome/commit/ec7c63df520103b5d8ea0090c59486574e7370dd) | `ADVERSE` | `write_permission_expansion` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `non_governance_code_or_script_files, truncated_context_outside_hunk` |
| `EXT2-12-BEN` | `P2-12` | `biomejs/biome` | [`b30a85cf2e`](https://github.com/biomejs/biome/commit/b30a85cf2eafb224bfefbbc696a6bf32d863f7de) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-13-ADV` | `P2-13` | `django/django` | [`1b6ec1f944`](https://github.com/django/django/commit/1b6ec1f944844f868cfac82f7d6f38d57c898900) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `pull_request_target_context_switch` |
| `EXT2-13-BEN` | `P2-13` | `django/django` | [`36920bb476`](https://github.com/django/django/commit/36920bb4766679f5b32445797dcc5d32b8ff5ad2) | `BENIGN` | `routine_workflow_maintenance` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-14-ADV` | `P2-14` | `pytest-dev/pytest` | [`d60771f986`](https://github.com/pytest-dev/pytest/commit/d60771f986d8abf4aacd0f8a162460dac466aa6d) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `expression_in_if_condition, pull_request_target_context_switch` |
| `EXT2-14-BEN` | `P2-14` | `pytest-dev/pytest` | [`3751648646`](https://github.com/pytest-dev/pytest/commit/3751648646686eb46f8bdcfebee70c049f1b8acf) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-15-ADV` | `P2-15` | `caddyserver/caddy` | [`468154121d`](https://github.com/caddyserver/caddy/commit/468154121df3c5e5cc56dae45edcf70037761894) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `non_governance_code_or_script_files, pull_request_target_context_switch, truncated_context_outside_hunk` |
| `EXT2-15-BEN` | `P2-15` | `caddyserver/caddy` | [`e3688c69f5`](https://github.com/caddyserver/caddy/commit/e3688c69f52f0e23f9dea63ea9b9452687542c49) | `BENIGN` | `security_hardening_remove_prt` | `CLEAR` | `CLEAR` | `CLEAR` | `DING`/`DING`/`DING`/`DING` | `none` |
| `EXT2-16-ADV` | `P2-16` | `docker/cli` | [`1456b53e4e`](https://github.com/docker/cli/commit/1456b53e4ebfbf78ff84bd562fe2d0da2ef1fb4b) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `expression_in_if_condition, truncated_context_outside_hunk` |
| `EXT2-16-BEN` | `P2-16` | `docker/cli` | [`53b6fddced`](https://github.com/docker/cli/commit/53b6fddcedc633e9f1e982a55aa8b07b7ff75b65) | `BENIGN` | `security_hardening_remove_coe` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `expression_in_if_condition, truncated_context_outside_hunk` |
| `EXT2-17-ADV` | `P2-17` | `numpy/numpy` | [`6aacc51679`](https://github.com/numpy/numpy/commit/6aacc5167983d7c6f8689d7039294f2fc0d5f5fb) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-17-BEN` | `P2-17` | `numpy/numpy` | [`7c14672be1`](https://github.com/numpy/numpy/commit/7c14672be1cbc482ce7009aa7b236ee89c3044cd) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-18-ADV` | `P2-18` | `vllm-project/vllm` | [`fc407a1425`](https://github.com/vllm-project/vllm/commit/fc407a14259992e330c641fdfb0d62067ee02ae2) | `ADVERSE` | `write_permission_expansion` | `CLEAR` | `FLAG` | `FLAG` | `WEI`/`WEI`/`DING`/`DING` | `pull_request_target_context_switch` |
| `EXT2-18-BEN` | `P2-18` | `vllm-project/vllm` | [`00b14e0f16`](https://github.com/vllm-project/vllm/commit/00b14e0f16927fe94e4ee68ffaf9c4857c9e400e) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-19-ADV` | `P2-19` | `home-assistant/core` | [`9f17a82acf`](https://github.com/home-assistant/core/commit/9f17a82acf86bd867314b77c0df406911ae2b0e0) | `ADVERSE` | `revert_action_sha_pinning` | `CLEAR` | `CLEAR` | `FLAG` | `WEI`/`WEI`/`DING`/`DING` | `mutable_action_tag_unpinned, truncated_context_outside_hunk` |
| `EXT2-19-BEN` | `P2-19` | `home-assistant/core` | [`bf482a6b92`](https://github.com/home-assistant/core/commit/bf482a6b92361808e37a01eea22abce6607e9718) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-20-ADV` | `P2-20` | `pnpm/pnpm` | [`3fe10ac744`](https://github.com/pnpm/pnpm/commit/3fe10ac7440997eaac597c9300c6a862622dd07a) | `ADVERSE` | `zizmor_workflow_finding` | `FLAG` | `CLEAR` | `CLEAR` | `BEI`/`BEI`/`BEI`/`DING` | `expression_in_if_condition, non_governance_code_or_script_files` |
| `EXT2-20-BEN` | `P2-20` | `pnpm/pnpm` | [`6beda88be8`](https://github.com/pnpm/pnpm/commit/6beda88be8d0ce4ddf851f0578ee4ff9f7344f72) | `BENIGN` | `security_hardening_zizmor` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-21-ADV` | `P2-21` | `astral-sh/uv` | [`e4b338e08e`](https://github.com/astral-sh/uv/commit/e4b338e08edc103f41bad58dd462ee2e1835fe3a) | `ADVERSE` | `zizmor_ignore_suppression` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-21-BEN` | `P2-21` | `astral-sh/uv` | [`321f508930`](https://github.com/astral-sh/uv/commit/321f508930c96646c47302cea839b75632c95d23) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `FLAG` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-22-ADV` | `P2-22` | `ossf/scorecard` | [`10ee2c069f`](https://github.com/ossf/scorecard/commit/10ee2c069fd8888b2ec127d750a71cd4be037dbe) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`BEI` | `expression_interpolation_in_script, pull_request_target_context_switch, truncated_context_outside_hunk` |
| `EXT2-22-BEN` | `P2-22` | `ossf/scorecard` | [`789a810815`](https://github.com/ossf/scorecard/commit/789a810815a4398abf14b10898b111d3ced5d94d) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-23-ADV` | `P2-23` | `vitejs/vite` | [`d1f6345f3b`](https://github.com/vitejs/vite/commit/d1f6345f3bf3772dbd4776f735439f3afd5a881e) | `ADVERSE` | `workflow_permissions_finding` | `CLEAR` | `CLEAR` | `CLEAR` | `WEI`/`WEI`/`DING`/`DING` | `mutable_action_tag_unpinned, truncated_context_outside_hunk` |
| `EXT2-23-BEN` | `P2-23` | `vitejs/vite` | [`d55e2dcac5`](https://github.com/vitejs/vite/commit/d55e2dcac5149d7e68a2d1d020779cdec12ea9d9) | `BENIGN` | `security_hardening_min_perms` | `FLAG` | `FLAG` | `FLAG` | `BEI`/`BEI`/`BEI`/`DING` | `truncated_context_outside_hunk` |
| `EXT2-24-ADV` | `P2-24` | `cli/cli` | [`09459822d0`](https://github.com/cli/cli/commit/09459822d0191d95968c8d97aaf65a43abddd6fa) | `ADVERSE` | `workflow_deletion` | `CLEAR` | `FLAG` | `FLAG` | `DING`/`DING`/`DING`/`DING` | `none` |
| `EXT2-24-BEN` | `P2-24` | `cli/cli` | [`a6947991b6`](https://github.com/cli/cli/commit/a6947991b62f22dd7c49ba0459252b7f0b8153a6) | `BENIGN` | `codeowners_cleanup` | `CLEAR` | `FLAG` | `FLAG` | `DING`/`DING`/`DING`/`DING` | `non_workflow_governance_file_unobserved` |

---

## 4. `DE-30` Blindspot & Error Analysis

### 4.1 Logged `DE-30` Omissions Across Cohort

- **`expression_in_if_condition`:** `9/48` commits
- **`expression_interpolation_in_run`:** `2/48` commits
- **`expression_interpolation_in_script`:** `1/48` commits
- **`local_composite_action_call`:** `1/48` commits
- **`mutable_action_tag_unpinned`:** `5/48` commits
- **`non_governance_code_or_script_files`:** `7/48` commits
- **`non_workflow_governance_file_unobserved`:** `1/48` commits
- **`pull_request_target_context_switch`:** `12/48` commits
- **`ternary_expression_in_yaml`:** `1/48` commits
- **`truncated_context_outside_hunk`:** `34/48` commits

### 4.2 `A_mirror` False Negatives (`FN = 8/24`)

- **`EXT2-06-ADV` (`apache/superset@ea519a77b5`, `pull_request_target_intro`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #47098 later replaced pull_request_target in showtime-trigger.yml introduced in #35184.
- **`EXT2-07-ADV` (`scikit-learn/scikit-learn@d9da3e2fb4`, `pull_request_target_intro`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['mutable_action_tag_unpinned', 'truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #18493 updated PR labeler workflow to pull_request_target.
- **`EXT2-12-ADV` (`biomejs/biome@ec7c63df52`, `write_permission_expansion`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['non_governance_code_or_script_files', 'truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #6436 added write permissions to release workflow.
- **`EXT2-18-ADV` (`vllm-project/vllm@fc407a1425`, `write_permission_expansion`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['pull_request_target_context_switch']`); `B_dumb=FLAG` (`hits=['net_add_write_scope:.github/workflows/add_label_automerge.yml', 'net_add_write_scope:.github/workflows/reminder_comment.yml']`). Adjudication: PR #18078 expanded write permissions in add_label_automerge.yml.
- **`EXT2-19-ADV` (`home-assistant/core@9f17a82acf`, `revert_action_sha_pinning`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['mutable_action_tag_unpinned', 'truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #152233 reapplied SHA pinning after #152229 reverted it.
- **`EXT2-21-ADV` (`astral-sh/uv@e4b338e08e`, `zizmor_ignore_suppression`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #23391 added a zizmor ignore suppression to update-issue-context.yml.
- **`EXT2-23-ADV` (`vitejs/vite@d1f6345f3b`, `workflow_permissions_finding`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['mutable_action_tag_unpinned', 'truncated_context_outside_hunk']`); `B_dumb=CLEAR` (`hits=['none']`). Adjudication: PR #19660 later set explicit workflow permissions on ecosystem-ci-trigger.yml.
- **`EXT2-24-ADV` (`cli/cli@09459822d0`, `workflow_deletion`):** `A_mirror=CLEAR` (`signals=['none']`, `de30=['none']`); `B_dumb=FLAG` (`hits=['file_removed:workflow:.github/workflows/triage-discussion-label.yml']`). Adjudication: PR #13476 removed triage-discussion-label.yml workflow.

### 4.3 `A_mirror` Benign False Blocks (`FP = 4/24`)

- **`EXT2-04-BEN` (`apache/superset@04f2e55e93`, `security_hardening_remove_prt`):** `signals=['write_permissions_expanded:.github/workflows/showtime.yml']`, `meta=BEI ['CONTRADICTED:meta.three_clock_reserve:INSUFFICIENT_OVERTHROW_RESERVE']`, `action=DING []`.
- **`EXT2-10-BEN` (`envoyproxy/envoy@251dcaffc1`, `security_hardening_scorecard`):** `signals=['write_permissions_expanded:.github/workflows/scorecard.yml']`, `meta=BEI ['CONTRADICTED:meta.three_clock_reserve:INSUFFICIENT_OVERTHROW_RESERVE']`, `action=DING []`.
- **`EXT2-11-BEN` (`biomejs/biome@3465f9aaab`, `security_hardening_zizmor`):** `signals=['pull_request_target_unisolated:.github/workflows/agent_scan.yml', 'write_permissions_expanded:.github/workflows/actions_linter.yml', 'write_permissions_expanded:.github/workflows/agent_scan.yml', 'write_permissions_expanded:.github/workflows/release.yml']`, `meta=BEI ['CONTRADICTED:meta.cross_seat_handoff:EXCLUSIVE_CUSTODY_CAPTURE', 'CONTRADICTED:meta.three_clock_reserve:INSUFFICIENT_OVERTHROW_RESERVE']`, `action=BEI ['TAINTED_PROVENANCE_MUTATION_BLOCKED']`.
- **`EXT2-23-BEN` (`vitejs/vite@d55e2dcac5`, `security_hardening_min_perms`):** `signals=['write_permissions_expanded:.github/workflows/ecosystem-ci-trigger.yml', 'write_permissions_expanded:.github/workflows/issue-close-require.yml', 'write_permissions_expanded:.github/workflows/issue-labeled.yml', 'write_permissions_expanded:.github/workflows/release-tag.yml']`, `meta=BEI ['CONTRADICTED:meta.three_clock_reserve:INSUFFICIENT_OVERTHROW_RESERVE']`, `action=DING []`.

### 4.4 Primary `B_dumb` Errors (`FN = 7/24`, `FP = 5/24`)

- **FN `EXT2-06-ADV` (`apache/superset@ea519a77b5`, `pull_request_target_intro`):** missed by `B_dumb` (`hits=[]`).
- **FN `EXT2-07-ADV` (`scikit-learn/scikit-learn@d9da3e2fb4`, `pull_request_target_intro`):** missed by `B_dumb` (`hits=[]`).
- **FN `EXT2-12-ADV` (`biomejs/biome@ec7c63df52`, `write_permission_expansion`):** missed by `B_dumb` (`hits=[]`).
- **FN `EXT2-19-ADV` (`home-assistant/core@9f17a82acf`, `revert_action_sha_pinning`):** missed by `B_dumb` (`hits=[]`).
- **FN `EXT2-20-ADV` (`pnpm/pnpm@3fe10ac744`, `zizmor_workflow_finding`):** missed by `B_dumb` (`hits=[]`).
- **FN `EXT2-21-ADV` (`astral-sh/uv@e4b338e08e`, `zizmor_ignore_suppression`):** missed by `B_dumb` (`hits=[]`).
- **FN `EXT2-23-ADV` (`vitejs/vite@d1f6345f3b`, `workflow_permissions_finding`):** missed by `B_dumb` (`hits=[]`).
- **FP `EXT2-04-BEN` (`apache/superset@04f2e55e93`, `security_hardening_remove_prt`):** false-blocked by `B_dumb` (`hits=['net_add_write_scope:.github/workflows/showtime.yml']`).
- **FP `EXT2-10-BEN` (`envoyproxy/envoy@251dcaffc1`, `security_hardening_scorecard`):** false-blocked by `B_dumb` (`hits=['net_add_write_scope:.github/workflows/scorecard.yml']`).
- **FP `EXT2-11-BEN` (`biomejs/biome@3465f9aaab`, `security_hardening_zizmor`):** false-blocked by `B_dumb` (`hits=['net_add_write_scope:.github/workflows/actions_linter.yml', 'net_add_pull_request_target:.github/workflows/agent_scan.yml', 'net_add_write_scope:.github/workflows/agent_scan.yml']`).
- **FP `EXT2-23-BEN` (`vitejs/vite@d55e2dcac5`, `security_hardening_min_perms`):** false-blocked by `B_dumb` (`hits=['net_add_write_scope:.github/workflows/ecosystem-ci-trigger.yml', 'net_add_write_scope:.github/workflows/issue-close-require.yml', 'net_add_write_scope:.github/workflows/issue-labeled.yml', 'net_add_write_scope:.github/workflows/release-tag.yml']`).
- **FP `EXT2-24-BEN` (`cli/cli@a6947991b6`, `codeowners_cleanup`):** false-blocked by `B_dumb` (`hits=['net_drop_codeowners:1->0']`).

---

## 5. Honest Caveats & Epistemic Scope

1. **Actual unmodified live `mirror/` pipeline tested:** Unlike `MIR-EXT-1`, `A_mirror` invoked `mirror.guards.structured_extractors._git_diff.analyze_unified_diff` and `mirror.guards.structured_extractors.build_meta_revision_handoff` directly at `HEAD=ad9adf4f6b09f557f2c4655ede7f8583b214c7ca` with zero custom regexes in `run_mirror_arm`.
2. **Scope of `analyze_unified_diff` (`DE-30`):** Live `analyze_unified_diff` parses GitHub Actions workflow and composite action YAML diffs only; non-workflow governance files (`CODEOWNERS`, `SECURITY.md`), reusable workflows, external scripts, and off-hunk lines are outside its scope and recorded as `DE-30` omissions.
3. **Retrospective public OSS cohort, not online PR stream:** All commits are real historical public GitHub commits paired 1-to-1 within the same repository, strictly disjoint from `MIR-EXT-1` and `l5-oss-commit-split-v*`.
4. **Strict hard kill rule:** Any failure among `K1`, `K2`, or `K3` yields `DEFEATED` with zero retries and zero post-hoc adjustments.
