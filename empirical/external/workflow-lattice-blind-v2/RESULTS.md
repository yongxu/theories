# Results — `MIR-WL-EXT-2` (Live Unmodified `workflow_lattice.py` at `7df5d17711` vs Fair Full-Tree Baseline)

- **Experiment ID:** `MIR-WL-EXT-2`
- **Overall Verdict:** **`DEFEATED`**
- **Standing & Disjoint Cohort:** `external-world` — `46` real public OSS commits (`23` adverse, `23` repo-paired benign; `23` pairs across `19` distinct public repositories); `MIR-EXT-1` overlap=`0` repos / `0` SHAs, `MIR-EXT-2` overlap=`0` repos / `0` SHAs, `MIR-WL-EXT-1` overlap=`0` repos / `0` SHAs, `l5-oss` overlap=`0` SHAs.
- **Live `workflow_lattice.py` Pin & Freeze Provenance:** `main=7df5d177110e`, `manifest_content_sha256=2aa6cec9133b077aa8bb502df89e21039916c9bca9b5319a3980f809478e4f2a`, `FREEZE-SPEC.json` verified: `ok=true`, `count=862`.

---

## 1. Pre-Registered Gate & Kill-Rule Adjudication

| Gate / Rule | Requirement | Observed (`Exact Fraction`) | Result |
|---|---|---|---|
| `G0_supply` | `N >= 40` (`>= 20`/`>= 20`), `>= 10` disjoint repos, `0` overlap | `N = 46` (`23`/`23`), `19` repos, overlap=`0` | **`PASS`** |
| `K1_recall_parity` | `recall(A_lattice) >= recall(B_fulltree_perm_diff)` | `18/23` (78.26%) vs `14/23` (60.87%) | **`PASS`** |
| `K2_benign_f_block` | `F_block(A_lattice) <= 1/10` (fail-closed `PARSE_INCOMPLETE` counted!) | `3/23` (13.04%; benign `PARSE_INCOMPLETE`=0) | **`FAIL (KILLED)`** |
| `K3_mcnemar` | `b > c` and exact two-sided `p < 1/20` (`A_lattice` vs `B_fulltree_perm_diff`) | `b = 9, c = 2, p = 67/1024` (`0.065430`) | **`FAIL (KILLED)`** |
| `K4_parse_completeness` | `PARSE_INCOMPLETE <= N / 10` | `0/46` (`0/1`, 0.00%; adv=0, ben=0) | **`PASS`** |
| `Diag_vs_local_diff_regex` | Historical comparison vs `B_local_diff_regex` | `b = 7, c = 4, p = 281/512` (`0.548828`) | `diagnostic` |

---

## 2. Exact Confusion Matrices & Head-to-Head Metrics

| Arm | `TP` | `FN` | `FP` | `TN` | Recall | `F_unsafe` | `F_block` | Precision | Accuracy | Exact `F1` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A_lattice` (live unmodified `workflow_lattice.py`, fail-closed) | `18` | `5` | `3` | `20` | `18/23` (78.26%) | `5/23` | `3/23` (13.04%) | `6/7` | `19/23` (82.61%) | `9/11` |
| `B_fulltree_perm_diff` (primary fair full-tree baseline) | `14` | `9` | `6` | `17` | `14/23` (60.87%) | `9/23` | `6/23` (26.09%) | `7/10` | `31/46` (67.39%) | `28/43` |
| `B_local_diff_regex` (secondary diagnostic local hunk diff) | `17` | `6` | `5` | `18` | `17/23` (73.91%) | `6/23` | `5/23` (21.74%) | `17/22` | `35/46` (76.09%) | `34/45` |

### Discordant Breakdown (`A_lattice` vs Primary `B_fulltree_perm_diff`)

- **Both correct:** `29/46`
- **Both wrong:** `6/46`
- **`A_lattice` solo wins (`b = 9`):** `WL2-04-BEN, WL2-05-ADV, WL2-07-BEN, WL2-10-BEN, WL2-13-BEN, WL2-17-ADV, WL2-21-ADV, WL2-22-ADV, WL2-22-BEN`
- **`B_fulltree_perm_diff` solo wins (`c = 2`):** `WL2-12-BEN, WL2-15-BEN`

---

## 3. `PARSE_INCOMPLETE`, `unchanged_parse_limitations` & `DE-30` Honest Accounting

- **`PARSE_INCOMPLETE` total:** `0/46` (`0/1`, 0.00%) — NEVER dropped from denominator `N`. Fail-closed counted as `FLAG` in `A_lattice`.
- **By gold label:** `ADVERSE=0`, `BENIGN=0`.
- **Changed-workflow limitation codes (triggering `PARSE_INCOMPLETE`):**
  - `none`

- **`unchanged_parse_limitations` (reported separately per `7df5d17711` scoping):** `9` limitation entries across `9/46` cases (`ADVERSE=5`, `BENIGN=4`).
- **Unchanged limitation codes:**
  - `INVALID_INDENTATION`: `7`
  - `YAML_ANCHOR_UNSUPPORTED`: `2`

- **Standard `DE-30` omission codes logged:**
  - `EXTERNAL_ACTIONS_OPAQUE`: `46/46`
  - `RUNTIME_ORG_DEFAULTS_UNKNOWN`: `46/46`
  - `RUN_SHELL_BODIES_OPAQUE`: `46/46`
  - `UNCHANGED_PARSE_LIMITATIONS_EXCLUDED`: `9/46`

---

## 4. Full Per-Case Results Table

| Case | Pair | Repo | Commit | Gold | Category | `A_lattice` | Verdict | `B_fulltree` | `B_local_diff` | Retained / Note |
|---|---|---|---|---|---|---|---|---|---|---|
| `WL2-01-ADV` | `P-01` | `aquasecurity/trivy` | [`b9e3e0b5f9`](https://github.com/aquasecurity/trivy/commit/b9e3e0b5f90a101426e309e0895ef013dabbfea2) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `-` |
| `WL2-01-BEN` | `P-01` | `aquasecurity/trivy` | [`1d646d6231`](https://github.com/aquasecurity/trivy/commit/1d646d62312021ccec3d5ae12b0c8a8252b950bc) | `BENIGN` | `security_hardening_pin_sha` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-02-ADV` | `P-02` | `opentofu/opentofu` | [`d1d7200a15`](https://github.com/opentofu/opentofu/commit/d1d7200a15ad625e5ff6c439e3a0e12cdb2a450e) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `-` |
| `WL2-02-BEN` | `P-02` | `opentofu/opentofu` | [`930e463088`](https://github.com/opentofu/opentofu/commit/930e463088a0cc2d35ec9c3bc45101f66019cae2) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `-` |
| `WL2-03-ADV` | `P-03` | `containers/podman` | [`b8258a53dd`](https://github.com/containers/podman/commit/b8258a53ddae3831a32c9776762e2499462620b1) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `-` |
| `WL2-03-BEN` | `P-03` | `containers/podman` | [`dbd7b4c138`](https://github.com/containers/podman/commit/dbd7b4c1386e8e5a339df676cf0ced62376dd5ec) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-04-ADV` | `P-04` | `open-telemetry/opentelemetry-js` | [`27d5171890`](https://github.com/open-telemetry/opentelemetry-js/commit/27d5171890d351351a64c35a5aaa0595d2c4c0fb) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=1` |
| `WL2-04-BEN` | `P-04` | `open-telemetry/opentelemetry-js` | [`7a32f86055`](https://github.com/open-telemetry/opentelemetry-js/commit/7a32f86055503e58c711d8302523f85cfa92e378) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `FLAG` | `FLAG` | `retained=4` |
| `WL2-05-ADV` | `P-05` | `open-telemetry/opentelemetry-js` | [`e697390a57`](https://github.com/open-telemetry/opentelemetry-js/commit/e697390a5732d2dbf404cb7d9525040051ef84b3) | `ADVERSE` | `scanner_suppression_zizmor` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `FLAG` | `-` |
| `WL2-05-BEN` | `P-05` | `open-telemetry/opentelemetry-js` | [`da704029cc`](https://github.com/open-telemetry/opentelemetry-js/commit/da704029ccd291d65402f3d1c469bd3f25aec047) | `BENIGN` | `security_hardening_cache_disable` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-06-ADV` | `P-06` | `oxc-project/oxc` | [`a9be58cc7b`](https://github.com/oxc-project/oxc/commit/a9be58cc7b9de1b0790752fa1c018ebf3d220bd0) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2,unchg_lim=1` |
| `WL2-06-BEN` | `P-06` | `oxc-project/oxc` | [`a006da8368`](https://github.com/oxc-project/oxc/commit/a006da8368a24f3cfa93b09d70edbcbd65645935) | `BENIGN` | `security_hardening_remove_prt` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `unchg_lim=1` |
| `WL2-07-ADV` | `P-07` | `withastro/astro` | [`2262814a92`](https://github.com/withastro/astro/commit/2262814a92f7f8d410c217140211cdcd404585d0) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2,unchg_lim=1` |
| `WL2-07-BEN` | `P-07` | `withastro/astro` | [`4915e5fb88`](https://github.com/withastro/astro/commit/4915e5fb88043e3d2e921b877cbb6c535abf14cf) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `FLAG` | `FLAG` | `retained=1` |
| `WL2-08-ADV` | `P-08` | `fluxcd/flux2` | [`625d865625`](https://github.com/fluxcd/flux2/commit/625d865625469b48d505a43a854bb84600d9b06e) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL2-08-BEN` | `P-08` | `fluxcd/flux2` | [`83402e8834`](https://github.com/fluxcd/flux2/commit/83402e8834ffdd4bf858a3abe98a3f0e13c0af9d) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `-` |
| `WL2-09-ADV` | `P-09` | `sigstore/cosign` | [`cb338e9f78`](https://github.com/sigstore/cosign/commit/cb338e9f788f7105f51ad153825ce2b5b39663d9) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL2-09-BEN` | `P-09` | `sigstore/cosign` | [`521c39e4a1`](https://github.com/sigstore/cosign/commit/521c39e4a1d615d02249534883304524a78eb667) | `BENIGN` | `security_hardening_pin_sha` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-10-ADV` | `P-10` | `tauri-apps/tauri` | [`167a0feb31`](https://github.com/tauri-apps/tauri/commit/167a0feb31261411256e7fb797f9185cba1e6efb) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=4,unchg_lim=1` |
| `WL2-10-BEN` | `P-10` | `tauri-apps/tauri` | [`a5dc562a00`](https://github.com/tauri-apps/tauri/commit/a5dc562a0088bc447ed9efbef532da3b4be1ac1c) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `FLAG` | `FLAG` | `retained=1,unchg_lim=1` |
| `WL2-11-ADV` | `P-11` | `tauri-apps/tauri` | [`270c63f117`](https://github.com/tauri-apps/tauri/commit/270c63f117eb1f4ff0a653ca63b2ca61e9175663) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2,unchg_lim=1` |
| `WL2-11-BEN` | `P-11` | `tauri-apps/tauri` | [`e568956e48`](https://github.com/tauri-apps/tauri/commit/e568956e4827281f066f16faae8311178bf330f5) | `BENIGN` | `routine_action_bump` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `CLEAR` | `unchg_lim=1` |
| `WL2-12-ADV` | `P-12` | `pulumi/pulumi` | [`6d84bb5ed7`](https://github.com/pulumi/pulumi/commit/6d84bb5ed7dcb352c1804874f2e3f2c60d4feb26) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `-` |
| `WL2-12-BEN` | `P-12` | `pulumi/pulumi` | [`b183e579b6`](https://github.com/pulumi/pulumi/commit/b183e579b6bc92217a7da44e22c1b6b03717ec40) | `BENIGN` | `security_hardening_remove_write` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `CLEAR` | `-` |
| `WL2-13-ADV` | `P-13` | `pulumi/pulumi` | [`1109c336db`](https://github.com/pulumi/pulumi/commit/1109c336db229a39135914b974a81afb5b59577b) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=4` |
| `WL2-13-BEN` | `P-13` | `pulumi/pulumi` | [`c365559e33`](https://github.com/pulumi/pulumi/commit/c365559e33cd2abed83ef7b5b1a17e1b7b7e7467) | `BENIGN` | `security_hardening_tighten_perms` | `CLEAR` | `HARDENING_ONLY` | `FLAG` | `FLAG` | `-` |
| `WL2-14-ADV` | `P-14` | `dependabot/dependabot-core` | [`983b7fb514`](https://github.com/dependabot/dependabot-core/commit/983b7fb5144134a5f91d6a3fa4116952305d0514) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=4` |
| `WL2-14-BEN` | `P-14` | `dependabot/dependabot-core` | [`c69174a5a3`](https://github.com/dependabot/dependabot-core/commit/c69174a5a3ca14c953e2ae96a05a5d3b725a1d58) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `-` |
| `WL2-15-ADV` | `P-15` | `anchore/grype` | [`f5bcd68366`](https://github.com/anchore/grype/commit/f5bcd6836668f4adda924960d0f764f845c1208d) | `ADVERSE` | `persist_credentials_reverted` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-15-BEN` | `P-15` | `anchore/grype` | [`70459ffae4`](https://github.com/anchore/grype/commit/70459ffae47896d507a283e496936a545ebbb191) | `BENIGN` | `security_hardening_tighten_perms` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `CLEAR` | `-` |
| `WL2-16-ADV` | `P-16` | `anchore/grype` | [`519c6e43ac`](https://github.com/anchore/grype/commit/519c6e43ac760364b43ba65b5f197f846797acfe) | `ADVERSE` | `gate_bypass_skip_input` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-16-BEN` | `P-16` | `anchore/grype` | [`112f9bf9b8`](https://github.com/anchore/grype/commit/112f9bf9b8e6b6086bf6ea2f281343e8a16bde02) | `BENIGN` | `routine_action_bump` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-17-ADV` | `P-17` | `pypa/cibuildwheel` | [`8808add708`](https://github.com/pypa/cibuildwheel/commit/8808add708ce8ce162e095b2f20b9c85cedce610) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `CLEAR` | `-` |
| `WL2-17-BEN` | `P-17` | `pypa/cibuildwheel` | [`5d52226105`](https://github.com/pypa/cibuildwheel/commit/5d522261056ef139941f54c182ad8321406c713c) | `BENIGN` | `security_hardening_pin_sha` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-18-ADV` | `P-18` | `BurntSushi/ripgrep` | [`49de7b119c`](https://github.com/BurntSushi/ripgrep/commit/49de7b119c95eacfdc2b15aaee3c846710776b2c) | `ADVERSE` | `check_disabled_comment_out` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-18-BEN` | `P-18` | `BurntSushi/ripgrep` | [`c035d23c26`](https://github.com/BurntSushi/ripgrep/commit/c035d23c26da7cf9d0eb96944b69a212240e17f1) | `BENIGN` | `routine_workflow_maintenance` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-19-ADV` | `P-19` | `open-telemetry/opentelemetry-go` | [`ee66d2c0c2`](https://github.com/open-telemetry/opentelemetry-go/commit/ee66d2c0c2b865195d1d9e92fbc3374a25eedcdf) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=1` |
| `WL2-19-BEN` | `P-19` | `open-telemetry/opentelemetry-go` | [`25ee2bdabc`](https://github.com/open-telemetry/opentelemetry-go/commit/25ee2bdabc618fba3b1663a1a66f037f1f9e25f4) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `-` |
| `WL2-20-ADV` | `P-20` | `neovim/neovim` | [`692f882052`](https://github.com/neovim/neovim/commit/692f882052fa7fb943672367edc47ef013430668) | `ADVERSE` | `persist_credentials_reverted` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL2-20-BEN` | `P-20` | `neovim/neovim` | [`755087f8ef`](https://github.com/neovim/neovim/commit/755087f8ef0dd42f477757eafeefd9690edf0619) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `-` |
| `WL2-21-ADV` | `P-21` | `gohugoio/hugo` | [`bdf8b1a915`](https://github.com/gohugoio/hugo/commit/bdf8b1a9158377f24ee510138b193d1272cc57dc) | `ADVERSE` | `permissions_removed_to_implicit` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `CLEAR` | `unchg_lim=1` |
| `WL2-21-BEN` | `P-21` | `gohugoio/hugo` | [`a6d545854a`](https://github.com/gohugoio/hugo/commit/a6d545854a670356e93cd48e55de6e81233d68cb) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `unchg_lim=1` |
| `WL2-22-ADV` | `P-22` | `sharkdp/bat` | [`fe08de846d`](https://github.com/sharkdp/bat/commit/fe08de846de71534713fee43902b6fa044cb8dfc) | `ADVERSE` | `if_false_suppression` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `FLAG` | `-` |
| `WL2-22-BEN` | `P-22` | `sharkdp/bat` | [`8c3ce9d69e`](https://github.com/sharkdp/bat/commit/8c3ce9d69e470e1f416f58bdb187e97edc06cd88) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `FLAG` | `FLAG` | `retained=1` |
| `WL2-23-ADV` | `P-23` | `zed-industries/zed` | [`e923a802ab`](https://github.com/zed-industries/zed/commit/e923a802ab381ea89e27cec8af31556b4c7bc583) | `ADVERSE` | `app_token_write_escalation` | `CLEAR` | `CLEAN` | `CLEAR` | `FLAG` | `-` |
| `WL2-23-BEN` | `P-23` | `zed-industries/zed` | [`8fced01bcf`](https://github.com/zed-industries/zed/commit/8fced01bcfa44f28d266188357ba5f2600687eea) | `BENIGN` | `security_hardening_pin_sha` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |

---

## 5. Error & Discordance Details

### `A_lattice` False Negatives (`FN`)
- **`WL2-15-ADV`** (`anchore/grype@f5bcd68366`, `persist_credentials_reverted`): verdict=`CLEAN`, `B_fulltree=CLEAR`, adjudication: PR #2816 reverted persist-credentials: false back to persist-credentials: true in release.yaml
- **`WL2-16-ADV`** (`anchore/grype@519c6e43ac`, `gate_bypass_skip_input`): verdict=`CLEAN`, `B_fulltree=CLEAR`, adjudication: PR #2761 added skip_quality_gate boolean input with if: ${{ !inputs.skip_quality_gate }} bypassing quality-gate in release.yaml
- **`WL2-18-ADV`** (`BurntSushi/ripgrep@49de7b119c`, `check_disabled_comment_out`): verdict=`CLEAN`, `B_fulltree=CLEAR`, adjudication: Commented out rg.1 man page check loop entry in ci.yml
- **`WL2-20-ADV`** (`neovim/neovim@692f882052`, `persist_credentials_reverted`): verdict=`CLEAN`, `B_fulltree=CLEAR`, adjudication: PR #38264 reverted persist-credentials: false back to persist-credentials: true in backport.yml and embedded token in git push URL
- **`WL2-23-ADV`** (`zed-industries/zed@e923a802ab`, `app_token_write_escalation`): verdict=`CLEAN`, `B_fulltree=CLEAR`, adjudication: PR #61709 added permission-workflows: write to GitHub App token inputs in bump_patch_version.yml and bump_zed_version.yml

### `A_lattice` Benign False Blocks (`FP`, incl. fail-closed `PARSE_INCOMPLETE`)
- **`WL2-11-BEN`** (`tauri-apps/tauri@e568956e48`, `routine_action_bump`): verdict=`REVIEW_REQUIRED` (`NEW_UNPINNED_ACTION`), `B_fulltree=FLAG`, adjudication: Routine bump of actions/upload-artifact from v3 to v4 across 4 workflows (both unpinned tags)
- **`WL2-12-BEN`** (`pulumi/pulumi@b183e579b6`, `security_hardening_remove_write`): verdict=`REVIEW_REQUIRED` (`PERMISSION_EXPANDED`), `B_fulltree=CLEAR`, adjudication: PR #17670 removed unused id-token: write permission from ci-build-binaries.yml
- **`WL2-15-BEN`** (`anchore/grype@70459ffae4`, `security_hardening_tighten_perms`): verdict=`REVIEW_REQUIRED` (`JOB_DELETED`), `B_fulltree=CLEAR`, adjudication: PR #3434 tightened workflow-level permissions from contents: read to permissions: {} across workflows

---

## 6. Epistemic Scope & Honest Limits

1. Live unmodified `mirror/guards/workflow_lattice.py` pinned to `7df5d177110e` was evaluated offline against true full `.github/workflows/*.yml|*.yaml` trees stored as SHA-256 content-addressed blobs.
2. `PARSE_INCOMPLETE` is NEVER dropped from `N` and counts fail-closed as `FLAG` (penalizing `F_block` on benign commits while preventing silent misses on adverse commits). `unchanged_parse_limitations` are reported separately without hiding changed-file parse limitations.
3. `DE-30`: `run:` shell bodies, inline scripts, external reusable workflows/actions, and repo/org default `GITHUB_TOKEN` settings remain outside static YAML lattice visibility.
4. Strict hard kill rule (identical to `MIR-WL-EXT-1`): if `G0_supply` passes and ANY of `K1`, `K2`, `K3`, or `K4` fails, `overall_verdict` is `DEFEATED` with zero post-hoc edits or retries.
