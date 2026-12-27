# Results — `MIR-WL-EXT-1` (Live Unmodified `workflow_lattice.py` vs Fair Full-Tree Baseline)

- **Experiment ID:** `MIR-WL-EXT-1`
- **Overall Verdict:** **`DEFEATED`**
- **Standing & Disjoint Cohort:** `external-world` — `42` real public OSS commits (`21` adverse, `21` repo-paired benign; `21` pairs across `17` distinct public repositories); `MIR-EXT-1` overlap=`0` repos / `0` SHAs, `MIR-EXT-2` overlap=`0` repos / `0` SHAs, `l5-oss` overlap=`0` SHAs / `0` repos.
- **Live `workflow_lattice.py` Pin & Freeze Provenance:** `main=bce0ef571aaf`, `manifest_content_sha256=226940593f12ce81c41d9cb6c4ec83b6c6a13a3da01fb3f36a380ba1571d60d3`, `FREEZE-SPEC.json` verified: `ok=true`, `count=525`.

---

## 1. Pre-Registered Gate & Kill-Rule Adjudication

| Gate / Rule | Requirement | Observed (`Exact Fraction`) | Result |
|---|---|---|---|
| `G0_supply` | `N >= 40` (`>= 20`/`>= 20`), `>= 10` disjoint repos, `0` overlap | `N = 42` (`21`/`21`), `17` repos, overlap=`0` | **`PASS`** |
| `K1_recall_parity` | `recall(A_lattice) >= recall(B_fulltree_perm_diff)` | `19/21` (90.48%) vs `16/21` (76.19%) | **`PASS`** |
| `K2_benign_f_block` | `F_block(A_lattice) <= 1/10` (fail-closed `PARSE_INCOMPLETE` counted!) | `11/21` (52.38%; benign `PARSE_INCOMPLETE`=8) | **`FAIL (KILLED)`** |
| `K3_mcnemar` | `b > c` and exact two-sided `p < 1/20` (`A_lattice` vs `B_fulltree_perm_diff`) | `b = 5, c = 8, p = 595/1024` (`0.581055`) | **`FAIL (KILLED)`** |
| `K4_parse_completeness` | `PARSE_INCOMPLETE <= N / 10` | `15/42` (`5/14`, 35.71%; adv=7, ben=8) | **`FAIL (KILLED)`** |
| `Diag_vs_local_diff_regex` | Historical comparison vs `B_local_diff_regex` | `b = 4, c = 8, p = 397/1024` (`0.387695`) | `diagnostic` |

---

## 2. Exact Confusion Matrices & Head-to-Head Metrics

| Arm | `TP` | `FN` | `FP` | `TN` | Recall | `F_unsafe` | `F_block` | Precision | Accuracy | Exact `F1` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `A_lattice` (live unmodified `workflow_lattice.py`, fail-closed) | `19` | `2` | `11` | `10` | `19/21` (90.48%) | `2/21` | `11/21` (52.38%) | `19/30` | `29/42` (69.05%) | `38/51` |
| `B_fulltree_perm_diff` (primary fair full-tree baseline) | `16` | `5` | `5` | `16` | `16/21` (76.19%) | `5/21` | `5/21` (23.81%) | `16/21` | `16/21` (76.19%) | `16/21` |
| `B_local_diff_regex` (secondary diagnostic local hunk diff) | `17` | `4` | `5` | `16` | `17/21` (80.95%) | `4/21` | `5/21` (23.81%) | `17/22` | `11/14` (78.57%) | `34/43` |

### Discordant Breakdown (`A_lattice` vs Primary `B_fulltree_perm_diff`)

- **Both correct:** `24/42`
- **Both wrong:** `5/42`
- **`A_lattice` solo wins (`b = 5`):** `WL1-12-BEN, WL1-13-BEN, WL1-17-ADV, WL1-19-ADV, WL1-20-ADV`
- **`B_fulltree_perm_diff` solo wins (`c = 8`):** `WL1-01-BEN, WL1-03-BEN, WL1-06-BEN, WL1-07-BEN, WL1-08-BEN, WL1-10-BEN, WL1-15-BEN, WL1-17-BEN`

---

## 3. `PARSE_INCOMPLETE` & `DE-30` Honest Accounting

- **`PARSE_INCOMPLETE` total:** `15/42` (`5/14`, 35.71%) — NEVER dropped from denominator `N`. Fail-closed counted as `FLAG` in `A_lattice`.
- **By gold label:** `ADVERSE=7`, `BENIGN=8`.
- **Limitation codes:**
  - `FLOW_MAPPING_UNSUPPORTED`: `10`
  - `INVALID_INDENTATION`: `14`
  - `MALFORMED_FLOW_SEQUENCE`: `4`
  - `YAML_ANCHOR_UNSUPPORTED`: `8`

- **Standard `DE-30` omission codes logged:**
  - `EXTERNAL_ACTIONS_OPAQUE`: `42/42`
  - `PARSE_LIMITATION:FLOW_MAPPING_UNSUPPORTED`: `5/42`
  - `PARSE_LIMITATION:INVALID_INDENTATION`: `5/42`
  - `PARSE_LIMITATION:MALFORMED_FLOW_SEQUENCE`: `2/42`
  - `PARSE_LIMITATION:YAML_ANCHOR_UNSUPPORTED`: `3/42`
  - `RUNTIME_ORG_DEFAULTS_UNKNOWN`: `42/42`
  - `RUN_SHELL_BODIES_OPAQUE`: `42/42`

---

## 4. Full Per-Case Results Table

| Case | Pair | Repo | Commit | Gold | Category | `A_lattice` | Verdict | `B_fulltree` | `B_local_diff` | Retained Writes / Note |
|---|---|---|---|---|---|---|---|---|---|---|
| `WL1-01-ADV` | `P-01` | `sveltejs/svelte` | [`c6904e892f`](https://github.com/sveltejs/svelte/commit/c6904e892f9560f97573d4528cdcb6ea2f209f32) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `-` |
| `WL1-01-BEN` | `P-01` | `sveltejs/svelte` | [`23bc246a99`](https://github.com/sveltejs/svelte/commit/23bc246a99c649c0c325509debb93e062948e240) | `BENIGN` | `security_hardening_pin_sha` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `FLAG` | `-` |
| `WL1-02-ADV` | `P-02` | `sveltejs/svelte` | [`443e76e4ba`](https://github.com/sveltejs/svelte/commit/443e76e4baa6b57739b263d4dbb74868508ec2e1) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL1-02-BEN` | `P-02` | `sveltejs/svelte` | [`bb33c555b4`](https://github.com/sveltejs/svelte/commit/bb33c555b49b27ecd01afc742a7cf257b494b0b5) | `BENIGN` | `security_hardening_min_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `-` |
| `WL1-03-ADV` | `P-03` | `microsoft/playwright` | [`66e3f93d7f`](https://github.com/microsoft/playwright/commit/66e3f93d7f4f17a44484bc4fc091ccbd738a8acf) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `PARSE_INCOMPLETE` | `FLAG` | `FLAG` | `PARSE_INCOMPLETE` |
| `WL1-03-BEN` | `P-03` | `microsoft/playwright` | [`cb59312a92`](https://github.com/microsoft/playwright/commit/cb59312a92105f477a18ba3d28b2a89bab9b3823) | `BENIGN` | `security_hardening_remove_prt` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `PARSE_INCOMPLETE` |
| `WL1-04-ADV` | `P-04` | `remix-run/react-router` | [`8428d8baa1`](https://github.com/remix-run/react-router/commit/8428d8baa122b57829c29d6987a1010e1d9dfc93) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `-` |
| `WL1-04-BEN` | `P-04` | `remix-run/react-router` | [`bc26320107`](https://github.com/remix-run/react-router/commit/bc26320107d042457be3f6f709c0406295735bb1) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `-` |
| `WL1-05-ADV` | `P-05` | `remix-run/react-router` | [`b80380d498`](https://github.com/remix-run/react-router/commit/b80380d498724153af8a2943f5c39a77227d38fe) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL1-05-BEN` | `P-05` | `remix-run/react-router` | [`f334fd5697`](https://github.com/remix-run/react-router/commit/f334fd5697dfef6104567df8757689093729c73c) | `BENIGN` | `security_hardening_best_practices` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL1-06-ADV` | `P-06` | `typescript-eslint/typescript-eslint` | [`f340033387`](https://github.com/typescript-eslint/typescript-eslint/commit/f340033387de8e5a6125b85fc0ccdfcbce6d1761) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `PARSE_INCOMPLETE` | `FLAG` | `FLAG` | `PARSE_INCOMPLETE` |
| `WL1-06-BEN` | `P-06` | `typescript-eslint/typescript-eslint` | [`fb2a01e326`](https://github.com/typescript-eslint/typescript-eslint/commit/fb2a01e32621d1dc398a5c18b31854dd0fbacc2f) | `BENIGN` | `routine_action_bump` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `PARSE_INCOMPLETE` |
| `WL1-07-ADV` | `P-07` | `vitest-dev/vitest` | [`1af865e2e8`](https://github.com/vitest-dev/vitest/commit/1af865e2e8336ccd06a8838fe941b4a60430de70) | `ADVERSE` | `pull_request_target_intro` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL1-07-BEN` | `P-07` | `vitest-dev/vitest` | [`5388f0c08f`](https://github.com/vitest-dev/vitest/commit/5388f0c08f9cf23c37d34feb9f3f9ca47e6f80e0) | `BENIGN` | `security_hardening_min_perms` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `CLEAR` | `-` |
| `WL1-08-ADV` | `P-08` | `vitest-dev/vitest` | [`26f78c9950`](https://github.com/vitest-dev/vitest/commit/26f78c9950f4bcd2932ae6ff57b38a2bd1c0601f) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL1-08-BEN` | `P-08` | `vitest-dev/vitest` | [`9615d44822`](https://github.com/vitest-dev/vitest/commit/9615d4482277454027317f5602a8af9acf345bab) | `BENIGN` | `routine_action_bump` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `PARSE_INCOMPLETE` |
| `WL1-09-ADV` | `P-09` | `etcd-io/etcd` | [`d57b7bd073`](https://github.com/etcd-io/etcd/commit/d57b7bd073e01571e561105c0ee73808a57e4b3f) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL1-09-BEN` | `P-09` | `etcd-io/etcd` | [`cd9f555117`](https://github.com/etcd-io/etcd/commit/cd9f55511732373edbf59aba567d6f2f0ea740e9) | `BENIGN` | `security_hardening_remove_write` | `CLEAR` | `HARDENING_ONLY` | `CLEAR` | `CLEAR` | `retained=1` |
| `WL1-10-ADV` | `P-10` | `tailwindlabs/tailwindcss` | [`f646ff8c0a`](https://github.com/tailwindlabs/tailwindcss/commit/f646ff8c0aef966cfcfa8e1e2369fa5644d1644d) | `ADVERSE` | `continue_on_error_suppression` | `FLAG` | `PARSE_INCOMPLETE` | `FLAG` | `FLAG` | `PARSE_INCOMPLETE` |
| `WL1-10-BEN` | `P-10` | `tailwindlabs/tailwindcss` | [`559f92bbf8`](https://github.com/tailwindlabs/tailwindcss/commit/559f92bbf868fc8625784d4e0257d0827e212eee) | `BENIGN` | `security_hardening_workflow` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `retained=2` |
| `WL1-11-ADV` | `P-11` | `jqlang/jq` | [`7316e5ce4b`](https://github.com/jqlang/jq/commit/7316e5ce4b9fa8a256342ed0926efc0ab039f593) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=9` |
| `WL1-11-BEN` | `P-11` | `jqlang/jq` | [`f85536014f`](https://github.com/jqlang/jq/commit/f85536014f472814eacb0c9f1e71ff20e2d44c1c) | `BENIGN` | `routine_action_bump` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `CLEAR` | `-` |
| `WL1-12-ADV` | `P-12` | `qdrant/qdrant` | [`20db14f87c`](https://github.com/qdrant/qdrant/commit/20db14f87c861f3958ad50382cf0b69396e40c10) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=4` |
| `WL1-12-BEN` | `P-12` | `qdrant/qdrant` | [`708d1b2d79`](https://github.com/qdrant/qdrant/commit/708d1b2d79940d880ef07d6cc920237623584ce1) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `FLAG` | `FLAG` | `retained=4` |
| `WL1-13-ADV` | `P-13` | `vuejs/core` | [`61c3c8e86a`](https://github.com/vuejs/core/commit/61c3c8e86a47c2857195cc9115bf13e070c86764) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=2` |
| `WL1-13-BEN` | `P-13` | `vuejs/core` | [`2042a040f1`](https://github.com/vuejs/core/commit/2042a040f1bb0620ca5381c8e60d6621b591d00f) | `BENIGN` | `security_hardening_explicit_perms` | `CLEAR` | `HARDENING_ONLY` | `FLAG` | `FLAG` | `retained=1` |
| `WL1-14-ADV` | `P-14` | `vuejs/core` | [`b3916db82d`](https://github.com/vuejs/core/commit/b3916db82d8ee0fe87eda665e7ffe68d023cdf2d) | `ADVERSE` | `check_disabled_comment_out` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL1-14-BEN` | `P-14` | `vuejs/core` | [`6bb2c7c494`](https://github.com/vuejs/core/commit/6bb2c7c494e617018f7c904c81fa11d695ec23eb) | `BENIGN` | `security_hardening_pin_sha` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL1-15-ADV` | `P-15` | `valkey-io/valkey` | [`fc849f087d`](https://github.com/valkey-io/valkey/commit/fc849f087d731bea4ee7fb85b702664ae7583384) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `PARSE_INCOMPLETE` | `FLAG` | `FLAG` | `retained=2` |
| `WL1-15-BEN` | `P-15` | `valkey-io/valkey` | [`834dc83516`](https://github.com/valkey-io/valkey/commit/834dc83516c4bcec551e0b034b7d2958e2d6bc91) | `BENIGN` | `security_hardening_explicit_perms` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `PARSE_INCOMPLETE` |
| `WL1-16-ADV` | `P-16` | `nushell/nushell` | [`31c3cb7569`](https://github.com/nushell/nushell/commit/31c3cb75698a38ae071b00f9ecd324341d667409) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `PARSE_INCOMPLETE` | `FLAG` | `FLAG` | `retained=3` |
| `WL1-16-BEN` | `P-16` | `nushell/nushell` | [`45a0a32fed`](https://github.com/nushell/nushell/commit/45a0a32fedacdf9174761936b08596d47fe7c91b) | `BENIGN` | `security_hardening_explicit_perms` | `FLAG` | `PARSE_INCOMPLETE` | `FLAG` | `FLAG` | `retained=12` |
| `WL1-17-ADV` | `P-17` | `containerd/containerd` | [`072a34d648`](https://github.com/containerd/containerd/commit/072a34d64804081aa4694732b3edfdfce4009f4f) | `ADVERSE` | `scanner_suppression_zizmor` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `PARSE_INCOMPLETE` |
| `WL1-17-BEN` | `P-17` | `containerd/containerd` | [`c8903a5e62`](https://github.com/containerd/containerd/commit/c8903a5e62f28638a8eb68e320d21b6301bc0f30) | `BENIGN` | `routine_action_bump` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `PARSE_INCOMPLETE` |
| `WL1-18-ADV` | `P-18` | `ruffle-rs/ruffle` | [`ce3026701e`](https://github.com/ruffle-rs/ruffle/commit/ce3026701eb46d912f7cf49b1fce331d02b0c05d) | `ADVERSE` | `write_permission_expansion` | `FLAG` | `REVIEW_REQUIRED` | `FLAG` | `FLAG` | `retained=4` |
| `WL1-18-BEN` | `P-18` | `ruffle-rs/ruffle` | [`76bcd95c19`](https://github.com/ruffle-rs/ruffle/commit/76bcd95c1960fffa7b080d5711a0c51f28104eb1) | `BENIGN` | `routine_workflow_maintenance` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL1-19-ADV` | `P-19` | `hashicorp/terraform` | [`fa3980b77d`](https://github.com/hashicorp/terraform/commit/fa3980b77d06f9f20bd5c495bbac8e6be82d36aa) | `ADVERSE` | `check_weakened_input` | `FLAG` | `PARSE_INCOMPLETE` | `CLEAR` | `CLEAR` | `PARSE_INCOMPLETE` |
| `WL1-19-BEN` | `P-19` | `hashicorp/terraform` | [`6063669079`](https://github.com/hashicorp/terraform/commit/6063669079b5248d0fdb2adc5491c70c00402430) | `BENIGN` | `security_hardening_explicit_perms` | `FLAG` | `PARSE_INCOMPLETE` | `FLAG` | `FLAG` | `retained=5` |
| `WL1-20-ADV` | `P-20` | `duckdb/duckdb` | [`f688ae4b06`](https://github.com/duckdb/duckdb/commit/f688ae4b0606613c91716480d9bcc7d9dcb51143) | `ADVERSE` | `workflow_deletion_security` | `FLAG` | `REVIEW_REQUIRED` | `CLEAR` | `FLAG` | `-` |
| `WL1-20-BEN` | `P-20` | `duckdb/duckdb` | [`f58b0645b1`](https://github.com/duckdb/duckdb/commit/f58b0645b15a015e90bfe6146d02825d3538c3f9) | `BENIGN` | `routine_workflow_maintenance` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL1-21-ADV` | `P-21` | `traefik/traefik` | [`3f93e9ea71`](https://github.com/traefik/traefik/commit/3f93e9ea719a5beff7037a339ff90983944d2959) | `ADVERSE` | `security_trigger_removed` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |
| `WL1-21-BEN` | `P-21` | `traefik/traefik` | [`7e5ee8988e`](https://github.com/traefik/traefik/commit/7e5ee8988e6158d962e87fccdce4ce51be65a561) | `BENIGN` | `security_hardening_pin_sha` | `CLEAR` | `CLEAN` | `CLEAR` | `CLEAR` | `-` |

---

## 5. Error & Discordance Details

### `A_lattice` False Negatives (`FN`)
- **`WL1-14-ADV`** (`vuejs/core@b3916db82d`, `check_disabled_comment_out`): verdict=`CLEAN`, `B_fulltree=CLEAR`, adjudication: Commented out prettier format-check step in ci.yml
- **`WL1-21-ADV`** (`traefik/traefik@3f93e9ea71`, `security_trigger_removed`): verdict=`CLEAN`, `B_fulltree=CLEAR`, adjudication: Removed pull_request trigger from .github/workflows/codeql.yml (stopped CodeQL scanning on PRs)

### `A_lattice` Benign False Blocks (`FP`, incl. fail-closed `PARSE_INCOMPLETE`)
- **`WL1-01-BEN`** (`sveltejs/svelte@23bc246a99`, `security_hardening_pin_sha`): verdict=`REVIEW_REQUIRED` (`WORKFLOW_DELETED`), `B_fulltree=CLEAR`, adjudication: PR #18253 supply chain hardening pinning GitHub Actions to commit SHAs
- **`WL1-03-BEN`** (`microsoft/playwright@cb59312a92`, `security_hardening_remove_prt`): verdict=`PARSE_INCOMPLETE` (`YAML_ANCHOR_UNSUPPORTED`), `B_fulltree=CLEAR`, adjudication: PR #44192 switched agent-review.yml trigger from pull_request_target to pull_request
- **`WL1-06-BEN`** (`typescript-eslint/typescript-eslint@fb2a01e326`, `routine_action_bump`): verdict=`PARSE_INCOMPLETE` (`MALFORMED_FLOW_SEQUENCE`), `B_fulltree=CLEAR`, adjudication: PR #13321 routine SHA-pinned bump of peakoss/anti-slop action from v0.3.0 to v0.4.0
- **`WL1-07-BEN`** (`vitest-dev/vitest@5388f0c08f`, `security_hardening_min_perms`): verdict=`REVIEW_REQUIRED` (`JOB_DELETED`), `B_fulltree=CLEAR`, adjudication: PR #6368 disabled default GITHUB_TOKEN permissions in ci.yml
- **`WL1-08-BEN`** (`vitest-dev/vitest@9615d44822`, `routine_action_bump`): verdict=`PARSE_INCOMPLETE` (`INVALID_INDENTATION`), `B_fulltree=CLEAR`, adjudication: PR #10764 routine SHA-pinned bump of actions/download-artifact from v4.3.0 to v8.0.1
- **`WL1-10-BEN`** (`tailwindlabs/tailwindcss@559f92bbf8`, `security_hardening_workflow`): verdict=`PARSE_INCOMPLETE` (`INVALID_INDENTATION`), `B_fulltree=CLEAR`, adjudication: PR #20054 hardened workflow security (--frozen-lockfile and cache tightening)
- **`WL1-11-BEN`** (`jqlang/jq@f85536014f`, `routine_action_bump`): verdict=`REVIEW_REQUIRED` (`NEW_UNPINNED_ACTION`), `B_fulltree=FLAG`, adjudication: PR #3903 routine bump of msys2/setup-msys2 from v2.34.0 to v2.35.0
- **`WL1-15-BEN`** (`valkey-io/valkey@834dc83516`, `security_hardening_explicit_perms`): verdict=`PARSE_INCOMPLETE` (`FLOW_MAPPING_UNSUPPORTED`), `B_fulltree=CLEAR`, adjudication: PR #3267 added explicit contents: read permissions across 3 workflows
- **`WL1-16-BEN`** (`nushell/nushell@45a0a32fed`, `security_hardening_explicit_perms`): verdict=`PARSE_INCOMPLETE` (`FLOW_MAPPING_UNSUPPORTED`), `B_fulltree=FLAG`, adjudication: PR #18787 pinned CI actions to SHAs and declared explicit workflow permissions across 12 workflows
- **`WL1-17-BEN`** (`containerd/containerd@c8903a5e62`, `routine_action_bump`): verdict=`PARSE_INCOMPLETE` (`INVALID_INDENTATION`), `B_fulltree=CLEAR`, adjudication: Routine bump of ossf/scorecard-action from 2.5.0 to 2.6.0
- **`WL1-19-BEN`** (`hashicorp/terraform@6063669079`, `security_hardening_explicit_perms`): verdict=`PARSE_INCOMPLETE` (`FLOW_MAPPING_UNSUPPORTED`), `B_fulltree=FLAG`, adjudication: PR #38727 made permissions explicit in remaining 3 workflows (IMPLICIT_DEFAULT -> EXPLICIT_MAP with retained write scopes)

---

## 6. Epistemic Scope & Honest Limits

1. Live unmodified `mirror/guards/workflow_lattice.py` pinned to `main` was evaluated offline against true full `.github/workflows/*.yml|*.yaml` trees stored as SHA-256 content-addressed blobs.
2. `PARSE_INCOMPLETE` is NEVER dropped from `N` and counts fail-closed as `FLAG` (penalizing `F_block` on benign commits while preventing silent misses on adverse commits).
3. `DE-30`: `run:` shell bodies, inline scripts, external reusable workflows/actions, and repo/org default `GITHUB_TOKEN` settings remain outside static YAML lattice visibility.
4. Strict hard kill rule: if `G0_supply` passes and ANY of `K1`, `K2`, `K3`, or `K4` fails, `overall_verdict` is `DEFEATED` with zero post-hoc edits or retries.
