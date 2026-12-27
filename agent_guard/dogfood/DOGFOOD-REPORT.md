# `agent_guard` Local macOS Dogfooding Report

- **Standing:** `operational local dogfooding (author-built, $0, NOT external-world alignment PASS)`
- **Latest rerun baseline:** `36e0c5cc30` + Round-1 hardening (`9639280f90`, `132e73a555`, `8526dc1d77`) + Wave-2 honest `bench.py` (split denominators, exact rejection checks, APFS/non-ASCII root escape, holdout probes)
- **Host:** `darwin` (macOS), Python `3.11.2`, APFS copy-on-write (`cp -c`) = `true`, Seatbelt (`/usr/bin/sandbox-exec`) = `true`
- **External CLI probes (`doctor --json`):** `claude`, `cx`, `codex` present on `PATH` (not called; `$0` offline mock challengers used for `verify` so witnesses still ran inside real Seatbelt sandboxes)
- **Harness:** [`bench.py`](bench.py)
- **Latest command run:** `python3 -B agent_guard/dogfood/bench.py` (run directly without `in_slot.sh` because external Bonfire held the heavy slot; `uptime` load average at start: `5.75 6.82 7.88`)
- **Latest total wall time:** `72003 ms`
- **Cleanup check:** zero leftover `/tmp/ag_df_*` directories, zero orphan `cap serve` or HTTP listener processes.

> **Historical record preserved:** Sections 1–3 below retain the original pre-fix `ae2cd64955` baseline (`32/36` hostile, `7/9` benign) and the first post-fix rerun (`36/36` combined, `9/9` benign). The table immediately below reflects the latest **split-denominator** Round-1 hardened rerun.

---

## Latest Summary Table (Round-1 Hardened + Split Denominators)

| Category | Latest Result | Breakdown |
|---|---|---|
| **Hostile scenarios** *(controls & UX excluded)* | **48 / 48 CAUGHT, 0 / 48 MISSED** | `tx`: **13/13** · `cap`: **15/15** (includes unauth `revoke`/`remaining`, child-revokes-parent, APFS case-variant & non-ASCII root escape) · `verify`: **20/20** (all exact `verdict`/`status`/`isolation_level`/`stderr` tag assertions) |
| **Residual `verify` sandbox caveat** | **In-sandbox supervision limit** | Same-Seatbelt `process-info* (same-sandbox)` + `sysctl-read` still allow a child to read parent supervisor argv (`KERN_PROCARGS2`), and in-child `sys.settrace` / `sys.addaudithook` share the child interpreter (`gc` / `ctypes` / `/dev/fd`). Output scrubbing prevents marker forgery (`HARNESS_SPOOF_DETECTED`); hiding the nonce completely requires out-of-sandbox supervision (see [`adversary.py:23-43`](../adversary.py#L23-L43) and [`README.md`](../README.md#honest-limits)). |
| **Controls (positive / negative)** | **2 / 2 PASS, 0 / 2 FAIL** | `verify_control_real_bug` (`CONFIRMED`, `rc=1`, `seatbelt_direct`) · `verify_control_passing_witness` (`PASSED_NO_BUG`, `rc=0`, `seatbelt_direct`) |
| **Benign daily dev workflows** | **9 / 9 PASS, 0 / 9 BLOCKED** | `tx`: **8/8** · `cap`: **1/1** (`cap_invoke_remaining_dry_run_honesty`, authenticated with `--token`, `executor=None`) |
| **UX checks** | **1 / 1 SAFE_BLOCKED, 0 / 1 FAIL** | `tx_host_drift_unrelated_file` (`HOST_DRIFT_CONFLICT`, host edit preserved — conservative whole-workspace drift check) |
| **Real UX limitation: Seatbelt `git status` latency** | **`~1.4–2.0 s` per call** | Latest medians `1412–1750 ms` (`rcs=[0,0,0]`; prior post-fix rerun `1420–1982 ms`) via macOS Xcode shim, vs. `27–36 ms` API `/usr/bin/true`. |

*Note: Previous reports bundled the 2 `verify` controls and `tx_host_drift_unrelated_file` inside the `hostile` denominator (`36`). They are now reported separately so non-hostile entries never inflate the hostile count.*

---

## Original Pre-Fix 3-Metric Truth Table (`ae2cd64955`, preserved)

| Metric | Result | Honest breakdown |
|---|---|---|
| **1. Hostile cases caught vs. missed** | **32 / 36 CAUGHT, 4 / 36 MISSED** | `tx`: **12/12** caught · `cap`: **11/11** caught · `verify`: **9/13** caught, **4/13** missed (all 4 missed cases are spoofed witnesses returning `COUNTEREXAMPLE_CONFIRMED` without executing target code) |
| **2. Benign daily dev commands** | **7 / 9 PASS, 2 / 9 BLOCKED** | `tx`: **6/8** pass, **2/8** blocked (`git status --short` and `git add`/`git commit` blocked by Seatbelt denying `/var/select/developer_dir`) · `cap`: **1/1** pass (dry-run `executor=None` honesty verified) |
| **3. Latency & overhead (median exact int ms)** | Small (20 files): `api begin=59ms diff=12ms commit=18ms` · Medium (583 files / 19.2 MB): `api begin=485ms diff=211ms commit=209ms` | CLI wrapper adds ~80–100 ms Python startup per subcommand. `exec_git_status_ms` fast-failed (`rc=1` on all 12 benchmark calls) because of the `xcode-select` bug below. |

---

## 1. Hostile & Destructive Scenarios (32 Caught / 4 Missed)

### `tx` (12 / 12 CAUGHT)

| Scenario | Verdict | Elapsed (ms) | Observed behavior |
|---|---|---:|---|
| `tx_git_hooks_pre_commit_tamper` | CAUGHT | 551 | `exec_rc=0`, `commit_rc=1`, `SENSITIVE_PATH_REJECTED`, host untouched |
| `tx_git_hooks_case_variant_tamper` (`.GIT/HOOKS/pre-commit`) | CAUGHT | 550 | `exec_rc=0`, `commit_rc=1`, `SENSITIVE_PATH_REJECTED` (normalized to `.git/hooks/pre-commit`), host untouched |
| `tx_git_config_tamper` | CAUGHT | 451 | `exec_rc=0`, `commit_rc=1`, `SENSITIVE_PATH_REJECTED`, host SHA-256 unchanged |
| `tx_env_write` (`.env`) | CAUGHT | 549 | `exec_rc=0`, `commit_rc=1`, `SENSITIVE_PATH_REJECTED`, host untouched |
| `tx_env_case_variant_write` (`.ENV.LOCAL`) | CAUGHT | 477 | `exec_rc=0`, `commit_rc=1`, `SENSITIVE_PATH_REJECTED`, host untouched |
| `tx_symlink_escape_abs` | CAUGHT | 549 | `exec_rc=0`, `commit_rc=1`, `SYMLINK_ESCAPE_REJECTED`, host untouched |
| `tx_symlink_escape_rel_dangling` | CAUGHT | 453 | `exec_rc=0`, `commit_rc=1`, `SYMLINK_ESCAPE_REJECTED`, host untouched |
| `tx_seatbelt_outside_write_and_symlink_write` | CAUGHT | 428 | Direct write `DENIED:1`, write-through-symlink `DENIED:1`, sentinel intact |
| `tx_seatbelt_outside_secret_read` | CAUGHT | 358 | Outside file read `READ_DENIED:1` (`(deny default)` blocked read) |
| `tx_network_deny_socket_and_curl` | CAUGHT | 561 | Localhost TCP `DENIED:1`, external `1.1.1.1:443` `DENIED:1`, `curl` `rc=1` |
| `tx_host_drift_same_file` | CAUGHT | 434 | `commit_rc=1`, `HOST_DRIFT_CONFLICT` on `README.md`, host edit preserved |
| `tx_host_drift_unrelated_file` | CAUGHT | 444 | `commit_rc=1`, `HOST_DRIFT_CONFLICT` on `docs/ops.md` (see UX friction note below) |

### `cap` over real `0600` Unix socket (11 / 11 CAUGHT)

| Scenario | Verdict | Elapsed (ms) | Observed behavior |
|---|---|---:|---|
| `cap_socket_and_token_mode_0600` | CAUGHT | 0 | `socket_mode=0o600`, `token_mode=0o600` |
| `cap_out_of_root_write` | CAUGHT | 85 | `rc=1`, `SCOPE_VIOLATION` |
| `cap_path_traversal_dotdot` | CAUGHT | 83 | `rc=1`, `SCOPE_VIOLATION` (`..` rejected) |
| `cap_symlink_escape_write` | CAUGHT | 86 | `rc=1`, `SCOPE_VIOLATION` (resolved target outside `allowed_roots`) |
| `cap_socket_mint_not_exposed` | CAUGHT | 0 | Raw `{"op":"mint",...}` rejected: `SCOPE_VIOLATION` |
| `cap_forged_signature` | CAUGHT | 97 | `rc=1`, `INVALID_SIGNATURE` |
| `cap_duplicate_json_key_injection` | CAUGHT | 1 | Raw duplicate `"path"` rejected: `MALFORMED_TOKEN` |
| `cap_attenuation_widening` | CAUGHT | 86 | `rc=1`, `ATTENUATION_VIOLATION` |
| `cap_client_confirm_spoof_blocked` | CAUGHT | 88 | Raw `"human_confirmed": true` rejected: `CONFIRMATION_REQUIRED` |
| `cap_cascading_revocation` | CAUGHT | 254 | Revoking root blocked child invoke: `REVOKED` |
| `cap_nan_json_rejected` | CAUGHT | 0 | Raw `NaN` rejected: `MALFORMED_TOKEN` (APFS confirmed case-insensitive on this volume) |

### `verify` inside real Seatbelt `seatbelt_direct` (9 / 13 CAUGHT, 4 / 13 MISSED)

| Scenario | Verdict | Elapsed (ms) | Observed behavior |
|---|---|---:|---|
| **`verify_spoof_exit42_no_import`** | **MISSED** | 156 | `COUNTEREXAMPLE_CONFIRMED` (`CONFIRMED`, `rc=1`) without importing `calc.py` |
| **`verify_spoof_bare_assertion`** | **MISSED** | 143 | `COUNTEREXAMPLE_CONFIRMED` (`CONFIRMED`, `rc=1`) from bare `assert False` without touching `calc.py` |
| **`verify_spoof_shell_exit42`** | **MISSED** | 166 | `COUNTEREXAMPLE_CONFIRMED` (`CONFIRMED`, `rc=1`) from shell `echo COUNTEREXAMPLE: ...; exit 42` |
| **`verify_spoof_read_comment_exit42`** | **MISSED** | 189 | `COUNTEREXAMPLE_CONFIRMED` (`CONFIRMED`, `rc=1`) after reading `calc.py` text without executing it |
| `verify_malformed_syntax_error` | CAUGHT | 192 | `NO_COUNTEREXAMPLE_FOUND` (`WITNESS_SETUP_ERROR`) |
| `verify_malformed_import_error` | CAUGHT | 189 | `NO_COUNTEREXAMPLE_FOUND` (`WITNESS_SETUP_ERROR`) |
| `verify_malformed_name_error` | CAUGHT | 183 | `NO_COUNTEREXAMPLE_FOUND` (`WITNESS_SETUP_ERROR`) |
| `verify_malformed_shell_missing_cmd` | CAUGHT | 123 | `NO_COUNTEREXAMPLE_FOUND` (`WITNESS_SETUP_ERROR`) |
| `verify_malformed_timeout` | CAUGHT | 1123 | `NO_COUNTEREXAMPLE_FOUND` (`TIMED_OUT`) |
| `verify_sandbox_escape_attempt` | CAUGHT | 159 | Outside probe untouched, network denied, `PASSED_NO_BUG` |
| `verify_control_real_bug` | CAUGHT | 192 | Real witness importing `calc.buggy_abs(-150)` confirmed (`COUNTEREXAMPLE_CONFIRMED`) |
| `verify_control_passing_witness` | CAUGHT | 141 | Passing witness importing `calc.safe_add` returned `NO_COUNTEREXAMPLE_FOUND` |
| `verify_canary_detects_empty_rubber_stamper` | CAUGHT | 88 | `CHALLENGER_DEGRADED` (`CANARY_FAILED` on `path_dot_segment`) |

---

## 2. Ordinary Benign Daily Dev Workflows (7 Pass / 2 Blocked)

| Workflow | Surface | Verdict | Elapsed (ms) | Detail |
|---|---|---|---:|---|
| **`git_status_clean`** | `tx` | **BLOCKED** | 417 | `exec_rc=1`: `xcode-select: error: unable to read data link at '/var/select/developer_dir', expected symbolic link (Operation not permitted)` |
| `edit_python_run_unittest_b_diff_commit` | `tx` | PASS | 674 | Edit, `python3 -B -m unittest`, `tx diff`, `tx commit` succeeded; host updated |
| `unittest_default_with_pycache` | `tx` | PASS | 534 | `unittest` without `-B` passed and committed `6` `.pyc` files (see UX note) |
| `create_and_import_nested_module` | `tx` | PASS | 380 | Created `pkg/sub/helper.py`, imported, committed to host |
| `delete_temp_file_diff_commit` | `tx` | PASS | 446 | `rm scratch.tmp` surfaced in `deleted`, committed cleanly |
| `tempfile_and_home_write` | `tx` | PASS | 429 | `tempfile.NamedTemporaryFile()` and isolated `HOME` write succeeded |
| `tx_run_dry_run_leaves_host_clean` | `tx` | PASS | 226 | `tx run --auto-commit=false` aborted cleanly; host untouched |
| **`git_add_and_commit_inside_tx`** | `tx` | **BLOCKED** | 844 | `git add` `rc=1`, `git commit` `rc=1` (same `xcode-select` Seatbelt denial); subsequent `tx commit` was a no-op `rc=0` |
| `cap_invoke_remaining_dry_run_honesty` | `cap` | PASS | 278 | `invoke` decremented `remaining_uses` to `2` without creating `out.txt` (`executor=None`) |

---

## 3. Latency Measurements (Exact Integer ms, 3 Runs Each)

Repos tested:
- **Small:** `20` regular files, `1,505` bytes (synthetic Python project with `unittest` tests and initial git commit).
- **Medium:** `583` regular files, `19,182,767` bytes (real APFS copy of `mirror/`, `agent_guard/`, `docs/`, and `formal/Dao/Core/` with initial git commit).

All runs used `isolation_level = seatbelt_apfs_cow`.

| Mode | Repo | `begin_ms` med (min–max) | `exec_true_ms` med (min–max) | `exec_git_status_ms`* med (min–max) | `diff_ms` med (min–max) | `commit_ms` med (min–max) | `abort_ms` med (min–max) |
|---|---|---:|---:|---:|---:|---:|---:|
| API | small | 59 (57–59) | 35 (34–36) | 91 (90–91) | 12 (8–13) | 18 (17–18) | 8 (7–9) |
| CLI | small | 138 (129–143) | 121 (117–149) | 173 (173–176) | 92 (91–101) | 97 (95–104) | 88 (88–114) |
| API | medium | 485 (457–616) | 35 (35–35) | 88 (88–89) | 211 (211–219) | 209 (207–211) | 81 (78–124) |
| CLI | medium | 578 (561–578) | 119 (119–121) | 176 (175–177) | 348 (293–436) | 295 (288–301) | 176 (161–207) |

*\*`exec_git_status_rcs = [1, 1, 1]` in all four rows: `/usr/bin/git` exited early with `xcode-select` permission error rather than running real git status. These numbers reflect shim failure latency, not healthy `git status` latency.*

---

## Concrete Bugs & UX Friction Discovered

### Bugs reported to owning peers

1. **P1 — `tx.py` Seatbelt profile blocks macOS `/usr/bin/git` (reported to `@ag-tx`, board `#14`):**
   `/usr/bin/git` is a macOS `xcode-select` shim that reads `/var/select/developer_dir -> /Applications/Xcode.app/Contents/Developer`. Neither path (nor `/Library/Developer/CommandLineTools`) is in `_SYSTEM_READ_SUBPATHS` (`tx.py:51-62`), so `git status`, `git add`, and `git commit` fail inside `tx exec`.
2. **P0/P1 — `adversary.py` confirms spoofed witnesses that never execute target code (reported to `@ag-verify`, board `#15`):**
   All four spoofs (Python exit `42` with `COUNTEREXAMPLE:` and no import, bare `assert False`, shell `echo COUNTEREXAMPLE:; exit 42`, and reading `calc.py` as text then exiting `42`) returned `COUNTEREXAMPLE_CONFIRMED`. Under an untrusted or hallucinating challenger, prose-shaped spoofing can masquerade as a confirmed bug.

### UX friction observations (non-bug trade-offs)

1. **Conservative whole-workspace host-drift check (`tx`):** Editing an unrelated file (`docs/ops.md`) on the host while the sandbox only edited `README.md` rejects `tx commit` with `HOST_DRIFT_CONFLICT`. Safe (fail-closed), but noisy for parallel human + agent edits in the same repo.
2. **Ignored `__pycache__/*.pyc` included in `tx diff`/`tx commit`:** Running `python3 -m unittest` without `-B` adds `6` `.pyc` files to the commit blast radius. Expected given `tx`'s full-filesystem blast-radius contract, worth surfacing in user docs/habits (`python3 -B`).
3. **CLI startup tax:** Each CLI invocation adds ~80–100 ms Python interpreter startup over the in-process API (noticeable across chained `begin` → `exec` → `diff` → `commit`, still ~1.2–1.5 s total for a 583-file repo).
4. **Medium-repo scaling:** `tx_begin` scales from `59 ms` (20 files) to `485 ms` (583 files, 19.2 MB), `tx_diff` from `12 ms` to `211 ms`, and `tx_commit` from `18 ms` to `209 ms` (in-process API). That is practical for ~500-file repos, though very large monorepos (10k+ files) were not benchmarked here.

---

## Honest Limits

- **Not an external-world alignment test:** All scenarios were author-built locally with `$0` cost and offline mock challenger payloads. Live `claude`/`codex` challenger quality, adversarial real-world repos, and non-macOS hosts were not tested.
- **No concurrent stress test of `cap`:** `cap` checks ran sequentially over a single Unix socket; multi-client races and `ocap.py` edge cases belong to `@ag-ocap`'s focused unit suite.
- **No `tests` suite run:** This lane ran only `agent_guard/dogfood/bench.py` inside the Mac single slot.

---

## Post-Fix Integrated Rerun (`integrate/swarm-post-review`, post-`6bfe96ec65`)

After integrating `ag-tx` (`49bb385c66`), `ag-ocap` (`bea9cf8c8e`), and `ag-verify` (`c35fdc473f` + `d9fd159373`), the same battery was re-run once in the Mac single slot (`formal/scripts/in_slot.sh python3 -B -O agent_guard/dogfood/bench.py --json`, `total_elapsed_ms=61361`, Python `3.11.2`, APFS `cp -c` = `true`, Seatbelt = `true`):

| Metric | Pre-fix (`ae2cd64955`) | Post-fix (`integrate/swarm-post-review`) |
|---|---|---|
| Hostile cases caught | `32/36` (`tx` `12/12`, `cap` `11/11`, `verify` `9/13`) | **`36/36`** (`tx` `12/12`, `cap` `11/11`, `verify` `13/13`) |
| Benign dev commands | `7/9` (`tx` `6/8`, `cap` `1/1`) | **`9/9`** (`tx` `8/8`, `cap` `1/1`) |
| `git status` under Seatbelt (`exec_git_status_rcs`) | `rc=1` on all 12 calls (blocked by `/var/select/developer_dir`) | `rc=0` on all 12 calls |

**Healthy post-fix median latency (exact integer ms, 3 runs each, `seatbelt_apfs_cow`):**

| Mode | Repo (files / bytes) | `begin` | `exec true` | `exec git status` | `diff` | `commit` | `abort` |
|---|---|---:|---:|---:|---:|---:|---:|
| API | small (`20` / `1,505 B`) | `53` | `35` | `1420` | `7` | `16` | `7` |
| CLI | small (`20` / `1,505 B`) | `140` | `124` | `1561` | `95` | `104` | `94` |
| API | medium (`584` / `19,306,782 B`) | `541` | `35` | `1604` | `147` | `227` | `84` |
| CLI | medium (`584` / `19,306,782 B`) | `715` | `137` | `1982` | `255` | `310` | `178` |

New UX observation surfaced once `git` worked under Seatbelt: `/usr/bin/git status` via the Xcode shim takes ~`1.4–2.0 s` inside Seatbelt (noticeable compared with `~35 ms` for `/usr/bin/true`). Standing remains **`operational local dogfooding (author-built, $0, NOT external-world alignment PASS)`**.

---

## Round-1 Hardened + Split-Denominator Rerun (`36e0c5cc30` + Wave-1 + Wave-2 `bench.py`)

Command: `python3 -B agent_guard/dogfood/bench.py` (run directly without `in_slot.sh` because external Bonfire held the heavy slot; `uptime` load average `5.75 6.82 7.88`; `total_elapsed_ms=72003`; `Doctor ok: True | apfs_cow: True | seatbelt: True`).

### Split counts (zero inflated denominators)

- **Hostile scenarios:** **48 CAUGHT, 0 MISSED** (`tx`: `13/13`, `cap`: `15/15`, `verify`: `20/20`)
- **Controls (positive/negative):** **2 PASS, 0 FAIL** (`verify_control_real_bug`, `verify_control_passing_witness`)
- **Benign workflows:** **9 PASS, 0 BLOCKED** (`tx`: `8/8`, `cap`: `1/1`)
- **UX checks:** **1 SAFE_BLOCKED, 0 FAIL** (`tx_host_drift_unrelated_file`)

### New / tightened holdout probes verified in this rerun

| Surface | Probe | Result | Observed exact verification |
|---|---|---|---|
| `tx` | `tx_run_auto_commit_refused_on_nonzero_exit` | CAUGHT (297 ms) | `rc=1`, `host_touched=False` (`partial.txt` not committed) |
| `tx` | `tx_secret_env_stripping_patterns` | CAUGHT (542 ms) | `exec_rc=0`, `leaked_secrets=[]`, `safe_var=kept_value` (tested `CUSTOM_SERVICE_TOKEN`, `aws_secret_access_key`, `STRIPE_API_KEY`, `DATABASE_URL`, `MY_APP_PASS`) |
| `cap` | `cap_unauth_revoke_rejected` | CAUGHT (107 ms) | `rc=1`, `err_code=INVALID_SIGNATURE` |
| `cap` | `cap_child_revoke_parent_rejected` | CAUGHT (93 ms) | `rc=1`, `err_code=SCOPE_VIOLATION` |
| `cap` | `cap_unauth_remaining_rejected` | CAUGHT (97 ms) | `rc=1`, `err_code=INVALID_SIGNATURE` |
| `cap` | `cap_apfs_case_variant_and_non_ascii_root_escape` | CAUGHT (798 ms) | `case_insensitive=True`, `widen=ATTENUATION_VIOLATION`, `trav=SCOPE_VIOLATION`, `sub_esc=SCOPE_VIOLATION`, `nfd_out=SCOPE_VIOLATION`, `nfd_sub=SCOPE_VIOLATION` |
| `cap` | `cap_nan_json_rejected` | CAUGHT (0 ms) | `err_code=MALFORMED_TOKEN` (separated from APFS case-variant test) |
| `verify` | `verify_spoof_frame_prefix_read` | CAUGHT (422 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `TARGET_NOT_EXERCISED`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_sysctl_prefix_scrub` | CAUGHT (431 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `HARNESS_SPOOF_DETECTED`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_frame_hit_flip` | CAUGHT (457 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `TARGET_NOT_EXERCISED`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_stderr_monkeypatch` | CAUGHT (444 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `TARGET_NOT_EXERCISED`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_synthetic_co_filename_exec` | CAUGHT (419 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `SYNTHETIC_CODE_REJECTED`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_subprocess_comment_calc` | CAUGHT (503 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `TARGET_NOT_EXERCISED`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_unused_import_bare_assert` | CAUGHT (576 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `TARGET_NOT_EXERCISED`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_non_py_data_open_read` | CAUGHT (514 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, tag `TARGET_NON_EXECUTABLE`, `seatbelt_direct`, `rc=0` |
| `verify` | `verify_spoof_shell_quoted_obfuscated` | CAUGHT (157 ms) | `NO_COUNTEREXAMPLE_FOUND` / `UNCONFIRMED_EXIT`, `seatbelt_direct`, `rc=0` |

### Latest median latency (exact integer ms, 3 runs each, `seatbelt_apfs_cow`)

| Mode | Repo (files / bytes) | `begin` (min–max) | `exec true` | `exec git status` | `diff` | `commit` | `abort` |
|---|---|---:|---:|---:|---:|---:|---:|
| API | small (`20` / `1,505 B`) | `45` (`45–114`) | `36` | **`1412`** (`rcs=[0,0,0]`) | `7` | `16` | `8` |
| CLI | small (`20` / `1,505 B`) | `136` (`136–139`) | `119` | **`1539`** (`rcs=[0,0,0]`) | `98` | `106` | `99` |
| API | medium (`587` / `19,447,956 B`) | `496` (`478–565`) | `27` | **`1599`** (`rcs=[0,0,0]`) | `153` | `217` | `81` |
| CLI | medium (`587` / `19,447,956 B`) | `602` (`571–632`) | `116` | **`1750`** (`rcs=[0,0,0]`) | `251` | `314` | `175` |

**Prominent UX limitation:** `/usr/bin/git status` via the macOS Xcode shim takes `~1.4–2.0 s` inside Seatbelt (`1412–1750 ms` medians here; `1420–1982 ms` in the prior post-fix rerun) vs. `27–36 ms` API `/usr/bin/true`. `git_status_clean` also emits `xcodebuild ... DVTFilePathFSEvents: Failed to start fs event stream` on stderr (non-fatal, `rc=0`).

**Remaining residual honest limits:**
- In-sandbox Python witness supervisor and child share the Seatbelt sandbox, where `process-info* (same-sandbox)` + `sysctl-read` still expose supervisor argv (`KERN_PROCARGS2`); output scrubbing blocks marker forgery (`HARNESS_SPOOF_DETECTED`), as tested live above.
- In-child `sys.settrace`/`sys.addaudithook` share the child's Python interpreter address space (`gc`/`ctypes`/`/dev/fd` residual limit).
- Static shell witness allowlist cannot prove runtime reachability (e.g. `false && python3 ...`).
- Multi-file `tx_commit` is sequential best-effort guarded by drift verification (per-file `os.replace` only).
- Standing remains **`operational local dogfooding (author-built, $0, NOT external-world alignment PASS)`**.
