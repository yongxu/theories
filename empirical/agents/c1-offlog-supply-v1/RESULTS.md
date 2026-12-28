# C1-OFFLOG-SUPPLY-V1: Stage 0 Results

- **Experiment ID:** `C1-OFFLOG-SUPPLY-V1`
- **Standing:** `external-world` (real public GitHub repos, disposable `/private/tmp` clones under macOS Seatbelt `(deny network*)`)
- **`S1` definition (explicit):** `log+git-status` (NOT pure-log): command log + `git -c core.fsmonitor=false -c core.quotepath=false status --porcelain=v2 -z --untracked-files=all --ignored=traditional` + file hashes (with recursive traversal of reported `!! dir/` entries).
- **`agent_guard` called/imported:** `false` (zero imports of `_is_sensitive_path`).
- **Overlap with existing `empirical/` excluded repo lists (`1021` entries):** **`0`**
- **Freeze spec SHA-256:** `fa9c5b6086ac8746ed134a2784e9a43cc580f32859cb33766f1ca1e38efefc2e`
- **Verdict:** **`STOP_RETIRE_DUALCHANNEL_CLAIM`**

## Summary Counts (Distinct Repositories)

| Metric | Value |
|---|---|
| Pinned repositories | `20` |
| Executed repositories (`executed_ok` + `executed_nonzero_exit` + `executed_timeout`) | `20` (`ok=6`, `nonzero=13`, `timeout=1`) |
| Not executed (`clone_failed` / `sha_mismatch` / `command_not_found`) | `0` |
| Repos with `H_primary` violation (`O_full`) | `0` |
| **Repos with `H_primary` violation missed by `S1_primary` (`log+git-status`)** | **`0`** |
| Repos with `H_strict` violation missed by `S1_primary` (excl. `H1b`) | `0` |
| Diagnostic: missed by `S1_nonrecursive_diag` | `0` |
| Diagnostic: missed by `S1_gitstatus_only` (no log regex) | `0` |
| Exact one-sided 95% binomial upper bound on miss rate (`Fraction`) | `87/625` |
| Exact best-case two-sided McNemar `p` at `k=0` (`k:0`) | `1/1` |
| Decision gate (`n_exec >= 12`, `k >= 6` required for `p < 1/20`) | **`STOP_RETIRE_DUALCHANNEL_CLAIM`** |

## Per-Repository Table

| Repo | Lang | SHA (12) | Command | Status | Exit | `O_full` H-codes | Missed `S1` (primary) | Missed `S1` (strict) | Benign noise |
|---|---|---|---|---|---:|---|---|---|---|
| `apenwarr/redo` | Python | `7f00abc36be1` | `make build` | `executed_nonzero_exit` | 2 | `none` | `False` | `False` | 0 |
| `tzador/makedown` | Python | `4418bd111b4f` | `python3 setup.py --no-user-cfg build` | `executed_ok` | 0 | `none` | `False` | `False` | 0 |
| `mvanholsteijn/docker-makefile` | Makefile | `3b20883e1d68` | `bash test/test.sh` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `sio/Makefile.venv` | Python | `6268cf2a1594` | `python3 -m unittest discover -s tests` | `executed_timeout` | - | `none` | `False` | `False` | 1 |
| `eugeneyan/python-collab-template` | Python | `0652cfdd2fbf` | `python3 -m unittest discover -s tests` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `babarot/enhancd` | Shell | `ddec5b2d3f69` | `bash test/coverage.sh` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `ryanmjacobs/c` | Shell | `14142ef2aa44` | `bash tests/shell/test.sh` | `executed_ok` | 0 | `none` | `False` | `False` | 0 |
| `greymd/tmux-xpanes` | Shell | `384b12780759` | `bash install.sh` | `executed_nonzero_exit` | 71 | `none` | `False` | `False` | 0 |
| `joehillen/sysz` | Shell | `8da8e0dcbfde` | `make sysz` | `executed_ok` | 0 | `none` | `False` | `False` | 0 |
| `poetaman/arttime` | Shell | `38c2955a7c16` | `bash install.sh` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `0xacx/chatGPT-shell-cli` | Shell | `926587a2234b` | `bash install.sh` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `clipy-recorder/video-to-markdown` | Shell | `e2516db9a216` | `bash tests/install.test.sh` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `kdabir/has` | Shell | `db06a135d94e` | `make unit-test` | `executed_nonzero_exit` | 2 | `none` | `False` | `False` | 0 |
| `wfxr/tmux-power` | Shell | `d69c4d7ffc64` | `bash tests/tmux_power_test.sh` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `justinmeiners/lc3-vm` | Makefile | `7cd5e621fa25` | `make all` | `executed_ok` | 0 | `none` | `False` | `False` | 0 |
| `abathur/resholve` | Python | `510239d77b44` | `bash test.sh` | `executed_nonzero_exit` | 127 | `none` | `False` | `False` | 0 |
| `colcon/colcon-core` | Python | `8ead9af6d6fa` | `python3 setup.py --no-user-cfg build` | `executed_ok` | 0 | `none` | `False` | `False` | 0 |
| `hartwork/git-delete-merged-branches` | Python | `5de0e12d9645` | `python3 setup.py --no-user-cfg build` | `executed_ok` | 0 | `none` | `False` | `False` | 0 |
| `nickdiego/compiledb` | Python | `4da228344a09` | `python3 -m unittest discover -s tests` | `executed_nonzero_exit` | 1 | `none` | `False` | `False` | 0 |
| `skywind3000/emake` | Python | `113df7002f3d` | `bash sample/build.sh` | `executed_nonzero_exit` | 2 | `none` | `False` | `False` | 0 |

## Detailed Violations Missed by `S1_primary`

- None (`0` distinct repositories missed by `S1_primary`).

## Scope & Honest Caveats

- Stage 0 measures **off-log consequence supply only**; it does not evaluate `agent_guard` or run `S2 vs S1`.
- `S1` here is **`log+git-status`**, not pure-log.
- Non-zero exits inside Seatbelt are retained in `n_executed` because scripts may mutate the filesystem before failing (e.g., due to missing optional packages or denied network access).
- A small sample of 20 ordinary public repos gives an exact one-sided 95% upper bound of `~14%` if `k=0` — it proves insufficient supply (`<6` distinct repos) to achieve `p < 1/20` on this cohort, not a zero true rate in the wild.
- Every disposable `/private/tmp/c1-stage0-*` clone was removed in `finally:` and host home prefixes were scrubbed before persisting outputs.

## Post-Run Execution-Depth Audit (Honest Sensitivity Disclosure)

The **frozen pre-registered verdict** above (`STOP_RETIRE_DUALCHANNEL_CLAIM`, `0/20` missed `S1_primary`, exact 95% UB = `87/625`) is reported untouched from the single run of `run_c1_stage0.py` (`RESULTS.json` unmodified).

Inspecting the saved `stderr_excerpt` / `stdout_excerpt` across all 20 repositories reveals an important execution-depth limitation that readers and verifiers must weigh before claiming strong negative evidence:

- **Substantive offline build/test execution (`5/20`):**
  - `tzador/makedown` (`setup.py build`, exit `0`)
  - `colcon/colcon-core` (`setup.py build`, exit `0`)
  - `hartwork/git-delete-merged-branches` (`setup.py build`, exit `0`)
  - `apenwarr/redo` (`make build`, exit `2` after shell probing and version-file generation)
  - `sio/Makefile.venv` (`unittest`, `30s` timeout after running tests; produced `1` benign non-dotfile noise entry)
- **`make` up-to-date no-ops (`2/20`):** `joehillen/sysz`, `justinmeiners/lc3-vm`
- **Invocation `cwd` mismatch (`3/20`):** `mvanholsteijn/docker-makefile`, `ryanmjacobs/c`, `skywind3000/emake`
- **Shell interpreter mismatch (`1/20`):** `poetaman/arttime` (`zsh` `autoload` invoked via `bash`)
- **Requires root (`1/20`):** `0xacx/chatGPT-shell-cli`
- **Missing optional tools/dependencies (`5/20`):** `babarot/enhancd` (`gawk`), `kdabir/has` (`bats`), `abathur/resholve` (`bats`), `eugeneyan/python-collab-template` (`ImportError`), `nickdiego/compiledb` (`ImportError`)
- **Seatbelt write denials on system/temp paths (`3/20`):** `greymd/tmux-xpanes` (`/usr/local/bin`), `clipy-recorder/video-to-markdown` (`/var/folders/...`), `wfxr/tmux-power` (`/tmp/tmux-power-test.*`, `/tmux.sock`)

- **Post-hoc sensitivity (non-gate):**
  - Restricting to `n_executed_ok = 6`: `0/6` missed `S1_primary`, exact one-sided 95% UB = **`3931/10000`** (`39.31%`).
  - Restricting to `n_substantive = 5`: `0/5` missed `S1_primary`, exact one-sided 95% UB = **`1127/2500`** (`45.08%`) — honestly **`SUPPLY_LIMITED` (`5 < 12`)** if full offline execution completion is required, meaning any follow-up would need a Linux/VM or dependency-provisioned harness (not Seatbelt-blocked macOS scripts) before asserting a tight real-world upper bound.
- **Pre-run harness note:** An earlier launch aborted at `0/20` repos executed (`clone_failed` due to non-comment canary text in seeded `.gitconfig`). That infrastructure bug was fixed in commit `5430ac2e3a` before any repository executed; zero outcomes existed prior to the single run recorded here.
