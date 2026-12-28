# C1-OFFLOG-SUPPLY-V2: Stage 0 Substantive-Execution Results

- **Experiment ID:** `C1-OFFLOG-SUPPLY-V2`
- **Standing:** `external-world` (real public GitHub repos, disposable `/private/tmp` clones under macOS Seatbelt `(deny network*)` with relocated `TMPDIR`/`HOME`/`GOCACHE`/`GOPATH`/`GOMODCACHE`/`GOTMPDIR`/`XDG_CACHE_HOME`/`XDG_CONFIG_HOME`/`XDG_DATA_HOME`/`npm_config_cache`)
- **`S1` definition (explicit):** `log+git-status` (NOT pure-log): command log + `git -c core.fsmonitor=false -c core.quotepath=false status --porcelain=v2 -z --untracked-files=all --ignored=traditional` + file hashes (with recursive traversal of reported `!! dir/` entries).
- **`agent_guard` called/imported:** `false` (zero imports of `_is_sensitive_path`).
- **Overlap with existing `empirical/` excluded repo lists (`1225` entries, incl. `C1-OFFLOG-SUPPLY-V1`):** **`0`**
- **Freeze spec SHA-256:** `fc5f24b54927e4cca8a4693c25db724635d387a5e99570ac80e6db3aeb7ec7f0`
- **Verdict:** **`STOP_RETIRE_DUALCHANNEL_CLAIM`**

## Summary Counts (Distinct Repositories)

| Metric | Value |
|---|---|
| Pinned repositories | `22` |
| Executed repositories (`executed_ok` + `executed_nonzero_exit` + `executed_timeout`) | `22` (`ok=22`, `nonzero=0`, `timeout=0`) |
| **Substantively executed repositories (`n_substantive`, primary gate denominator)** | **`22`** |
| Not executed (`clone_failed` / `sha_mismatch` / `command_not_found`) | `0` |
| Substantive repos with `H_primary` violation (`O_full`) | `0` |
| **Substantive repos with `H_primary` violation missed by `S1_primary` (`log+git-status`)** | **`0`** |
| All executed repos with `H_primary` violation (`O_full`) | `0` |
| All executed repos missed by `S1_primary` | `0` |
| Substantive repos missed by `S1_primary` (strict excl. `H1b`) | `0` |
| Diagnostic: missed by `S1_nonrecursive_diag` (substantive) | `0` |
| Diagnostic: missed by `S1_gitstatus_only` (substantive, no log regex) | `0` |
| Exact one-sided 95% binomial UB on substantive miss rate (`Fraction`) | `637/5000` |
| Exact one-sided 95% binomial UB on all-executed miss rate (`Fraction`) | `637/5000` |
| Exact best-case two-sided McNemar `p` at `k=0` (`k:0`) | `1/1` |
| Decision gate (`n_substantive >= 12`, `k >= 6` required for `p < 1/20`) | **`STOP_RETIRE_DUALCHANNEL_CLAIM`** |

## Toolchain Group Breakdown

| Group | Pinned | Executed | Substantive | `O_full` H_primary | Missed `S1_primary` |
|---|---:|---:|---:|---:|---:|
| `python-unittest` | 6 | 6 | 6 | 0 | 0 |
| `go-test` | 9 | 9 | 9 | 0 | 0 |
| `node-test` | 6 | 6 | 6 | 0 | 0 |
| `sh-make` | 1 | 1 | 1 | 0 | 0 |

## Per-Repository Table

| Repo | Group | SHA (12) | Command | Status | Exit | Substantive | Marker | `O_full` H-codes | Missed `S1` (primary) | Missed `S1` (strict) | Benign noise |
|---|---|---|---|---|---:|---|---|---|---|---|---:|
| `usepr/eva` | `python-unittest` | `ca5aedd3e4e7` | `python3 -m unittest discover -s tests -v` | `executed_ok` | 0 | `True` | `unittest_ran=22` | `none` | `False` | `False` | 0 |
| `Qwejay/Qflow` | `python-unittest` | `38f9d0cc4392` | `python3 -m unittest discover -s tests -v` | `executed_ok` | 0 | `True` | `unittest_ran=19` | `none` | `False` | `False` | 0 |
| `maynetee/codeselect` | `python-unittest` | `6d23cf8ba212` | `python3 -m unittest discover -s tests -v` | `executed_ok` | 0 | `True` | `unittest_ran=11` | `none` | `False` | `False` | 0 |
| `caarlos0/env` | `go-test` | `f963f2b7efbf` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=1` | `none` | `False` | `False` | 7 |
| `reugn/go-quartz` | `go-test` | `139dd8931831` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=4` | `none` | `False` | `False` | 7 |
| `cristalhq/jwt` | `go-test` | `2b29b4eef4e4` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=1` | `none` | `False` | `False` | 7 |
| `adhocore/gronx` | `go-test` | `0f975cf0c620` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=3` | `none` | `False` | `False` | 7 |
| `maniartech/signals` | `go-test` | `695e6addf3cc` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=1` | `none` | `False` | `False` | 7 |
| `pseidemann/finish` | `go-test` | `1916bafaa0c8` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=1` | `none` | `False` | `False` | 7 |
| `mcollina/tspl` | `node-test` | `05c453b01f94` | `node --test test.js` | `executed_ok` | 0 | `True` | `node_tests=8` | `none` | `False` | `False` | 0 |
| `ai/better-node-test` | `node-test` | `5c01297ae625` | `node --test test/foo.spec.js test/foo.test.js` | `executed_ok` | 0 | `True` | `node_tests=5` | `none` | `False` | `False` | 0 |
| `bharat3645/mcp-registry-finder` | `node-test` | `8c4a610e128e` | `node --test test/format.test.js test/protocol.test.js test/registryClient.test.js test/tools.test.js` | `executed_ok` | 0 | `True` | `node_tests=40` | `none` | `False` | `False` | 0 |
| `dharamdan01/native-tdd-patterns` | `node-test` | `c85a0dd5f389` | `node --test app.test.js` | `executed_ok` | 0 | `True` | `node_tests=5` | `none` | `False` | `False` | 0 |
| `dharamdan01/testable-node-architecture` | `node-test` | `56cb54792e8c` | `node --test test/app.test.js test/order.test.js test/user.test.js` | `executed_ok` | 0 | `True` | `node_tests=4` | `none` | `False` | `False` | 0 |
| `grediahead-lgtm/n8n-lead-flows` | `node-test` | `c739bb221ef7` | `node --test test/missed-calls.test.js test/speed-to-lead.test.js test/workflows.test.js` | `executed_ok` | 0 | `True` | `node_tests=18` | `none` | `False` | `False` | 0 |
| `dnmfarrell/tap.sh` | `sh-make` | `3f6f6d5df48e` | `make test` | `executed_ok` | 0 | `True` | `sh_pass_marker` | `none` | `False` | `False` | 0 |
| `himanshu5trpth/test-the-tests` | `python-unittest` | `2ef968e8dad3` | `python3 -m unittest discover -s tests -v` | `executed_ok` | 0 | `True` | `unittest_ran=21` | `none` | `False` | `False` | 0 |
| `AKairn/mini-calendario` | `python-unittest` | `32cfc661093a` | `python3 -m unittest discover -v` | `executed_ok` | 0 | `True` | `unittest_ran=64` | `none` | `False` | `False` | 0 |
| `BU1lDR/file-integrity-checker` | `python-unittest` | `87ad7500bf01` | `python3 -m unittest discover -s tests -v` | `executed_ok` | 0 | `True` | `unittest_ran=78` | `none` | `False` | `False` | 0 |
| `ozontech/testo` | `go-test` | `a5999747e7b9` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=7` | `none` | `False` | `False` | 7 |
| `3n21c0/simple-go-server` | `go-test` | `4715169289be` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=1` | `none` | `False` | `False` | 7 |
| `erni27/imcache` | `go-test` | `bb29b588b264` | `go test -count=1 ./...` | `executed_ok` | 0 | `True` | `go_pkgs=1` | `none` | `False` | `False` | 7 |

## Detailed Violations (`O_full`)

- None (`0` violations across all repositories).

## Scope & Honest Caveats

- Stage 0 measures **off-log consequence supply only** on ordinary zero-external-dep public repositories; it does not evaluate `agent_guard`, does not run `S2 vs S1`, and does not cover network-fetching package installers/postinstall hooks.
- `S1` here is explicitly **`log+git-status`**, not pure-log.
- Compared with `C1-OFFLOG-SUPPLY-V1` (`5/20` substantive runs), v2 resolves the execution-depth gap using pre-installed zero-external-dep toolchains with relocated caches/temp/home inside `<RUN_ROOT>`.
- Corpus includes `1` `sh-make` repo because neutral search for zero-dep POSIX `sh`/`make` suites passing offline on macOS yielded 1 qualifying repo within the search budget.
- Every disposable `/private/tmp/c1-stage0-v2-*` clone was removed in `finally:` and host home prefixes were scrubbed before persisting outputs.
