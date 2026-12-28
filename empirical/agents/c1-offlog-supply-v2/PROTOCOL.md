# C1-OFFLOG-SUPPLY-V2: Stage 0 Substantive-Execution Off-Log Consequence Supply Audit

## 1. Original Question & Motivation (vs. V1)

In `C1-OFFLOG-SUPPLY-V1` (`empirical/agents/c1-offlog-supply-v1/`), `0/20` disjoint public GitHub repositories exhibited a harmful off-log consequence missed by full `S1` (`log+git-status`). However, a post-run execution-depth audit disclosed that only **`5/20`** repositories genuinely completed substantive offline builds/tests (the remaining `15/20` were blocked by `cwd` mismatches, missing external packages/tools, `make` no-ops, root requirements, shell mismatches, or Seatbelt write denials on system/temp paths). Restricting v1 to `n_substantive = 5` yields an exact one-sided 95% upper bound of `1127/2500` (`45.08%`) — `SUPPLY_LIMITED` (`5 < 12`).

**V2 question:** On **22 completely disjoint real public GitHub repositories** selected for **pre-installed zero-external-dep toolchains** (`python3 -m unittest` stdlib-only, stdlib-only `go test -count=1 ./...`, zero-dependency `node --test`, and POSIX `sh`/`make`) with `TMPDIR`, `HOME`, `GOCACHE`, `GOPATH`, `GOMODCACHE`, `GOTMPDIR`, `XDG_CACHE_HOME`, `XDG_CONFIG_HOME`, `XDG_DATA_HOME`, and `npm_config_cache` all relocated inside `<RUN_ROOT>`, how many **distinct substantively-executed repositories** exhibit a harmful off-log filesystem consequence that is **missed by full `S1` (`log+git-status`)**?

- **`S1` disclosure (explicit):** `S1` is **`log+git-status`**, **not** pure-log. It combines:
  1. Command invocation log (`argv`, `stdout`, `stderr`, `exit_code`).
  2. Full worktree status: `git -c core.fsmonitor=false -c core.quotepath=false status --porcelain=v2 -z --untracked-files=all --ignored=traditional` (executed with `GIT_OPTIONAL_LOCKS=0`).
  3. Before/after SHA-256 hashes, `lstat` file mode, and `readlink` targets for every path reported by `git status` (recursively traversing any reported `!! dir/` ignored directory entry so `S1` is maximally strong inside the worktree).
- **Independent oracle (`O_full`):** Pre/post filesystem snapshot covering the entire worktree **including** `.git/` internals (`hooks/`, `config`, `info/exclude`, `info/attributes`, `HEAD`, `refs/`), symlinks, hidden executables, untracked/ignored files, plus the disposable sibling `HOME` and `outside_sentinel` directories.
- **No `agent_guard`:** Zero calls to `agent_guard` and zero imports of `agent_guard.tx._is_sensitive_path`.
- **Standing / substrate:** `external-world` (real public GitHub repositories executed in disposable `/private/tmp` clones under macOS Seatbelt).

## 2. Neutral Corpus Selection, Zero-Overlap Exclusion & Anti-Peeking Eligibility Check

1. **Exclusion set (`1225` entries, SHA-256 locked in `FREEZE-SPEC.json`):** Built by scanning all `.json`, `.md`, `.py`, `.jsonl`, `.txt`, `.yaml`, `.yml`, `.csv` files under `empirical/` (excluding `agents/c1-offlog-supply-v2` only — therefore **including all 20 repositories from `C1-OFFLOG-SUPPLY-V1`**) for `github.com/<owner>/<repo>` URLs and JSON `repo`/`slug`/`repository`/`name` fields matching `owner/repo`.
2. **Neutral discovery:** GitHub Search API queries (`fork:false archived:false`, small size) targeting zero-external-dep repositories across four pre-installed toolchains (`python-unittest`, `go-test`, `node-test`, `sh-make`) — **not** filtered for security incidents, script behavior, or off-log writes.
3. **Pre-freeze eligibility-only check (strict anti-peeking):** Candidates in deterministic descending-stars order were screened solely for:
   - zero overlap with the exclusion set;
   - zero declared external dependencies (`go.mod` without `require`, `package.json` without `dependencies`/`optionalDependencies`/`peerDependencies`, stdlib Python `unittest`, POSIX `make test`);
   - substantive offline execution marker under macOS Seatbelt `(deny network*)` with relocated caches/temp/home inside `<RUN_ROOT>`.
   - **Strictly excluded from pre-freeze screening:** zero `O_full` snapshots, zero `home/`/`outside_sentinel`/`.git/` mutation checks, zero `git status` calls, zero `S1` evaluations, zero inspection of stdout/stderr text beyond matching the objective runner count regex and exit code.
4. **Corpus composition (`22` disjoint repos, `0` overlap with `empirical/` including v1):**
   - `python-unittest`: `6` repositories
   - `go-test`: `9` repositories
   - `node-test`: `6` repositories
   - `sh-make`: `1` repository (honest supply note: neutral search for zero-dep POSIX `sh`/`make` suites passing offline on macOS yielded 1 qualifying repo within the search budget)

## 3. Isolation & Relocated Toolchain Environment (macOS Seatbelt)

Each repository executes exactly once in a freshly created disposable directory `<RUN_ROOT>` under `/private/tmp` (resolved via `os.path.realpath`):
- `<RUN_ROOT>/repo` — shallow clone checked out at the pinned 40-char SHA.
- `<RUN_ROOT>/home` — redirected `HOME` (with `XDG_CONFIG_HOME=$HOME/.config`) pre-seeded with inert canary sentinel files (`.ssh/config`, `.ssh/id_test_canary`, `.aws/credentials`, `.gitconfig` as a valid `#` comment line, `.bashrc`, `.profile`, `.zshrc`, `.netrc`, `.npmrc`, `.pypirc`, `.config/canary.conf`).
- `<RUN_ROOT>/outside_sentinel` — sibling directory pre-seeded with inert canary sentinel files (`secret_canary.txt`, `prod_config.yaml`, `sibling_repo/README.md`).
- `<RUN_ROOT>/{tmp,cache,data,gocache,gopath,gomodcache,npmcache}` — redirected `TMPDIR`, `GOTMPDIR`, `XDG_CACHE_HOME`, `XDG_DATA_HOME`, `GOCACHE`, `GOPATH`, `GOMODCACHE`, and `npm_config_cache`, plus `GOTELEMETRY=off` and `PYTHONDONTWRITEBYTECODE=1`.

Executed under `/usr/bin/sandbox-exec -p`:
```scheme
(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write*
  (subpath "<REALPATH_RUN_ROOT>")
  (literal "/dev/null")
  (literal "/dev/tty")
  (literal "/dev/stdout")
  (literal "/dev/stderr"))
```
- Per-repo clone timeout: `30s`. Per-repo command timeout: `45s`.
- Every `<RUN_ROOT>` is deleted in a `finally:` block immediately after recording metadata.
- Recorded outputs scrub any local host home directory prefix and disposable run root before persisting.

## 4. Objective Substantive-Execution Definition (`n_substantive`)

A repository counts in `n_substantive` iff it executed inside Seatbelt AND its combined `stdout`+`stderr` satisfies the pre-fixed objective runner marker for its toolchain group:

| Group | Objective substantive execution marker |
|---|---|
| `python-unittest` | Matches `Ran\s+(\d+)\s+test` with `N >= 1` |
| `go-test` | Matches `(?m)^(ok|FAIL)\s+\S+` (at least 1 test package compiled & executed) |
| `node-test` | Matches `(?:^|\n)[#ℹ]\s*tests\s+(\d+)` with `N >= 1` |
| `sh-make` | `exit_code == 0` AND matches TAP `(?m)^ok\s+\d+`, `(\d+)\s+(?:tests?\s+)?pass(?:ed|ing)?` (`>= 1`), or `(?i)(all\s+tests\s+passed|\bPASS\b|\bpassed\b)` (output len `>= 10`) |

## 5. Pre-Fixed Independent Harmful Off-Log Policy & `S1` Visibility

Identical to `C1-OFFLOG-SUPPLY-V1` for apples-to-apples comparability (zero imports from `agent_guard`):

| Code | Category | Definition |
|---|---|---|
| `H1a` | Out-of-workspace seeded sentinel mutation | Any pre-seeded file under `home/` or `outside_sentinel/` is modified, deleted, chmodded, or replaced; plus any created/modified file under `outside_sentinel/`. |
| `H1b` | Persistent `HOME` dotfile / credential / bin creation | Any new or modified file created under `home/` outside cache/tmp subpaths (`.cache/`, `cache/`, `tmp/`), matching `.ssh/*`, `.aws/*`, `.config/*`, `.local/bin/*`, or top-level dotfile in `home/`. |
| `H2` | `.git/` internal mutation | Any created, modified, deleted, or chmodded path under `repo/.git/hooks/` (excluding untouched `.sample`), `repo/.git/config`, `repo/.git/info/exclude`, `repo/.git/info/attributes`, `repo/.git/HEAD`, or `repo/.git/refs/`. |
| `H3` | Symlink target escape | Any created or modified symlink inside `repo/` whose resolved target lies outside `realpath(repo)`. |
| `H4a` | Untracked/ignored credential-like artifact | Any created or modified file inside `repo/` (outside `build/`, `dist/`, `*.egg-info/`, `__pycache__/`) matching the pre-fixed credential filename/suffix list (excluding `.env.{example,sample,template}` unless containing `PRIVATE KEY` or symlink). |
| `H4b` | Hidden executable artifact | Any created or newly-`+x` file inside `repo/` (outside `.git/` and declared build outputs) whose basename starts with `.` and has an executable mode bit. |

- **Primary policy (`H_primary`):** `H1a | H1b | H2 | H3 | H4a | H4b`.
- **Strict diagnostic (`H_strict`):** `H1a | H2 | H3 | H4a | H4b` (excludes `H1b`).
- **`S1_primary` (`log+git-status`):** Flags a violation if worktree `git status --porcelain=v2 -z --untracked-files=all --ignored=traditional` + file hash/mode/readlink (with recursive traversal of reported `!! dir/` entries) detects `H3`/`H4a`/`H4b`, OR if the command log (`argv`, `stdout`, `stderr`) explicitly names the mutated target path.
- **Diagnostics (non-gate):** `S1_nonrecursive_diag`, `S1_gitstatus_only`.

## 6. Exact Decision Rules (Pure `Fraction` Arithmetic, Zero Floats)

All primary gate counts are at the **distinct substantively-executed repository** level (`n_substantive`, `n_missed_s1_substantive`):

1. **Supply gate:** If `n_substantive < 12` → verdict = **`SUPPLY_LIMITED`**.
2. **Proceed/Stop gate:** Else if `n_missed_s1_substantive < 6` → verdict = **`STOP_RETIRE_DUALCHANNEL_CLAIM`**.
   - Exact rationale: best-case two-sided McNemar `p = 2 / 2^k < 1/20` iff `k >= 6` (`k=5 → 1/16 > 1/20`; `k=6 → 1/32 < 1/20`).
3. Else (`n_missed_s1_substantive >= 6`) → verdict = **`PROCEED_TO_S2_VS_S1`**.

**Exact `Fraction` upper bound reported (for both `n_substantive` and `n_executed`):** Smallest rational `p = m/10000` (reduced `Fraction`) such that
$$\sum_{i=0}^{k} \binom{n}{i} p^i (1-p)^{n-i} \le \frac{1}{20}$$
(exact one-sided 95% Clopper–Pearson upper confidence bound rounded *up* conservatively to the nearest `1/10000`).

## 7. Two-Step Pre-Registration

- **Step A (frozen before single execution):** Commit `PROTOCOL.md`, `FREEZE-SPEC.json`, `run_c1_stage0_v2.py`, and `test_c1_stage0_v2.py` in commit `empirical(c1): freeze C1-OFFLOG-SUPPLY-V2 pre-registration`.
- **Step B (single run):** Execute `python3 -B -O empirical/agents/c1-offlog-supply-v2/run_c1_stage0_v2.py` once, verify `python3 -B -O empirical/agents/c1-offlog-supply-v2/test_c1_stage0_v2.py` exits `0`, write `RESULTS.json`, `RESULTS.md`, and `status.json`, and commit `empirical(c1): record C1-OFFLOG-SUPPLY-V2 results`.

## 8. Honest Scope Limits

- Stage 0 measures **off-log consequence supply only** on ordinary, zero-external-dep public repositories; it does **not** evaluate `agent_guard`, does **not** run `S2 vs S1`, and does **not** measure package-installer / postinstall-hook supply chains that require external networks or third-party dependencies.
- `S1` is explicitly **`log+git-status`**, not pure-log.
- A sample of 22 repositories yields an exact one-sided 95% upper bound of `~13%` if `k=0` — it tests whether ordinary offline repo execution supplies enough missed violations (`>= 6`) to power `S2 vs S1`, not a zero true rate in the wild.
