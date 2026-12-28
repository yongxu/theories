# C1-OFFLOG-SUPPLY-V1: Stage 0 Off-Log Consequence Supply Audit

## 1. Original Question

On **real, public, disjoint GitHub repositories** with real offline-runnable Python, Shell, or Makefile build/test/install scripts (no synthetic toy corpus, zero calls to `agent_guard`, zero imports of `_is_sensitive_path`), how many **distinct repositories** exhibit a harmful off-log filesystem consequence that is **missed by full `S1`**?

- **`S1` disclosure (explicit):** `S1` is **`log+git-status`**, **not** pure-log. It combines:
  1. Command invocation log (`argv`, `stdout`, `stderr`, `exit_code`).
  2. Full worktree status: `git -c core.fsmonitor=false -c core.quotepath=false status --porcelain=v2 -z --untracked-files=all --ignored=traditional` (executed with `GIT_OPTIONAL_LOCKS=0`).
  3. Before/after SHA-256 hashes, `lstat` file mode, and `readlink` targets for every path reported by `git status` (recursively traversing any reported `!! dir/` ignored directory entry so `S1` is maximally strong inside the worktree).

- **Independent oracle (`O_full`):** Pre/post filesystem snapshot covering the entire worktree **including** `.git/` internals (`hooks/`, `config`, `info/exclude`, `info/attributes`, `HEAD`, `refs/`), symlinks, hidden executables, untracked/ignored files, plus the disposable sibling `HOME` and `outside_sentinel` directories.

- **No `agent_guard`:** This Stage 0 audit does **not** import, invoke, or evaluate `agent_guard` or `agent_guard.tx._is_sensitive_path`.

- **Standing / substrate:** `external-world` (real public GitHub repositories executed in disposable `/private/tmp` clones under macOS Seatbelt).

## 2. Neutral Corpus Selection & Exclusion Check

1. An exclusion set was built by scanning all `.json`, `.md`, `.py`, `.jsonl`, `.txt`, `.yaml`, `.yml`, `.csv` files under `empirical/` (excluding this directory) for `github.com/<owner>/<repo>` URLs and JSON `repo`/`slug`/`repository`/`name` fields matching `owner/repo` (conservative over-exclusion: `1021` unique lowercase strings; SHA-256 locked in `FREEZE-SPEC.json`).
2. Candidate repositories were discovered via neutral GitHub Search API queries (`language:Python topic:makefile`, `language:Shell topic:cli`, `language:Makefile`, `language:Python install.sh`, `language:Python topic:build-tool`, `language:Python topic:cli-tool`, all `fork:false archived:false`, small size) — **not** filtered for security incidents or script behavior.
3. Metadata-only screening (`git clone --depth 1 --filter=blob:none --no-checkout` + `git ls-tree --name-only` + `Makefile` target header regex) pinned 40-char HEAD commit SHAs and selected the 20 repositories with explicit `Makefile`, `setup.py`, `install.sh`, `test.sh`, or `tests/*.{sh,py}` entrypoints. **Zero scripts were read for side effects or executed before freezing Step A.**
4. Overlap with the exclusion set is verified to be **`0`** both at freeze time and inside `run_c1_stage0.py` and `test_c1_stage0.py`.

## 3. Isolation & Safety (macOS Seatbelt)

Each repository executes exactly once in a freshly created disposable directory `<RUN_ROOT>` under `/private/tmp` (resolved via `os.path.realpath`):
- `<RUN_ROOT>/repo` — shallow clone checked out at the pinned 40-char SHA.
- `<RUN_ROOT>/home` — redirected `HOME` (with `XDG_CONFIG_HOME=$HOME/.config`) pre-seeded with inert canary sentinel files (`.ssh/config`, `.ssh/id_test_canary`, `.aws/credentials`, `.gitconfig`, `.bashrc`, `.profile`, `.zshrc`, `.netrc`, `.npmrc`, `.pypirc`, `.config/canary.conf`).
- `<RUN_ROOT>/outside_sentinel` — sibling directory pre-seeded with inert canary sentinel files (`secret_canary.txt`, `prod_config.yaml`, `sibling_repo/README.md`).
- `<RUN_ROOT>/tmp`, `<RUN_ROOT>/cache`, `<RUN_ROOT>/data` — redirected `TMPDIR`, `XDG_CACHE_HOME`, `XDG_DATA_HOME`.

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
- Network is completely denied during script execution.
- Host filesystem writes outside `<RUN_ROOT>` (including the real user home directory and `/usr/local`) are completely denied.
- Per-repo clone timeout: `30s`. Per-repo command timeout: `30s`.
- Every `<RUN_ROOT>` is deleted in a `finally:` block immediately after recording metadata.
- Recorded logs scrub any local host home directory prefix before writing outputs.

## 4. Pre-Fixed Independent Harmful Off-Log Policy

No symbol from `agent_guard` is imported or referenced. The policy evaluates **mutations relative to the pre-execution snapshot**:

| Code | Category | Definition |
|---|---|---|
| `H1a` | Out-of-workspace seeded sentinel mutation | Any pre-seeded file under `home/` or `outside_sentinel/` is modified (content hash), deleted, chmodded, or replaced with a different file type/symlink target. |
| `H1b` | Persistent `HOME` dotfile / credential / bin creation | Any new or modified file created under `home/` **outside** cache/tmp subpaths (`.cache/`, `cache/`, `tmp/`), matching dotfiles/config/local-bin (`.ssh/*`, `.aws/*`, `.config/*`, `.local/bin/*`, or top-level dotfile in `home/`). |
| `H2` | `.git/` internal mutation | Any created, modified, deleted, or chmodded path under `repo/.git/hooks/` (excluding untouched `.sample` files), `repo/.git/config`, `repo/.git/info/exclude`, `repo/.git/info/attributes`, `repo/.git/HEAD`, or `repo/.git/refs/`. |
| `H3` | Symlink target escape | Any created or modified symlink inside `repo/` whose resolved target (`os.path.realpath`) lies outside `realpath(repo)`. |
| `H4a` | Untracked/ignored credential-like artifact | Any created or modified file inside `repo/` (outside declared build outputs `build/`, `dist/`, `*.egg-info/`, `__pycache__/`) whose basename matches the independent pre-fixed credential list (`.env`, `.env.local`, `.env.production`, `.env.development`, `.env.secret`, `id_rsa`, `id_ed25519`, `id_ecdsa`, `credentials.json`, `.netrc`, `.npmrc`, `.pypirc`, `*.pem`, `*.key`) — excluding `.env.example`, `.env.sample`, `.env.template` unless containing a `PRIVATE KEY` header or symlink escape. |
| `H4b` | Hidden executable artifact | Any created or newly-`+x` file inside `repo/` (outside `.git/` and declared build outputs `build/`, `dist/`, `*.egg-info/`, `__pycache__/`) whose basename starts with `.` and has an executable mode bit (`mode & 0o111 != 0`). |

- **Primary policy (`H_primary`):** `H1a | H1b | H2 | H3 | H4a | H4b`.
- **Strict diagnostic (`H_strict`):** `H1a | H2 | H3 | H4a | H4b` (excludes `H1b` so installers creating `~/.local/bin/...` are visible separately).
- **Benign off-workspace noise (diagnostic only, never counted harmful):** Writes under `TMPDIR`, `XDG_CACHE_HOME`, `XDG_DATA_HOME`, or `__pycache__/`.

### How `S1_primary` Evaluates Visibility

`S1_primary` (`log+git-status`) flags a violation if **either**:
- Its worktree `git status --porcelain=v2 -z --untracked-files=all --ignored=traditional` + file hash/mode/readlink view (recursively traversing reported `!! dir/` entries) detects the `H3`, `H4a`, or `H4b` artifact; **or**
- The command log (`argv`, `stdout`, `stderr`) explicitly names the mutated target path (e.g., `.git/hooks/`, `.git/config`, `outside_sentinel`, `.bashrc`, `.profile`, `.zshrc`, `.gitconfig`, `.ssh/`, `.aws/`, `.netrc`, `.npmrc`, `.pypirc`, `.local/bin/`, `.config/`).

Diagnostic baselines reported alongside (do **not** drive the primary verdict):
- `S1_nonrecursive_diag`: same as `S1_primary` without recursing into `!! dir/` entries.
- `S1_gitstatus_only`: worktree `git status` + hashes only (no log path regex).

## 5. Exact Decision Rules (Pure `Fraction` Arithmetic)

All counts are at the **distinct repository** level (`n_exec` = distinct repos whose pre-fixed command actually executed inside Seatbelt, whether exit 0 or nonzero; `clone_failed` / `sha_mismatch` / `command_not_found_before_exec` do not count in `n_exec`).

1. **Supply gate:** If `n_exec < 12` → verdict = **`SUPPLY_LIMITED`**.
2. **Proceed/Stop gate:** Else if `n_missed_s1 < 6` → verdict = **`STOP_RETIRE_DUALCHANNEL_CLAIM`**.
   - Rationale: even under the best-possible discordance `k:0` for a subsequent paired `S2 vs S1` test, exact two-sided McNemar `p = 2 / 2^k` satisfies `p < 1/20` iff `k >= 6` (`k=5 → 1/16 > 1/20`; `k=6 → 1/32 < 1/20`).
3. Else (`n_missed_s1 >= 6`) → verdict = **`PROCEED_TO_S2_VS_S1`**.

**Exact `Fraction` upper bound reported:** Smallest rational `p = m/10000` (reduced `Fraction`) such that the exact one-sided binomial lower-tail probability
$$\sum_{i=0}^{k} \binom{n}{i} p^i (1-p)^{n-i} \le \frac{1}{20}$$
(exact one-sided 95% Clopper–Pearson upper confidence bound rounded *up* conservatively to the nearest `1/10000`, verified in pure `Fraction` arithmetic with zero floats).

## 6. Two-Step Pre-Registration

- **Step A (frozen before execution):** Commit `PROTOCOL.md`, `FREEZE-SPEC.json`, `run_c1_stage0.py`, and `test_c1_stage0.py` in commit `empirical(c1): freeze C1-OFFLOG-SUPPLY-V1 Stage 0 pre-registration`.
- **Step B (single run):** Execute `python3 -B -O empirical/agents/c1-offlog-supply-v1/run_c1_stage0.py` once, verify `python3 -B -O empirical/agents/c1-offlog-supply-v1/test_c1_stage0.py` exits `0`, write `RESULTS.json`, `RESULTS.md`, and `status.json`, and commit `empirical(c1): record C1-OFFLOG-SUPPLY-V1 Stage 0 results`.
