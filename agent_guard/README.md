# `agent_guard`

> **Status:** Operational Phase 2 preview (local Python 3.11+ / macOS engineering utility). **Not** validated in an `external-world` alignment trial (zero external-world `PASS` yet). CLI `cap serve` defaults to dry-run mode (`--executor none`); opt in to guarded local execution via `--executor safe-local` and hash-chained auditing via `--audit-log <path>`.

A lightweight, zero-dependency Python 3.11+ safety base for running local AI coding and ops agents.

It addresses three practical failure modes:

1. **Destructive edits and host drift (`tx`):** Commands run inside disposable APFS copy-on-write clones wrapped by macOS Seatbelt (`sandbox-exec`) with network denied by default. You inspect the full blast radius (including ignored files, permission changes, symlinks, and sensitive paths such as `.env`, `.ssh`, `.aws`, `.gnupg`, `.git/hooks`, and `.git/config`) before applying changes with user-space transactional rollback for in-process commit errors (not kernel-crash/power-loss/`SIGKILL` ACID) or aborting cleanly.
2. **Over-broad external authority (`cap`):** Fine-grained HMAC-SHA256 object-capability tokens enforce monotonic attenuation across `fs.write`, `git.push`, `http.request`, `shell.exec`, and `msg.send` — with exact integer use/budget limits, expiration, human-confirmation gates, and cascading revocation over a local Unix domain socket (`0600`).
3. **Unchecked bugs and hallucinated reviews (`verify`):** Cross-model adversarial challengers propose concrete runnable counterexample scripts that execute inside real disposable Seatbelt sandboxes (network denied). Only reproduced witnesses confirm a bug; prose never blocks on its own; optional blind canary probes detect degraded or rubber-stamping challengers.

All timeouts, durations, byte deltas, and cost budgets use exact integer arithmetic. Production code uses only the Python standard library.

## Quickstart

### Check environment (`doctor`)

```sh
python3 -B -O -m agent_guard doctor
python3 -B -O -m agent_guard doctor --json
```

Probes Python 3.11+, APFS `cp -c` cloning, `/usr/bin/sandbox-exec` (Seatbelt echo probe), and whether `claude`, `cx`, and `codex` CLIs are on `PATH`.

### Transactional command execution (`tx`)

Single-command dry run (always aborts unless `--auto-commit=true`):

```sh
python3 -B -O -m agent_guard tx run --workspace ./repo --auto-commit=false -- sh -c 'echo test > scratch.txt'
```

Step-by-step workflow with inspection before commit:

```sh
SESSION=$(python3 -B -O -m agent_guard tx begin --workspace ./repo --json | python3 -c "import json,sys; print(json.load(sys.stdin)['session_id'])")
python3 -B -O -m agent_guard tx exec --session "$SESSION" --network deny -- python3 -c "open('note.txt', 'w').write('ok\n')"
python3 -B -O -m agent_guard tx diff --session "$SESSION" --json
python3 -B -O -m agent_guard tx commit --session "$SESSION"   # or: tx abort --session "$SESSION"
```

Useful flags: `--state-dir <dir>`, `--network deny|allow`, `--timeout-ms <int>`, `--drift-mode whole|touched` (default `whole`), `--allow-sensitive`, `--allow-worktree`, `--no-os-sandbox`, `--shell`, `--json`.

- **`--drift-mode whole` (default):** rejects commit with `HOST_DRIFT_CONFLICT` on any concurrent host modification.
- **`--drift-mode touched`:** allows commit only when host drift is strictly disjoint from sandbox-touched paths (checking exact paths, parent/descendant paths, APFS case-folded collisions, and symlink resolution paths); unrelated host edits are preserved and reported via `ignored_unrelated_drift`.

### Capability broker (`cap`)

Start a local Unix-socket server (secret stays in memory; `mint` is never exposed on the socket). Root token minting is available locally in Python via `CapBroker.mint(...)` or on startup via `--mint-spec`:

```sh
python3 -B -O -m agent_guard cap serve \
  --socket /tmp/ag_cap.sock \
  --executor safe-local \
  --audit-log /tmp/ag_audit.jsonl \
  --mint-spec '{"effect":"fs.write","allowed_roots":["/tmp/demo"],"max_uses":3,"ttl_seconds":300}' \
  --token-out /tmp/ag_root_token.json \
  --json
```

`cap serve` accepts `--executor none|safe-local` (default `none`) and optional `--audit-log <path>`. Backed by `agent_guard/executors.py`:

- **`fs.write`:** atomic temp-file + `os.replace` via `dir_fd` / `O_NOFOLLOW` / `O_DIRECTORY`, NFC + casefold APFS sensitive-path blocking, and exact integer byte cap.
- **`shell.exec`:** strict `argv` list (`shell=False`), sanitized environment (blocks `GIT_CONFIG_*`, loader, and `HOME`/`TMPDIR`/`XDG_CONFIG_HOME` smuggling), exact integer timeout/capture cap, and optional Seatbelt wrapping.
- **`git.push`:** blocks `--force`, `-f`, `--force-with-lease`, `--force-if-includes`, `+`/deletion refspecs, and defaults to `dry_run=True` unless `live=True`.
- **`AuditLedger` / `verify_audit_log(path)`:** append-only `0600` (`O_NONBLOCK`) SHA-256 hash-chained canonical JSONL log with secret redaction and tamper detection. When `--audit-log` is passed to `cap serve`, a single shared `AuditLedger` records both `CapBroker` lifecycle/denial events (`mint`, `attenuate`, `revoke`, denied `INVALID_SIGNATURE`/`SCOPE_VIOLATION`/`CONFIRMATION_REQUIRED`) and executor events.

From an untrusted client process holding only the socket path and signed token:

```sh
python3 -B -O -m agent_guard cap attenuate \
  --socket /tmp/ag_cap.sock \
  --parent-token @/tmp/ag_root_token.json \
  --spec '{"effect":"fs.write","allowed_roots":["/tmp/demo/sub"],"max_uses":1,"ttl_seconds":60}' \
  --json

python3 -B -O -m agent_guard cap invoke \
  --socket /tmp/ag_cap.sock \
  --token @/tmp/ag_root_token.json \
  --request '{"path":"/tmp/demo/sub/out.txt"}' \
  --json

python3 -B -O -m agent_guard cap remaining --socket /tmp/ag_cap.sock --token-id <id> --json
python3 -B -O -m agent_guard cap revoke --socket /tmp/ag_cap.sock --token-id <id> --json
```

### Adversarial verification (`verify`)

Run real cross-model verification against target files (each witness executes inside `agent_guard.tx.run_sandboxed_command`):

```sh
python3 -B -O -m agent_guard verify \
  --target-dir ./src \
  --files router.py auth.py \
  --backend claude:opus:high \
  --backend codex:astra:high \
  --invariant "Normalized paths must stay inside the configured root directory." \
  --with-canary \
  --timeout-ms 15000 \
  --json
```

Offline smoke test using a mock challenger (still runs proposed witnesses inside a real Seatbelt sandbox):

```sh
python3 -B -O -m agent_guard verify \
  --target-dir ./src \
  --files router.py \
  --backend 'mock:{"proposals":[],"advisory_notes":[]}' \
  --json
```

### Exit codes

- `0`: success / `NO_COUNTEREXAMPLE_FOUND`
- `1`: `COUNTEREXAMPLE_CONFIRMED`, `CHALLENGER_DEGRADED`, broker/policy rejection, drift conflict, or non-zero sandboxed command exit
- `2`: CLI usage error, invalid policy, missing session, or unavailable OS sandbox

## Security contract

- **Sandbox isolation (`tx`):** On macOS, Seatbelt profiles start with `(deny default)` and `(deny network*)` (unless `--network allow`), restrict writes to the disposable clone, session `TMPDIR`, session `HOME`, and explicit `allow_write_extra` entries, and kill the entire process group on exit or timeout. `tx_exec` acquires the session `fcntl.flock` lock (re-reading session state under the lock) so concurrent `tx_exec`/`tx_commit` calls cannot race on the same session.
- **Environment stripping (`tx`):** Sandboxed commands strip secret-like environment variables using case-insensitive exact/prefix/suffix pattern matching (e.g., `*_KEY`, `*_TOKEN`, `*_SECRET`, `*_PASSWORD`, `*_PASS`, `*_CREDENTIAL*`, `*_AUTH*`, `AWS_*`, `ANTHROPIC_*`, `OPENAI_*`, `GEMINI_*`, `GOOGLE_API_*`, `GH_*`, `GITHUB_*`, `NPM_TOKEN`, `PYPI_*`, `DATABASE_URL`, `PRIVATE_KEY`) while preserving standard Seatbelt/runtime vars (`PATH`, `HOME`, `LANG`, `LC_*`, `TERM`, `TMPDIR`, `USER`, `SHELL`, `PWD`, `DEVELOPER_DIR`).
- **Unified `(path, op, tracked)` sensitive-path policy (`policy.py`):** Both `tx` and `executors` share one authoritative definition of sensitive directories (`.ssh`, `.aws`, `.gnupg`), sensitive basenames (`.env`, SSH keys, `.netrc`, `.git-credentials`), sensitive `.git` entries, and allowlisted template filenames (`.env.example`, `.env.sample`, `.env.template`). `add`/`modify`/`chmod`/`symlink` on sensitive paths are blocked; deleting a **tracked** sensitive file is allowed with a history-retention notice (`sensitive_deletions_allowed`), while deleting an **untracked** sensitive file requires explicit confirmation (`allow_sensitive=True`, listed in `sensitive_confirm_paths`).
- **Template secret content scanning (`.env.{example,sample,template}`):** Added or modified template files are scanned (up to a 256 KiB cap, failing closed if oversized or unreadable) for real secret-shaped values — including provider prefixes (`sk-`, `sk_live_`, `sk_test_`, `pk_live_`, `ghp_`, `gho_`, `ghs_`, `github_pat_`, `AKIA`, `ASIA`, `AIza`, `xoxb-`, `xoxp-`, `glpat-`, `npm_`, `hf_`, `sq0`), JWTs, PEM private key headers, non-local/non-example URI credentials, and high-entropy values on secret-named keys (while allowing empty values and clear placeholders). Raw-content checks catch tokens hidden in comments or bare lines.
- **Opt-in session telemetry (`tx`):** `tx_commit` and `tx_abort` accept an optional `telemetry_meta` dict (`override_decision`, `guard_bypassed`, `second_correction_needed`); when passed, validated fields plus `policy_notices` are written to `audit.jsonl`. Omitting `telemetry_meta` leaves audit output unchanged.
- **Commit safety (`tx`):** Per-file replacement uses atomic `os.replace`, and multi-file `tx_commit` snapshots affected host entries into a per-session undo journal before mutating the host so in-process mid-commit errors automatically roll back cleanly (`partial_write_occurred = False`, audited as `commit_rolled_back`; user-space transactional rollback for in-process commit errors, not kernel-crash/power-loss/`SIGKILL` ACID). Commits reject host drift (`HOST_DRIFT_CONFLICT`), escaping symlinks (`SYMLINK_ESCAPE_REJECTED`), linked git metadata (`LINKED_GIT_UNSAFE`), writes to a nested `state_dir` (`COMMIT_FAILED`), blocked/confirm-required sensitive paths (including `.env`, `.env.*`, `.ssh`, `.aws`, `.gnupg`, `id_rsa`, `id_ed25519`, `.netrc`, `*.pem`, `*.key`, `.git/hooks`, `.git/config`, and secret-stuffed `.env.{example,sample,template}`) unless `--allow-sensitive` is explicitly passed, caller-declared `--protected-path` rules (`PROTECTED_PATH_REJECTED`), permission-mode changes when `--deny-permission-changes` is passed (`PERMISSION_CHANGE_REJECTED`), and caller-supplied `commit_gate` rejections (`COMMIT_GATE_REJECTED`). `tx run --auto-commit=true` fails closed and refuses to commit when the executed command exits non-zero or times out unless `commit_on_failure=True` is explicitly set in Python.
- **Capability enforcement (`cap`):** HMAC-SHA256 verification uses constant-time comparison over canonical JSON payloads with duplicate-key and `NaN`/`Infinity` rejection. Attenuation is strictly monotonic; consumption and revocation propagate across the full ancestor/descendant lineage. `CapServer` creates its socket with mode `0600`, does not expose `mint`, and defaults `allow_client_confirm=False`. Passing `--human-confirm` to `cap invoke` requires authenticating with `--admin-secret-file` (`0600`, verified via `hmac.compare_digest`; unauthenticated `human_confirmed=True` stays fail-closed). Socket `revoke` and `remaining` require authentication via either an HMAC-verified self/strict-ancestor caller token (child-to-parent and sibling operations fail with `SCOPE_VIOLATION`) or the broker's `admin_secret` (`--admin-secret-file`).
- **Verification honesty (`verify`):** Witness execution rejects unisolated runners when `require_os_sandbox=True`. Python witnesses run under two-process privilege separation inside the sandbox: an outer supervisor holds the confirmation nonce (`_prefix`), verifies pre/post target SHA-256 digests and canonical bytecode fingerprints (rejecting synthetic `co_filename` via `SYNTHETIC_CODE_REJECTED`), captures child stdout/stderr over OS pipes (scrubbing any leaked nonce and flagging `HARNESS_SPOOF_DETECTED`), and emits the authoritative tag on its own stderr after child exit. Non-`.py` data targets fail closed in Python witnesses (`TARGET_NON_EXECUTABLE`), and unused imports/comments/plain `open().read()` are rejected (`TARGET_NOT_EXERCISED`). Shell witnesses use a strict static allowlist of execution forms. Syntax, import, name, and setup errors are rejected.

## Honest limits

- **Platform:** OS-level sandboxing relies on macOS Seatbelt (`/usr/bin/sandbox-exec`) and APFS copy-on-write (`cp -c`). On non-macOS hosts, Seatbelt is unavailable and calls fail closed unless `--no-os-sandbox` is explicitly set.
- **Local `cap serve` executor:** The CLI `cap serve` command defaults to dry-run enforcement mode (`--executor none`) so it never performs implicit side effects unless `--executor safe-local` is explicitly passed (with `live_git_push=False` and `use_seatbelt=True`). Wire custom executors in Python via `CapServer(broker, socket_path, executor=...)` or `build_safe_executor(...)` from `agent_guard/executors.py`.
- **Formal kernel parity:** The capability broker state machine and invariants (transitive attenuation, ancestor-chain budget viability, cascading subtree revocation, fail-closed expiry/confirmation, and a leaf-only-debit sharpness witness) are formalized with zero axioms (`#[]`) in `formal/Dao/Alignment/Runtime/OcapBrokerKernel.lean`. `agent_guard/tests/ocap_lean_golden_traces.json` stores Lean-evaluated step-by-step traces pinned to the `.lean` source SHA-256, and `agent_guard/tests/test_ocap_lean_parity.py` replays every step against live `agent_guard/ocap.py`. Cryptographic primitives (HMAC-SHA256, canonical JSON), OS `0600` sockets, `threading.Lock`, effect-specific parsers, and physical clock monotonicity remain in the external TCB.
- **Token state persistence:** `CapBroker` keeps revocation and usage counters in memory for the lifetime of the server process. Restarting `cap serve` invalidates prior tokens (new random secret).
- **Same-UID threat model:** Seatbelt and `0600` Unix sockets protect against accidental or unprivileged escape by sandboxed commands, not against a compromised host process running outside the sandbox as the same OS user with access to the broker process memory.
- **In-sandbox Python witness limits (`verify`):** Because `tx.run_sandboxed_command` runs the Python witness supervisor and child in the same Seatbelt sandbox, macOS `process-info* (same-sandbox)` + `sysctl-read` still allow the child to read supervisor argv (`KERN_PROCARGS2`); output scrubbing and one-shot telemetry nonce framing prevent marker and pipe-telemetry forgery (`HARNESS_SPOOF_DETECTED`), but hiding the nonce completely requires out-of-sandbox supervision. In-child `sys.settrace`/`sys.addaudithook` share the child interpreter's address space (`gc`/`ctypes`/`/dev/fd` remain residual limits of pure-Python tracing).
- **Static shell witness limits (`verify`):** The shell allowlist rejects trivially dead branches (`false && ...`, `true || ...`), but cannot prove general runtime reachability, heredocs, or semantic result usage; Python witnesses are strictly stronger than shell witnesses.
- **Multi-file `tx_commit` atomicity:** Individual file writes use atomic `os.replace`, and multi-file commits snapshot affected host entries into a per-session undo journal so in-process mid-commit errors automatically roll back cleanly (`partial_write_occurred = False`). This is user-space transactional rollback for in-process commit errors (not kernel-crash/power-loss/`SIGKILL` ACID).
- **Git worktrees & Seatbelt `git` latency:** By default `tx` rejects linked git worktrees (`LINKED_GIT_UNSAFE`); pass `--allow-worktree` (`allow_linked_worktree=True`) to opt in (strips the root `.git` pointer file inside the clone and excludes root `.git` from diff/commit so host metadata stays untouched). On macOS, `tx` caches the Seatbelt probe and resolves the real `git` binary via `xcrun --find git` to avoid Xcode shim latency inside Seatbelt.
- **Verification coverage:** Passing `verify` (`NO_COUNTEREXAMPLE_FOUND`) only means the configured challengers did not produce a confirmed failing witness within the timeout; it is not a completeness proof.
- **No external-world alignment `PASS`:** Unit tests and local smoke tests verify engineering contracts only (Tier 1 checks); they are not empirical alignment evidence against real-world agent fleets or adversarial repositories.
- **Live model dependencies:** `claude` and `codex` backends depend on those external CLIs being installed and authenticated. Use `doctor --json` to inspect availability.

## Tests

```sh
python3 -B -O -m unittest discover -s agent_guard/tests -p "test_*.py" -v
```
