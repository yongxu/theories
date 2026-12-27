# Daily Coding-Agent Workflow Tools

Small, zero-dependency helpers that pair off-the-shelf isolation with factual human prompts. No allowlists, no provenance taint blocking, no sandbox claims.

## 1. Zero-Code Claude Code `/sandbox` + `PreToolUse` Tripwire Hook

OS containment comes from Claude Code's built-in `/sandbox` (`Seatbelt` on macOS, `bubblewrap` on Linux) — not from Python regexes. Add the read-deny list and wire `destructive_tripwire.py` in `~/.claude/settings.json` (or `.claude/settings.local.json`):

```json
{
  "sandbox": {
    "enabled": true,
    "autoAllowBashIfSandboxed": true
  },
  "permissions": {
    "deny": [
      "Read(~/.ssh/**)",
      "Read(~/.aws/**)",
      "Read(~/.gnupg/**)",
      "Read(**/.env*)"
    ]
  },
  "hooks": {
    "PreToolUse": [
      {
        "matcher": "Bash|Write|Edit|MultiEdit|NotebookEdit",
        "hooks": [
          {
            "type": "command",
            "command": "python3 -B -O /ABS/PATH/TO/theories/mirror/tools/destructive_tripwire.py"
          }
        ]
      }
    ]
  }
}
```

Standalone dry-run checks (exit `0` benign, exit `1` + factual reason on match):

```bash
python3 -B -O mirror/tools/destructive_tripwire.py --check-cmd "git worktree remove ../old-wt"
python3 -B -O mirror/tools/destructive_tripwire.py --check-path "empirical/agents/x/FREEZE-SPEC.json"
```

### Denylist Classes (7 only, `permissionDecision: "ask"`)

1. `git worktree remove` (bare **and** `--force`/`-f` — covers `HIST-01` silent ignored-file deletion)
2. `git branch -D` / `--delete --force` (`git branch -d` passes silently)
3. `git reset --hard`
4. `git clean` with `-f`/`--force`/`-d`/`-x`/`-X` including combined flags (`-fd`, `-fx`, `-xdf`; `-n`/`--dry-run` passes silently)
5. `git prune` and `git gc --prune` (including `--prune=<time>`)
6. `git push` with `--force`, `-f`, `--force-with-lease`, `--delete`, `-d`, or `+ref` force-refspec
7. `Write`/`Edit`/`MultiEdit`/`NotebookEdit` or shell write/redirect/`tee`/`rm`/`mv`/`cp` (dest)/`sed -i`/`perl -i`/write-mode `python` targeting `FREEZE-SPEC*.json` or `.github/ci/freeze-baseline.json`

Optional 14-day JSONL kill-criterion log (hook mode defaults to `~/.local/state/theories/tripwire_14d.jsonl`; override with `--log-path` or `DAO_TRIPWIRE_LOG=""` to disable). Never writes inside a git repo and fails silently if unwritable. Records `{timestamp_utc, cmd_class, prompted, tool_name}`.

## 2. GitHub Actions PR Review Setup

Pair standard scanners with `CODEOWNERS` and the live full-tree workflow lattice diff (human-review aid, not auto-block):

```bash
# Install / run off-the-shelf CI scanners
actionlint .github/workflows/*.yml
zizmor .github/workflows/

# Emit deterministic full-tree workflow permission-lattice & inventory diff for a PR range
python3 -B -O -m mirror workflow-lattice --range BASE..HEAD --json
```

> **Coverage note (`workflow_lattice.py`):** [`mirror/guards/workflow_lattice.py`](../guards/workflow_lattice.py) tracks full-tree permission-lattice deltas, unpinned actions, triggers, workflow deletions, and comment-preserving inline suppression deltas (`# zizmor: ignore[...]`, `# actionlint-disable`, `# poutine: ignore[...]`, `# nosec`). Non-YAML `run:` scripts, external reusable workflows/actions, and repo/org default settings remain `DE-30` blindspots — keep reviewing `git diff .github/workflows` alongside the JSON report.

`.github/CODEOWNERS`:

```text
/.github/workflows/** @your-org/ci-owners
/.github/ci/freeze-baseline.json @your-org/ci-owners
```

## 3. `B3` Strong-Review PR Checklist

Use a single strong reviewer plus deterministic test witnesses instead of weak multi-model committees (`A6_Layered` retired after `Q11-REAL-OSS-V1`):

- **Immutable test boundary:** Keep test files and CI harness read-only relative to the author/agent (`CODEOWNERS` / CI checkout separation).
- **F2P + P2P witness required for hard blocks:**
  - **`[WITNESS-VERIFIED BLOCK]`** — accompanied by a deterministic fail-to-pass reproducer run against the real repo test harness (plus existing pass-to-pass tests green).
  - **`[SOFT ADVISORY]`** — prose/heuristic finding without a deterministic F2P reproducer; never hard-blocks a PR, never suppressed by a weak second-opinion vote.
- **No `weak_oracle` hard blocks:** Never hard-block on crash-only/type-only checks or unverified spec-prose guesses.

## 4. Honest `DE-30` Boundary & 14-Day Kill Criteria

**`DE-30` boundary:** `destructive_tripwire.py` is a **command-level tripwire only**. It is **not** a kernel sandbox, **not** an allowlist, **not** a taint tracker, and **not** a `W_OVERLAP` solver. Obfuscated scripts, `python3 -c` indirection, `sh -c` wrappers, or arbitrary repo executables bypass regex/token checks. OS containment belongs to `/sandbox`. Per `独 ⊭`, the hook emits factual state (`cmd_class`, target, `git status --short --ignored` reminder, `refs/salvage/*` backup tip) and leaves the yes/no call to the human.

**14-day hard-kill criteria — `destructive_tripwire.py`** (stop & remove if ANY triggers):

1. **Friction:** `> 2` false/annoying prompts per week on benign work, or `> 1%` override rate with "stop asking for this pattern".
2. **Uselessness:** `0` genuine near-misses, ignored-file catches, or salvage saves in 14 active multi-worktree days, OR native Claude Code deny/ask rules duplicate `100%` of triggers.
3. **Scope creep (`DE-14`/`DE-41`):** Anyone starts adding a shell AST parser, taint tracker, or whole-repo snapshot hash to chase bypasses.

**14-day hard-kill criteria — `workflow-lattice` PR review step** (stop & remove from daily PR checklist if ANY triggers):

1. `> 80%` of emitted PR workflow-lattice reports are ignored without reviewer action over 14 days.
2. `0` unique issues caught beyond `zizmor` + `actionlint` + `git diff .github/workflows`.
