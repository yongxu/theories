# Agent Collaboration Upgrade Kit (`agent-collab-kit`)

A self-contained, zero-dependency toolkit (Python 3.10+ stdlib only, `-B -O -W error` clean) that brings fast, conflict-resilient, lossless multi-agent engineering workflows to **any** Git repository.

## Contents

- [SKILL.md](SKILL.md) — Agent entry SOP (diagnose → choose level → bootstrap → verify).
- [PLAYBOOK.md](PLAYBOOK.md) — The 7 Universal Laws, bottleneck lookup table, and per-stack recipes.
- [AGENTS-SNIPPET.md](AGENTS-SNIPPET.md) — Drop-in rules block for any project's `AGENTS.md` / `CLAUDE.md`.
- [scripts/doctor.py](scripts/doctor.py) — Host + Git profiler & lossless `--fix-git` optimizer (`repack -a -d -k`, `commit-graph`, performance config, stale `gc.log`, orphan dev server scan).
- [scripts/worktree.py](scripts/worktree.py) — macOS APFS `clonefile` CoW worktrees, safe CoW cache cloning (`--with-caches`), deterministic per-worktree port/schema `.env.worktree` allocation (`--env`), and `refs/salvage/`-protected `prune-merged`.
- [scripts/gate.py](scripts/gate.py) — Declarative `inner`/`seal` path-glob runner, cross-worktree content-addressed pass cache, `flock` heavy slots + RAM/Swap/Disk headroom guard, and `--train` branch blame attribution.
- [scripts/train.py](scripts/train.py) — Lock-free dropbox queue + MapReduce merge-train (`enqueue`, `land`, `watch` micro-batching, `--reduce-only --output-branch`, hotspot single-pass regeneration, Drop-on-Red fast-evict + Binary Bisect fallback, atomic `--ff-only` with retry).
- [scripts/bootstrap.py](scripts/bootstrap.py) — Auto-detects target stack and emits `.collab/collab.json`.
- [presets/](presets/) — Starter configs: [fullstack-web.json](presets/fullstack-web.json), [compiled-systems.json](presets/compiled-systems.json), [python-ml-docs.json](presets/python-ml-docs.json).
- [tests/test_collab_kit.py](tests/test_collab_kit.py) — End-to-end unit test suite running on isolated temporary Git repositories.

## Quick Start in Any Target Repo

```bash
# 1. Diagnose host + Git health
python3 -B -O path/to/agent-collab-kit/scripts/doctor.py --repo /path/to/repo --json

# 2. Apply lossless Git hygiene fixes if recommended
python3 -B -O path/to/agent-collab-kit/scripts/doctor.py --repo /path/to/repo --fix-git

# 3. Auto-generate starter .collab/collab.json
python3 -B -O path/to/agent-collab-kit/scripts/bootstrap.py --repo /path/to/repo --write

# 4. Create CoW worktrees with isolated ports, verify, enqueue, and batch-land
python3 -B -O path/to/agent-collab-kit/scripts/worktree.py new ../wt-feat --branch feat/x --env --repo /path/to/repo
python3 -B -O path/to/agent-collab-kit/scripts/gate.py run --tier inner --repo ../wt-feat
python3 -B -O path/to/agent-collab-kit/scripts/train.py enqueue --branch feat/x --repo /path/to/repo
python3 -B -O path/to/agent-collab-kit/scripts/train.py land --from-queue --repo /path/to/repo
```

## Extracting to Another Machine or Global Skill Folder

This directory has zero imports outside itself and Python's standard library. Copy the entire `agent-collab-kit/` folder anywhere (including a global agent skills directory) and run:

```bash
python3 -B -O -W error -m unittest discover -s tests -v
```
