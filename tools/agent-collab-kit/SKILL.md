---
name: agent-collab-kit
description: Diagnose multi-agent Git, worktree, verification, and merge bottlenecks in any repository and install a zero-dependency MapReduce collaboration pipeline (doctor, APFS CoW worktrees with port/env isolation, content-addressed gate, and Drop-on-Red/Bisect merge train).
---

# Agent Collaboration Upgrade Kit (`agent-collab-kit`)

Use this kit to eliminate serial `main`-head lockups, redundant rebuilds/re-tests across worktrees, shared-file merge conflicts, port collisions, and Git/host slowdowns in **any** repository (full-stack web, Rust/Go/C++/Lean compiled repos, Python/ML/docs).

All tools under [scripts/](scripts/) run on stock Python 3.10+ stdlib only (`python3 -B -O`) with zero third-party packages.

## 4-Step Upgrade SOP

### Step 1: Diagnose the real bottleneck first (read-only)
Never guess whether the bottleneck is CPU, swap thrashing, loose Git objects, stale worktrees, or serial merge contention. Run:
```bash
python3 -B -O <KIT>/scripts/doctor.py --repo <TARGET_REPO> --json
```
Inspect `host`, `git`, `worktrees`, `processes_matching_repo`, and `recommendations`.
If Git object fragmentation (`loose_objects > 1000` or `packs > 10`), missing `commit-graph`, or stale `gc.log` appears, apply lossless Git fixes:
```bash
python3 -B -O <KIT>/scripts/doctor.py --repo <TARGET_REPO> --fix-git
```

### Step 2: Pick the lightest adoption level that solves the problem
- **Level 1 (Solo or 2–3 agents, minimal setup):**
  Run `doctor.py --fix-git` and copy [AGENTS-SNIPPET.md](AGENTS-SNIPPET.md) into the target repo's `AGENTS.md` / `CLAUDE.md`.
- **Level 2 (Parallel agents needing clean isolation & fast checks):**
  Generate `.collab/collab.json` in Step 3 and use [worktree.py](scripts/worktree.py) (APFS CoW + per-worktree ports in `.env.worktree` + lossless `refs/salvage/` cleanup) and [gate.py](scripts/gate.py) (`--tier inner` during work, `--tier seal` before landing, cross-worktree content-addressed pass caching).
- **Level 3 (High-concurrency multi-branch landing):**
  Add [train.py](scripts/train.py): agents enqueue finished branches (`enqueue`) and a single train batches merges (`land --from-queue` or `watch`), auto-resolving hotspot files once at Root Reduce and isolating red branches via Drop-on-Red / Bisect-on-Red.

### Step 3: Generate `.collab/collab.json`
Preview first, then write when reviewed:
```bash
python3 -B -O <KIT>/scripts/bootstrap.py --repo <TARGET_REPO>
# Once satisfied:
python3 -B -O <KIT>/scripts/bootstrap.py --repo <TARGET_REPO> --write
```
Review [PLAYBOOK.md](PLAYBOOK.md) for stack-specific hotspot and port-isolation guidance (`pnpm-lock.yaml` / `Cargo.lock` vs generated artifacts, sharded task boards, deterministic `PORT` offsets).

### Step 4: Verify cleanly before handing back
```bash
python3 -B -O <KIT>/scripts/gate.py plan --repo <TARGET_REPO> --tier inner
python3 -B -O <KIT>/scripts/train.py status --repo <TARGET_REPO>
```

## Non-Negotiable Safety Rules
1. **Zero destructive Git cleanup:** NEVER run `git prune`, `git gc --prune`, or `git clean`. Always record `refs/salvage/...` before removing a worktree, resetting, or evicting a branch.
2. **Never hold shared hotspots as hand-edited lists:** Shard ownership (one file per task/route module/migration) or register derived outputs/lockfiles under `hotspots` in `.collab/collab.json`.
3. **Never stack multiple concurrent heavy runs when swap/disk headroom is short.** Respect `gate.py hold` / `headroom` throttling.
