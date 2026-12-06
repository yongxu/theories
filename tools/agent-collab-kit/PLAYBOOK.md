# Multi-Agent Engineering Playbook

Core patterns extracted from high-concurrency local multi-agent development on macOS (applicable across web apps, compiled systems, and Python/docs repositories).

---

## The 7 Universal Laws

1. **Measure before optimizing — bottlenecks migrate.**
   Fixing one stage moves pressure to the next: subprocess spawn latency → O(N²) scans → swap/loose-object thrashing → serial merge queue overhead. Always run [doctor.py](scripts/doctor.py) before tuning.
2. **Eliminate shared hotspot files.**
   Central checklists, barrel export indexes, lockfiles, and generated manifests create O(N²) merge conflicts. Replace them with:
   - **Sharded single-writer files** (one file per task row, feature module, or migration),
   - **Lock-free out-of-band queue drops** (atomic file rename into a queue folder), and
   - **Root-Reduce-only single-pass regeneration** (conflict resolution takes `ours`, and derived files/lockfiles regenerate **once** per batch).
3. **Map linearly for creation; Reduce in micro-batches for global overhead.**
   Parallel agents work in independent CoW worktrees ([worktree.py](scripts/worktree.py)) backed by shared read-only / content-addressed caches. Global integration (full builds, E2E suites, index renders) runs once per micro-batch in a persistent hot worktree ([train.py](scripts/train.py)).
4. **Drop-on-Red + Bisect isolation with blame attribution.**
   One broken branch must never stall ten clean branches behind it. When a batch fails, attribute changed globs per branch (`gate.py --train`) to fast-evict culprit branches, fall back to binary bisection when interaction fails, save a `refs/salvage/...` ref, and land the healthy survivors.
5. **Two-tier verification + cross-worktree content-addressed pass cache.**
   Keep an **Inner Loop** (`--tier inner`: typecheck, lint, targeted unit tests, seconds) distinct from **Seal** (`--tier seal`: full build, E2E, full workspace tests). Cache pass receipts in `<git-common-dir>/collab-gate/passes/` keyed by `(command, sorted tracked blob SHAs matching reads)` so unchanged subtrees hit in milliseconds across worktrees.
6. **Monotonic structural contracts over brittle global snapshots.**
   Prefer structural invariants (`at_least` counts, schema validity, module-scoped checks) over exact global line/file counts that every parallel branch breaks on merge.
7. **Hardware headroom backpressure + lossless salvage safety.**
   Gate heavy concurrent compiles/tests on actual disk/swap headroom (`acquire_slot` via kernel `flock`), isolate per-worktree dev ports/PIDs, NEVER run `git prune` / `git gc --prune` / `git clean`, and ALWAYS checkpoint `refs/salvage/...` before any reset or worktree removal.

---

## Stack Adaptation Guide

### 1. Full-Stack Web (Next.js / Vite / TS / Prisma / Playwright)
Preset: [presets/fullstack-web.json](presets/fullstack-web.json)
- **Port & DB isolation:** Enable `worktree_env`. Use `worktree.py new ... --env` so each worktree gets deterministic `PORT`, `API_PORT`, `PLAYWRIGHT_PORT`, and `DATABASE_SCHEMA` written to an excluded `.env.worktree`. Record dev server PIDs so `prune-merged` tears them down cleanly when the worktree retires.
- **Lockfiles (`pnpm-lock.yaml` / `package-lock.json`):** Configure under `hotspots.lockfile_refresh` with `--lockfile-only`. On conflict, `train.py` keeps `ours` and refreshes the lockfile once at batch end.
- **Generated code (Prisma, GraphQL, OpenAPI):** Register `prisma/schema.prisma` / `src/generated/**` under `hotspots.regenerate`.
- **Caches:** Clone `node_modules` and `.next/cache` via APFS CoW (`worktree.py new --with-caches`) instead of symlinking, so package installs in one worktree never corrupt another.

### 2. Compiled Systems (Rust / Go / C++ / Lean)
Preset: [presets/compiled-systems.json](presets/compiled-systems.json)
- **Memory & swap protection:** Set `headroom.heavy_slots: 1` (or `2` only when swap is well below threshold) so parallel `cargo test` / `lake build` jobs do not trigger macOS swap death spirals.
- **Split Inner vs Seal:** Keep `cargo check --workspace` / `go vet ./...` as `inner` (`heavy: false`) and full test/release builds as `seal` (`heavy: true`).

### 3. Python / ML / Documentation Repositories
Preset: [presets/python-ml-docs.json](presets/python-ml-docs.json)
- Always run Python checks with `python3 -B -O` to skip `.pyc` tree pollution across worktrees and catch runtime-only issues early.
- Scope each test module's `reads` globs narrowly in `.collab/collab.json` so doc-only edits never re-run slow numerical/ML suites.

---

## Common Bottleneck Diagnosis Table

| Symptom | Likely Root Cause | Action |
|---|---|---|
| `git status` / `git log` takes multiple seconds | Loose object bloat, missing commit-graph, `gc.log` stuck | `doctor.py --fix-git` |
| Every worktree takes minutes & GiBs to create | Full copy checkout + cold `node_modules` / `.lake` | `worktree.py new ... --with-caches` (APFS CoW) |
| Parallel web/E2E agents fail or kill each other | Shared `:3000` port / shared DB schema / orphan dev servers | Enable `worktree_env`; use `.env.worktree`; run `doctor.py` |
| Agents wait forever on `main` or clash on lockfiles/indexes | Serial merging + hotspot files | Enable `train.py` + `hotspots` + micro-batching |
| 1 failing PR blocks 5 unrelated clean PRs | All-or-nothing merge queue | `train.py land` (`Drop-on-Red` + `Bisect` active by default) |
