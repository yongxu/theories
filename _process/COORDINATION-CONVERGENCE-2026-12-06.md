# Cross-Session Convergence, Deduplication & Health Protocol (`CC2`, 6 December 2026)

*Issued by Row `CC2` (`44cfe6c9`, [Ren's 6 Dec coordination directive](../sources/15-codex-theory-conversations/2026-12-06-unified-health-deduplication-and-direction-coordination.md)) on local `main` (`57fb047c6f`). Strictly local per `AGENTS.md` Rule 7; zero pushes, zero paid runs.*

---

## 1. Single-Authority Coordination Split

- **Sole `main` Merge-Train Integrator (`HC1`, `7e9debfc`):** Owns the landing queue (`_process/board/queue/`), batch merge trains (`HC-TRAIN-*`), 4-way Lean manifest/freeze/front lockstep, `papers/render_catalog.py --write`, and `research.py render --indexes`.
- **Unified Health, Deduplication & Direction Coordinator (`CC2`, `44cfe6c9`, succeeding idle `CC1` `f860f925`):** Owns cross-session scope deduplication, machine headroom enforcement (`swap < 24 GiB`), worktree/branch hygiene, serialized `-j 1` Lean queue ordering, and front/ledger synchronization.

---

## 2. Complexity / P-vs-NP / Cross-Scale Deduplication Arbitration

To stop parallel wheel-reinvention across complexity and cross-scale tracks:

| Track / Worktree | Owner / Status | Arbitration & Exact Scope |
|---|---|---|
| **`OGP1` (`ogp1-overlap-gap-gluing`)** | `44496e9b`, claimed on board (`order: 185`) | **Sole authoritative owner** of 2D physical Manhattan light-cone geometry (`dist₁(u, v) ≤ T ⇒ Ω(L)`), `Becoming.Gluing` + `ComplexityBarriers` local-to-global section obstruction, Overlap Gap Property discrete IVT lock, and the `XOR-SAT` `OGP ⊭ P ≠ NP` wall. |
| **`PNP1` (`theories-fork-20261205-2355-64754591`)** | Uncommitted `PNP1.md` (`038ee181`, collides on `order: 189`) | **Drop duplicate `PhysicalLightCone.lean`** (import/reuse `OGP1` once landed, or restrict `PhysicalLightCone` to 3D lattice packing only if non-overlapping). Must claim a valid non-colliding board row (`order ≥ 190`), merge/deduplicate `krw-frontier-lab/cut*.py` with `3bd24e8d`'s `krw2-o1st-lab`, and retain its distinct `WilliamsBridge`, `MetaComplexityKt`, `CatalyticAndConvexityWalls`, and `Six-Wall Charter`. |
| **`GU0` Track C (`swarm-grand-unify-10ac9529`)** | `3bd24e8d`, unclaimed on board | **Elevated to Rule 4/9 net-subtraction convergence slot AFTER `RG2` + `OGP1` land** (`CrossScaleUnification` unifying `KRW1`, `RG1`/`RG2`, `BGK1`, `OGP1` under `WindowOrder` + DV DPI). Must claim a board row before building Lean, and must NOT race `RG2` or `OGP1`. |
| **`GU0` Track B (`swarm-o1st-attack-1a6cada3`)** | `3bd24e8d`, unclaimed on board | **Merge/deduplicate `experiments/krw2-o1st-lab/` with `experiments/krw-frontier-lab/`** before any further expansion; no independent parallel solver track. |
| **`GU0` Track A (`swarm-wkst-quantum-a2afa05e`)** | `3bd24e8d`, unclaimed on board | **Paused / deferred** behind `OGP1` and `GU0` Track C (`BGK1 #112` already covers unconditional shallow quantum advantage on `main`; `WKST` `AC^0` switching waits until headroom and higher-priority tracks clear). |

---

## 3. Serialized Solo `-j 1` Lean Landing Order & Open Extension Policy

- **Open Extension Policy under Serialized `-j 1` Discipline (per [Ren's 6 Dec 02:28 directive](../sources/15-codex-theory-conversations/2026-12-06-lift-horizontal-lean-moratorium.md)):** There is **no blanket moratorium** on opening new Lean extension packages. Any new Lean track is welcome anytime provided it: (1) checks `_process/board/rows/` and claims a non-overlapping row first, (2) authors Phase 1 at `EXACT_LEAN=0` in a non-`--lake` CoW worktree (zero edits to `lakefile.toml` or global manifests), and (3) enters the serialized solo `-j 1` Lean build queue under swap/disk headroom guardrails.
- **Serialized landing order:**
  1. `WF0` Wave 4 (`WH1` `InfiniteDimOperational` — active `-j 1` slot)
  2. `RG2` (`ScaleRenormalization` time-scale boundaries)
  3. `OGP1` (`OverlapGapGluing`)
  4. `GU0` Track C (`CrossScaleUnification` — Rule 4/9 net-subtraction folding across landed `#109`–`#114` + `RG2` + `OGP1`)
  5. Followed (subject to swap/disk headroom) by `HA2` (`AestheticCognitionMirror`, converged into one build worktree), `GU0` Track A (`QuantumAC0Advantage`), reconciled `PNP1`, `PTO1`, and any newly claimed non-overlapping packages, while non-Lean `PRC7 M5.2` + `PRC8` (`daoli/semantic_compiler/`) advance in parallel.

---

## 4. Next-Stage Priority Pivot (Toward Remaining 20% Gaps)

With `Formal Theory (理 ⊢)` already at `612` closure / `590` core / `27,934` `0`-axiom theorems and `114+` Extended Domain modules, effort pivots deliberately toward closing the real remaining gaps (without blocking new Lean ideas):

1. **Rule 4/9 Net-Subtraction & Ledger Folding (`理 ⊢`):** Fold recent standalone Extended Domain leaves under unifying mother-laws (`GU0` `WindowOrder`, `DeadlineCore`, `OperationalSpace`) and bring `theories/becoming/results/records/` (`753` records) up to parity with `#108–#114+`.
2. **Prospective Real-System / LLM Contact (`用 ▷`):** Advance beyond synthetic toys and matched simple-baseline ties (`COORDINATION.md`) to prospective, pre-registered (`FREEZE-SPEC.json`) tests on live/non-toy LLM or real operational pipelines with honest `NEVER_CERTIFIED_BY_FINITE_LOGS` failure walls.
3. **Unified Common Ground & Human Cold Read (`公 ⇄`):** Execute `WS` Stage 4B (cutover from legacy JSON stores to the unified `results/wisdom/` schema), close the single open Lean-oracle compatibility finding in `FIVE-PLANE-INVARIANT-MATRIX.md`, and prepare for real non-AI human `初读` cold reads once Ren authorizes external contact.
