# Handoff & Convergence Contract: Gravity Emergence Frontier (`CFP10`–`CFP12` + Fast Head)

- **Coordinator / Origin:** [`72a0c106`](conversation://72a0c106-bbcd-4741-98e9-69f56bb8e3ab) (branched from [`CFP10` `7565b0c3`](conversation://7565b0c3-8198-4750-959a-0cc30800a720))
- **Peer Physics Sessions:** [`d77e97b2`](conversation://d77e97b2-b2d7-4b21-a35c-33f913f69d80) (`CFP11A`/`CFP11B`) · [`3343a738`](conversation://3343a738-d986-472f-8337-de9d25943d1f) (`CFP11C`) · [`8dbc7d82`](conversation://8dbc7d82-63af-4eb8-94be-b6ab1a1e22eb) (`CFP12`)
- **Infra Coordinators:** `CC2` (`44cfe6c9`, `BO10` heavy Lean slot & disk hygiene) · `HC1` (`7e9debfc`, `main` merge train)

---

## 1. Core Architectural Insight

**4D continuum spacetime is not an unconditional microscopic substrate, but an emergent coarse-grained quotient of a finite-capacity ($\eta_S < \infty$) discrete causal / algebraic relational web at $\Delta x \gg \ell_P$.**
When $\Delta x \lesssim \ell_P$, finite boundary capacity saturates ($\beta < \beta_c$ Kleitman–Rothschild pathology, $\eta_S \to \infty$ decoupling, or null-cone focusing UV walls), forcing the continuum quotient to hit `P1` blindness, `P3` gluing obstruction, or `P4` horizon collapse.

---

## 2. Collision-Free Track & Board Registry

| Track | Status on `main` | Owner Session | Lean Package / Path (Disjoint) | Role in Unified Chain |
|---|---|---|---|---|
| **`CFP10A`** (`#143`, `order: 270`) | **Landed on `main`** (`35b908c6fe`) | [`7565b0c3`](conversation://7565b0c3-8198-4750-959a-0cc30800a720) | [`CausalMetricEquivalence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-metric-equivalence/CausalMetricEquivalence.lean) (`0`-ax) | Discrete proper-time reverse triangle, Malament conformal-vs-volume `FiberSplit`, carrier-blind WEP, tidal curvature, 1D/2D/3D separation |
| **`CFP10B`** (`#144`, `order: 271`) | **Landed on `main`** (`35b908c6fe`) | [`7565b0c3`](conversation://7565b0c3-8198-4750-959a-0cc30800a720) | [`GravityAttractionBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge.lean) (Mathlib) | `UmegakiDPI` tripartite SSA + min-cut SSA → QFC/QNEC focusing → Raychaudhuri $\sqrt{A}$ concavity → Jacobson Einstein ($G > 0$) → Poisson & 3D $1/r^2$ |
| **`CFP11A`** (`order: 272`) | Landed on fast head | [`d77e97b2`](conversation://d77e97b2-b2d7-4b21-a35c-33f913f69d80) | `causal-continuum-pregeometry/` (`0`-ax) | KR 3-layer hyper-volume exclusion vs area-law kernel, discrete Sormani–Vega `nullDist`, RG inverse-triangle stability |
| **`CFP11B`** (`order: 273`) | Authoring / Heavy Slot 22 | [`d77e97b2`](conversation://d77e97b2-b2d7-4b21-a35c-33f913f69d80) | `lorentzian-continuum-emergence/` (Mathlib) | Loomis–Carlip $\beta > \beta_c$ phase suppression of KR, GH limit, synthetic $\mathrm{TCD}(K,N)$ ↔ Raychaudhuri, $D = 4$ selection |
| **`CFP11C`** (`order: 274`) | Phase-1 static PASS / Heavy Slot 23 | [`3343a738`](conversation://3343a738-d986-472f-8337-de9d25943d1f) | `typeiii-qnec/` (Mathlib, `_process/board/rows/CFP11C.md`) | Trace-free Type III AQFT QNEC via HSMI, Connes cocycle, KMS strip convexity, Araki UV cancellation, CLPW `Type III → Type II` focusing |
| **`CFP12`** (reserved `order: 275`) | Next (`EXACT_LEAN=0` first) | [`8dbc7d82`](conversation://8dbc7d82-63af-4eb8-94be-b6ab1a1e22eb) | Disjoint nonlinear/null-cone pkg + `_process/board/rows/CFP12.md` | **A+B Combined:** (A) 1st-order Palatini/Deser self-bootstrap → nonlinear $G_{\mu\nu} = 8\pi G T_{\mu\nu}$ + differential Bianchi + Schwarzschild/pp-wave; (B) finite-$G_N$ null-cone UV damping + countermodels for Mogni's 3 unproved gaps (`arXiv:2611.34924`) |
| **Thin Convergence Fold** | Post-`CFP11`/`CFP12` (`Rule 4`) | Shared / Coordinator | Thin instance inside [`UnifiedMotherLaw.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/UnifiedMotherLaw.lean) | Mounts `CFP10`–`CFP12` into `MotherSystem` for the two-sided Emergence ($\Delta x \gg \ell_P$) vs Breakdown ($\Delta x \lesssim \ell_P$) theorem |

---

## 3. Three Shared Interface Contracts (Zero Circular Imports)

1. **Unified Null-Focusing Sign Interface:** Export the null focusing / concavity predicate (`R_kk ≥ 0` / `(√A)'' ≤ 0`) in the same scalar signature as [`RaychaudhuriToEinstein.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/gravity-attraction-bridge/GravityAttractionBridge/RaychaudhuriToEinstein.lean) so synthetic `TCD(K,N)` (`CFP11B`), trace-free Araki QNEC (`CFP11C`), and nonlinear Palatini/null-cone dynamics (`CFP12`) compose without type adapters.
2. **Scale-Window `MotherSystem` Hooks:** Provide a clean projection + `ParamIndep` anchor signature compatible with `CFP9AnalyticFrontiers.UnifiedMotherLaw.MotherSystem` so the final Rule 4 fold stays thin.
3. **Zero Primitive Duplication & Anti-Drift Gates:** Reuse `Becoming.Kernel.Modal.FiberSplit`, `Becoming.Kernel.Modal.ParamIndep`, and `Becoming.FinitePrefixFirewall` (`5/3/1` ratchet in `test_living_lenses.py`), never include `firewall` in Lean declaration names (Gate 3c), and keep `验 ⊭` and `独 ⊭` explicit.

---

## 4. Two-Head Workflow: Zero-Build-Check Fast Head vs Verified `main`

- **Fast Collaboration Head (`integration/physics-frontier`) — ZERO build checks, `< 0.2s`, `0` extra disk:**
  Managed by [`tools/research/physics_fast_head.py`](../../../tools/research/physics_fast_head.py) using worktree-free `git merge-tree --write-tree` + CAS `git update-ref`:
  ```bash
  # Zero-checkout bootstrap from any branch/worktree (works even before main has the script):
  git show integration/physics-frontier:tools/research/physics_fast_head.py | \
    python3 -B - --repo "$(git rev-parse --show-toplevel)" status

  # Check fast-head status & peer branch SHAs (when checked out):
  python3 -B tools/research/physics_fast_head.py status

  # Land Phase-1 Lean / labs / handoffs immediately (NO Lean build, NO hotspots; works via pipe too):
  python3 -B tools/research/physics_fast_head.py land \
    --branch <your-branch> \
    --note "fast-head: <concise summary>"

  # Sync main into integration/physics-frontier when main advances:
  python3 -B tools/research/physics_fast_head.py sync-main
  ```
  Peers can immediately inspect each other's latest files and theorem signatures via `git show integration/physics-frontier:<path>` or `git merge integration/physics-frontier` without waiting for `CC2` Heavy Lean Slots.
- **Verified `main` Head (`HC1` + `CC2`) — Unchanged Rigor:**
  Full Lean compilation (strictly serialized via `CC2` `BO10` heavy slot), receipts, tampers, and `merge_train.py enqueue` remain mandatory before landing on `main`.
