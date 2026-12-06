# 2026-12-07 — Coordinated Closure of Item 1 (`M5`) & Item 2 (`PNP5`, `TC0-2` Superlinear-Wire `FastCAPP` + Wall 1B-2 Lean 4 Formalization)

- **Date:** 2026-12-07 01:01 WIB (Asia/Bangkok)
- **Baseline commit:** `06b1fb5dd4` (local `main`, respecting `HC-TRAIN-95` queue head via isolated worktree `antigravity/pnp5-superlinear-tc0-20261207`)
- **Role:** Verbatim source record per `AGENTS.md` Rule 5.

## Ren's verbatim words

> please, work with other agents, finish 1&2

## Coordinated Two-Item Execution Plan

Executed strictly locally (`AGENTS.md` Rule 7) in disjoint isolated worktrees with serialized Lean slot coordination through `CC2` (`44cfe6c9`) and `HC1` (`7e9debfc`):

1. **Item 1 — `M5` (Compat-Alias Shell Consolidation & Module Hygiene):**
   - Owned exclusively by the dedicated `M5` workstream (`19` deprecated compat-alias shells, including `ObservationalFidelity`, `FiniteProbKrylov`, `PassThrough`, `LayerJoins.*`).
   - Strictly disjoint from `PNP5`: `PNP5` makes **zero** edits to and **zero** imports of any of the `19` `M5` compat-alias shells, `lakefile.toml`, global manifests, `FOUNDATION-FREEZE-v1.json`, `Becoming.Kernel.*`, or `daoli/`.
2. **Item 2 — `PNP5` (`order: 228`, branch `antigravity/pnp5-superlinear-tc0-20261207`):**
   - Formalize `TC0-2`'s superlinear-width & superlinear-wire white-box $\mathbf{TC}^0$ `FastCAPP` breakthroughs and sharp Wall 1B-2 obstruction into additive Lean 4 module `PnPFrontierBridge.SuperlinearWireTC0FastCAPP` (`experiments/integrated-correction/general-framework/generative-basis/lean/pnp-frontier-bridge/PnPFrontierBridge/SuperlinearWireTC0FastCAPP.lean`, Lean `v4.30.0-rc2`, zero `sorry`, zero `UniversalKernel`, zero regressions to `WhiteBoxTC0FastCAPP.lean` or `WilliamsBridge.lean`):
     - **Route 1A (`IS-Collapse`, Theorem 1A):** Co-occurrence independent-set partition ($|K| \ge n / (1 + D_2)$), exact `0.0`-error `#SAT`/CAPP collapse, Word-RAM op budget $O^*(2^{n - n/(2(1+D_2))})$ covering superlinear width $s_1 = n^{1+\delta}$ ($\delta < 1$, constant fan-in) and superlinear wires $w = n^{1+\delta}$ ($\delta < 1/2$, balanced fan-in) for unbounded integer weights $W \in \mathbb{Z}$, wired into `WilliamsBridge.williams_algo_to_lb_contradiction`.
     - **Route 1B (`CI-BranchPrune` / `Derandomized-RR-CI`, Theorem 1B):** Integer-safe Hoeffding gate freezing (exact doubled margin $m_{2,j}$, union bound without cross-gate independence) + critical-index heavy-variable branching soundness & certified additive error $\le \varepsilon$ across unbalanced superlinear wire regimes ($w = n^{9/8 - \gamma}$ with Servedio regularity as explicit named premise, $w = n^{6/5 - \gamma}$ general regular, $w = n^{5/4 - \gamma}$ regular with fan-in gap).
     - **Route 2 (`Latent-1D` / `OneSided-TightKD`, Theorems 2A–2B):** Exact integer-cleared rank-1 ($r = 1$) and constant-rank ($r = O(1)$) LTF weight-matrix factorization $D_j \cdot w^{(j)} = \sum_{t=1}^r a_{j,t} u^{(t)}$ showing exact `#SAT`/CAPP collapses to the $r$-dimensional latent subspace for arbitrary $s_1 = \mathrm{poly}(n)$, eliminating exponential $(2B)^{s_1}$ empty-cell blowup.
     - **Route 3 (`Wall 1B-2` Sharp Expander Obstruction, Theorems 3A–3B) & Honesty Boundaries:** Dense full-rank expander $\mathsf{THR} \circ \mathsf{THR}$ ($w = s_1 n$, $G_C = K_n$, $|K| = 1$, $r = s_1$) forces zero IS-Collapse exponent saving and collapses low-rank compression to $r = s_1$, cleanly separating depth-2 / structured superlinear-wire breakthroughs from the open depth-independent wire exponent required for general $\mathbf{NEXP} \not\subseteq \mathbf{TC}^0$ / `HasSuccinctCookLevin`, while preserving `NEXP ⊭ NP` and Firewalls 1 & 2 (`Finite ⊭ Eternal`, `Dynamics ⊭ Orientation`).
   - **Two-Phase Resource Discipline:** Phase 1 runs strictly `EXACT_LEAN=0` (authoring, fresh blind read-only Gemini `pro` hostile audit, remediation, `--scan-only --with-tampers`, `test_anti_drift_gates.py`, commit + salvage `refs/salvage/pnp5-phase1-20261207`, ping `CC2` `44cfe6c9` for clean Lean slot). Phase 2 runs `-j 1` Lean `v4.30.0-rc2` verification (`--with-tampers`, `--check-only`, `test_anti_drift_gates.py`), salvage `refs/salvage/pnp5-phase2-20261207`, waiting queue card for `HC1` (`7e9debfc`), and release notification with `ZERO_LEAN_PROCS`.
