# Master Map: Computational Complexity, Light Cones, and Local-to-Global Obstructions

[Home](../../../README.md) · [中文总图](COMPLEXITY-AND-OBSTRUCTIONS-MAP.zh.md) · [Boundary Charter](COMPLEXITY-BOUNDARY-CHARTER.md) · [Formal Kernel](../KERNEL.md) · [Canonical Map](CANONICAL-MAP.md)

*A 3-minute index across five verified Lean 4 packages (`ProjectionAudit`, `ComplexityBarriers` / `CB1–CB3`, `CompositionalDepth` / `CB4`, `KRWComposition` / `KRW1 #111`, and `QuantumShallowAdvantage` / `BGK1 #112`) and active frontier tracks under [`COMPLEXITY-BOUNDARY-CHARTER.md`](COMPLEXITY-BOUNDARY-CHARTER.md). Strictly respects Rule 1 & Rule 2 (`Finite ⊭ Eternal`, `Dynamics ⊭ Orientation`).*

> **Honesty Boundary (What is NOT Proved):**
> Nothing on `main` proves $\mathrm{P} \neq \mathrm{NP}$, $\mathrm{P} \neq \mathrm{BQP}$, $\mathrm{P} \not\subseteq \mathrm{NC}^1$, or a super-cubic De Morgan formula lower bound in $\mathrm{P}$. Every result below separates **explicit restricted models** (oracle-dependent, constant-depth `NC^0`, resolution/CSP polymorphism classes, bounded-composition `KW` games) or proves **explicit non-entailment walls** blocking illegitimate jumps from narrow barriers to grand separations.

---

## 1. Five-Layer Map (from Information Blindness to Unconditional Shallow Advantage)

```mermaid
flowchart LR
    L0["Layer 0-1: Projection vs. Cost<br/>Becoming.Kernel + ProjectionAudit<br/>(Ker ≠ 0 vs. Ker = 0)"]
    L2["Layer 2: Restricted CSP & Barriers<br/>CB1–CB3 ComplexityBarriers<br/>(BGS, PHP, 1-in-3 SAT ≠ Mal'tsev, VP≠VNP ⊭ P≠NP)"]
    L3["Layer 3: Compositional Formula Depth<br/>CB4 CompositionalDepth + KRW1 #111<br/>(U_m ⋄ U_k, M_compat α=1/2, SC1–SC8, O1–O6 N^2 wall)"]
    L4["Layer 4: Unconditional Shallow Quantum Advantage<br/>BGK1 QuantumShallowAdvantage #112<br/>(QNC^0 depth=5 Win=1 vs. 0-ax NC^0 Ω(log L))"]
    L5["In-Flight Frontiers (branch-only, not on main)<br/>OGP1 OverlapGapGluing + O1-ST Single-Trajectory Walk + AC^0 Switching"]
    L0 --> L2 --> L3 --> L4 --> L5
```

| Layer | Row & Package (on `main`) | Core Mechanism Proved | Exact Stop / Boundary | Source Entry |
|---|---|---|---|---|
| **0–1. Blindness vs. Hardness** | `Becoming.Kernel.*` + [`ProjectionAudit.Core`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/projection-audit/ProjectionAudit/Core.lean) | Separates **lossy observation blindness** (`Ker ≠ 0`, `C_6` vs `K_4 + 2K_1` fiber split) from **lossless computational hardness** (`Ker = 0`). | Orthogonal to worst-case time (`BPP`/`NP`/`BQP`). | [Boundary Charter](COMPLEXITY-BOUNDARY-CHARTER.md) |
| **2. Classical & Physical Barriers** | `CB1–CB3` · [`ComplexityBarriers`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers.lean) | Diagonalization (`P ⊊ EXP`), Baker–Gill–Solovay relativization, CSP polymorphism (`3-SAT ≤_p 3-Coloring`, affine Mal'tsev strictly in `FieldElimination`), Haken `Resolution` on `PHP_n`, `P=NP ⇒ ¬∃ OWF`, `VP≠VNP ⊭ P≠NP`. | Fails to separate `P` vs `NP` across relativization, natural proofs, and algebraic cancellation walls. | [COMPLEXITY-BARRIERS](COMPLEXITY-BARRIERS.md) |
| **3. Compositional Depth & KRW Frontier** | `CB4` [`CompositionalDepth`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/CompositionalDepth.lean) + `KRW1 #111` [`KRWComposition`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/krw-composition/KRWComposition.lean) | De Morgan `Parity ≥ n^2`, two-stage $U_m \diamond U_k$, `M_compat` $\alpha=1/2$ DV lift ($L(\mathrm{IP}_{2r}) \ge 2r^2$, $L(\mathrm{XOR}_2 \diamond \mathrm{MAJ}_3) \ge 16$), strong `SC1–SC8` ($L(\mathrm{XOR}_2 \circledast \mathrm{MAJ}_3) \ge 19$), single-step peel ($L(\mathrm{Parity}_3 \diamond \mathrm{Parity}_3) \ge 82$), `O1–O6` exact $N^2$ barrier diagnosis, plus Razborov–Rudich Natural Proofs & `≤ 20 n^4` Extended-Resolution `PHP_n`. | `O1–O6` proves all single-phase/leaf-sum bounds stall at $N^2$; breaking past $N^2$ / $N^3$ requires dynamic single-trajectory adversarial walks (`O1-ST`), and still leaves $\mathrm{P} \not\subseteq \mathrm{NC}^1$ open. | [COMPOSITIONAL-DEPTH](COMPOSITIONAL-DEPTH.md) · [KRW Synthesis](../../../drafts/2026-12-05-krw-frontier/UNIFIED-KRW-FRONTIER-SYNTHESIS.md) |
| **4. Unconditional `QNC^0` vs. `NC^0`** | `BGK1 #112` · [`QuantumShallowAdvantage`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage.lean) | Explicit `depth = 5` 2D nearest-neighbor grid protocol solves valid Mermin–GHZ instances with exact Born prob **`1`** (`partialTraceB = (1/2)•1`) while every randomized classical `NC^0` circuit obeys `≤ 3/4 + O(K^d/L)` (`0`-axiom `ClassicalLightCone`), forcing depth `Ω(log L)`. | Light-cone isolation collapses above `O(log L)` depth (`NC^1 ⊆ P`); explicit `QNC^0 ≠ NC^0 ⊭ P ≠ BQP`. | [QUANTUM-SHALLOW-ADVANTAGE](QUANTUM-SHALLOW-ADVANTAGE.md) |

---

## 2. How the Pieces Fit Into `Seeing the Way` (`见道`)

1. **One Shared Question Across Scales (`贯`):** Every package above studies the same structural dichotomy: when can **local or shallow descriptions** track a **global non-local constraint**?
   - In `ProjectionAudit` (`Ker ≠ 0`) and `QuantumOperatorLayer` (`(1/2)•1` marginal blindness), coarse single-site reads miss joint constraints.
   - In `BGK1`, bounded classical fan-in creates backward light cones (`≤ K^d`) that isolate endpoints on most grid geometries, locking classical shallow circuits into the `≤ 3/4` local ceiling while entangled Bell-swapping bridges them in depth `5`.
   - In `CB4` + `KRW1`, composing functions $f \diamond g$ preserves or loses depth depending on cross-block correlation (`TC`, `e^{-B}` KL-DPI decay, false-block leaves `Parity_3 ⋄ Parity_3` `88 < 100`).
2. **Governance Under the Four-Wall Rejection Filter:** All conjecture work—especially in-flight tracks listed below—must clear the four walls in [`COMPLEXITY-BOUNDARY-CHARTER.md`](COMPLEXITY-BOUNDARY-CHARTER.md#4-route-b--the-four-wall-rejection-filter) (Relativization, Easy-Control `3-XOR` Mirror, Natural Proofs, Algebrization) and preserve both `Finite ⊭ Eternal` and `Dynamics ⊭ Orientation`.

---

## 3. Active Frontier Tracks (In-Flight — Not Yet Landed on `main`)

*(Note: paths below live on isolated feature/swarm branches and are backticked rather than linked until landed via `HC1`.)*

- **`OGP1` (`OverlapGapGluing`, branch `antigravity/ogp1-overlap-gap-gluing-20261206`):** Unifying static local-to-global gluing (`Becoming.Gluing` + `ComplexityBarriers`), physical 2D Manhattan light cones (`dist₁(u, v) ≤ T ⇒ Ω(L)`), and Overlap Gap Property (`OGP` ↔ *self-sealing lock*), paired with an explicit `GF(2)` `XOR-SAT` jump counterexample proving `OGP ⊭ P ≠ NP`. Prototype docs/lab: ``theories/becoming/topics/OVERLAP-GAP-GLUING.md``, ``experiments/overlap-gap-gluing-lab/``.
- **`KRW2 / O1-ST` (`swarm-o1st-attack`):** Testing single-trajectory top-down adversarial walks (`experiments/krw2-o1st-lab/`) numerically first (`XOR_2 ⋄ MAJ_3` `16 → 20`, `Parity_3 ⋄ Parity_3` `82 → 88`) to probe past `O5/O6`'s $N^2$ leaf-sum wall before Lean formalization.
- **`AC^0` Switching Wall (`swarm-wkst-quantum`):** Scoped under `3bd24e8d` to factor Håstad's Switching Lemma (`Parity ∉ AC^0`) as reusable classical circuit lower-bound infrastructure (`AC0SwitchingWall.lean`).
