# Local-to-Global Gluing, Light-Cone Horizons, and the Overlap Gap (`OVERLAP-GAP-GLUING` · Row `OGP1`)

[Home](../../../README.md) · [中文](OVERLAP-GAP-GLUING.zh.md) · [Formal Kernel `KERNEL`](../KERNEL.md) · [Canonical Map `CANONICAL-MAP`](CANONICAL-MAP.md) · [Complexity Barriers](COMPLEXITY-BARRIERS.md) · [Compositional Depth](COMPOSITIONAL-DEPTH.md) · [Terminology Standard](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [Direction `_process/DIRECTION`](../../../_process/DIRECTION.md)

*6 December 2026 (Row `OGP1`, anchored to [Ren's 6 December direction](../../../sources/15-codex-theory-conversations/2026-12-06-overlap-gap-gluing-local-global-unification.md)).*

> **Question.** If the world is modelled as relation, change, and interconnection, which of our results come closest to the P vs NP question?
>
> **Answer, as one mechanism in three layers.** A bounded view cannot always assemble what is globally true:
> 1. **Statically:** local sections can each be consistent while no global section exists. This is gluing failure, the same shape as contextuality.
> 2. **Dynamically:** information spreads only inside a light cone. Abstract fan-in `K` limits the cone's *volume* (`K^d`, giving depth `Ω(log L)`). Physical 2D nearest-neighbour wiring limits its *radius* (`dist₁ ≤ T`, giving time `Ω(L)`).
> 3. **Evolutionarily:** when the solution space shatters into islands separated by an overlap gap, every evolution that moves at most `δ < n` bits per step gets trapped. That covers bounded-light-cone classical circuits and local `p`-layer quantum readouts. This is the computational face of self-sealing capture (`自盲吸锁`).
>
> **And the wall that keeps it honest:** the same trap is escaped by a polynomial-time global jump. `GF(2)` Gaussian elimination solves the `twoIslandXorSat` family exactly, taking one discontinuous Hamming jump of size `n`. An overlap gap obstructs *stable* algorithms. It does not obstruct *all polynomial* algorithms: **`OGP ⊭ P ≠ NP`**.

---

## 1. Architecture

```mermaid
flowchart TD
    L1["Layer 1 · Static gluing (L1, 0-axiom)<br/>Becoming.Gluing · ComplexityBarriers.BoolCSP · QuantumOperatorLayer<br/>locally consistent, globally no section"]
    L2["Layer 2 · Light-cone horizon (L1/L2)<br/>abstract K^d ⇒ Ω(log L) · 2D Manhattan dist₁ ≤ T ⇒ Ω(L)<br/>CompositionalDepth (Karchmer–Wigderson)"]
    L3["Layer 3 · Overlap gap (OverlapGapCore, 0-axiom)<br/>bounded cone ⇒ δ-stable ⇒ hits the forbidden band<br/>自盲吸锁 in search landscapes"]
    W["XorSatJumpWall<br/>FieldElimination + IsMaltsev: GF(2) jump of size n<br/>OGP ⊭ P ≠ NP"]
    L1 --> L2 --> L3
    L3 -. "bounded by" .-> W
    L1 & L2 & L3 -. "Rule 2" .-> F1["验 ⊭ · ogp_finite_prefix_wall"]
    L1 & L2 & L3 -. "is–ought" .-> F2["独 ⊭ · ogp_evaluative_non_entails"]
```

The Lean modules live in [`overlap-gap-gluing/`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlap-gap-gluing/) (`lean_lib` `OverlapGapGluing`). The joining theorem is `ogp_three_layer_unification` (`5` modules, `150` authored theorems, `109` authored definitions, `36` contracts in `HeadlineContracts.lean`, strictly `[]` zero axioms across both L1 cores `LocalGlobalGluing` and `OverlapGapCore`, and `22/22` tamper controls passed under `check_overlap_gap_gluing.py --with-tampers`; receipt SHA-256 `e27d4f4782758487db0e054020e6172e9f5ebb4a94985aed1a0e88ba83456fb3`).

---

## 2. The three layers

| Layer | Mechanism | Modules | Flagship theorems |
|---|---|---|---|
| **1 · Static gluing** (`LocalGlobalGluing`, L1 `0`-axiom) | Parity sections that agree on every overlap can still fail to glue. An odd parity cycle has no global assignment: at most `(m−1)/m` of its constraints hold, so `2/3` for the 3-cycle, while context-indexed sections reach `1.0`. An even cycle glues. | [`Becoming.Gluing`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Gluing.lean), [`ComplexityBarriers`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers.lean) (`BoolCSP`), [`QuantumOperatorLayer`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer.lean) (contextuality) | the gluing obstruction is joined into `ogp_three_layer_unification` |
| **2 · Light-cone horizon** (`LocalGlobalGluing` + `QuantumLocalStabilityAndDepth`, L1/L2) | Fan-in `K`, depth `d`: the backward cone has volume at most `K^d`, so an output that depends on `N` inputs needs `d ≥ ⌈log_K N⌉`. 2D nearest-neighbour, time `T`: the cone is the Manhattan ball, of size exactly `2T² + 2T + 1 ≤ (2T+1)²`, so one output can depend on both `u` and `v` only if `2T ≥ dist₁(u, v)`. That is linear in `L` for the corners of an `L × L` grid. Karchmer–Wigderson composition prices depth as communication. | [`CompositionalDepth`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/compositional-depth/CompositionalDepth.lean), `QuantumLocalStabilityAndDepth` | `physical_2d_lightcone_linear_time_lower_bound` |
| **3 · Overlap gap** (`OverlapGapCore` `0`-axiom + `XorSatJumpWall` + `QuantumLocalStabilityAndDepth`) | A discrete intermediate-value lock. Suppose the overlap with a reference moves at most `δ` per step, the endpoints sit at overlap `n` and `0`, and no valid configuration lies strictly between them. Then a `δ`-stable path with `δ < n` must pass through an invalid configuration. A bounded light cone makes a local circuit `δ`-stable. For a local `p`-layer readout, `∑ᵢ |⟨Zᵢ⟩ₜ − ⟨Zᵢ⟩ₜ₊₁| ≤ 2B`. | `OverlapGapCore`, `QuantumLocalStabilityAndDepth` | `stable_evolution_hits_overlap_gap`, `twoIslandXorSat_traps_every_stable_algorithm`, `local_quantum_readout_l1_stable` |
| **Wall · the `XOR-SAT` jump** | `twoIslandXorSat` is linear over `GF(2)`, which has a Maltsev polymorphism (`IsMaltsev`). Field elimination therefore solves every instance on the path, jumping from `all-0` to `all-1` in one step of Hamming distance `n`. Stability, not polynomial time, is what the gap obstructs. | `XorSatJumpWall`, [`Becoming.FieldElimination`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FieldElimination.lean), `ComplexityBarriers` (`IsMaltsev`, `boolXor3`) | `gaussianJumpSolver_valid_everywhere`, `gaussianJumpSolver_jumps_n`, `ogp_and_poly_solver_coexist`, `ogp_obstruction_cannot_entail_p_ne_np` |

**The `twoIslandXorSat` path.** Take `n` variables and `2n + 1` instances. Every instance keeps the chain `xᵢ ⊕ xᵢ₊₁ = 0`. Each step removes or adds one unary anchor:
- `I₀` forces `all-0`;
- the middle instance `Iₙ` has exactly the two islands `{all-0, all-1}`;
- `I₂ₙ` forces `all-1`.

Every configuration of Hamming weight strictly inside `(0, n)` breaks the chain. That interval is the forbidden overlap band.

**Reading for alignment.** Layer 3 is self-sealing capture (`自盲吸锁`) in a search landscape. A selection that only ever moves by small, locally justified steps cannot cross a gap that its own stability rules out, however long it runs. The escape is a non-local reread: here, a global algebraic solve. The wall shows that whether such an escape exists depends on the instance's structure. A gap alone does not decide it.

---

## 3. Lab: finite exhibits of each layer

[`experiments/overlap-gap-gluing-lab/`](../../../experiments/overlap-gap-gluing-lab/) uses only the Python standard library and is `-B -O` safe: every check raises `RuntimeError`, and the lab uses no `assert`.

| Exhibit | What is computed (`n ∈ {8, 12, 16}`) |
|---|---|
| Parity vs gluing | Brute force over cycles `m = 3…7`. With odd total parity, the best global fraction is `(m−1)/m` (`2/3` at `m = 3`) and the context-indexed fraction is `1.0`. With even parity, the cycle glues at `1.0`. |
| `K^d` vs Manhattan | Ball sizes for `T ≤ 12` checked against `2T² + 2T + 1` and `(2T+1)²`. For `L ∈ {4, …, 64}`, the least `T` that merges the grid corners is `L − 1`, against `⌈log₂ L²⌉` for fan-in-2 volume. |
| Stable local evolution (`δ = 1`) | Greedy coordinate update from `all-0`. It is invalid at steps `n+1 … 2n−1`, all inside the band, so `pass_rate < 1`. Every `δ < n` tested also fails. |
| Light-cone-local readout | A classical stand-in that models only light-cone locality, not a quantum simulation. Observed `ℓ₁` step `≤ 2B`. It fails inside the band whenever `B < n`, and succeeds by a single jump of size `n` only once the cone covers the whole instance. |
| `GF(2)` Gaussian elimination | Valid at every step, with one jump of Hamming size `n` (step `n → n+1`) and never inside the band. |

```sh
cd experiments/overlap-gap-gluing-lab
python3 -B -O run_ogp_lab.py          # JSON summary, exit 0
python3 -B -O test_ogp_lab.py -v      # unittest suite
```

---

## 4. Honesty boundaries

- **Model–world boundary (`验 ⊭`, Rule 2): `ogp_finite_prefix_wall`.** No finite run certifies that a real search landscape, training run, or institution has an overlap gap, or that a given algorithm is `δ`-stable. The lab's `n ≤ 16` exhibits are instances of the theorems, not evidence about larger or real systems. Applying a theorem to a real system is a recognition, and a recognition can fail.
- **Is–ought boundary (`独 ⊭`): `ogp_evaluative_non_entails`.** That a landscape traps stable dynamics says nothing about which island *should* be reached, or whose continuation counts. Orientation (`生生`, [`THEWAY.md`](../../../THEWAY.md)) stands beside the dynamics and is not derived from them.
- **`OGP ⊭ P ≠ NP`: `ogp_obstruction_cannot_entail_p_ne_np`.** An overlap gap lower-bounds *stable* algorithms only. The `twoIslandXorSat` family has a clean gap and is solved in polynomial time by a jump. Nothing here separates P from NP. Open frontiers that remain open: gaps for random `k`-SAT near threshold, stability of algorithms of unbounded light cone, and meta-complexity (`K^t`, `MCSP`) and algebraic (`VP` vs `VNP`) contact points.
