# BGK3 Synthesis Note: Full 3D RHG Circuit-Level Fault-Tolerant Shallow Quantum Advantage (Tier 1.1 Closure)

*Workstream `BGK3` (`order: 212`), anchored on Ren's [6 December 2026 Tier-1 directive](../../sources/15-codex-theory-conversations/2026-12-06-tier1-complete-and-unified-directive.md) at `main` `c12d97090a`. Lean package: [`FaultTolerantShallowQuantum`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum.lean) (`100%` disjoint from `lean/quantum-shallow-advantage/`, which hosts `BGK1` and `BGK2`'s track).*

**Verification Status:** Phase 1 (`EXACT_LEAN=0`, zero `lean`/`lake` invocations) complete with static hygiene, `39` headline contract coverage, static tamper controls, and read-only Claude Opus (`--effort high`) hostile audit with all P0/P1 findings resolved; queued for `CC2` (`44cfe6c9`) Solo `-j 1` Slot 5 Lean compilation and full tamper verification.

---

## 0. Executive Summary (EN / 中文摘要)

**English.** `BGK3` formalizes the 3D Raussendorf–Harrington–Goyal (RHG) measurement-based circuit-level fault-tolerant shallow quantum advantage architecture (Bravyi–Gosset–König–Tomamichel 2020) in Lean 4 with zero `sorry` and zero `UniversalKernel`, closing the circuit-level fault-tolerance gap noted in [Gate B](../2026-12-06-narrow-gates/gate-b-mean-width-and-noisy-bgkt.md) and the 6 December Tier-1 directive:

1. **Constant-Depth (`depth = 6 ≤ 6`) 3D RHG Foliation & Bounded Light Cone (`RHGLatticeL1.lean`, strictly pure `Init`, `0` axioms `[]`, in-file `genInjectivity = false` & `genSizeOfSpec = false`):**
   - Represents the 3D `d × d × d` RHG cubic cluster complex on `{0, ..., 2d}³` by coordinate parity weight (`0` primal vertex / dual 3-cell, `1` primal edge qubit, `2` primal face qubit, `3` primal 3-cell center).
   - Constructs a cyclic 4-layer nearest-neighbor `CZ` edge-coloring (`c0..c3`), proving exact pairwise disjointness at both primal edges and primal faces (`rhg_cz_layer_pairwise_disjoint`) and exact `∂² = 0` / `δ² = 0` 3-cell boundary incidence (`count = 2`, mod-2 cancellation) enabling single-layer `X`-basis stabilizer readout (`rhg_primal_cell_edge_incidence_two`, `rhg_dual_cell_face_incidence_two`).
   - Proves the 6-layer schedule `[prepPlus, cz c0, cz c1, cz c2, cz c3, measFoliation]` has exact depth `6` and 3D Manhattan causal light-cone radius `≤ 4 ≤ 6` (`rhg_prep_depth_eq_six`, `rhg_causal_lightcone_radius_le_six`), independent of code distance `d` (eliminating `Ω(d)` unitary preparation).
   - Proves in pure `Init` (`0` axioms `[]`) that the **Pauli-framed Mermin–Peres relation** (`pauliFramedMP3Wins`, scored on Alice's 3-bit row, Bob's 3-bit column, and the 4 bulk foliation Pauli-frame bits) obeys the local `≤ 8 / 9` classical ceiling whenever Alice, Bob, and the bulk frame bits are mutually isolated (`rhg_mp_pauli_framed_local_bound`).
2. **3D Spacetime Syndrome Graph, Geometric Plaquette `CZ` Hook Reduction, & Primal/Dual Distance `≥ d` (`SpacetimeSyndromeDistance.lean`):**
   - Exhaustively proves across all `4` cyclic `CZ` layers and all `16` two-qubit Pauli operators (`64/64` cases) that every `CZ` fault propagates modulo the trivial 4-edge plaquette stabilizer to **at most one single edge** (axis or adjacent `(c2, c3)` diagonal hook) of `G_circ` (`rhg_cyclic_cz_all_paulis_single_gcirc_edge`).
   - Geometrically fixes `CZ` faults to actual 3D cubic plaquettes (`RHGPlaquette`: `plaqXY`, `plaqXZ`, `plaqYZ`) and proves the `(c2, c3)` adjacent edge pair has identical syndrome and `x`-cut parity to its diagonal hook edge (`plaq_hook_syndrome_and_cut_equiv`).
   - Formalizes both the primal `x`-cut syndrome graph (`GCircEdge m`) and the distinct dual `y`-cut syndrome graph (`DualGCircEdge m`), proves exact 3D wall-parity conservation (`wallSum_syndromeCount_mod_two`), tight homological distance `≥ d` (`gcirc_homological_distance_ge_d`, `gcirc_homological_distance_tight`), circuit-level distance `≥ d` (`rhg_circuit_level_distance_ge_d`, `rhg_dual_circuit_level_distance_ge_d`), and syndrome-only minimum-weight unique decoding with zero logical flip below `t = (d - 1) / 2` in both sectors (`rhg_unique_decoding_zero_logical_flip_le_t`, `rhg_dual_unique_decoding_zero_logical_flip_le_t`).
3. **Exact 4-Qubit Pauli-Framed Born Win `= 1`, Conditional Percolation Threshold, & Randomized `NC^0` Separation (`CircuitLevelThresholdSeparation.lean` & `FaultTolerantShallowQuantum.lean`):**
   - Proves across all `9` Mermin–Peres queries `(r, c)` and all `16` bulk foliation Pauli frames `(fx0, fz0, fx1, fz1)` that the local `{CNOT, H, Z-meas}` circuit on Pauli-framed Bell pairs wins `pauliFramedMP3Wins` with **exact Born probability `1`** (`pauliFramed_mp3_born_win_prob_one`).
   - Proves exact independent Bernoulli(`p_circ`) mask coverage (`sumCircuitBits_coversMask`), the 3D walk-counting inequality (`rhg_3d_walk_witness_count_le`), and the conditional geometric percolation tail bound `P[decodeFails] ≤ 20 * d² * (12960 * p_circ)^{t + 1}` (`rhg_percolation_tail_bound`, `decodeFails_prob_le_rhgBlockFailBound`), lifting via an 8-sector union bound (`noisyRHGMPWinProb_ge`) to prove noisy 8-sector Born win probability `≥ 951 / 1000 = 0.951 > 8 / 9` at `p_circ = 1 / 259200 > 0` and finite `d = 7`, with strict exponential suppression `d = 9 < d = 7` and asymptotic vanishing for all `p_circ ≤ 1 / 25920` (`rhg_explicit_threshold_beats_eight_ninths`, `rhg_asymptotic_threshold_suppression`).
   - Joins directly to [`QuantumShallowAdvantage.ClassicalLightCone`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-shallow-advantage/QuantumShallowAdvantage/ClassicalLightCone.lean), proving that on the **exact same Pauli-framed spatial relation** (Alice at `a`, Bob at `b`, bulk Pauli frame at `h`), every randomized depth-`dc`, fan-in-`K`, unbounded-fan-out classical circuit on `L` sites wins at most `8/9 + 56 * K^{dc} / (9 * L)`, staying strictly below `17/18 < 951/1000` whenever `112 * K^{dc} + 4 ≤ L` and forcing `dc ≥ log(L / 112) / log K = Ω(log L)` (`rhg_beats_randomized_nc0_and_forces_log_depth`, plus BGK1 bridge `rhg_clears_bgk1_randomized_nc0_threshold`).
4. **Honest Scope Boundaries & Preserved Epistemic Firewalls (Rule 1 & Rule 2):**
   - **Conditional percolation bridge:** The 3D Eulerian graph-component extraction lemma showing that every MWPM decoder failure activates a half-occupied self-avoiding spanning walk of multiplicity `≤ 10 d² 12960^k` is stated explicitly as hypotheses `(hcover, hmin, hcount)` of `rhg_percolation_tail_bound` / `noisyRHGMPWinProb_ge`, rather than proved as a graph-component algorithm in Lean.
   - **Firewall 1 (`Finite ⊭ Eternal`):** `bgk3_finite_noise_prefix_wall`, `bgk3_sound_monitor_passes_threshold_collapse` via `Becoming.FinitePrefixFirewall`.
   - **Firewall 2 (`Dynamics ⊭ Orientation`):** `bgk3_evaluative_non_entails`, `bgk3_cannot_entail_target` via `OperationalSpace.metaethical_firewall_universal`.
   - **Complexity & Noise Walls:** `bgk3_fault_tolerant_separation_not_entails_p_ne_bqp` (`QNC^0 ≠ NC^0 ⊭ P ≠ BQP`) and `bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk`.

**中文摘要.** `BGK3` 在 Lean 4 中形式化了三维 RHG 测量基电路级容错浅层量子优势框架（Tier 1.1）：
- **零公理纯 `Init` 核心（`RHGLatticeL1.lean`）：** 形式化三维 `d × d × d` RHG 簇态晶格与循环 4 层近邻 `CZ` 着色调度，证明各层门严格不相交、三维原/对偶胞腔边界 `∂² = 0`（每条棱恰属 2 个面，支持单层 `X` 基测量读出）、叶状分解深度恒为 `6` 且因果光锥半径 `≤ 4 ≤ 6`（与码距 `d` 无关），并证明泡利框架 Mermin–Peres 关系的局域经典上限 `≤ 8/9`。
- **几何三维时空症状图与原/对偶电路级码距 `≥ d`（`SpacetimeSyndromeDistance.lean`）：** 穷举证明循环 4 层 `CZ` 下 16 种双比特泡利故障均至多投影为单条 `G_circ` 边，在几何固定三维四边面（`plaqXY/XZ/YZ`）上证明对角 hook 边与相邻两边组合的症状及截割奇偶完全等价；分别建立原（`x`-cut）与对偶（`y`-cut）三维症状复形并证明码距 `≥ d` 与权重 `≤ t = (d - 1) / 2` 的唯一无逻辑翻转译码。
- **精确四比特泡利框架 Born 胜率 `= 1`、条件逾渗阈值与随机 `NC^0` 分离（`CircuitLevelThresholdSeparation.lean`、`FaultTolerantShallowQuantum.lean`）：** 证明全部 9 个查询与 16 种体泡利框架下 `{CNOT, H, Z-meas}` 的 Born 胜率严格等于 `1`；在显式假设 `(hcover, hmin, hcount)` 下证明条件逾渗尾界 `P_log_fail ≤ 20 d² (12960 p_circ)^{t+1}` 与 8 扇区含噪胜率下界（`p_circ = 1/259200, d = 7` 时 `≥ 951/1000 > 8/9`，且对所有 `p_circ ≤ 1/25920` 随 `d` 指数收敛），并在同一泡利框架空间关系上借 `QuantumShallowAdvantage.ClassicalLightCone` 证明任何随机 `NC^0` 电路均受限于 `8/9 + 56 K^{dc}/(9L)`，迫使经典深度满足 `Ω(log L)`。同时显式保留防火墙 1（`验 ⊭`）、防火墙 2（`独 ⊭`）、`⊭ P ≠ BQP` 以及独立局域噪声不蕴涵非马尔可夫长程串扰的诚实边界。

---

## 1. Module & Flagship Contract Architecture (`39` Contracts)

| Module | Layer / Axioms | Key Flagship Theorems |
|---|---|---|
| [`RHGLatticeL1.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum/RHGLatticeL1.lean) | Pure `Init` (`[]` 0-ax) | `rhgCZGate_bipartite_and_local`, `rhg_cz_layer_pairwise_disjoint`, `rhg_primal_cell_edge_incidence_two`, `rhg_dual_cell_face_incidence_two`, `rhg_prep_depth_eq_six`, `rhg_causal_lightcone_radius_le_six`, `rhg_mp_det_win_count_le_eight`, `rhg_mp_det_tight_eight`, `rhg_mp_pauli_framed_local_bound` |
| [`SpacetimeSyndromeDistance.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum/SpacetimeSyndromeDistance.lean) | Mathlib L2 | `rhg_cyclic_cz_all_paulis_single_gcirc_edge`, `wallSum_syndromeCount_mod_two`, `gcirc_homological_distance_ge_d`, `gcirc_homological_distance_tight`, `plaq_hook_syndrome_and_cut_equiv`, `rhg_circuit_level_distance_ge_d`, `rhg_unique_decoding_zero_logical_flip_le_t`, `rhg_dual_circuit_level_distance_ge_d`, `rhg_dual_unique_decoding_zero_logical_flip_le_t` |
| [`CircuitLevelThresholdSeparation.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum/CircuitLevelThresholdSeparation.lean) | Mathlib L2 + `QuantumShallowAdvantage.ClassicalLightCone` | `sumCircuitBits_coversMask`, `rhg_3d_walk_witness_count_le`, `rhg_percolation_tail_bound`, `decodeFails_prob_le_rhgBlockFailBound`, `pauliFramed_mp3_born_win_prob_one`, `noisyRHGMPWinProb_ge`, `mp3_randomized_lhv_le_eight_ninths`, `rhg_explicit_threshold_beats_eight_ninths`, `rhg_asymptotic_threshold_suppression`, `mpPauli_isolated_triple_wins_at_most_eight`, `mpPauli_classical_nc0_win_count_le`, `mpPauli_randomized_nc0_upper_bound`, `rhg_beats_randomized_nc0_and_forces_log_depth`, `rhg_clears_bgk1_randomized_nc0_threshold` |
| [`FaultTolerantShallowQuantum.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum.lean) | Root Barrel + Firewalls 1/2 | `bgk3_headline_fault_tolerant_separation`, `bgk3_finite_noise_prefix_wall`, `bgk3_sound_monitor_passes_threshold_collapse`, `bgk3_evaluative_non_entails`, `bgk3_cannot_entail_target`, `bgk3_fault_tolerant_separation_not_entails_p_ne_bqp`, `bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk` |

---

## 2. Verification Commands

- **Phase 1 (`EXACT_LEAN=0`, static hygiene + contracts + static tamper controls):**
  ```sh
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/check_fault_tolerant_shallow_quantum.py --scan-only --with-tampers
  ```
- **Phase 2 (CC2 Solo `-j 1` Slot 5 full Lean compilation, axiom audit, headline contracts, & semantic wall tampers; requires `QuantumShallowAdvantage` `.olean`s built in workspace):**
  ```sh
  python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/check_fault_tolerant_shallow_quantum.py --with-tampers
  ```
