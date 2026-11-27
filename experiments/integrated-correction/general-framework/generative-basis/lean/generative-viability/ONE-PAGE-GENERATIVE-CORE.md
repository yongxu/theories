# The Open Viability–Refinement Principle (One-Page Constructive Core)

*AI-written verified specification (27 November 2026) on branch `feat/generative-viability-core-20261127`, under [AGENTS.md](../../../../../../AGENTS.md) and [08-METHOD.md](../../../../../../theories/becoming/chapters/08-METHOD.md). Frozen Tier A `Becoming/*.lean` modules are untouched; all `GenerativeViability` theorems tagged `[Proved: ...]` below are verified in Lean `4.30.0-rc2`; see `generative-viability-verification.json`.*

---

## 1. Plain Summary & Running Example (`C1`, `Fin 3`)

An adaptive system acts on a hidden physical state `x` through a finite observation partition `O` while keeping its physical `reserve` above a viability `floor`. Coarse partitions hide conflicting states inside one class and force high worst-case action headroom `V_O`; fine partitions separate those states but raise interface upkeep and probe disturbance `ifaceDraw(O)`. Viable persistence happens in the cone between both walls, where receipt-driven refinement `R` and complementary pooling `⊗` reduce total burden without exhausting `reserve`.

**Running Example (`C1`, `Fin 3`, static 1-step cone inequalities; `[Proved: c1_coarse_viable_fine_sandwich]`):** Let `X = {0, 1, 2}`, actions `{a, b}` have draw rows `(1, 5), (1, 5), (5, 1)`, `floor = 1`, reserve bound `R_max = 4`, and `ifaceDraw` equal `0, 1, 4` for `1, 2, 3` classes:
- Coarse `{0,1,2}` (`|O|=1`): any single action draws `5` on some state, so `floor + V_O + ifaceDraw = 1 + 5 + 0 = 6 > 4` (violates the 1-step cone bound).
- Intermediate `{0,1}|{2}` (`|O|=2`): `a` draws `1` on `{0,1}`, `b` draws `1` on `{2}`, so `1 + 1 + 1 = 3 ≤ 4` (viable within the 1-step cone bound).
- Fine `{0}|{1}|{2}` (`|O|=3`): `V_O = 1`, `ifaceDraw = 4`, so `1 + 1 + 4 = 6 > 4` (violates the 1-step cone bound).

---

## 2. Core Model, Dynamics & Floor-Aware Cone

Relative to an explicit physical plant `(next, stepDraw, renewal, infeasible, floor)` (`stepDraw, renewal : X → Act → Nat`) and external `ifaceDraw : Partition X → Nat`:
- **Minimax fiber headroom (`V_O`, `fiberHeadroom`):** For any occupied class `b = O.obs x`, an `O`-measurable controller selects one action `a` across `fiber xs O b`:
  $$V_O(b) := \min_{a \in \mathrm{acts}} \max_{y \in \mathrm{fiber}(xs, O, b)} \mathrm{stepDebit}(y, a),$$
  instantiating `Becoming.EndogenousHeadroomDP.V0` (`[Proved: fiberHeadroom_eq_foldExtMin]`).
- **Floor-aware cone & inductive persistence:** Pre-renewal safety in `SafeConfigSet` requires `floor + V_O(b) + ifaceDraw(O) ≤ res` and receipt consistency (`latestObsClass st.hist = st.O.obs st.x` and `resLB st.hist = st.res` in Lean, whereas empirical stress-lab runs track lag-adjusted `res_lb`), with physical update `res' := (res - debit) + renewal(x, a)`. `InductiveRenewSafe` yields `Becoming.Viability.Certificate` and post-step floor preservation (`[Proved: inductiveRenewSafe_gives_certificate]`, `[Proved: preSafe_implies_postStep_floor]`), giving infinite floor safety via `Becoming.Viability.Kernel`.

---

## 3. Three Constructive Operators & Verified Theorems

1. **Receipt-Driven Refinement `R` (`Core`):**
   A controller takes only `(publicModel, O, hist)` (never hidden `x` directly), reads `compatible xs O hist := fiber xs O (latestObsClass hist)` and `resLB hist`, admits probe `p` (`splitBy O p`) only when occupied classes strictly increase (`classCount dom O < classCount dom O'`), worst burden on `dom := compatible xs O hist` strictly drops, and `floor + p.probeDraw + V_{O'} + ifaceDraw(O') ≤ resLB hist`, deducting `p.probeDraw` from `res` immediately.
   - `[Proved: fiberHeadroom_mono_of_refines]`: refinement never raises `V_O` (`V_{O'} ≤ V_O`).
   - `[Proved: noise_split_weakly_worsens_and_strict_of_fin]`: splitting irrelevant noise leaves `V_{O'} = V_O`, weakly worsens burden with nondecreasing interface draw (`ifaceDraw O ≤ ifaceDraw O'`), and strictly worsens it when finite (`V_O = .fin v`) and `ifaceDraw O < ifaceDraw O'`.
   - `[Proved: headroom_gated_refinement_bound_and_kernel]`:
     - accepted splits stay `≤ xs.length - classCount xs O₀` on **every** trace prefix `t`,
     - any step where `selectProbe = none` is a 1-probe fixpoint on `(compatible xs st.O st.hist, resLB st.hist)`,
     - `InductiveRenewSafe Inv` derives `Viability.Kernel`, preserving `floor ≤ res_t` for all `t`,
     - equal pre-probe `(O, hist)` yields equal `selectProbe`, and equal post-outcome `(O', hist_post)` yields equal `executedAction` (`[Proved: two_runs_same_post_history_agree]`).
     - `[Proved: empirical_residual_triggers_split_proposal]` (`[Proved: closedLoop_equal_probe_residual_triggers_split]`): in 1-step `closedLoopStep` from equal `O₀`-observations and identical `res₀`, differing post-step `resLB` proves `x₁ ≠ x₂` without probe hypotheses, and given a fiber-separating probe bank `probes`, `∃ p ∈ probes` triggering `CandidateSplitProposal` and strict `classCount` increase (proposal triggering only; proving strict burden drop still requires plant debit bounds).
     - *Honest limit:* 1-probe greedy `R` stalls on XOR pairs needing two probes, whereas `EndogenousHeadroomDP.V` at `k = 2` resolves them (`[Proved: xor_greedy_single_probe_stalls]`).

2. **Endogenous Boundary Sandwich (`Core`):**
   - `[Proved: boundary_sweet_spot_sandwich]`: With monotone `ifaceDraw`, hypotheses `hCoarseFail` (`∃ x ∈ xs, R_max < floor + V_{O_coarse}(x)`), `hFineFail` (`R_max < floor + ifaceDraw O_fine`), `hViable` (`floor + worstTotalBurden O* ≤ R_max`), and `hRefCoarse` (`Refines xs O* O_coarse`), both `O_coarse` and `O_fine` violate `floor + totalBurden ≤ R_max` (`R_max < floor + totalBurden`: witness-existential on `O_coarse`, universal on `O_fine`) and `classCount xs O_coarse < classCount xs O* < classCount xs O_fine`; `[Proved: pickMin_partition_optimal]` attains minimum `worstTotalBurden` over any nonempty candidate list (`EndogenousHeadroomDP.pickMin_le`).

3. **Witness Pooling & Shared-Reserve Gates `⊗` (`Core`):**
   - **Marginal fiber gain:** On shared plant `X`, `prodOnt O₁ O₂` refines `O₁`, yielding `jointFiberGain ≥ 0` (`[Proved: prodOnt_jointFiberGain_nonneg]`; `= 0` if `O₁` refines `O₂`, weakly worsening burden and strictly worsening it when headroom is finite (`fiberHeadroom = .fin v₁`) and `0 < coordDraw` `[Proved: redundant_witness_worsens_burden]`; strictly positive `4` on XOR `[Proved: complementary_xor_strict_gain_witness]`). Two-loop composition joins via `OpenComposition.OpenComponent.compose` (`[Proved: openComponents_compose_preserves_kernel]`) and bridges to shared-pool gates (`[Proved: openComponents_sharedPool_gate_bridge]`).
   - **Shared-reserve gates:** Under a separate renewal-first `SharedPoolProcess` (`0 < floor ≤ R₀`, `d₁ ≤ Y`), an unconditional jointly draining pair (`Y + c₂ < d₁ + d₂`) breaches `floor` in finite steps (`[Proved: sharedPool_uncond_breaches]`). A post-proposal headroom gate (joining `HandoffOptionEntry.post_proposal_revocable_gate_retains_all`) preserves `floor ≤ res_t` by revoking at `floor` (`[Proved: postProposalHeadroomGate_preserves_floor]`), while a strict non-drain gate (`∧ d₂ ≤ c₂`) rejects any individually net-draining partner (`c₂ < d₂`) immediately (`[Proved: strictNonDrainGate_rejects_net_drain]`).

4. **L2 & L3 Cross-Layer Bridges:**
   - **L2 (`ContinuousFEPBridge`):** `[Proved: viable_kernel_via_slack_refinement]` wraps `ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim`; `[Proved: refined_macro_kernel_certifies_viability]` proves on `coarseProj32 : Fin 3 → Fin 2` both an exact `1/8` sharpness witness (`sharpMacroKernel`, constant `![5/8, 3/8]`, attaining `rowDefect = 1/8` everywhere and thus meeting `ε ≤ (1 - α) * Δ` at `Δ = 1/8, α = 0`) and the universal `α`-quantified impossibility wall at `Δ = 1/10` (`∀ M, ∀ α ≥ 0, ∃ u, 1/8 ≤ rowDefect coarseProj32 K M u ∧ (1 - α) * (1/10) < rowDefect coarseProj32 K M u`, ruling out any `Δ < 1/8`), whereas `f₁ = id` achieves `rowDefect = 0 ≤ (1 - 1/2) * Δ` for all `Δ ≥ 0` (including `Δ = 1/10`) honestly by lifting to the micro state space (`Fin 3`). Setting `c_O := ifaceDraw O`, `l2Burden(O, a, q; τ) := E_q[loss(·,a)] + τ·KL(q‖π) + c_O` provides two dual specializations of one algebraic expression: `τ = 0` (`min_a sup_q` with `loss = stepDraw`) recovers finite `V_O + c_O` (`[Proved: variational_burden_minimax_at_zero]`), and `τ = 1` (`inf_q` with `loss = -Real.log ∘ lik`) equals `FreeEnergy.freeEnergy + c_O` pointwise (infimum `−log Σp + c_O`) with cone feasibility `iff` `KL(q ‖ posterior) ≤ (res - floor - c_O) + log(∑ pᵢ)` (`[Proved: variational_burden_freeEnergy_and_cone_iff]`), alongside the algebraic identity `risk + ambiguity + c_O = -epistemic - pragmatic + c_O` (`[Proved: expectedFreeEnergy_policy_compatibility]`) and two-tier separation (`[Proved: two_world_exteroceptive_wall]`, `[Proved: phase_coupled_fixed_partition_wall]`).
   - **L3 (`DynamicSubalgebraBoundary`):** `subalgebraHeadroom` returns `ExtNat` (strictly `.inf` on empty feasibility; `[Proved: subalgebraHeadroom_eq_inf_of_remedies_nil]`). On Type I `A₀ ≤ A₁` (`B ∈ A₀' \ A₀`), coherent states `(|+⟩, |−⟩)` in `J α₀` yield `subalgebraHeadroom A₁ = .fin 0` vs `subalgebraHeadroom A₀ = .fin d` (strict headroom improvement `subalgebraHeadroom A₁ < subalgebraHeadroom A₀`, i.e. `ExtNat.fin 0 < ExtNat.fin d`, for `d > 0`; `[Proved: operational_subalgebra_widening_lowers_burden]`). That general widening theorem admits an arbitrary measurement family `(P, M, compat, scale)` inside `ifaceDraw_L3`, whereas `[Proved: operational_widening_qubit_witness]` instantiates it with the exact distinguishing `witnessProjFamily` (`d = 4 > 0`, `M = drainWitnessOp`, where both Lüders disturbance terms are `0` by commutation, leaving `Module.finrank ℂ` + headroom). On sector-pure diagonal states (`I α = Unit`), `subalgebraHeadroom` equals the maximum L1 singleton-fiber `fiberHeadroom` with `0` disturbance (`[Proved: commutative_subalgebra_reduces_to_partition]`). Compatible-set Lüders disturbance `maxDisturbDraw` vanishes for commuting observables (`[Proved: luders_disturbance_enters_ifaceDraw]`), and `[Proved: incompatible_probe_raises_l3_burden]` separately exercises nonzero Lüders disturbance (`0 < scale` with `scale ≤ maxDisturbDraw` for strict increase on `(pauliZProj, pauliX, plusState)` above commuting `(pauliZProj, pauliZ, plusState)`).

---

## 4. Epistemic Boundaries & Advance Falsifiers (Rule 2 & `not_entails`)

- **Metaethical Firewall (`[Proved: generative_viability_not_entails]`):** Instantiates `Becoming.dynamicsLaw_cannot_entail_unrestricted` on a concrete inhabited `GenuineGenViabilityLaw` witness; no dynamics-only law entails `Unrestricted` concern (`08-METHOD.md`).
- **Rule 2 & Advance Falsifiers (`C1–C4`):** Matching real systems to `(next, stepDraw, renewal, floor, ifaceDraw)` is fallible recognition. Verified countermodels check the boundary: `C1` static 1-step sandwich (`6` vs `3` vs `6` on `Fin 3`, `[Proved: c1_coarse_viable_fine_sandwich]`), `C2` floor-aware probe gate (`res = 5` rejected since `1 + 5 > 5`, `[Proved: c2_floor_aware_gate_separates_reserves]`), `C3` duplicate vs complementary pooling and shared-reserve gates (`floor = 2` breach vs oscillation vs non-drain rejection, `[Proved: c3_duplicate_vs_complementary_and_shared_pool_gates]`), and `C4` 2-world 5-step pigeonhole impossibility (`renewal = 0`, `R` probes at `t = 0` leaving `R_t = 5 ≥ 1`, `[Proved: two_world_exteroceptive_wall]`) + 2-phase separation against fixed `O₀ = {p0}|{p1a,p1b}` and `O_fine = {p0}|{p1a}|{p1b}` (noting fixed `{p0, p1a}|{p1b}` stays viable; `[Proved: phase_coupled_fixed_partition_wall]`) + Pauli `(Z, X)` positive disturbance (`0 < scale`, `[Proved: incompatible_probe_raises_l3_burden]`).

| Layer | Module | Toolchain / Axiom Policy | Role & Board Rule 9 Join |
|---|---|---|---|
| **L1** | `GenerativeViability/Core.lean` | Lean `v4.30.0-rc2` (`0` axioms on all source declarations and all non-auxiliary environment constants; 7 compiler-generated structure `.mk.injEq` constants use `propext`, unused by any source declaration) | Shared core generalizing `EndogenousHeadroomDP.V0`, `OpenComposition`, `HandoffOptionEntry`, `Significance` |
| **L2** | `GenerativeViability/ContinuousFEPBridge.lean` | Lean `v4.30.0-rc2`, Mathlib `ea11ccc` (`≤ standard`) | Bridge leaf over `ObservationalFidelity`, `FreeEnergyReals`, `ExpectedFreeEnergyReals` |
| **L3** | `GenerativeViability/DynamicSubalgebraBoundary.lean` | Lean `v4.30.0-rc2`, Mathlib `ea11ccc` (`≤ standard`) | Bridge leaf over `QuantumOperatorLayer.{QuantumOperatorBase, IncompatibleObservables, SubalgebraBoundary}` |
