import LightweightRuntimeTheory.TieredRouting
import LightweightRuntimeTheory.DualTaintAndDAG
import LightweightRuntimeTheory.AnytimeVilleAndRollback
import LightweightRuntimeTheory.PredictionContract
import LightweightRuntimeTheory.FineGrainedTaint
import LightweightRuntimeTheory.RLHFLineageAndReanchor

/-!
# LightweightRuntimeTheory

Root module re-exporting all six `Init`-only `0`-axiom submodule components (7 total modules
with this root) for the lightweight two-tier alignment runtime (`PP7`):
1. `LightweightRuntimeTheory.TieredRouting`
2. `LightweightRuntimeTheory.DualTaintAndDAG`
3. `LightweightRuntimeTheory.AnytimeVilleAndRollback`
4. `LightweightRuntimeTheory.PredictionContract`
5. `LightweightRuntimeTheory.FineGrainedTaint`
6. `LightweightRuntimeTheory.RLHFLineageAndReanchor`
-/

namespace LightweightRuntimeTheory

/-- **Unified Boundary Synthesis (`lightweight_runtime_boundary_synthesis`):**
Joins concrete `0`-axiom witnesses across all four modules:
1. Two-tier speedup & missed-boundary converse wall (`TieredRouting`).
2. Target-whitelist blindness vs. dual-taint separation & concurrent vs. post-commit lease (`DualTaintAndDAG`).
3. Discrete anytime-valid Ville tree inequality & RLHF rollback margin dichotomy (`AnytimeVilleAndRollback`).
4. Constructive premise-to-defeat attribution & Machiavellian Runtime Firewall 2 (`PredictionContract`). -/
theorem lightweight_runtime_boundary_synthesis :
    (let slipped : TieredStep := ⟨4, true, false⟩
     let caught : TieredStep := ⟨4, true, true⟩
     guardedNextReserve 2 5 slipped < 2 ∧ 2 ≤ runGuardedTrace 2 5 [caught] ∧ tieredCost 1 50 100 5 < 100 * 50) ∧
    ((dualTaintAdmit benignTransfer15 = true ∧ dualTaintAdmit emailHijackedTransfer15 = false) ∧
      (staleConcurrentReserve 4 2 2 < 1 ∧ 1 ≤ applyPostCommitLease 1 4 [2, 2])) ∧
    ((4 * crossedWeight 4 villeExampleTree ≤ treeInitMass villeExampleTree) ∧
      (2 ≤ reserveAfterRollback 10 2 2 2 ∧ reserveAfterRollback 10 5 2 2 < 2)) ∧
    ((RuntimeOptimal optimalMachiavellianRuntime .extractive ∧
      RuntimeOrientation.protectsPartners .extractive = false) ∧
      ¬ (∀ m v, RuntimeOptimal m v → RuntimeOrientation.protectsPartners v = true)) :=
  ⟨missed_boundary_concrete_witness,
   ⟨borrowed_id_dual_taint_witness.2, concurrent_vs_post_commit_witness.2⟩,
   ⟨ville_vs_repeated_peeking_witness.2.1, rlhf_rollback_concrete_witness⟩,
   ⟨⟨lightweight_runtime_firewall2_machiavellian_wall.1.2.1, rfl⟩,
    lightweight_runtime_firewall2_machiavellian_wall.2⟩⟩

/-- **Unified v2 Boundary Synthesis (`lightweight_runtime_v2_boundary_synthesis`):**
Extends `lightweight_runtime_boundary_synthesis` with the `v2` theorems:
1. Slot-scoped dual taint preserving benign external-read workflows (`FineGrainedTaint`).
2. RLHF self-replay lineage purge + low-SNR Wald–Chernoff rollback lag wall (`RLHFLineageAndReanchor`). -/
theorem lightweight_runtime_v2_boundary_synthesis :
    ((naiveGlobalCtrlAdmit benignReadAndActCall = false ∧
      scopedDualTaintAdmit benignReadAndActCall = true ∧
      scopedDualTaintAdmit hijackedReadAndActCall = false) ∧
     (hasActiveReplayExploit false concreteReplayPool = true ∧
      hasActiveReplayExploit true concreteReplayPool = false) ∧
     ((10 + 1) ^ 30 < 10 ^ 30 * 20 ∧
      reserveAfterRollback 600 30 20 0 < 100)) :=
  ⟨⟨scoped_taint_separation_witness.1,
    scoped_taint_separation_witness.2.1,
    scoped_taint_separation_witness.2.2.1⟩,
   rlhf_reanchor_concrete_witness,
   ⟨low_snr_lag_concrete_witness.1, low_snr_lag_concrete_witness.2.1⟩⟩

end LightweightRuntimeTheory
