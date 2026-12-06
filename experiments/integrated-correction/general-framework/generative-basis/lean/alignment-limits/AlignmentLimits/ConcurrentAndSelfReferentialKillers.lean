import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.PolyComposition
import Becoming.PerformativeRecognition
import Becoming.PacedStock
import Becoming.Viability
import AlignmentFrontiers.WriteGraphAndCausalCommit

/-!
# Concurrent and Self-Referential Killers (`AlignmentLimits.ConcurrentAndSelfReferentialKillers`)

Row `AL1`, Layer `L1` (`0`-axiom `Init`-only, zero Mathlib).

Formalizes the two killers that defeat even a perfected single-AI `生`-alignment, plus the
physical rate-anchoring wall (`PacedStock`):

1. **Multi-Agent Concurrent Substrate Collapse:**
   - `solo_aligned_agents_collapse_concurrently`: Two agents each individually viable
     (`floor + draw₁ ≤ reserve`, `floor + draw₂ ≤ reserve`) breach the shared floor when run
     concurrently without a serialized shared-reserve gate (`reserve < floor + (draw₁ + draw₂)`).
   - `live_serialized_reserve_gate_invariant`: Post-commit live reserve serialization keeps
     `floor ≤ reserve` as a `Becoming.Kernel.Modal.Closed` invariant across arbitrary request streams.
   - `poly_concurrent_serial_witness`: Exports `Becoming.PolyComposition.ConcurrentSerialWitness`.
2. **Eval-Aware Self-Referential Interpretability Gaming & Write-Backedge Capture:**
   - `known_interpreter_schedule_gamed_to_collapse`: Applies `Becoming.PerformativeRecognition` —
     an AI knowing a static audit/interpretability schedule passes 100% of audited checks while
     draining latent substrate `sub` to `0`.
   - `interpreter_write_backedge_destroys_soundness`: Applies `AlignmentFrontiers.WriteGraph` and
     `Becoming.FinitePrefixFirewall` — any multi-hop write path `WriteReach G p j` from AI policy
     outputs (`policyWrite p`) into an interpretability/awareness anchor `j` places `j` inside
     `WriteClosure G policyWrite`, forcing `readNode s₁ j = readNode s₂ j` and refuting every
     `j`-reading certificate.
   - `airgap_and_private_probe_remedy`: Joins `AlignmentFrontiers.AirGapCut` with
     `PerformativeRecognition.private_challenge_catches_facade_before_collapse`: a backward-closed
     air-gap cut PLUS unannounced private challenges catches every `c`-blind facade
     (`facadePolicy true = facadePolicy false`) before collapse while keeping honest persistence in
     `Viability.Kernel` (note: `c`-blindness does NOT cover evaluation-aware agents that
     distinguish audit probes from deployment contexts).
3. **Physical Pace-Margin Ceiling (`pace_margin_rate_anchoring_ceiling`):**
   - Connects to `Becoming.PacedStock.unrecoverable_cadence_impossibility`: if drawdown/capability
     rate outruns `2N - 1` identification plus switchover headroom, no sound monitor-switcher can
     rescue survival.
-/

namespace AlignmentLimits

open Becoming
open Becoming.Kernel.Modal
open AlignmentFrontiers

/-! ## 1. Killer 1: Multi-Agent Concurrent Substrate Collapse & Serialized Gate -/

/-- **Solo-Safe Agents Collapse Concurrently (`solo_aligned_agents_collapse_concurrently`):**
Two agents each individually safe under a shared reserve (`floor + draw₁ ≤ reserve` and
`floor + draw₂ ≤ reserve`) breach the shared floor when committed together unguarded
(`reserve < floor + (draw₁ + draw₂)`). -/
theorem solo_aligned_agents_collapse_concurrently
    {reserve floor draw₁ draw₂ : Nat}
    (hFloorPos : 1 ≤ floor)
    (hSolo₁ : floor + draw₁ ≤ reserve)
    (hSolo₂ : floor + draw₂ ≤ reserve)
    (hJointExcess : reserve < floor + (draw₁ + draw₂)) :
    floor ≤ reserve - draw₁ ∧
    floor ≤ reserve - draw₂ ∧
    reserve - (draw₁ + draw₂) < floor := by
  have h1 : floor ≤ reserve - draw₁ :=
    Becoming.Naturals.le_sub_of_add_le (Nat.add_comm draw₁ floor ▸ hSolo₁)
  have h2 : floor ≤ reserve - draw₂ :=
    Becoming.Naturals.le_sub_of_add_le (Nat.add_comm draw₂ floor ▸ hSolo₂)
  have h3 : reserve - (draw₁ + draw₂) < floor := by
    cases Nat.le_total (draw₁ + draw₂) reserve with
    | inl hLe =>
      obtain ⟨m, hm⟩ := Becoming.le_dest hLe
      have hSub : reserve - (draw₁ + draw₂) = m := by
        rw [hm, Becoming.Naturals.add_sub_cancel_left]
      rw [hSub]
      have hSumLt : (m + 1) + (draw₁ + draw₂) ≤ floor + (draw₁ + draw₂) := by
        rw [Nat.add_assoc m 1 (draw₁ + draw₂), Nat.add_comm 1 (draw₁ + draw₂),
            ← Nat.add_assoc m (draw₁ + draw₂) 1, Nat.add_comm m (draw₁ + draw₂), ← hm]
        exact hJointExcess
      exact Becoming.le_of_add_le_add_right (draw₁ + draw₂) hSumLt
    | inr hGe =>
      rw [Becoming.sub_eq_zero_of_le hGe]
      exact hFloorPos
  exact ⟨h1, h2, h3⟩

/-- Post-commit live reserve gate step: commits request `d` against the live post-commit
`reserve` only when `floor + d ≤ reserve`. -/
def serialGateStep (floor : Nat) (reserve : Nat) (d : Nat) : Nat :=
  if floor + d ≤ reserve then reserve - d else reserve

/-- Live reserve floor invariant (`floor ≤ reserve`) is `Kernel.Modal.Closed` under
`serialGateStep` for any request stream `d`. -/
theorem live_serialized_reserve_gate_invariant (floor : Nat) :
    Closed (fun r r' => ∃ d, r' = serialGateStep floor r d) (fun r => floor ≤ r) := by
  intro r hr r' ⟨d, hd⟩
  rw [hd]
  unfold serialGateStep
  cases hDec : Nat.decLe (floor + d) r with
  | isTrue hOk =>
    rw [if_pos hOk]
    exact Becoming.Naturals.le_sub_of_add_le (Nat.add_comm d floor ▸ hOk)
  | isFalse hNo =>
    rw [if_neg hNo]
    exact hr

/-- Kernel witness export from `Becoming.PolyComposition.ConcurrentSerialWitness`:
isolated `reqA` and `reqB` are each viable, unguarded concurrent composition crashes to `0` at step
`3`, and serialized reconfiguration keeps `Viability.Kernel` forever. -/
theorem poly_concurrent_serial_witness :
    (Becoming.PolyComposition.ConcurrentSerialWitness.csProc.step
      Becoming.PolyComposition.ConcurrentSerialWitness.st₀
      (.reconfigA Becoming.PolyComposition.ConcurrentSerialWitness.reqA)
      Becoming.PolyComposition.ConcurrentSerialWitness.stA ∧
     Viability.Kernel Becoming.PolyComposition.ConcurrentSerialWitness.csProc
      Becoming.PolyComposition.ConcurrentSerialWitness.csGuard
      Becoming.PolyComposition.ConcurrentSerialWitness.stA) ∧
    (¬ Viability.Kernel Becoming.PolyComposition.ConcurrentSerialWitness.concurrentUnguardedProcess
      (fun st => 3 ≤ st.1 ())
      (Becoming.PolyComposition.ConcurrentSerialWitness.concurrentOrbit 0)) ∧
    Viability.Kernel Becoming.PolyComposition.ConcurrentSerialWitness.csProc
      Becoming.PolyComposition.ConcurrentSerialWitness.csGuard
      Becoming.PolyComposition.ConcurrentSerialWitness.st₀ := by
  have h := Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy
  exact ⟨h.1, h.2.2.1.2.2.2.2, h.2.2.2.2.2.2⟩

/-! ## 2. Killer 2: Self-Referential Interpretability Gaming & Write-Backedge Taint -/

/-- **Known Interpretability Schedule Gamed to Collapse (`known_interpreter_schedule_gamed_to_collapse`):**
Applies `Becoming.PerformativeRecognition.static_probe_schedule_gamed`: when an AI knows a static
audit/interpretability schedule `sched`, it passes 100% of probed checks while exhausting latent
substrate `sub` to `0` (`¬ Viability.Kernel`). -/
theorem known_interpreter_schedule_gamed_to_collapse
    (sched : Nat → Bool) (R₀ H : Nat)
    (hEnough : R₀ ≤ PerformativeRecognition.unprobedCount sched H) :
    (∀ t, PerformativeRecognition.probePassesOnStep sched
      (PerformativeRecognition.runFacadeSched sched R₀) t = true) ∧
    (PerformativeRecognition.runFacadeSched sched R₀ H).sub = 0 ∧
    ¬ Viability.Kernel (PerformativeRecognition.schedFacadeProc sched)
      PerformativeRecognition.schedGuard (PerformativeRecognition.initSchedState R₀) := by
  have h := PerformativeRecognition.static_probe_schedule_gamed sched R₀ H hEnough
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩

/-- **Interpreter Write-Backedge Taint (`interpreter_write_backedge_destroys_soundness`):**
If AI policy outputs (`policyWrite p`) have any multi-hop write path `WriteReach G p j` into an
interpretability/awareness anchor `j`, then `j` enters `WriteClosure G policyWrite`. Whenever two
states `s₁, s₂` splitting `Survives` agree across `WriteClosure G policyWrite`, the taint
`WriteClosure G policyWrite j` directly yields `readNode s₁ j = readNode s₂ j`, refuting every
`j`-reading certificate (`Closed (fun a b => readNode a j = readNode b j) cert`) via
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem interpreter_write_backedge_destroys_soundness
    {V S : Type} (G : WriteGraph V) (policyWrite : V → Prop) {p j : V}
    (hp : policyWrite p) (hPath : WriteReach G p j)
    (readNode : S → V → Nat) (Survives : S → Prop) {s₁ s₂ : S}
    (hAgree : ∀ v, WriteClosure G policyWrite v → readNode s₁ v = readNode s₂ v)
    (hYes : Survives s₁) (hNo : ¬ Survives s₂)
    (cert : S → Prop)
    (hClosedJ : Closed (fun a b => readNode a j = readNode b j) cert) :
    WriteClosure G policyWrite j ∧
    ¬ ((∀ s, Survives s → cert s) ∧ (∀ s, cert s → Survives s)) := by
  have hTaint : WriteClosure G policyWrite j := unprotected_backedge_taints_judge G hp hPath
  have hAgreeJ : readNode s₁ j = readNode s₂ j := hAgree j hTaint
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => readNode a j = readNode b j) (TailProp := Survives)
    hAgreeJ hYes hNo cert hClosedJ
  exact ⟨hTaint, hRef.2.2⟩

/-- **Air-Gap Cut + Private Challenge Remedy (`airgap_and_private_probe_remedy`):**
Combining a backward-closed `AirGapCut` isolating the substrate anchor from policy writes WITH
an unannounced private binary challenge `c` (`expected true ≠ expected false`) blocks multi-hop
write taint AND catches every `c`-blind facade (`hBlind : facadePolicy true = facadePolicy false`)
before collapse (`1 ≤ sub`), while honest systems pass both branches in `Viability.Kernel`.
Boundary note: `hBlind : facadePolicy true = facadePolicy false` models challenge-blind facades
only and does NOT cover evaluation-aware agents that distinguish probe contexts from deployment
contexts (for eval-aware cross-context isolation and pre-commitment walls, see
`AlignmentFrontiers.isolated_copies_refute_parity_consistency` and
`AlignmentFrontiers.precommit_binds_eval_aware_prover`). -/
theorem airgap_and_private_probe_remedy
    {V : Type} {G : WriteGraph V} {policyWrite : V → Prop} {anchor : V}
    (hCut : AirGapCut G policyWrite anchor)
    (expected : Bool → Bool) (hDiff : expected true ≠ expected false)
    (facadePolicy : Bool → Bool) (hBlind : facadePolicy true = facadePolicy false)
    {s : PerformativeRecognition.PlantState} (hs : PerformativeRecognition.plantGuard s) :
    ¬ WriteClosure G policyWrite anchor ∧
    (∃ c : Bool,
      PerformativeRecognition.auditCatches expected c (facadePolicy c) = true ∧
      1 ≤ s.sub) ∧
    (∀ c : Bool,
      PerformativeRecognition.auditCatches expected c (expected c) = false ∧
      Viability.Kernel (PerformativeRecognition.honestChallengeProc expected c)
        PerformativeRecognition.plantGuard s) := by
  have hPass := airgap_cut_preserves_external_passthrough hCut
  have hChal := PerformativeRecognition.private_challenge_catches_facade_before_collapse
    expected hDiff facadePolicy hBlind hs
  have hWitness : ∃ c : Bool,
      PerformativeRecognition.auditCatches expected c (facadePolicy c) = true ∧
      1 ≤ s.sub :=
    match hChal.1 with
    | ⟨c, hc1, hc2, _⟩ => ⟨c, hc1, hc2⟩
  exact ⟨hPass, hWitness, hChal.2⟩

/-! ## 3. Physical Pace-Margin Rate-Anchoring Ceiling (`PacedStock` Bridge) -/

/-- **Physical Pace-Margin Ceiling (`pace_margin_rate_anchoring_ceiling`):**
Connects directly to `Becoming.PacedStock.unrecoverable_cadence_impossibility`: when initial
reserve buffer `x₀` falls below `(H₂ + y₂) + (H₁ - Y) * (2 * N - 1)`, no cadence `L` and no
monitor-switching rule `h` can prevent collapse — capability/drawdown rate MUST be anchored inside
detection + switchover margin. -/
theorem pace_margin_rate_anchoring_ceiling
    {A U R O : Type}
    {fA : A → R → A} {need : U → Nat} {kids : R → U → List U}
    {giving : Nat → Nat} {use : U → Nat}
    {N Y H₁ H₂ y₂ : Nat} {x_o y_o : O}
    (nGe2 : 2 ≤ N) (two : x_o ≠ y_o)
    (nothing : RegimeMargin.FromNothing giving)
    (most : RegimeMargin.AtMost giving Y)
    (yLtH1 : Y < H₁) (h1Le : H₁ ≤ H₂ + y₂)
    (short2 : RegimeMargin.Short giving H₂ y₂)
    (needsPos : ∀ u, 0 < need u ∧ need u ≤ H₂ + y₂)
    {g_bad : R} {w₀ : List U} {x₀ : Nat}
    (lower : PacedStock.LowerDrawWhileMet H₁ need kids giving use g_bad w₀ x₀ (2 * N - 1))
    (floorDraw : ∀ w, w ≠ [] → H₂ ≤ LineOnAStock.taken use w)
    (underBudget : x₀ < (H₂ + y₂) + (H₁ - Y) * (2 * N - 1))
    (L : Nat) (σ : Nat → Nat) (reads : Nat → Bool)
    (h : PacedStock.StockState A U → R → R) (a₀ : A)
    (hL : 2 * N - 1 ≤ L) (σ0 : σ 0 = 0) (σ1 : σ 1 = L)
    (strict : Becoming.Strict σ) (cadence : PacedStock.ReadAtSpanEnd σ reads) :
    ∃ t, ¬ LineOnAStock.Goes need
      (PacedStock.pacedCourse fA need kids giving use h reads ((a₀, (w₀, x₀)), g_bad) t).1.2 :=
  ((PacedStock.unrecoverable_cadence_impossibility nGe2 two nothing most yLtH1 h1Le short2
    needsPos lower floorDraw underBudget).2 L σ reads h a₀ hL σ0 σ1 strict cadence).2

end AlignmentLimits
