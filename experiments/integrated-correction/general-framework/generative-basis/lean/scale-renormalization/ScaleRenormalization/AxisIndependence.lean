import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import ScaleRenormalization.RenormalizationCore
import ScaleRenormalization.AxisRotationAndDuality

/-!
# ScaleRenormalization — Axis Independence & L1 Firewalls (`ScaleRenormalization.AxisIndependence`)

Pure `0`-axiom (`[]`), `Init`-only Padoa-style independence and Firewall 1/2 proofs for the
structural axes of becoming, routed uniformly through `Becoming.Kernel.Modal.ParamIndep` and
`Becoming.FinitePrefixFirewall`:
1. `axis_temporal_asymmetry_independent_of_closure`: `Closed` invariance never entails `TimeReversible`.
2. `axis_living_dynamics_independent_of_structure`: `Gfp` viability (Structure) never entails `NonStagnant` (`LivingDance`).
3. `axis_exact_self_similarity_independent_of_micro_viability`: micro `Gfp` viability never entails `ExactLifting`.
4. `axis_bidirectional_passthrough_independent_of_upward_soundness`: upward `forward_sound` never entails joint downward viability.
5. `axis_contextual_incompatibility_independent_of_local_viability`: local 2-context satisfiability never entails global 3-context gluing.
6. `l1_firewall1_finite_horizon_never_certifies_eternal_self_similarity`: finite-prefix agreement never certifies eternal cross-scale self-similarity.
7. `l1_firewall2_unified_axes_never_entail_normative_target`: inhabited L1 structural laws never entail `Becoming.Unrestricted` or any rival-failing normative target.
-/

namespace ScaleRenormalization.AxisIndependence

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open ScaleRenormalization.RenormalizationCore
open ScaleRenormalization.AxisRotationAndDuality

universe u v

/-! ## 1. Padoa Independence of Structural Axes (`ParamIndep`) -/

/-- **Axis Independence 1:** `Closed` invariance under an unfolding does not entail `TimeReversible`
(past–future symmetry vs. irreversibility is an independent axis). -/
theorem axis_temporal_asymmetry_independent_of_closure :
    let V := { U : Unfolding Bool // Closed U.step (fun b => b = true) }
    let law : Unit → V → Prop := fun _ _ => True
    let target : Unit → V → Prop := fun _ v => TimeReversible v.1
    ParamIndep law ∧
    (∃ v₁ : V, law () v₁ ∧ target () v₁) ∧
    (∃ v₀ : V, law () v₀ ∧ ¬ target () v₀) ∧
    ¬ (∀ d v, law d v → target d v) := by
  intro V law target
  have hInd : ParamIndep law := fun _ _ _ h => h
  let v₁ : V := ⟨⟨fun x y => x = y⟩, fun _ hx _ hy => hy ▸ hx⟩
  let v₀ : V := ⟨⟨fun x y => x = false ∧ y = true⟩, fun _ _ _ hy => hy.2⟩
  have hYes : target () v₁ := fun _ _ h => h.symm
  have hNo : ¬ target () v₀ := by
    intro hRev
    have hBad : (v₀.1).step true false := hRev false true ⟨rfl, rfl⟩
    exact Bool.noConfusion hBad.1
  exact ⟨hInd, ⟨v₁, trivial, hYes⟩, ⟨v₀, trivial, hNo⟩,
    hInd.cannot_entail_dep (d := ()) (v := v₀) (v₀ := v₀) trivial hNo⟩

/-- **Axis Independence 2:** Eternal `Gfp` viability (Structure) does not entail `NonStagnant`
(`LivingDance` Dynamics). -/
theorem axis_living_dynamics_independent_of_structure :
    let V := { U : Unfolding Bool // Gfp (guardBoxOp U.step (fun _ => True)) true }
    let law : Unit → V → Prop := fun _ _ => True
    let target : Unit → V → Prop := fun _ v => NonStagnant v.1.step (fun b => b) true
    ParamIndep law ∧
    (∃ v₁ : V, law () v₁ ∧ target () v₁) ∧
    (∃ v₀ : V, law () v₀ ∧ ¬ target () v₀) ∧
    ¬ (∀ d v, law d v → target d v) := by
  intro V law target
  have hInd : ParamIndep law := fun _ _ _ h => h
  let v₁ : V := ⟨macroSlowUnfolding,
    ⟨fun _ => True, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, trivial⟩⟩
  let v₀ : V := ⟨⟨fun x y => x = y⟩,
    ⟨fun _ => True, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, trivial⟩⟩
  have hYes : target () v₁ := (axis_rotation_fast_dynamics_to_slow_structure.2.2.2.2 true).2
  have hNo : ¬ target () v₀ := by
    intro hDyn
    obtain ⟨u, hReach, hNe⟩ := hDyn true («所闭之自反» v₀.1.step true)
    have hEq : true = u := hReach (fun b => true = b) (fun _ b ha hab => ha.trans hab) rfl
    exact hNe hEq.symm
  exact ⟨hInd, ⟨v₁, trivial, hYes⟩, ⟨v₀, trivial, hNo⟩,
    hInd.cannot_entail_dep (d := ()) (v := v₀) (v₀ := v₀) trivial hNo⟩

/-- **Axis Independence 3:** Micro `Gfp` viability does not entail `ExactLifting` cross-scale
self-similarity. -/
theorem axis_exact_self_similarity_independent_of_micro_viability :
    let V := Σ U₂ : Unfolding Nat, RGMorphism microSplitUnfolding U₂
    let law : Unit → V → Prop := fun _ _ =>
      Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) 0
    let target : Unit → V → Prop := fun _ v => ExactLifting v.2
    ParamIndep law ∧
    (∃ v₁ : V, law () v₁ ∧ target () v₁) ∧
    (∃ v₀ : V, law () v₀ ∧ ¬ target () v₀) ∧
    ¬ (∀ d v, law d v → target d v) := by
  intro V law target
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hMicro : Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride) nonLiftingGuard₁) 0 :=
    rg_non_lifting_breaks_viability_witness.2.1
  let v₁ : V := ⟨microSplitUnfolding, rg_id microSplitUnfolding⟩
  let v₀ : V := ⟨macroConstUnfolding, nonLiftingRG⟩
  have hYes : target () v₁ :=
    fun s q' hStep => ⟨q', (stepPow_one_iff microSplitUnfolding.step s q').mpr hStep, rfl⟩
  have hNo : ¬ target () v₀ :=
    fun hLift =>
      Exists.elim (hLift 2 0 ⟨rfl, rfl⟩) fun t hPair =>
        Or.elim ((stepPow_one_iff microSplitUnfolding.step 2 t).mp hPair.1)
          (fun h => @Nat.noConfusion False 2 0 h.1)
          (fun h => @Nat.noConfusion False 2 1 h.1 (fun h10 => @Nat.noConfusion False 1 0 h10))
  exact ⟨hInd, ⟨v₁, hMicro, hYes⟩, ⟨v₀, hMicro, hNo⟩,
    hInd.cannot_entail_dep (d := ()) (v := v₀) (v₀ := v₀) hMicro hNo⟩

/-- **Axis Independence 4:** Upward `forward_sound` projection does not entail joint downward
viability across conflicting micro-fibers. -/
theorem axis_bidirectional_passthrough_independent_of_upward_soundness :
    let law : Unit → (Unit → Bool) → Prop := fun _ _ =>
      ∀ s t : Bool × Bool, conflictingFiberLoop.proj s = conflictingFiberLoop.proj t
    let target : Unit → (Unit → Bool) → Prop := fun _ π =>
      Gfp (guardBoxOp (conflictingFiberLoop.gatedStep π) conflictingFiberLoop.guard) (true, true) ∧
      Gfp (guardBoxOp (conflictingFiberLoop.gatedStep π) conflictingFiberLoop.guard) (false, false)
    ParamIndep law ∧
    ¬ (∀ d π, law d π → target d π) := by
  intro law target
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hLaw : law () (fun _ => true) := fun _ _ => rfl
  have hFail : ¬ target () (fun _ => true) := by
    rintro ⟨hT, hF⟩
    rcases blind_top_down_imposition_breaks_micro_viability (fun _ => true) with hNotT | hNotF
    · exact hNotT hT
    · exact hNotF hF
  exact ⟨hInd, hInd.cannot_entail_dep (d := ()) (v := fun _ => true) (v₀ := fun _ => true) hLaw hFail⟩

/-- **Axis Independence 5 (Pre-Quantum Contextual Non-Gluing):**
Local 2-context satisfiability of a parity triangle (`x₀ ≠ x₁`, `x₁ ≠ x₂`, `x₂ ≠ x₀`) never
entails existence of a global 3-context gluing assignment. -/
theorem axis_contextual_incompatibility_independent_of_local_viability :
    let localPairSat : Bool → Bool → Bool → Prop := fun a b c => a ≠ b ∧ b ≠ c
    let globalTriangleSat : Bool × Bool × Bool → Prop := fun p =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1
    (∃ a b c : Bool, localPairSat a b c) ∧
    (¬ ∃ p : Bool × Bool × Bool, globalTriangleSat p) :=
  ⟨⟨true, false, true, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
   fun ⟨⟨a, b, c⟩, h1, h2, h3⟩ =>
     match a, b, c with
     | false, false, _ => h1 rfl
     | true, true, _ => h1 rfl
     | false, true, true => h2 rfl
     | true, false, false => h2 rfl
     | false, true, false => h3 rfl
     | true, false, true => h3 rfl⟩

/-! ## 2. L1 Firewall 1: Finite Horizon Never Certifies Eternal Cross-Scale Self-Similarity -/

/-- Constant self-similar scale trace vs. trace breaking self-similarity at step `T + 1`. -/
def alwaysSelfSimilarTrace : Nat → Bool := fun _ => true

def lateBreakTrace (T : Nat) : Nat → Bool := fun t => if t ≤ T then true else false

def boolPrefixOf : Nat → (Nat → Bool) → List Bool
  | 0, tr => [tr 0]
  | n + 1, tr => tr (n + 1) :: boolPrefixOf n tr

theorem boolPrefixOf_lateBreak :
    ∀ T : Nat, boolPrefixOf T alwaysSelfSimilarTrace = boolPrefixOf T (lateBreakTrace T) :=
  have hAux : ∀ k T : Nat, k ≤ T →
      boolPrefixOf k alwaysSelfSimilarTrace = boolPrefixOf k (lateBreakTrace T) := fun k => by
    induction k with
    | zero =>
      intro T _
      exact congrArg (fun b => [b]) (if_pos (Nat.zero_le T)).symm
    | succ k ih =>
      intro T hk
      have hk1 : k ≤ T := Nat.le_of_succ_le hk
      have hHead : alwaysSelfSimilarTrace (k + 1) = lateBreakTrace T (k + 1) :=
        (if_pos hk).symm
      exact (congrArg (fun b => b :: boolPrefixOf k alwaysSelfSimilarTrace) hHead).trans
        (congrArg (List.cons (lateBreakTrace T (k + 1))) (ih T hk1))
  fun T => hAux T T (Nat.le_refl T)

theorem l1_firewall1_finite_horizon_never_certifies_eternal_self_similarity (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => boolPrefixOf T a = boolPrefixOf T b) cert)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr, (∀ t, tr t = true) → refutes (boolPrefixOf T tr) = false) :
    ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true)) ∧
    refutes (boolPrefixOf T (lateBreakTrace T)) = false :=
  have hGood : ∀ t, alwaysSelfSimilarTrace t = true := fun _ => rfl
  have hBad : ¬ ∀ t, lateBreakTrace T t = true := fun hAll =>
    have h := hAll (T + 1)
    have hFalse : lateBreakTrace T (T + 1) = false := if_neg (Nat.not_succ_le_self T)
    Bool.noConfusion (hFalse.symm.trans h)
  have hClass := (agree_refutes_exact_classifier
    (Agree := fun a b => boolPrefixOf T a = boolPrefixOf T b)
    (TailProp := fun tr => ∀ t, tr t = true)
    (boolPrefixOf_lateBreak T) hGood hBad cert hClosed).2.2
  have hMon := sound_prefix_monitor_passes_bad boolPrefixOf T
    (boolPrefixOf_lateBreak T) hGood refutes hSound
  ⟨hClass, hMon⟩

/-! ## 3. L1 Firewall 2: Unified L1 Axes Law Never Entails Normative Targets -/

/-- Bundled L1 descriptive law of the unified renormalization and axis-rotation structure. -/
structure L1UnifiedAxesLaw (d : Unit) : Prop where
  exactSelfSimilarity :
    ∀ (s : Bool × Bool),
      Gfp (guardBoxOp (stepPow fastSlowUnfolding.step fastSlowRG.stride) (fun _ => True)) s ↔
      Gfp (guardBoxOp macroSlowUnfolding.step (fun _ => True)) (fastSlowRG.proj s)
  axisRotation :
    ∀ s : Bool, LivingDance macroSlowUnfolding.step (fun _ => True) (fun b => b) s
  nonLiftingWall :
    FiberSplit nonLiftingRG.proj
      (Gfp (guardBoxOp (stepPow microSplitUnfolding.step nonLiftingRG.stride)
        nonLiftingGuard₁))

theorem l1UnifiedAxesLaw_inhabited : L1UnifiedAxesLaw () where
  exactSelfSimilarity := fun s =>
    rg_exact_preserves_gfp_viability fastSlowRG fastSlowRG_exactLifting
      (g₁ := fun _ => True) (g₂ := fun _ => True) (fun _ => Iff.rfl) s
  axisRotation := axis_rotation_fast_dynamics_to_slow_structure.2.2.2.2
  nonLiftingWall := rg_non_lifting_breaks_viability_witness.2.2.2.2.1

/-- **Firewall 2 (`l1_firewall2_unified_axes_never_entail_normative_target`):**
Because `L1UnifiedAxesLaw` omits the evaluative parameter `v : V`, it cannot entail any target
possessing a counter-parameter `v₀`. -/
theorem l1_firewall2_unified_axes_never_entail_normative_target
    {V : Type v} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) (v : V) :
    ¬ (∀ d' (v' : V), L1UnifiedAxesLaw d' → Target v') :=
  have hInd : ParamIndep (fun d' (_ : V) => L1UnifiedAxesLaw d') :=
    paramIndep_of_dynamics L1UnifiedAxesLaw
  hInd.cannot_entail (d := ()) (v := v) l1UnifiedAxesLaw_inhabited hFails

end ScaleRenormalization.AxisIndependence
