import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.World
import Becoming.Testing
import Becoming.Selection
import Becoming.SelectionGap
import Becoming.Observation
import Becoming.Counterfactual
import ExchangeLawRepresentation.LocalExchangeCharacterization
import ExchangeLawRepresentation.RepresentationObstructionWalls
import ExchangeLawRepresentation.GeneralizedUnfoldingSpine
import ExchangeLawRepresentation.GrammarLiftingBoundary

/-!
# Causal-Cone Selection & Counterfactual Invariance Barrier (`CausalConeSelectionBarrier`)

Lifts coupling-blindness and counterfactual invariance (`unselected_beyond_coupling`,
`unexcluded_beyond_coupling`, `apart_only_downstream`, `act_courses_unselected`) directly onto
`RelationalUnfolding.edge` causal cones via `Becoming.Kernel.Modal.Closed`, proving they hold
**free of `Nat` time and finite `present`**:

1. **Modal Causal-Cone Nucleus (`CausalCone`, `ConeAgree`, `ConeExcludes`):**
   - `CausalCone U a b := relClosure U.edge a b` captures directed reachability along `U.edge`.
   - Proves `causalCone_backward_closed` and `causalCone_forward_closed` directly from
     `Kernel.Modal.relClosure`.
   - Lifts all four laws onto arbitrary `RelationalUnfolding` causal cones via `Kernel.Modal.Closed`
     and `Kernel.Modal.gfp_step_viability` (free of `Nat` time and finite `List` `present`):
     * `cone_unselected_beyond_coupling`
     * `cone_unexcluded_beyond_coupling`
     * `cone_apart_only_downstream`
     * `cone_act_courses_unselected`
2. **`Becoming` Coupling-Web Bridge:**
   - Embeds `(W : Web F C, L : Flow F C, obs)` into `ofCouplingWeb` and proves
     `withinCoupling_iff_causalCone`, recovering `Flow.unselected_beyond_coupling`,
     `Flow.unexcluded_beyond_coupling`, `apart_only_downstream`, and `act_courses_unselected` as the
     `Nat`-step, finite-`present` specializations.
3. **Instantiations Across Obstruction Walls 1, 2, 4, and 5:**
   - Wall 1 (`wall1_inf_simultaneous_cone_blindness`): infinite simultaneous participants
     beyond the observer's causal cone, defeating finite `present`.
   - Wall 2 (`wall2_indefinite_switch_cone_invariance`): control-routed causal cones in the
     operational switch (`switchOutcome`), free of fixed global causal order.
   - Wall 4 (`wall4_dense_dyadic_cone_blindness`): dense `dyadicOrderedScale` perturbations
     beyond the observed cone, with no `Nat` level embedding.
   - Wall 5 (`wall5_specker_contextual_cone_invariance`): Specker-triangle context-local cones
     invariant under flips of the unobserved third variable, with no global section.
4. **Dual Boundaries (`验 ⊭` and `独 ⊭`):**
   - `causal_cone_prefix_noncertification` (`FinitePrefixFirewall.agree_refutes_exact_classifier`) and
     `causal_cone_dynamics_cannot_entail_normative` (`EvaluativeIndependence.Independent.cannot_entail`).
-/

namespace ExchangeLawRepresentation.CausalConeSelectionBarrier

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open ExchangeLawRepresentation.LocalExchangeCharacterization
open ExchangeLawRepresentation.RepresentationObstructionWalls
open ExchangeLawRepresentation.GeneralizedUnfoldingSpine
open ExchangeLawRepresentation.GrammarLiftingBoundary

universe u v w

/-! ## 1. `RelationalUnfolding.edge` Causal Cones & `Kernel.Modal.Closed` Invariance -/

/-- Directed causal cone along `U.edge`: `b` is reachable from `a` through `U.edge`-closed
invariants (`Kernel.Modal.relClosure U.edge a b`), free of `Nat` time and finite `present`. -/
def CausalCone (U : RelationalUnfolding.{u, v}) (a b : U.Carrier) : Prop :=
  relClosure U.edge a b

/-- Agreement of two site-indexed valuations across a cone region `Cone : U.Carrier → Prop`. -/
def ConeAgree (U : RelationalUnfolding.{u, v}) (Cone : U.Carrier → Prop)
    {Val : Type w} (v₁ v₂ : U.Carrier → Val) : Prop :=
  ∀ x, Cone x → v₁ x = v₂ x

/-- Cone-exclusion: no valuation satisfying `claim` agrees with `v` on `Cone`. -/
def ConeExcludes (U : RelationalUnfolding.{u, v}) (Cone : U.Carrier → Prop)
    {Val : Type w} (claim : (U.Carrier → Val) → Prop) (v : U.Carrier → Val) : Prop :=
  ∀ v', claim v' → ¬ ConeAgree U Cone v v'

/-- Backward causal cone of `g` is closed under stepping back along `U.edge`. -/
theorem causalCone_backward_closed (U : RelationalUnfolding.{u, v}) {x y g : U.Carrier}
    (hEdge : U.edge x y) (hIn : CausalCone U y g) : CausalCone U x g :=
  relClosure_trans (relClosure_step hEdge) hIn

/-- Complement of forward causal cone of `c` is closed under stepping back along `U.edge`. -/
theorem causalCone_forward_closed (U : RelationalUnfolding.{u, v}) {c x y : U.Carrier}
    (hEdge : U.edge x y) (hOff : ¬ CausalCone U c y) : ¬ CausalCone U c x :=
  fun hIn => hOff (relClosure_trans hIn (relClosure_step hEdge))

/-- Every bidirectional selection respecting `ConeAgree U Cone` is `Kernel.Modal.Closed` under
`ConeAgree U Cone` and its converse (`FinitePrefixFirewall.through_closed`). -/
theorem cone_selects_iff_closed (U : RelationalUnfolding.{u, v}) (Cone : U.Carrier → Prop)
    {Val : Type w} (select : (U.Carrier → Val) → Prop)
    (hThrough : ∀ v₁ v₂, ConeAgree U Cone v₁ v₂ → (select v₁ ↔ select v₂)) :
    Closed (ConeAgree U Cone) select ∧ Closed (fun a b => ConeAgree U Cone b a) select :=
  through_closed hThrough

/-- Cone-local joint update condition: each `y ∈ Cone` evolves by reading only `U.edge`-predecessors
`{x | U.edge x y}`, while any difference between two laws (`act` / `part`) stays outside `Cone`. -/
def ConeLocalJointStep (U : RelationalUnfolding.{u, v}) (Cone : U.Carrier → Prop)
    {Val : Type w} (step₁ step₂ : (U.Carrier → Val) → (U.Carrier → Val) → Prop) : Prop :=
  ∀ v₁ v₂ v₁' v₂', ConeAgree U Cone v₁ v₂ → step₁ v₁ v₁' → step₂ v₂ v₂' →
    ConeAgree U Cone v₁' v₂'

/-- Joint unlabeled transition pairing `step₁` and `step₂` on `(U.Carrier → Val) × (U.Carrier → Val)`. -/
def coneJointRel {U : RelationalUnfolding.{u, v}} {Val : Type w}
    (step₁ step₂ : (U.Carrier → Val) → (U.Carrier → Val) → Prop) :
    ((U.Carrier → Val) × (U.Carrier → Val)) → ((U.Carrier → Val) × (U.Carrier → Val)) → Prop :=
  fun p q => step₁ p.1 q.1 ∧ step₂ p.2 q.2

/-- Joint `Generative.Process` for cone-local counterfactual evolutions (free of `Nat` time and
finite `present`). -/
def coneJointProcess {U : RelationalUnfolding.{u, v}} {Val : Type w}
    (step₁ step₂ : (U.Carrier → Val) → (U.Carrier → Val) → Prop) :
    Process ((U.Carrier → Val) × (U.Carrier → Val)) Unit :=
  ⟨fun p _ q => coneJointRel step₁ step₂ p q⟩

/-- Constructing `ConeLocalJointStep` for any pair of deterministic cone-local updates whose
differing part `part` stays strictly outside a backward-closed causal cone `Cone`. -/
theorem coneLocalJointStep_of_beyond_cone (U : RelationalUnfolding.{u, v})
    (Cone : U.Carrier → Prop) {Val : Type w}
    (hBack : ∀ x y, U.edge x y → Cone y → Cone x)
    (part : U.Carrier → Bool) (hBeyond : ∀ h, part h = true → ¬ Cone h)
    (upd₁ upd₂ : (U.Carrier → Val) → U.Carrier → Val)
    (hLocal : ∀ y v₁ v₂, part y = false →
      (∀ x, U.edge x y → v₁ x = v₂ x) → upd₁ v₁ y = upd₂ v₂ y) :
    ConeLocalJointStep U Cone (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v) := by
  intro v₁ v₂ v₁' v₂' hAgree h₁ h₂ y hy
  subst h₁
  subst h₂
  have hPartFalse : part y = false := by
    cases hP : part y
    · rfl
    · exact absurd hy (hBeyond y hP)
  exact hLocal y v₁ v₂ hPartFalse fun x hEdge => hAgree x (hBack x y hEdge hy)

/-- **`Kernel.Modal.Closed` & `Modal.Gfp` Viability of `ConeAgree` (`cone_agree_modal_closed`):**
Any cone-local joint step preserves `ConeAgree U Cone` as a `Modal.Closed` invariant and certifies
eternal `Modal.Gfp` agreement along all `Generative.Trace` runs. -/
theorem cone_agree_modal_closed (U : RelationalUnfolding.{u, v}) (Cone : U.Carrier → Prop)
    {Val : Type w} {step₁ step₂ : (U.Carrier → Val) → (U.Carrier → Val) → Prop}
    (hLocal : ConeLocalJointStep U Cone step₁ step₂)
    {v₁ v₂ : U.Carrier → Val} (hInit : ConeAgree U Cone v₁ v₂) :
    Closed (coneJointRel step₁ step₂) (fun p => ConeAgree U Cone p.1 p.2) ∧
    Gfp (guardBoxOp (procStepRel (coneJointProcess step₁ step₂))
      (fun p => ConeAgree U Cone p.1 p.2)) (v₁, v₂) := by
  have hClosed : Closed (coneJointRel step₁ step₂) (fun p => ConeAgree U Cone p.1 p.2) :=
    fun p hp q ⟨h1, h2⟩ => hLocal p.1 p.2 q.1 q.2 hp h1 h2
  have hPost : PostFixed (guardBoxOp (procStepRel (coneJointProcess step₁ step₂))
      (fun p => ConeAgree U Cone p.1 p.2)) (fun p => ConeAgree U Cone p.1 p.2) :=
    (postFixed_guardBoxOp_iff _ _ _).mpr ⟨fun _ hp => hp, fun p hp q ⟨_, hStep⟩ => hClosed p hp q hStep⟩
  exact ⟨hClosed, gfp_greatest hPost (v₁, v₂) hInit⟩

/-- **Causal-Cone Lift of `unselected_beyond_coupling` (`cone_unselected_beyond_coupling`):**
Free of `Nat` time and finite `present`: for any target site `g : U.Carrier`, whenever a part
acts only outside `g`'s backward causal cone `{x | CausalCone U x g}` and updates read only
`U.edge`-predecessors, every `ConeAgree`-closed selection selects every reachable counterfactual
pair alike. -/
theorem cone_unselected_beyond_coupling (U : RelationalUnfolding.{u, v}) (g : U.Carrier)
    {Val : Type w} (part : U.Carrier → Bool)
    (hBeyond : ∀ h, part h = true → ¬ CausalCone U h g)
    (upd₁ upd₂ : (U.Carrier → Val) → U.Carrier → Val)
    (hLocal : ∀ y v₁ v₂, part y = false →
      (∀ x, U.edge x y → v₁ x = v₂ x) → upd₁ v₁ y = upd₂ v₂ y)
    {v₁ v₂ : U.Carrier → Val}
    (hInit : ConeAgree U (fun x => CausalCone U x g) v₁ v₂)
    {v₁' v₂' : U.Carrier → Val} {us : List Unit}
    (hTr : Trace (coneJointProcess (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v))
      (v₁, v₂) us (v₁', v₂'))
    {select : (U.Carrier → Val) → Prop}
    (hSelect : Closed (ConeAgree U (fun x => CausalCone U x g)) select) :
    select v₁' ↔ select v₂' := by
  have hConeLocal := coneLocalJointStep_of_beyond_cone U (fun x => CausalCone U x g)
    (fun _ _ hEdge hIn => causalCone_backward_closed U hEdge hIn) part hBeyond upd₁ upd₂ hLocal
  have hGfp := (cone_agree_modal_closed U (fun x => CausalCone U x g) hConeLocal hInit).2
  have hReach : ConeAgree U (fun x => CausalCone U x g) v₁' v₂' :=
    (gfp_step_viability (coneJointProcess (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v))
      (fun p => ConeAgree U (fun x => CausalCone U x g) p.1 p.2) (v₁, v₂)).mp hGfp
      (v₁', v₂') ⟨us, hTr⟩
  exact ⟨fun h1 => hSelect v₁' h1 v₂' hReach,
         fun h2 => hSelect v₂' h2 v₁' (fun x hx => (hReach x hx).symm)⟩

/-- **Causal-Cone Lift of `unexcluded_beyond_coupling` (`cone_unexcluded_beyond_coupling`):**
Free of `Nat` time and finite `present`: no claim satisfied by a reachable beyond-cone
counterfactual `v₂'` is excluded on `g`'s backward causal cone at `v₁'`. -/
theorem cone_unexcluded_beyond_coupling (U : RelationalUnfolding.{u, v}) (g : U.Carrier)
    {Val : Type w} (part : U.Carrier → Bool)
    (hBeyond : ∀ h, part h = true → ¬ CausalCone U h g)
    (upd₁ upd₂ : (U.Carrier → Val) → U.Carrier → Val)
    (hLocal : ∀ y v₁ v₂, part y = false →
      (∀ x, U.edge x y → v₁ x = v₂ x) → upd₁ v₁ y = upd₂ v₂ y)
    {v₁ v₂ : U.Carrier → Val}
    (hInit : ConeAgree U (fun x => CausalCone U x g) v₁ v₂)
    {v₁' v₂' : U.Carrier → Val} {us : List Unit}
    (hTr : Trace (coneJointProcess (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v))
      (v₁, v₂) us (v₁', v₂'))
    {claim : (U.Carrier → Val) → Prop} (hMeets : claim v₂') :
    ¬ ConeExcludes U (fun x => CausalCone U x g) claim v₁' := by
  have hConeLocal := coneLocalJointStep_of_beyond_cone U (fun x => CausalCone U x g)
    (fun _ _ hEdge hIn => causalCone_backward_closed U hEdge hIn) part hBeyond upd₁ upd₂ hLocal
  have hGfp := (cone_agree_modal_closed U (fun x => CausalCone U x g) hConeLocal hInit).2
  have hReach : ConeAgree U (fun x => CausalCone U x g) v₁' v₂' :=
    (gfp_step_viability (coneJointProcess (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v))
      (fun p => ConeAgree U (fun x => CausalCone U x g) p.1 p.2) (v₁, v₂)).mp hGfp
      (v₁', v₂') ⟨us, hTr⟩
  exact fun hExcl => hExcl v₂' hMeets hReach

/-- **Causal-Cone Lift of `apart_only_downstream` (`cone_apart_only_downstream`):**
Free of `Nat` time and finite `present`: two valuations initially differing only at `c : U.Carrier`
and evolving via `U.edge`-local updates stay identical at EVERY site `e` outside `c`'s forward
causal cone (`¬ CausalCone U c e`) along any finite trace. -/
theorem cone_apart_only_downstream (U : RelationalUnfolding.{u, v}) (c : U.Carrier)
    {Val : Type w} (upd₁ upd₂ : (U.Carrier → Val) → U.Carrier → Val)
    (hLocal : ∀ y v₁ v₂, ¬ CausalCone U c y →
      (∀ x, U.edge x y → v₁ x = v₂ x) → upd₁ v₁ y = upd₂ v₂ y)
    {v₁ v₂ : U.Carrier → Val} (hOthers : ∀ e, e ≠ c → v₁ e = v₂ e)
    {v₁' v₂' : U.Carrier → Val} {us : List Unit}
    (hTr : Trace (coneJointProcess (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v))
      (v₁, v₂) us (v₁', v₂')) :
    ConeAgree U (fun e => ¬ CausalCone U c e) v₁' v₂' := by
  have hInit : ConeAgree U (fun e => ¬ CausalCone U c e) v₁ v₂ :=
    fun e hOff => hOthers e (fun hEq => hOff (Eq.subst hEq.symm (relClosure_refl U.edge c)))
  have hConeLocal : ConeLocalJointStep U (fun e => ¬ CausalCone U c e)
      (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v) := by
    intro a b a' b' hAgree ha hb y hy
    subst ha
    subst hb
    exact hLocal y a b hy fun x hEdge => hAgree x (causalCone_forward_closed U hEdge hy)
  have hGfp := (cone_agree_modal_closed U (fun e => ¬ CausalCone U c e) hConeLocal hInit).2
  exact (gfp_step_viability (coneJointProcess (fun v v' => v' = upd₁ v) (fun v v' => v' = upd₂ v))
    (fun p => ConeAgree U (fun e => ¬ CausalCone U c e) p.1 p.2) (v₁, v₂)).mp hGfp
    (v₁', v₂') ⟨us, hTr⟩

/-- **Causal-Cone Lift of `act_courses_unselected` (`cone_act_courses_unselected`):**
Free of `Nat` time and finite `present`: two counterfactual act rules `act₁, act₂` on `part`
that agree on every site inside `g`'s backward causal cone against a shared cone-local rest rule
`law` induce indistinguishable valuations across `g`'s causal cone under every `ConeAgree`-closed
selection. -/
theorem cone_act_courses_unselected (U : RelationalUnfolding.{u, v}) (g : U.Carrier)
    {Val : Type w} (part : U.Carrier → Bool)
    (law act₁ act₂ : (U.Carrier → Val) → U.Carrier → Val)
    (hLaw : ∀ y v₁ v₂, part y = false →
      (∀ x, U.edge x y → v₁ x = v₂ x) → law v₁ y = law v₂ y)
    (hAct : ∀ y v₁ v₂, part y = true → CausalCone U y g →
      (∀ x, U.edge x y → v₁ x = v₂ x) → act₁ v₁ y = act₂ v₂ y)
    {v₁ v₂ : U.Carrier → Val}
    (hInit : ConeAgree U (fun x => CausalCone U x g) v₁ v₂)
    {v₁' v₂' : U.Carrier → Val} {us : List Unit}
    (hTr : Trace
      (coneJointProcess
        (fun v v' => v' = fun y => bif part y then act₁ v y else law v y)
        (fun v v' => v' = fun y => bif part y then act₂ v y else law v y))
      (v₁, v₂) us (v₁', v₂'))
    {select : (U.Carrier → Val) → Prop}
    (hSelect : Closed (ConeAgree U (fun x => CausalCone U x g)) select) :
    select v₁' ↔ select v₂' := by
  have hConeLocal : ConeLocalJointStep U (fun x => CausalCone U x g)
      (fun v v' => v' = fun y => bif part y then act₁ v y else law v y)
      (fun v v' => v' = fun y => bif part y then act₂ v y else law v y) := by
    intro a b a' b' hAgree ha hb y hy
    subst ha
    subst hb
    have hPred : ∀ x, U.edge x y → a x = b x := fun x hEdge =>
      hAgree x (causalCone_backward_closed U hEdge hy)
    cases hP : part y
    · dsimp only
      rw [hP]
      exact hLaw y a b hP hPred
    · dsimp only
      rw [hP]
      exact hAct y a b hP hy hPred
  have hGfp := (cone_agree_modal_closed U (fun x => CausalCone U x g) hConeLocal hInit).2
  have hReach : ConeAgree U (fun x => CausalCone U x g) v₁' v₂' :=
    (gfp_step_viability _ (fun p => ConeAgree U (fun x => CausalCone U x g) p.1 p.2)
      (v₁, v₂)).mp hGfp (v₁', v₂') ⟨us, hTr⟩
  exact ⟨fun h1 => hSelect v₁' h1 v₂' hReach,
         fun h2 => hSelect v₂' h2 v₁' (fun x hx => (hReach x hx).symm)⟩

/-! ## 2. Bridge to `Becoming`'s Coupling Closure (`WithinCoupling` & `ExchangeLaw`) -/

/-- Embed any `(W : Web F C, L : Flow F C, obs)` coupling graph into `RelationalUnfolding`. -/
def ofCouplingWeb {F C : Type} (W : Web F C) (L : Flow F C) (obs : F → C → Prop) :
    RelationalUnfolding.{0, 0} where
  Carrier := F
  edge g h := L.CoupledFrom W obs g h
  Summary := F
  obs g := g

/-- `Flow.WithinCoupling` is extensionally identical to `CausalCone (ofCouplingWeb W L obs)`. -/
theorem withinCoupling_iff_causalCone {F C : Type} (W : Web F C) (L : Flow F C)
    (obs : F → C → Prop) (f g : F) :
    L.WithinCoupling W obs f g ↔ CausalCone (ofCouplingWeb W L obs) f g :=
  ⟨fun hWithin =>
     WithinClosureOf.least (WithinClosureOf.of_member rfl hWithin)
       (CausalCone (ofCouplingWeb W L obs) f)
       (fun _ _ hIn hEdge => relClosure_trans hIn (relClosure_step hEdge))
       (fun _ hEq => hEq ▸ relClosure_refl (ofCouplingWeb W L obs).edge f),
   fun hCone =>
     hCone (L.WithinCoupling W obs f)
       (fun _ hIn _ hEdge => hIn.trans (WithinClosure.of_rel hEdge))
       (WithinClosure.refl f)⟩

/-- `Becoming` `Nat`-time, finite-`present` coupling-blindness specialization packaged over
`ofCouplingWeb` causal cones (`Flow.unselected_beyond_coupling` and
`Flow.unexcluded_beyond_coupling`). -/
theorem flow_cone_unselected_and_unexcluded {F C : Type} {L : Flow F C} {W : Web F C}
    {obs : F → C → Prop} {part : F → Bool} {l : Nat → C → Nat}
    (without : L.WithheldLevels part W l) {f : F}
    (balanced : ∀ t g c, CausalCone (ofCouplingWeb W L obs) f g → W.CoupledInto obs g c →
      L.BalancesOn W [c] t)
    (beyond : ∀ h, part h = true → ¬ CausalCone (ofCouplingWeb W L obs) f h)
    {g : F} (within : CausalCone (ofCouplingWeb W L obs) f g) {t : Nat}
    {select claim : (Nat → C → Nat) → Prop}
    (through : W.SelectsThrough obs g t select) (meets : claim l) :
    (select W.level ↔ select l) ∧ ¬ W.Excludes obs claim g W.level t :=
  ⟨Flow.unselected_beyond_coupling without
      (fun t g' c hW => balanced t g' c ((withinCoupling_iff_causalCone W L obs f g').mp hW))
      (fun h hp hW => beyond h hp ((withinCoupling_iff_causalCone W L obs f h).mp hW))
      ((withinCoupling_iff_causalCone W L obs f g).mpr within) through,
   Flow.unexcluded_beyond_coupling without
      (fun t g' c hW => balanced t g' c ((withinCoupling_iff_causalCone W L obs f g').mp hW))
      (fun h hp hW => beyond h hp ((withinCoupling_iff_causalCone W L obs f h).mp hW))
      meets t g ((withinCoupling_iff_causalCone W L obs f g).mpr within)⟩

/-! ## 3. Concrete Instantiations Across Walls 1, 2, 4, and 5 -/

/-- Wall 1 unfolding: `none` is the observer; `some 0` couples into `none`, while infinitely many
simultaneous participants `some (n + 1)` act outside `none`'s causal cone. -/
def wall1Unfolding : RelationalUnfolding.{0, 0} where
  Carrier := Option Nat
  edge x y := x = some 0 ∧ y = none
  Summary := Nat
  obs _ := 0

def optionIsNone : Option Nat → Bool
  | none => true
  | some _ => false

theorem option_some_ne_none {n : Nat} : some n ≠ none :=
  fun h => Bool.noConfusion (congrArg optionIsNone h)

def optionIsZero : Option Nat → Bool
  | none => false
  | some 0 => true
  | some (_ + 1) => false

theorem option_some_succ_ne_zero {m : Nat} : some (m + 1) ≠ some 0 :=
  fun h => Bool.noConfusion (congrArg optionIsZero h)

/-- **Wall 1 Instantiation (`wall1_inf_simultaneous_cone_blindness`):**
Even though infinitely many simultaneous exchangers `n ∉ present 0` (`0 < infSimultaneousExchange 0 n`)
defeat every finite `present : Nat → List Nat`, every `ConeAgree`-closed selection through `none`'s
causal cone is blind to all perturbations on `some (n + 1)`. -/
theorem wall1_inf_simultaneous_cone_blindness (present : Nat → List Nat)
    (select : (Option Nat → Nat) → Prop)
    (hSelect : Closed (ConeAgree wall1Unfolding (fun x => CausalCone wall1Unfolding x none)) select)
    (v₁ v₂ : Option Nat → Nat)
    (hObs : v₁ none = v₂ none ∧ v₁ (some 0) = v₂ (some 0)) :
    (∃ k : Nat, k ∉ present 0 ∧ 0 < infSimultaneousExchange 0 k) ∧
    (∀ m : Nat, ¬ CausalCone wall1Unfolding (some (m + 1)) none) ∧
    (select v₁ ↔ select v₂) := by
  have hNotSucc : ∀ m : Nat, ¬ CausalCone wall1Unfolding (some (m + 1)) none := by
    intro m hm
    have hBad : (none : Option Nat) ≠ none ∧ (none : Option Nat) ≠ some 0 :=
      hm (fun z => z ≠ none ∧ z ≠ some 0)
        (fun _ ha _ hab => absurd hab.1 ha.2)
        ⟨option_some_ne_none, option_some_succ_ne_zero⟩
    exact hBad.1 rfl
  have hConeAgree : ConeAgree wall1Unfolding (fun x => CausalCone wall1Unfolding x none) v₁ v₂ := by
    intro x hx
    cases x with
    | none => exact hObs.1
    | some n =>
      cases n with
      | zero => exact hObs.2
      | succ m => exact absurd hx (hNotSucc m)
  exact ⟨unbounded_simultaneous_takers_no_finite_present present,
    hNotSucc,
    ⟨fun h1 => hSelect v₁ h1 v₂ hConeAgree, fun h2 => hSelect v₂ h2 v₁ (fun z hz => (hConeAgree z hz).symm)⟩⟩

theorem wall1_inf_simultaneous_cone_unexcluded
    (claim : (Option Nat → Nat) → Prop)
    (v₁ v₂ : Option Nat → Nat)
    (hObs : v₁ none = v₂ none ∧ v₁ (some 0) = v₂ (some 0))
    (hMeets : claim v₂) :
    ¬ ConeExcludes wall1Unfolding (fun x => CausalCone wall1Unfolding x none) claim v₁ := by
  have hNotSucc : ∀ m : Nat, ¬ CausalCone wall1Unfolding (some (m + 1)) none := by
    intro m hm
    have hBad : (none : Option Nat) ≠ none ∧ (none : Option Nat) ≠ some 0 :=
      hm (fun z => z ≠ none ∧ z ≠ some 0)
        (fun _ ha _ hab => absurd hab.1 ha.2)
        ⟨option_some_ne_none, option_some_succ_ne_zero⟩
    exact hBad.1 rfl
  have hConeAgree : ConeAgree wall1Unfolding (fun x => CausalCone wall1Unfolding x none) v₁ v₂ := by
    intro x hx
    cases x with
    | none => exact hObs.1
    | some n =>
      cases n with
      | zero => exact hObs.2
      | succ m => exact absurd hx (hNotSucc m)
  exact fun hEx => hEx v₂ hMeets hConeAgree

/-- Wall 2 unfolding parameterized by switch control `ctrl : Bool`: `ctrl = false` routes `false → true`,
`ctrl = true` routes `true → false`. -/
def switchConeUnfolding (ctrl : Bool) : RelationalUnfolding.{0, 0} where
  Carrier := Bool
  edge x y := x = ctrl ∧ y = !ctrl
  Summary := Bool
  obs x := x

/-- **Wall 2 Instantiation (`wall2_indefinite_switch_cone_invariance`):**
No fixed causal-order model (`DefiniteOrderModel`) realizes `switchOutcome`, yet for every
control branch `ctrl : Bool`, the downstream site `!ctrl` is strictly outside `ctrl`'s backward
causal cone, keeping `ctrl` invariant under counterfactual perturbations at `!ctrl`. -/
theorem wall2_indefinite_switch_cone_invariance (ctrl : Bool)
    (select : (Bool → Bool) → Prop)
    (hSelect : Closed (ConeAgree (switchConeUnfolding ctrl)
      (fun x => CausalCone (switchConeUnfolding ctrl) x ctrl)) select)
    (v₁ v₂ : Bool → Bool) (hSameCtrl : v₁ ctrl = v₂ ctrl) :
    (∀ m : DefiniteOrderModel, ¬ (∀ c a b : Bool, m.eval c a b = switchOutcome c a b)) ∧
    ¬ CausalCone (switchConeUnfolding ctrl) (!ctrl) ctrl ∧
    (select v₁ ↔ select v₂) := by
  have hNotReach : ¬ CausalCone (switchConeUnfolding ctrl) (!ctrl) ctrl := by
    intro hCone
    have hEq : ctrl = !ctrl :=
      hCone (fun z => z = !ctrl)
        (fun a ha b hab => by
          have hBad : ctrl = !ctrl := hab.1.symm.trans ha
          cases ctrl <;> exact Bool.noConfusion hBad)
        rfl
    cases ctrl <;> exact Bool.noConfusion hEq
  have hConeAgree : ConeAgree (switchConeUnfolding ctrl)
      (fun x => CausalCone (switchConeUnfolding ctrl) x ctrl) v₁ v₂ := by
    intro x hx
    cases x <;> cases ctrl
    · exact hSameCtrl
    · exact absurd hx hNotReach
    · exact absurd hx hNotReach
    · exact hSameCtrl
  exact ⟨no_fixed_causal_order_realizes_switch,
    hNotReach,
    ⟨fun h1 => hSelect v₁ h1 v₂ hConeAgree,
     fun h2 => hSelect v₂ h2 v₁ (fun z hz => (hConeAgree z hz).symm)⟩⟩

/-- Wall 4 unfolding: `false` is the observed site, `true` carries dense `Option DyadicPos`
halving perturbations. -/
def dyadicConeUnfolding : RelationalUnfolding.{0, 0} where
  Carrier := Bool
  edge _ _ := False
  Summary := Bool
  obs b := b

/-- **Wall 4 Instantiation (`wall4_dense_dyadic_cone_blindness`):**
Despite `DyadicPos` admitting no strict order-preserving embedding into `Nat`
(`no_strict_order_embedding_dyadic_to_nat`), every selection through `false`'s causal cone is blind
to dense `halvingChain n` steps at site `true`. -/
theorem wall4_dense_dyadic_cone_blindness (n : Nat)
    (select : (Bool → Option DyadicPos) → Prop)
    (hSelect : Closed (ConeAgree dyadicConeUnfolding
      (fun x => CausalCone dyadicConeUnfolding x false)) select)
    (base : Option DyadicPos) :
    (∀ φ : DyadicPos → Nat, ¬ (∀ x y : DyadicPos, DyadicPos.lt x y → φ x < φ y)) ∧
    DyadicPos.lt (halvingChain (n + 1)) (halvingChain n) ∧
    (select (fun b => bif b then some (halvingChain n) else base) ↔
      select (fun b => bif b then some (halvingChain (n + 1)) else base)) := by
  have hAgree : ConeAgree dyadicConeUnfolding (fun x => CausalCone dyadicConeUnfolding x false)
      (fun b => bif b then some (halvingChain n) else base)
      (fun b => bif b then some (halvingChain (n + 1)) else base) := by
    intro x hx
    cases x with
    | false => rfl
    | true =>
      exact absurd
        (hx (fun z => z = true) (fun _ _ _ h => False.elim h) rfl)
        Bool.noConfusion
  exact ⟨no_strict_order_embedding_dyadic_to_nat,
    halvingChain_strict_desc n,
    ⟨fun h1 => hSelect _ h1 _ hAgree,
     fun h2 => hSelect _ h2 _ (fun z hz => (hAgree z hz).symm)⟩⟩

/-- Wall 5 context-local causal-cone unfolding over `TriVar`: edges stay strictly inside the two
measured variables of `c : TriangleContext`. -/
def contextualConeUnfolding (c : TriangleContext) : RelationalUnfolding.{0, 0} where
  Carrier := TriVar
  edge x y := (x = (contextVars c).1 ∨ x = (contextVars c).2) ∧
    (y = (contextVars c).1 ∨ y = (contextVars c).2)
  Summary := TriangleContext
  obs _ := c

def outsideTriangleVar : TriangleContext → TriVar
  | .c01 => .v2
  | .c12 => .v0
  | .c20 => .v1

theorem outsideTriangleVar_not_in_context (c : TriangleContext) :
    outsideTriangleVar c ≠ (contextVars c).1 ∧ outsideTriangleVar c ≠ (contextVars c).2 := by
  cases c <;> exact ⟨TriVar.noConfusion, TriVar.noConfusion⟩

def flipOutsideTriangle (c : TriangleContext) (assign : TriVar → Bool) (v : TriVar) : Bool :=
  match c, v with
  | .c01, .v2 => !(assign .v2)
  | .c12, .v0 => !(assign .v0)
  | .c20, .v1 => !(assign .v1)
  | .c01, .v0 => assign .v0
  | .c01, .v1 => assign .v1
  | .c12, .v1 => assign .v1
  | .c12, .v2 => assign .v2
  | .c20, .v0 => assign .v0
  | .c20, .v2 => assign .v2

theorem wall5_outside_not_in_cone (c : TriangleContext) :
    ¬ CausalCone (contextualConeUnfolding c) (outsideTriangleVar c) (contextVars c).1 := by
  have hOut := outsideTriangleVar_not_in_context c
  intro hCone
  have hEq : (contextVars c).1 = outsideTriangleVar c :=
    hCone (fun z => z = outsideTriangleVar c)
      (fun _ hz _ hEdge => by
        cases hEdge.1 with
        | inl h1 => exact absurd (hz.symm.trans h1) hOut.1
        | inr h2 => exact absurd (hz.symm.trans h2) hOut.2)
      rfl
  exact hOut.1 hEq.symm

theorem wall5_flipped_preserves_context (c : TriangleContext)
    (assign : TriVar → Bool) (hValid : LocalContextValid c assign) :
    LocalContextValid c (flipOutsideTriangle c assign) := by
  have hAgree : ConeAgree (contextualConeUnfolding c)
      (fun v => v = (contextVars c).1 ∨ v = (contextVars c).2) assign
      (flipOutsideTriangle c assign) := by
    intro v hv
    cases c <;> cases v <;>
      first | rfl | (cases hv with | inl h => exact TriVar.noConfusion h | inr h => exact TriVar.noConfusion h)
  have h1 := hAgree (contextVars c).1 (.inl rfl)
  have h2 := hAgree (contextVars c).2 (.inr rfl)
  intro hEq
  exact hValid (h1.trans (hEq.trans h2.symm))

/-- **Wall 5 Instantiation (`wall5_specker_contextual_cone_invariance`):**
For every `TriangleContext c`, the unmeasured variable `outsideTriangleVar c` lies outside `c`'s
causal cone, so flipping `outsideTriangleVar c` preserves `LocalContextValid c` and every
cone-local selection, even though no global context-free assignment exists. -/
theorem wall5_specker_contextual_cone_invariance (c : TriangleContext)
    (assign : TriVar → Bool) (hValid : LocalContextValid c assign)
    (select : (TriVar → Bool) → Prop)
    (hSelect : Closed (ConeAgree (contextualConeUnfolding c)
      (fun v => v = (contextVars c).1 ∨ v = (contextVars c).2)) select) :
    (¬ ∃ g : TriVar → Bool, GlobalSection g) ∧
    (LocalContextValid c (flipOutsideTriangle c assign) ∧
      (select assign ↔ select (flipOutsideTriangle c assign))) := by
  have hAgree : ConeAgree (contextualConeUnfolding c)
      (fun v => v = (contextVars c).1 ∨ v = (contextVars c).2) assign
      (flipOutsideTriangle c assign) := by
    intro v hv
    cases c <;> cases v <;>
      first | rfl | (cases hv with | inl h => exact TriVar.noConfusion h | inr h => exact TriVar.noConfusion h)
  exact ⟨triangle_no_global_section,
    wall5_flipped_preserves_context c assign hValid,
    ⟨fun h1 => hSelect assign h1 (flipOutsideTriangle c assign) hAgree,
     fun h2 => hSelect (flipOutsideTriangle c assign) h2 assign (fun z hz => (hAgree z hz).symm)⟩⟩

/-! ## 4. Dual Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- **Model–World Boundary (`验 ⊭`, `causal_cone_prefix_noncertification`):**
No classifier closed under `PrefixAgree T` can be both sound and complete for eternal downstream
causal-cone invariance (`∀ t, tr t = 0`), via `FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem causal_cone_prefix_noncertification (T : Nat)
    (cert : (Nat → Nat) → Prop) (hClosed : Closed (PrefixAgree T) cert) :
    ((∀ tr, cert tr → (∀ t, tr t = 0)) → ¬ cert traceZero) ∧
    ((∀ tr, (∀ t, tr t = 0) → cert tr) → cert (traceDelayedJump T)) ∧
    ¬ ((∀ tr, (∀ t, tr t = 0) → cert tr) ∧ (∀ tr, cert tr → (∀ t, tr t = 0))) :=
  agree_refutes_exact_classifier
    (Agree := PrefixAgree T)
    (TailProp := fun tr => ∀ t, tr t = 0)
    (delayed_jump_prefix_agree T)
    (fun _ => rfl)
    (fun hAll => Nat.zero_ne_one ((hAll (T + 1)).symm.trans (if_neg (Nat.not_succ_le_self T))))
    cert
    hClosed

/-- Domain packaging a `RelationalUnfolding` together with an unreached site pair `(u, g)`. -/
structure CausalConeDomain where
  unfolding : RelationalUnfolding.{0, 0}
  observer : unfolding.Carrier
  beyondSite : unfolding.Carrier
  outsideCone : ¬ CausalCone unfolding beyondSite observer

def causalConeDomainHolds (d : CausalConeDomain) (_ : NormativeStance) : Prop :=
  ¬ CausalCone d.unfolding d.beyondSite d.observer

def wall1ConeDomain : CausalConeDomain where
  unfolding := wall1Unfolding
  observer := none
  beyondSite := some 1
  outsideCone hCone := by
    have hBad : (none : Option Nat) ≠ none ∧ (none : Option Nat) ≠ some 0 :=
      hCone (fun z => z ≠ none ∧ z ≠ some 0)
        (fun _ ha _ hab => absurd hab.1 ha.2)
        ⟨option_some_ne_none, option_some_succ_ne_zero⟩
    exact hBad.1 rfl

/-- **Evaluative Boundary (`独 ⊭`, `causal_cone_dynamics_cannot_entail_normative`):**
No causal-cone invariance property holding independently of `NormativeStance` can entail
`v.countsExternal = true`, via `EvaluativeIndependence.Independent.cannot_entail`. -/
theorem causal_cone_dynamics_cannot_entail_normative :
    ¬ (∀ (d : CausalConeDomain) (v : NormativeStance),
      causalConeDomainHolds d v → v.countsExternal = true) :=
  Independent.cannot_entail
    (D := CausalConeDomain) (V := NormativeStance)
    (law := causalConeDomainHolds)
    (Target := fun v => v.countsExternal = true)
    (fun _ _ _ h => h)
    (d := wall1ConeDomain)
    (v := ⟨true⟩)
    wall1ConeDomain.outsideCone
    (v₀ := ⟨false⟩)
    Bool.noConfusion

end ExchangeLawRepresentation.CausalConeSelectionBarrier
