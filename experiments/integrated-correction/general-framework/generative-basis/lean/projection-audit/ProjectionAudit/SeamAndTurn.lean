import ProjectionAudit.Core
import Becoming.Kernel.DissipativeOpen

/-!
# ProjectionAudit.SeamAndTurn — Multi-Step Discourse Seams & Structural Turns (`转折`)

Row `PRC3` (3 December 2026). Strictly `0`-axiom (`[]`), `Init`-only formalization of
process-step composition, verbal seam leaks, and genuine structural turns (`转折`) over
`Becoming.Kernel.DissipativeOpen.OrderedScale`.

Formalizes why chaining pure verbal statements ("因为 A → 所以 B → 但是 C") fails or turns:
1. **Exact Compositional Seam Alignment (`composeStep`, `composeChain`):**
   Chaining sound reasoning steps `s₁ ; s₂` preserves soundness across arbitrarily many steps when
   every postcondition discharges the next step's full precondition (`SeamAligned`), including
   coordinates hidden in `Ker(π_lang)`.
2. **Verbal Seam Leak Obstruction (`seamLeak_refutes_composition`, `seamLeak_compatible_with_verbal_match`):**
   Even when `s₁` and `s₂` are individually sound and their verbal interface labels match identically,
   a state witnessing `SeamDeficit s₁ s₂ x := s₁.post x ∧ ¬ s₂.pre x` breaks composition (`SeamLeak`).
3. **Genuine Structural Turns (`StructuralTurn`, `unscoped_contradictory_turn_refuted`, `orderedThresholdTurn`):**
   Opposite conclusions on the same verbal trunk are contradictory unless scoped across a fiber
   boundary `Gate` vs `¬ Gate`; crossing a threshold `θ` on any `OrderedScale` induces a certified
   `StructuralTurn` and proves the verbal trunk is `Situational`.
-/

namespace ProjectionAudit

open Becoming.Kernel.DissipativeOpen

universe u v w

/-! ## 1. Sound Reasoning Steps & Multi-Step Chain Composition -/

set_option genInjectivity false in
/-- One sound reasoning step on full dynamic specifications: whenever `pre x` holds, `post x` holds. -/
structure ReasoningStep (Full : Type u) where
  pre : Full → Prop
  post : Full → Prop
  sound : ∀ x, pre x → post x

/-- Exact seam alignment between consecutive reasoning steps: every state satisfying `s₁.post`
discharges `s₂.pre` (including variables dropped during verbalization). -/
def SeamAligned {Full : Type u} (s₁ s₂ : ReasoningStep Full) : Prop :=
  ∀ x, s₁.post x → s₂.pre x

/-- Composing two seam-aligned reasoning steps yields a sound composite step. -/
def composeStep {Full : Type u} (s₁ s₂ : ReasoningStep Full)
    (hSeam : SeamAligned s₁ s₂) : ReasoningStep Full where
  pre := s₁.pre
  post := s₂.post
  sound x hPre := s₂.sound x (hSeam x (s₁.sound x hPre))

/-- Recursive seam alignment along a nonempty chain of reasoning steps (via `List.rec`,
emitting zero `_unsafe_rec` compiler helpers). -/
def ChainAligned {Full : Type u} (head : ReasoningStep Full) (tail : List (ReasoningStep Full)) : Prop :=
  List.rec (motive := fun _ => ReasoningStep Full → Prop)
    (fun _ => True)
    (fun t _ ih s => SeamAligned s t ∧ ih t)
    tail head

/-- Final postcondition reached by a nonempty chain of reasoning steps (via `List.rec`,
emitting zero `_unsafe_rec` compiler helpers). -/
def chainPost {Full : Type u} (head : ReasoningStep Full) (tail : List (ReasoningStep Full)) : Full → Prop :=
  List.rec (motive := fun _ => ReasoningStep Full → Full → Prop)
    (fun s => s.post)
    (fun t _ ih _ => ih t)
    tail head

/-- **Multi-Step Chain Soundness (`chain_sound`, `0` axioms):**
Whenever every adjacent seam along a chain is aligned, the initial precondition entails the final
postcondition. -/
theorem chain_sound {Full : Type u} :
    ∀ (head : ReasoningStep Full) (tail : List (ReasoningStep Full)),
      ChainAligned head tail → ∀ x, head.pre x → chainPost head tail x
  | s, [], _, x, hPre => s.sound x hPre
  | s, t :: rest, ⟨hSeam, hRest⟩, x, hPre =>
    chain_sound t rest hRest x (hSeam x (s.sound x hPre))

/-! ## 2. Verbal Seam Leaks (`接缝漏水`) -/

/-- Exact seam deficit at state `x`: `s₁`'s postcondition holds, yet `s₂`'s required precondition
fails (typically because a dropped premise was elided across the verbal turn). -/
def SeamDeficit {Full : Type u} (s₁ s₂ : ReasoningStep Full) (x : Full) : Prop :=
  s₁.post x ∧ ¬ s₂.pre x

/-- Witnessed seam leak breaking the composed transition `s₁.pre → s₂.post`. -/
def SeamLeak {Full : Type u} (s₁ s₂ : ReasoningStep Full) : Prop :=
  ∃ x, s₁.pre x ∧ s₁.post x ∧ ¬ s₂.pre x ∧ ¬ s₂.post x

/-- **Seam Leak Refutes Composition (`seamLeak_refutes_composition`, `0` axioms):**
A single `SeamLeak` witness simultaneously refutes `SeamAligned s₁ s₂`, refutes end-to-end
soundness `∀ x, s₁.pre x → s₂.post x`, and exhibits a concrete `SeamDeficit` witness. -/
theorem seamLeak_refutes_composition {Full : Type u} {s₁ s₂ : ReasoningStep Full}
    (hLeak : SeamLeak s₁ s₂) :
    (¬ SeamAligned s₁ s₂) ∧
    (¬ ∀ x, s₁.pre x → s₂.post x) ∧
    (∃ x, SeamDeficit s₁ s₂ x) :=
  match hLeak with
  | ⟨x, hPre₁, hPost₁, hNotPre₂, hNotPost₂⟩ =>
    ⟨fun hAligned => hNotPre₂ (hAligned x hPost₁),
     fun hComp => hNotPost₂ (hComp x hPre₁),
     ⟨x, hPost₁, hNotPre₂⟩⟩

/-- **Surface Match Does Not Prevent a Seam Leak (`seamLeak_compatible_with_verbal_match`, `0` axioms):**
Even when the verbal output label of `s₁` equals the verbal input label of `s₂`
(`surfaceOut = surfaceIn`), a `SeamLeak` still refutes end-to-end composition while exhibiting
both the matching surface labels and the underlying seam deficit. -/
theorem seamLeak_compatible_with_verbal_match {Full : Type u} {Verbal : Type v}
    {s₁ s₂ : ReasoningStep Full} {surfaceOut surfaceIn : Verbal}
    (hSurfaceMatch : surfaceOut = surfaceIn) (hLeak : SeamLeak s₁ s₂) :
    surfaceOut = surfaceIn ∧
    (¬ SeamAligned s₁ s₂) ∧
    (¬ ∀ x, s₁.pre x → s₂.post x) ∧
    (∃ x, SeamDeficit s₁ s₂ x) :=
  ⟨hSurfaceMatch, seamLeak_refutes_composition hLeak⟩

/-! ## 3. Genuine Structural Turns (`转折`) vs. Unscoped Verbal Contradictions -/

/-- A **genuine structural turn** (`转折`): two full specifications project to the exact same
verbal trunk (`verbal x₁ = verbal x₂`), lie on opposite sides of a formal boundary `Gate`, and
realize opposite conclusions `Concl x₁` vs `¬ Concl x₂`. -/
def StructuralTurn {Full : Type u} {Verbal : Type v}
    (verbal : Full → Verbal) (Gate Concl : Full → Prop) : Prop :=
  ∃ x₁ x₂, verbal x₁ = verbal x₂ ∧ Gate x₁ ∧ ¬ Gate x₂ ∧ Concl x₁ ∧ ¬ Concl x₂

/-- Every genuine structural turn forces situationality of `Concl` relative to `verbal`. -/
theorem structuralTurn_implies_situational {Full : Type u} {Verbal : Type v}
    {verbal : Full → Verbal} {Gate Concl : Full → Prop}
    (hTurn : StructuralTurn verbal Gate Concl) :
    Situational verbal Concl ∧ ¬ VerbalInvariant verbal Concl :=
  match hTurn with
  | ⟨x₁, x₂, hEq, _, _, hYes, hNo⟩ =>
    have hSit : Situational verbal Concl := ⟨x₁, x₂, hEq, hYes, hNo⟩
    ⟨hSit, situational_not_verbalInvariant hSit⟩

/-- **Unscoped Verbal Contradiction Refutation (`unscoped_contradictory_turn_refuted`, `0` axioms):**
If a fiber `verbal x = w` is inhabited, no discourse may assert both `Concl` and `¬ Concl`
unconditionally over `verbal x = w`: non-contradictory discourse turns on a shared verbal trunk
must be scoped to disjoint fiber regimes (`Gate` vs `¬ Gate`). -/
theorem unscoped_contradictory_turn_refuted {Full : Type u} {Verbal : Type v}
    (verbal : Full → Verbal) (w : Verbal) (Concl : Full → Prop)
    (hInhab : ∃ x, verbal x = w)
    (hPos : ∀ x, verbal x = w → Concl x)
    (hNeg : ∀ x, verbal x = w → ¬ Concl x) : False :=
  match hInhab with
  | ⟨x, hx⟩ => hNeg x hx (hPos x hx)

/-- **Ordered-Scale Threshold Turn (`orderedThresholdTurn`, `0` axioms):**
Over any `OrderedScale V`, crossing a threshold `θ` (`M.le (measure x₁) θ` vs
`¬ M.le (measure x₂) θ`) along the same verbal trunk with opposite conclusions certifies a
`StructuralTurn` gated by `fun x => M.le (measure x) θ`. -/
theorem orderedThresholdTurn {Full : Type u} {Verbal : Type v} {V : Type w}
    (M : OrderedScale V) (verbal : Full → Verbal) (measure : Full → V)
    (θ : V) (Concl : Full → Prop)
    {x₁ x₂ : Full}
    (hEq : verbal x₁ = verbal x₂)
    (hBelow : M.le (measure x₁) θ)
    (hAbove : ¬ M.le (measure x₂) θ)
    (hYes : Concl x₁) (hNo : ¬ Concl x₂) :
    StructuralTurn verbal (fun x => M.le (measure x) θ) Concl :=
  ⟨x₁, x₂, hEq, hBelow, hAbove, hYes, hNo⟩

end ProjectionAudit
