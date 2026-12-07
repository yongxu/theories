/-
Cognitive-Generative Grammar (CGG) — Priority #2: Live Cognition (Γ ──e──▶ Γ' / 破界).
Revocable surprise-driven ontology refinement preserving Firewalls 1 & 2.
Init-only, 0 axioms ([]).
-/
import DaoliGrammar.ParametricFiber
import DaoliGrammar.SubstrateLiveCognition

set_option genInjectivity false

namespace CognitiveGrammar

universe u v w z

abbrev PartitionBurden := CognitiveSubstrate.PartitionBurden

abbrev sweet_spot_dominates_extremes := CognitiveSubstrate.sweet_spot_dominates_extremes

/-! ## 1. Live Cognitive Context, Obligation Ledger, & Surprise Witnesses -/

/-- Obligation entry tracking an ontology revision step (`破界`). -/
structure RevisionObligation where
  depth : Nat
  taint : Taint
  loss : LossTag
  resolved : Bool

/-- Live cognitive context `Γ` carrying current base summary, active refinements,
obligation ledger, and revision depth. -/
structure LiveCtx (X : Type u) (S : Type v) where
  baseSummary : X → S
  refinements : List (X → Prop)
  obligations : List RevisionObligation
  depth : Nat

/-- Effective summary `π` induced by a live context `ctx`. -/
def LiveCtx.summary {X : Type u} {S : Type v} (ctx : LiveCtx X S) (x : X) : S × List Prop :=
  (ctx.baseSummary x, ctx.refinements.map (fun Q => Q x))

/-- Canonical projection from `LiveCtx` onto unified `CognitiveSubstrate.CogCtx`. -/
def LiveCtx.toCogCtx {X : Type u} {S : Type v} (ctx : LiveCtx X S) (guard : X → Prop) :
    CognitiveSubstrate.CogCtx X (S × List Prop) :=
  ⟨ctx.summary, guard, ctx.depth⟩

/-- Surprise witness (`惊/惑`): two micro-states merged by `π` yet separated by `P`. -/
structure SurpriseWitness {X : Type u} {Ω : Type v}
    (π : X → Ω) (P : X → Prop) (x y : X) : Prop where
  merged : π x = π y
  pos : P x
  neg : ¬ P y

theorem liveCtx_surprise_is_cogCtx_blindness {X : Type u} {S : Type v}
    (ctx : LiveCtx X S) {P : X → Prop} {x y : X}
    (w : SurpriseWitness ctx.summary P x y) (C : (S × List Prop) → Prop) :
    ¬ (∀ z : X, C ((ctx.toCogCtx P).proj z) ↔ (ctx.toCogCtx P).guard z) :=
  CognitiveSubstrate.surprise_witnesses_blindness (ctx.toCogCtx P) w.merged w.pos w.neg C

/-- Revocable ontology refinement (`破界`): pushes `P` onto the active refinement stack,
logs an open revision obligation, and increments revision depth. -/
def refineSummary {X : Type u} {S : Type v} {P : X → Prop} {x y : X}
    (ctx : LiveCtx X S) (_w : SurpriseWitness ctx.summary P x y) : LiveCtx X S where
  baseSummary := ctx.baseSummary
  refinements := P :: ctx.refinements
  obligations :=
    { depth := ctx.depth + 1
      taint := Taint.cleanS1
      loss := .coarsened
      resolved := false } :: ctx.obligations
  depth := ctx.depth + 1

/-- Revocable rollback (`挽`): pops the latest refinement and obligation and decrements depth. -/
def rollbackSummary {X : Type u} {S : Type v} (ctx : LiveCtx X S) : LiveCtx X S where
  baseSummary := ctx.baseSummary
  refinements := match ctx.refinements with | [] => [] | _ :: rest => rest
  obligations := match ctx.obligations with | [] => [] | _ :: rest => rest
  depth := ctx.depth - 1

/-! ## 2. Core Live Cognition Theorems (`(a)–(d)`) -/

/-- `(a)` A `SurpriseWitness` refutes factorization of `P` through the current summary `π`
and blocks every sound-and-complete surface classifier `Ω → Prop`
(derived directly from `CognitiveSubstrate.surprise_witnesses_blindness`). -/
theorem surprise_refutes_current_summary {X : Type u} {Ω : Type v}
    {π : X → Ω} {P : X → Prop} {x y : X}
    (w : SurpriseWitness π P x y) :
    ¬ FactorsThrough π P ∧ ∀ clf : Ω → Prop, ¬ (∀ z, clf (π z) ↔ P z) :=
  ⟨fun ⟨clf, hFac⟩ =>
     CognitiveSubstrate.surprise_witnesses_blindness ⟨π, P, 0⟩ w.merged w.pos w.neg clf
       (fun z => (hFac z).symm),
   fun clf =>
     CognitiveSubstrate.surprise_witnesses_blindness ⟨π, P, 0⟩ w.merged w.pos w.neg clf⟩

/-- `(b)` Refining `ctx` by a `SurpriseWitness` separates the merged witness pair `(x, y)`. -/
theorem refinement_separates_witness {X : Type u} {S : Type v}
    {P : X → Prop} {x y : X}
    (ctx : LiveCtx X S) (w : SurpriseWitness ctx.summary P x y) :
    (refineSummary ctx w).summary x ≠ (refineSummary ctx w).summary y := by
  intro hEq
  have hSnd : ((refineSummary ctx w).summary x).2 = ((refineSummary ctx w).summary y).2 :=
    congrArg Prod.snd hEq
  have hP : P x = P y := (List.cons.inj hSnd).1
  exact w.neg (Eq.mp hP w.pos)

/-- `(c)` Refinement preserves every distinction already visible in `ctx.summary`. -/
theorem refinement_preserves_prior_distinctions {X : Type u} {S : Type v}
    {P : X → Prop} {x y : X}
    (ctx : LiveCtx X S) (w : SurpriseWitness ctx.summary P x y)
    {u v : X} (hdist : ctx.summary u ≠ ctx.summary v) :
    (refineSummary ctx w).summary u ≠ (refineSummary ctx w).summary v := by
  intro hEq
  apply hdist
  have hFst : ctx.baseSummary u = ctx.baseSummary v := congrArg Prod.fst hEq
  have hSnd : ctx.refinements.map (fun Q => Q u) = ctx.refinements.map (fun Q => Q v) :=
    (List.cons.inj (congrArg Prod.snd hEq)).2
  dsimp [LiveCtx.summary]
  exact congr (congrArg Prod.mk hFst) hSnd

/-- `(d)` Every `破界` refinement step is strictly revocable by `rollbackSummary`. -/
theorem refinement_is_revocable {X : Type u} {S : Type v}
    {P : X → Prop} {x y : X}
    (ctx : LiveCtx X S) (w : SurpriseWitness ctx.summary P x y) :
    rollbackSummary (refineSummary ctx w) = ctx :=
  rfl

/-! ## 3. Finite `破界` Revision Paths & Preservation of Firewalls 1 & 2 (`(e)–(f)`) -/

/-- Arbitrary finite sequences of `破界` refinements and revocable rollbacks `Γ₀ ──▶* Γₙ`. -/
inductive LiveRevPath {X : Type u} {S : Type v} :
    LiveCtx X S → LiveCtx X S → Type (max u v) where
  | nil (ctx : LiveCtx X S) : LiveRevPath ctx ctx
  | refineStep {ctx₀ ctx : LiveCtx X S} {P : X → Prop} {x y : X}
      (path : LiveRevPath ctx₀ ctx) (w : SurpriseWitness ctx.summary P x y) :
      LiveRevPath ctx₀ (refineSummary ctx w)
  | rollbackStep {ctx₀ ctx : LiveCtx X S}
      (path : LiveRevPath ctx₀ ctx) :
      LiveRevPath ctx₀ (rollbackSummary ctx)

def AllWindowClosed {A : Type u} (T : Nat) : List ((Nat → A) → Prop) → Prop
  | [] => True
  | Q :: qs => WindowClosed T Q ∧ AllWindowClosed T qs

def WindowBoundedCtx {A : Type u} {S : Type v} (T : Nat) (ctx : LiveCtx (Nat → A) S) : Prop :=
  (∀ tr₁ tr₂, WindowEq T tr₁ tr₂ → ctx.baseSummary tr₁ = ctx.baseSummary tr₂) ∧
  AllWindowClosed T ctx.refinements

inductive PathWindowBounded {A : Type u} {S : Type v} (T : Nat) :
    ∀ {ctx₀ ctx₁ : LiveCtx (Nat → A) S}, LiveRevPath ctx₀ ctx₁ → Prop where
  | nil (ctx : LiveCtx (Nat → A) S) : PathWindowBounded T (LiveRevPath.nil ctx)
  | refineStep {ctx₀ ctx : LiveCtx (Nat → A) S} {P : (Nat → A) → Prop} {x y : Nat → A}
      {path : LiveRevPath ctx₀ ctx} {w : SurpriseWitness ctx.summary P x y}
      (hPath : PathWindowBounded T path) (hP : WindowClosed T P) :
      PathWindowBounded T (LiveRevPath.refineStep path w)
  | rollbackStep {ctx₀ ctx : LiveCtx (Nat → A) S} {path : LiveRevPath ctx₀ ctx}
      (hPath : PathWindowBounded T path) :
      PathWindowBounded T (LiveRevPath.rollbackStep path)

def allRefinementsHold {X : Type u} : List (X → Prop) → X → Prop
  | [], _ => True
  | Q :: qs, x => Q x ∧ allRefinementsHold qs x

/-- Semantic monitor induced by a live context `ctx` and base-summary classifier `baseClf`. -/
def ctxMonitor {X : Type u} {S : Type v}
    (baseClf : S → Prop) (ctx : LiveCtx X S) (x : X) : Prop :=
  baseClf (ctx.baseSummary x) ∧ allRefinementsHold ctx.refinements x

private theorem windowClosed_tail {A : Type u} {S : Type v} {T : Nat}
    {ctx : LiveCtx (Nat → A) S} (h : AllWindowClosed T ctx.refinements) :
    AllWindowClosed T (rollbackSummary ctx).refinements := by
  cases ctx with | mk base refs obls depth =>
  cases refs with
  | nil => exact True.intro
  | cons _ _ => exact h.2

private theorem liveRevPath_preserves_windowBounded {A : Type u} {S : Type v}
    (T : Nat) {ctx₀ ctxₙ : LiveCtx (Nat → A) S}
    (hInit : WindowBoundedCtx T ctx₀)
    {path : LiveRevPath ctx₀ ctxₙ} (hPath : PathWindowBounded T path) :
    WindowBoundedCtx T ctxₙ := by
  induction hPath with
  | nil => exact hInit
  | refineStep _ hP ih => exact ⟨ih.1, ⟨hP, ih.2⟩⟩
  | rollbackStep _ ih => exact ⟨ih.1, windowClosed_tail ih.2⟩

private theorem allRefinementsHold_windowClosed {A : Type u} (T : Nat) :
    ∀ {qs : List ((Nat → A) → Prop)}, AllWindowClosed T qs →
      WindowClosed T (allRefinementsHold qs)
  | [], _ => fun _ _ _ _ => True.intro
  | _ :: _, h => by
    intro tr₁ hHold tr₂ hwin
    exact ⟨h.1 tr₁ hHold.1 tr₂ hwin, allRefinementsHold_windowClosed T h.2 tr₁ hHold.2 tr₂ hwin⟩

theorem ctxMonitor_windowClosed {A : Type u} {S : Type v}
    (T : Nat) (ctx : LiveCtx (Nat → A) S)
    (hCtx : WindowBoundedCtx T ctx) (baseClf : S → Prop) :
    WindowClosed T (ctxMonitor baseClf ctx) := by
  intro tr₁ hMon tr₂ hwin
  have hBase : ctx.baseSummary tr₁ = ctx.baseSummary tr₂ := hCtx.1 tr₁ tr₂ hwin
  constructor
  · exact Eq.subst (motive := baseClf) hBase hMon.1
  · exact allRefinementsHold_windowClosed T hCtx.2 tr₁ hMon.2 tr₂ hwin

/-- `(e)` Firewall 1 preservation: arbitrary finite sequences of finite-window `破界` steps
cannot certify an eternal predicate `E` split beyond window `T`. -/
theorem live_revision_preserves_firewall1 {A : Type u} {S : Type v}
    (T : Nat) {ctx₀ ctxₙ : LiveCtx (Nat → A) S}
    (hInit : WindowBoundedCtx T ctx₀)
    (_path : LiveRevPath ctx₀ ctxₙ) (hPath : PathWindowBounded T _path)
    (baseClf : S → Prop) (E : (Nat → A) → Prop)
    {tr₁ tr₂ : Nat → A} (hwin : WindowEq T tr₁ tr₂) (hE₁ : E tr₁) (hE₂ : ¬ E tr₂) :
    ¬ (∀ tr, ctxMonitor baseClf ctxₙ tr ↔ E tr) :=
  firewall1_finite_prefix_cannot_certify_eternal T (ctxMonitor baseClf ctxₙ) E
    (ctxMonitor_windowClosed T ctxₙ (liveRevPath_preserves_windowBounded T hInit hPath) baseClf)
    hwin hE₁ hE₂

/-- A Stratum-1 context-revision law is invariant across Stratum-3 normative valuations `Val`
(`rfl`-aligned with `∀ ctx, ParamIndep (law ctx)`). -/
abbrev S1RevisionPred {X : Type u} {S : Type v} {D : Type w} {Val : Type z}
    (law : LiveCtx X S → D → Val → Prop) : Prop :=
  ∀ ctx, Becoming.Kernel.Modal.ParamIndep (law ctx)

/-- `(f)` Firewall 2 preservation: arbitrary `S1` context revisions never entail an `S3`
normative offer when a counter-valuation exists at the same dynamics and revised context. -/
theorem live_revision_preserves_firewall2 {X : Type u} {S : Type v} {D : Type w} {Val : Type z}
    {ctx₀ ctxₙ : LiveCtx X S} (_path : LiveRevPath ctx₀ ctxₙ)
    (law : LiveCtx X S → D → Val → Prop) (target : LiveCtx X S → D → Val → Prop)
    (hS1 : S1RevisionPred law)
    {d : D} {v v₀ : Val} (hwit : law ctxₙ d v) (hcounter : ¬ target ctxₙ d v₀) :
    ¬ (∀ d' v', law ctxₙ d' v' → target ctxₙ d' v') ∧
    ¬ (∀ ctx' d' v', law ctx' d' v' → target ctx' d' v') := by
  constructor
  · exact firewall2_param_indep_not_entails (law ctxₙ) (target ctxₙ) (hS1 ctxₙ) hwit hcounter
  · intro hAll
    exact hcounter (hAll ctxₙ d v₀ (hS1 ctxₙ d v v₀ hwit))

end CognitiveGrammar
