import CompilerTarget
import DaoliDSL.Notation
import DaoliDSL.Glyphs

/-!
# Daoli DSL Observable Object & Step Ledger (`Daoli.DSL.Object`)

Strictly **`0`-axiom** (`[]`, `Init`-only) formal core for `ObservableObject` (`界体`) and
`StepLedger` (`行迹`), sitting below `DaoliDSL.lean`:
- Imports ONLY `CompilerTarget`, `DaoliDSL.Notation`, `DaoliDSL.Glyphs`.
- Zero `Lean.*`, zero `Mathlib.*`, zero `OperationalSpace.*`, zero `SeeingTheWay.*`, zero `DaoliDSL`.
- Zero `String` literals, zero `Char` literals, zero `sorry`/`axiom`/`unsafe`/`implemented_by`/`#eval`.
- Zero Stratum-3 glyphs in any authored declaration or identifier.
- All `structure`s containing `Prop` fields disable `genInjectivity` so Lean 4 does not synthesize
  `.mk.injEq` pulling `propext`.
-/

namespace Daoli.DSL.Object

open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open ConstructiveSynthesis.ReflectiveCapture
open scoped Daoli.Target Daoli.DSL

universe u v w z v₂ w₂

/-- Fiber loss status for `LossLedger` entries (`KEPT`, `COARSENED`, `DROPPED`, `WIDENED`). -/
inductive LossStatus where
  | kept
  | coarsened
  | dropped
  | widened

/-- Epistemic stratum permitted in formal `Daoli.DSL.Object` theorems (`S1` / `S2` only;
`S3` and `U` carry zero `lean_anchors` per Firewall 2). -/
inductive BoundaryStratum where
  | s1
  | s2

/-- Explicit Rule-2 open-boundary marker (`mapped` vs `unmappedYet` / `依然未知`). -/
inductive OpenBoundaryTag where
  | mapped
  | unmappedYet

def LossStatus.isPreserving : LossStatus → Bool
  | .kept => true
  | .coarsened => false
  | .dropped => false
  | .widened => true

def LossStatus.isBlindnessRisk : LossStatus → Bool
  | .kept => false
  | .coarsened => true
  | .dropped => true
  | .widened => false

def BoundaryStratum.toSurfaceStratum : BoundaryStratum → Daoli.DSL.Glyphs.SurfaceStratum
  | .s1 => .S1
  | .s2 => .S2

theorem boundaryStratum_allows_lean_anchors (b : BoundaryStratum) :
    Daoli.DSL.Glyphs.isForbiddenLeanAnchorStratum b.toSurfaceStratum = false := by
  cases b <;> rfl

theorem object_boundary_stratum_safe (b : BoundaryStratum) :
    前[b = .s1 ∨ b = .s2] ⊩
      (Daoli.DSL.Glyphs.isForbiddenLeanAnchorStratum b.toSurfaceStratum = false) :=
  fun _ => boundaryStratum_allows_lean_anchors b

def OpenBoundaryTag.hasOpenLocus : OpenBoundaryTag → Bool
  | .mapped => false
  | .unmappedYet => true

-- Disable generated constructor injectivity lemmas (`injEq` on `Prop` fields pulls `propext`).
set_option genInjectivity false in
/-- Formal `ObservableObject` (`界体`): state carrier `S`, observation family `Fin k → (S → O)`
and summary `obsMap : S → O`, guard predicate `guard`, causal coupling and disturbance relations,
`Nat` reserve/floor tracking, and explicit Rule-2 `OpenBoundaryTag`. -/
structure ObservableObject (S : Type u) (O : Type v) (A : Type w) (k : Nat) where
  proc : Process S A
  obsFamily : Fin k → (S → O)
  obsMap : S → O
  guard : S → Prop
  coupled : S → S → Prop
  disturbs : S → S → Prop
  reserve : S → Nat
  floor : Nat
  boundaryTag : OpenBoundaryTag

abbrev «界体» := @ObservableObject

/-- Two states collide under `obj`'s observation interface (`obsAgree`) when they agree on
both `obsMap` and every channel in `obsFamily`. -/
def ObservableObject.obsAgree {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k) (s₁ s₂ : S) : Prop :=
  obj.obsMap s₁ = obj.obsMap s₂ ∧ ∀ i : Fin k, obj.obsFamily i s₁ = obj.obsFamily i s₂

/-- Reserve safety predicate on state `s` (`floor ≤ reserve s`). -/
def ObservableObject.reserveSafe {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k) (s : S) : Prop :=
  obj.floor ≤ obj.reserve s

/-- Sub-process restricted to uncoupled transitions (`¬ obj.coupled s t`). -/
def ObservableObject.uncoupledSubprocess {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k) : Process S A where
  step s a t := obj.proc.step s a t ∧ ¬ obj.coupled s t

set_option genInjectivity false in
/-- Formal `StepLedger` (`行迹`): single step `fromState → toState` under action `action`,
recording fiber `lossStatus`, uncoupled invariance predicate, non-disturbance predicate,
reserve headroom preservation, and `BoundaryStratum` (`s1` or `s2`). -/
structure StepLedger {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k) where
  fromState : S
  toState : S
  action : A
  stepValid : obj.proc.step fromState action toState
  lossStatus : LossStatus
  uncoupledInvariant : Prop
  nonDisturbing : Prop
  reserveHeadroomOk : obj.floor ≤ obj.reserve toState
  stratum : BoundaryStratum

abbrev «行迹» := @StepLedger

/-- **Theorem 1 (`界盲` Fiber Collision Refutes Exact Certification):**
Whenever two states `(s₁, s₂)` collide under `obj.obsAgree` while splitting target `P`,
no `obsAgree`-closed certificate `C` can be both sound and complete for `P`. -/
theorem object_fiber_collision_refutes_exact_cert
    {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k)
    {P C : S → Prop} {s₁ s₂ : S}
    (hCollide : obj.obsAgree s₁ s₂)
    (hYes : P s₁) (hNo : ¬ P s₂)
    (hClosed : Daoli.Target.«闭» obj.obsAgree C) :
    ¬ (∀ s, C s ↔ P s) :=
  Daoli.Target.«同盲不可两全» hCollide hYes hNo hClosed

/-- **Theorem 2 (Uncoupled Step Invariance):**
Any predicate `P : S → Prop` preserved by uncoupled transitions of `obj` is modal-closed under
`procStepRel obj.uncoupledSubprocess`, lies inside its guarded `Gfp` viability kernel, and is
preserved along every finite `Trace` of `obj.uncoupledSubprocess`. -/
theorem object_uncoupled_step_invariant
    {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k)
    {P : S → Prop}
    (hInv : ∀ s a t, obj.proc.step s a t → ¬ obj.coupled s t → P s → P t) :
    Daoli.Target.«闭» (procStepRel obj.uncoupledSubprocess) P ∧
      (∀ s, P s → Daoli.Target.«核» (Daoli.Target.«守步» (procStepRel obj.uncoupledSubprocess) P) s) ∧
      (∀ s t as, P s → Trace obj.uncoupledSubprocess s as t → P t) :=
  have hClosed : Closed (procStepRel obj.uncoupledSubprocess) P :=
    closed_iff_process_invariant.mpr fun s a t ⟨hStep, hUnc⟩ => hInv s a t hStep hUnc
  have hPost : PostFixed (guardBoxOp (procStepRel obj.uncoupledSubprocess) P) P :=
    (postFixed_guardBoxOp_iff (procStepRel obj.uncoupledSubprocess) P P).mpr ⟨fun _ h => h, hClosed⟩
  ⟨hClosed,
   fun s hs => gfp_greatest hPost s hs,
   fun s t as hs hTr =>
     (gfp_step_viability obj.uncoupledSubprocess P s).mp (gfp_greatest hPost s hs) t ⟨as, hTr⟩⟩

/-- Conditional non-disturbance along finite non-disturbing traces preserves `obj.obsMap`. -/
theorem object_non_disturbing_trace_preserves_obs
    {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k)
    (hNonDisturb : ∀ s a t, obj.proc.step s a t → ¬ obj.disturbs s t → obj.obsMap s = obj.obsMap t) :
    ∀ {s t : S} {as : List A},
      Trace ⟨fun x a y => obj.proc.step x a y ∧ ¬ obj.disturbs x y⟩ s as t →
      obj.obsMap s = obj.obsMap t
  | _, _, [], .nil _ => rfl
  | s, _, _ :: _, .cons ⟨hStep, hNoDist⟩ rest =>
    (hNonDisturb s _ _ hStep hNoDist).trans
      (object_non_disturbing_trace_preserves_obs obj hNonDisturb rest)

/-- **Theorem 3 (Dissipative Step Preserves Sublevel & `Gfp` Viability):**
For any `Nat`-valued `DiscreteDissipative` dynamics over `S`, neutral coupling (`inRate ≤ outRate`)
makes every sublevel `{s | D.storage s ≤ R}` modal-closed, `Gfp`-certified, and trace-invariant. -/
theorem object_dissipative_step_preserves_sublevel
    {S : Type u} {A : Type v} {O : Type w}
    (D : DiscreteDissipative Nat natOrderedScale S A O)
    (Allowed : S → A → Prop) (R : Nat)
    (hNeutral : ∀ s a, Allowed s a → D.inRate a (D.out s a) ≤ D.outRate a (D.out s a)) :
    Daoli.Target.«闭» (D.allowedStepRel Allowed) (D.sublevel R) ∧
      (∀ s, D.sublevel R s →
        Daoli.Target.«核» (Daoli.Target.«守步» (D.allowedStepRel Allowed) (D.sublevel R)) s) ∧
      (∀ s s' as, D.sublevel R s → Trace (D.toProcess Allowed) s as s' → D.sublevel R s') :=
  have hClosed : Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
    nat_neutral_pair_invariant D R hNeutral
  ⟨hClosed,
   fun s hs => (neutral_pair_gfp_viability D R natOrderedScale_rightCancellative hNeutral (fun _ h => h) hs).1,
   fun s s' as hs hTr => (neutral_pair_gfp_viability D R natOrderedScale_rightCancellative hNeutral (fun _ h => h) hs).2 s' ⟨as, hTr⟩⟩

/-- Cyclic two-component dissipative sublevel preservation via `Daoli.Target.«偶环中和守核»`. -/
theorem object_coupled_dissipative_preserves_sublevel
    {X₁ : Type u} {U₁ : Type v} {Y₁ : Type w}
    {X₂ : Type z} {U₂ : Type v₂} {Y₂ : Type w₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat)
    (hNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      D₁.inRate u₁ (D₁.out x₁ u₁) + D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      D₁.outRate u₁ (D₁.out x₁ u₁) + D₂.outRate u₂ (D₂.out x₂ u₂)) :
    Daoli.Target.«闭» ((coupledPair D₁ D₂).allowedStepRel Allowed)
        (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R) ∧
      (∀ x₁ x₂, D₁.storage x₁ + D₂.storage x₂ ≤ R →
        Daoli.Target.«核»
          (Daoli.Target.«守步» ((coupledPair D₁ D₂).allowedStepRel Allowed)
            (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R))
          (x₁, x₂)) ∧
      (∀ x₁ x₂ x₁' x₂' us, D₁.storage x₁ + D₂.storage x₂ ≤ R →
        Trace ((coupledPair D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
        D₁.storage x₁' + D₂.storage x₂' ≤ R) :=
  Daoli.Target.«偶环中和守核» D₁ D₂ Allowed R hNeutral

/-- Direct `Nat` reserve floor conservation for `ObservableObject` steps (`0` axioms). -/
theorem object_step_reserve_preserves_floor
    {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k)
    {s t : S} {inflow outflow : Nat}
    (hFloor : obj.reserveSafe s)
    (hBalance : obj.reserve s + inflow ≤ obj.reserve t + outflow)
    (hNet : outflow ≤ inflow) :
    obj.reserveSafe t :=
  Nat.le_trans hFloor
    (Becoming.le_of_add_le_add_right outflow
      (Nat.le_trans
        (Nat.add_le_add (Nat.le_refl (obj.reserve s)) hNet)
        hBalance))

/-- **Theorem 4 (`AG EF` Open-Future Preserved Under Revocable Handoff):**
If `obj₁` maintains `OpenFuture` at `s₀` for target family `T` and `handoff` is a revocable
`Daoli.Target.HandoffMap` from `obj₁.proc` to `obj₂.proc`, then `obj₂` preserves `OpenFuture`
at `c₀` for the lifted target family `liftTargets handoff.proj T`. -/
theorem object_open_future_preserved_under_handoff
    {S : Type u} {O₁ : Type v} {A : Type w} {k₁ : Nat}
    {C : Type z} {O₂ : Type v₂} {B : Type w₂} {k₂ : Nat}
    (obj₁ : ObservableObject S O₁ A k₁)
    (obj₂ : ObservableObject C O₂ B k₂)
    {T : (S → Prop) → Prop} {s₀ : S} {c₀ : C}
    (hOpen : Daoli.Target.«返» obj₁.proc T s₀)
    (handoff : Daoli.Target.HandoffMap obj₁.proc obj₂.proc s₀ c₀) :
    Daoli.Target.«返» obj₂.proc (liftTargets handoff.proj T) c₀ :=
  Daoli.Target.«撤接保返» handoff.proj hOpen handoff.revocable

/-- **Theorem 5 (Firewall 1 — Finite `StepLedger` Prefixes Never Certify Eternal Properties):**
Any finite-window monitor `M` over `StepLedger` trajectories that is closed under `T`-prefix
equality cannot both soundly and completely decide a tail-splitting property `P`. -/
theorem object_finite_ledger_never_eternal
    {S : Type u} {O : Type v} {A : Type w} {k : Nat}
    (obj : ObservableObject S O A k) (T : Nat)
    (M : (Nat → StepLedger obj) → Prop)
    (hWin : Daoli.Target.«闭» (Daoli.Native.«窗同» T) M)
    (P : (Nat → StepLedger obj) → Prop)
    {tr₁ tr₂ : Nat → StepLedger obj}
    (hPre : Daoli.Native.«窗同» T tr₁ tr₂)
    (hGood : P tr₁) (hBad : ¬ P tr₂) :
    ((∀ tr, P tr → M tr) → M tr₂) ∧ ¬ (∀ tr, M tr ↔ P tr) :=
  Daoli.Target.«窗验不证全» T M hWin P hPre hGood hBad

/-- **Theorem 6 (Firewall 2 — Dynamics Cannot Entail Normative Commitments):**
Any dynamical law over `ObservableObject` that is parameter-independent (`Daoli.Target.«独»`)
and admits a counter-parameter `v₀` violating `normTarget` never entails `normTarget`. -/
theorem object_dynamics_cannot_entail_normative
    {S : Type u} {O : Type v} {A : Type w} {k : Nat} {V : Type z}
    {law normTarget : ObservableObject S O A k → V → Prop}
    (hInd : Daoli.Target.«独» law)
    {obj : ObservableObject S O A k} {v v₀ : V}
    (hHold : law obj v) (hFail : ¬ normTarget obj v₀) :
    ¬ (∀ obj' v', law obj' v' → normTarget obj' v') :=
  Daoli.Target.«独不推义» hInd hHold hFail

end Daoli.DSL.Object
