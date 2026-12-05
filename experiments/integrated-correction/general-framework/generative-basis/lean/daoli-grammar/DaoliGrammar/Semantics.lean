/-
Cognitive-Generative Grammar (CGG v1.0) — Relational & Stratified Semantics.
Init-only (0 axioms).
-/
import DaoliGrammar.Syntax
import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal -- strictly K_6c Wall-4 diagonalization boundary marker

set_option genInjectivity false

namespace CognitiveGrammar

universe u v w

/-- Primitive relation / condition unfolding. -/
abbrev Rel (α : Type u) := α → α → Prop

/-- Equivalence class predicate structure (Class / 类). -/
structure ClassRel (α : Type u) where
  rel : Rel α
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

abbrev seqRel {α : Type u} (R S : Rel α) : Rel α :=
  fun x z => ∃ y, R x y ∧ S y z

abbrev meetRel {α : Type u} (R S : Rel α) : Rel α :=
  fun x y => R x y ∧ S x y

abbrev converseRel {α : Type u} (R : Rel α) : Rel α :=
  fun x y => R y x

abbrev mutualRel {α : Type u} (R : Rel α) : Rel α :=
  fun x y => R x y ∧ R y x

/-- 能<R>: domain projection (agentive / enabling pole of a relation). -/
abbrev domProjSem {α : Type u} (R : Rel α) : α → Prop :=
  fun x => ∃ y, R x y

/-- 所<R>: codomain projection (patient / generated pole of a relation). -/
abbrev codProjSem {α : Type u} (R : Rel α) : α → Prop :=
  fun y => ∃ x, R x y

/-- 续[R, E]: continuation relative to a class E. -/
abbrev contRel {α : Type u} (R : Rel α) (E : ClassRel α) : Rel α :=
  meetRel R E.rel

/-- Grounded directly onto `Becoming.Kernel.Modal.Box` (`rfl` identity). -/
abbrev boxOp {α : Type u} (R : Rel α) (P : α → Prop) : α → Prop :=
  Becoming.Kernel.Modal.Box R P

/-- Grounded directly onto `Becoming.Kernel.Modal.Diamond` (`rfl` identity). -/
abbrev diaOp {α : Type u} (R : Rel α) (P : α → Prop) : α → Prop :=
  Becoming.Kernel.Modal.Diamond R P

/-- Grounded directly onto `Becoming.Kernel.Modal.Closed` (`rfl` identity). -/
abbrev closedPred {α : Type u} (R : Rel α) (P : α → Prop) : Prop :=
  Becoming.Kernel.Modal.Closed R P

/-- Reflexive-transitive reachability grounded onto `Becoming.Kernel.FiniteCounting.Reach`. -/
abbrev Reach {α : Type u} (R : Rel α) (x y : α) : Prop :=
  x = y ∨ Becoming.Kernel.FiniteCounting.Reach R x y

theorem Reach.refl {α : Type u} {R : Rel α} (x : α) : Reach R x x :=
  Or.inl rfl

theorem Reach.step {α : Type u} {R : Rel α} {x y z : α}
    (hxy : R x y) (hyz : Reach R y z) : Reach R x z :=
  match hyz with
  | .inl hEq => Or.inr (.one (hEq ▸ hxy))
  | .inr hMore => Or.inr (.more hxy hMore)

theorem Reach.recOn {α : Type u} {R : Rel α} {motive : α → α → Prop}
    {x y : α} (h : Reach R x y)
    (hrefl : ∀ z, motive z z)
    (hstep : ∀ {a b c : α}, R a b → Reach R b c → motive b c → motive a c) :
    motive x y := by
  cases h with
  | inl hEq => exact hEq ▸ hrefl x
  | inr hr =>
    induction hr with
    | one rab => exact hstep rab (Reach.refl _) (hrefl _)
    | more rab rbc ih => exact hstep rab (Or.inr rbc) ih

/-- Grounded directly onto `Becoming.Kernel.Modal.MonotoneOp` (`rfl` identity). -/
abbrev MonotoneOp {α : Type u} (F : (α → Prop) → (α → Prop)) : Prop :=
  Becoming.Kernel.Modal.MonotoneOp F

/-- Grounded directly onto `Becoming.Kernel.Modal.PostFixed` (`rfl` identity). -/
abbrev PostFixed {α : Type u} (F : (α → Prop) → (α → Prop)) (K : α → Prop) : Prop :=
  Becoming.Kernel.Modal.PostFixed F K

/-- 核 / 生生: grounded directly onto `Becoming.Kernel.Modal.Gfp` (`rfl` identity). -/
abbrev Gfp {α : Type u} (F : (α → Prop) → (α → Prop)) : α → Prop :=
  Becoming.Kernel.Modal.Gfp F

/-- Grounded directly onto `Becoming.Kernel.Modal.guardBoxOp` (`rfl` identity). -/
abbrev guardBoxOp {α : Type u} (R : Rel α) (G : α → Prop) : (α → Prop) → (α → Prop) :=
  Becoming.Kernel.Modal.guardBoxOp R G

/-! ## Abstraction I: Coarse-Graining / Quotient Nominalization -/

abbrev FiberEq {X : Type u} {S : Type v} (π : X → S) : Rel X :=
  fun x y => π x = π y

abbrev FactorsThrough {X : Type u} {S : Type v} (π : X → S) (P : X → Prop) : Prop :=
  ∃ Q : S → Prop, ∀ x, P x ↔ Q (π x)

abbrev HasSection {X : Type u} {S : Type v} (π : X → S) (sec : S → X) : Prop :=
  ∀ x, π (sec (π x)) = π x

/-! ## Abstraction II: Higher-Order Reification (No-Loss Lifting) -/

structure DynObj (α : Type u) (β : Type v) : Type (max u v) where
  fn : α → β

def reifyDyn {α : Type u} {β : Type v} (f : α → β) : DynObj α β :=
  ⟨f⟩

def unfoldDyn {α : Type u} {β : Type v} (obj : DynObj α β) : α → β :=
  obj.fn

def metaApply {α : Type u} {β : Type v} {γ : Type w}
    (F : DynObj (DynObj α β) γ) (f : α → β) : γ :=
  F.fn (reifyDyn f)

/-- Arbitrary-order recursive tower: dynamics at order n becomes an object at order n + 1. -/
def OrderTower : Nat → Type u → Type u
  | 0, α => α
  | n + 1, α => DynObj (OrderTower n α) (OrderTower n α)

def liftStep {n : Nat} {α : Type u} (f : OrderTower n α → OrderTower n α) :
    OrderTower (n + 1) α :=
  reifyDyn f

def unfoldStep {n : Nat} {α : Type u} (obj : OrderTower (n + 1) α) :
    OrderTower n α → OrderTower n α :=
  unfoldDyn obj

/-! ## Concrete Witnesses: River Persistence & 5-Stage Sheng Tower -/

structure RiverState where
  waterId : Nat
  shape : Bool

def riverStep (s : RiverState) : RiverState :=
  { waterId := s.waterId + 1, shape := s.shape }

def riverStepRel : Rel RiverState :=
  fun s s' => s' = riverStep s

def riverClass : ClassRel RiverState where
  rel s1 s2 := s1.shape = s2.shape
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

def riverIter (s : RiverState) : Nat → RiverState
  | 0 => s
  | n + 1 => riverStep (riverIter s n)

/-- Concrete 5-stage cognitive abstraction chain:
    生 (step) -> 生长 (order-1 object) -> 生长规律 (order-2 law) ->
    规律的演化 (order-3 meta-change) -> 演化规律 (order-4 invariant law). -/
structure ShengTowerWitness (α : Type u) where
  stage1Process : α → α
  stage2Object : OrderTower 1 α
  stage3Law : OrderTower 2 α
  stage4MetaEvolution : OrderTower 3 α
  stage5EvolutionLaw : OrderTower 4 α

def buildShengTower {α : Type u} (step : α → α) : ShengTowerWitness α :=
  let obj1 : OrderTower 1 α := liftStep step
  let law2 : OrderTower 2 α := liftStep (fun x : OrderTower 1 α => x)
  let evo3 : OrderTower 3 α := liftStep (fun f : OrderTower 2 α => f)
  let evoLaw4 : OrderTower 4 α := liftStep (fun g : OrderTower 3 α => g)
  { stage1Process := step
    stage2Object := obj1
    stage3Law := law2
    stage4MetaEvolution := evo3
    stage5EvolutionLaw := evoLaw4 }

/-! ## Firewall Predicates -/

/-- Grounded directly onto `Becoming.Kernel.Modal.ParamIndep` (`rfl` identity). -/
abbrev ParamIndep {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  Becoming.Kernel.Modal.ParamIndep law

abbrev WindowEq {A : Type u} (T : Nat) (tr1 tr2 : Nat → A) : Prop :=
  ∀ t, t ≤ T → tr1 t = tr2 t

/-- Grounded directly onto `Becoming.Kernel.Modal.Closed (WindowEq T)` (`rfl` identity). -/
abbrev WindowClosed {A : Type u} (T : Nat) (M : (Nat → A) → Prop) : Prop :=
  Becoming.Kernel.Modal.Closed (WindowEq T) M

end CognitiveGrammar
