import Dao.Core.Kernel.Continuation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.OneOperator

set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Staged Encounters, Factor Sedimentation, and Scale Relativity

When systems meet and combine without a preset objective, what distinctions can arise, what can
local dissipation clear, and where does goalless dynamics hit an impassable symmetry wall?

**Main theorem.** `behavioralAssocCollapsesStages`: associativity modulo stage-0 equivalence
collapses every higher staged closure back to stage 0 (`assocCollapsesStages` is a corollary;
`nonLiteralBehavioralAssocCollapseWitness` shows literal associativity is strictly stronger,
while `nonAssocInfiniteTowerWitness` gives a non-associative infinite refinement tower).

**Main theorem.** `hammingSupportLowerBound`: under canonical coordinate resets of size at most
`k`, any pair differing on at most `k` sites is erased from `FactorSediment` in one round.
`FactorSediment` is an apartness (`saddleRefutesTransitivity`), yielding a quotient when
cotransitive (`cotransitiveMakesQuotient`), yet accepts all replicated hashes
(`replicatedHashPassesFactorSediment`) while bare self-filtering hits an `Lfp`/`Gfp` dilemma
(`selfFilterLfpGfpDilemma`).

**Main theorem.** `totalResetRecoveryIffExternalAnchor`: wiping all coordinates of a closed agent
eliminates every internal distinction (`totalResetEliminatesAllInternalDistinctions`); across
total agent reset on `A × E`, survival is equivalent to current apartness and external anchoring.

**Main theorem.** `externalParasiteIsomorphismWall`: even with an agent/exterior cut and total
agent reset, symmetric dual exteriors make `swapExt` a process automorphism preserving `CanKeep`,
total reset, and equivariant fixed points, forcing every automorphism-invariant goalless criterion
to equate `extDist₁` and `extDist₂`. Scale expansion can break a local parasite
(`scaleExpansionBreaksLocalParasite`), while closing at any scale re-instantiates the wall
(`scaleClosureRegressWall`).

**Assumes.** Nothing beyond the explicit definitions and hypotheses. **Does not show.** How a
system acquires a preferred exterior or breaks an all-scale dynamical symmetry.
-/

namespace Dao.Core.Structure.EncounterSediment

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Observation Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel Dao.Core.Kernel.Continuation Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit Dao.Core.Kernel.OneOperator

universe u v w x

/-- Bridge an observation function into `Continuation.Same`. -/
def obsAsk {U : Type u} {O : Type v} (obs : U → O) (o : O) (s : U) : Prop := obs s = o

private theorem contextEqObsAskIff {U : Type u} {O : Type v} (obs : U → O) {s t : U} :
    ContextEq (obsAsk obs) s t ↔ obs s = obs t :=
  ⟨fun h => ((h (obs s)).mp rfl).symm, fun h _ => ⟨fun hs => h.symm.trans hs, fun ht => h.trans ht⟩⟩

/-! ## 1. Port coupling conservation and staged behavioral associativity -/

structure PortMachine (S : Type u) (I : Type v) (O : Type w) where
  step : S → I → S
  out  : S → O

def coupleStep {SX IX OX SY IY OY E : Type u}
    (MX : PortMachine SX IX OX) (MY : PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY) (p : SX × SY) (e : E) : SX × SY :=
  (MX.step p.1 (wireX e (MY.out p.2)), MY.step p.2 (wireY e (MX.out p.1)))

def coupleOut {SX IX OX SY IY OY : Type u}
    (MX : PortMachine SX IX OX) (MY : PortMachine SY IY OY) (p : SX × SY) : OX × OY :=
  (MX.out p.1, MY.out p.2)

/-- Bidirectional port coupling preserves product all-port congruence (never refines it). -/
theorem portCouplingPreservesAllCongruence {SX IX OX SY IY OY E : Type u}
    (MX : PortMachine SX IX OX) (MY : PortMachine SY IY OY)
    (wireX : E → OY → IX) (wireY : E → OX → IY) {x₁ x₂ : SX} {y₁ y₂ : SY}
    (hx : Same MX.step (obsAsk MX.out) x₁ x₂) (hy : Same MY.step (obsAsk MY.out) y₁ y₂) :
    Same (coupleStep MX MY wireX wireY) (obsAsk (coupleOut MX MY)) (x₁, y₁) (x₂, y₂) :=
  sameOfClosed (fun p q => Same MX.step (obsAsk MX.out) p.1 q.1 ∧ Same MY.step (obsAsk MY.out) p.2 q.2)
    (fun _ _ ⟨h1, h2⟩ =>
      (contextEqObsAskIff (coupleOut MX MY)).mpr
        (Prod.ext ((contextEqObsAskIff MX.out).mp (sameNow h1))
                  ((contextEqObsAskIff MY.out).mp (sameNow h2))))
    (fun _ q ⟨h1, h2⟩ e =>
      have ox := (contextEqObsAskIff MX.out).mp (sameNow h1)
      have oy := (contextEqObsAskIff MY.out).mp (sameNow h2)
      ⟨Eq.subst (motive := fun z => Same MX.step (obsAsk MX.out) _ (MX.step q.1 (wireX e z))) oy (sameStep h1 _),
       Eq.subst (motive := fun z => Same MY.step (obsAsk MY.out) _ (MY.step q.2 (wireY e z))) ox (sameStep h2 _)⟩)
    (x₁, y₁) (x₂, y₂) ⟨hx, hy⟩

section Staged
variable {U : Type u} {O : Type v}

/-- Cumulative stage-`n` partner generation from initial seed predicate `G₀`. -/
def Gen (meet : U → U → U) (G₀ : U → Prop) : Nat → U → Prop
  | 0, u => G₀ u
  | n + 1, u => Gen meet G₀ n u ∨
      Exists fun a => Exists fun b => Gen meet G₀ n a ∧ Gen meet G₀ n b ∧ u = meet a b

def stageStep (meet : U → U → U) (G₀ : U → Prop) (n : Nat) (s : U) :
    { u // Gen meet G₀ n u } ⊕ { u // Gen meet G₀ n u } → U
  | .inl ⟨u, _⟩ => meet s u
  | .inr ⟨u, _⟩ => meet u s

def StageSame (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) (n : Nat) : U → U → Prop :=
  Same (stageStep meet G₀ n) (obsAsk obs)

theorem stageSameAntitone (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) (n : Nat)
    {s t : U} (h : StageSame meet obs G₀ (n + 1) s t) : StageSame meet obs G₀ n s t :=
  sameOfClosed (StageSame meet obs G₀ (n + 1)) (fun _ _ e => sameNow e)
    (fun _ _ e act => match act with
      | .inl ⟨u, hu⟩ => sameStep e (.inl ⟨u, Or.inl hu⟩)
      | .inr ⟨u, hu⟩ => sameStep e (.inr ⟨u, Or.inl hu⟩)) s t h

private theorem stageSameToZero (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) :
    ∀ n {s t : U}, StageSame meet obs G₀ n s t → StageSame meet obs G₀ 0 s t
  | 0, _, _, h => h
  | n + 1, _, _, h => stageSameToZero meet obs G₀ n (stageSameAntitone meet obs G₀ n h)

def BehavioralAssoc (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) : Prop :=
  ∀ a b c, StageSame meet obs G₀ 0 (meet (meet a b) c) (meet a (meet b c))

private theorem behavioralAssocPreservesGen (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    (hBA : BehavioralAssoc meet obs G₀) :
    ∀ n u, Gen meet G₀ n u → ∀ s t, StageSame meet obs G₀ 0 s t →
      StageSame meet obs G₀ 0 (meet s u) (meet t u) ∧ StageSame meet obs G₀ 0 (meet u s) (meet u t)
  | 0, u, hu, _, _, hst => ⟨sameStep hst (.inl ⟨u, hu⟩), sameStep hst (.inr ⟨u, hu⟩)⟩
  | n + 1, u, Or.inl hOld, s, t, hst => behavioralAssocPreservesGen meet obs G₀ hBA n u hOld s t hst
  | n + 1, _, Or.inr ⟨a, b, ha, hb, heq⟩, s, t, hst => by
      cases heq
      have hsa := (behavioralAssocPreservesGen meet obs G₀ hBA n a ha s t hst).1
      have hsab := (behavioralAssocPreservesGen meet obs G₀ hBA n b hb _ _ hsa).1
      have hbs := (behavioralAssocPreservesGen meet obs G₀ hBA n b hb s t hst).2
      have habs := (behavioralAssocPreservesGen meet obs G₀ hBA n a ha _ _ hbs).2
      exact ⟨fun k => ((hBA s a b k).symm.trans (hsab k)).trans (hBA t a b k),
             fun k => ((hBA a b s k).trans (habs k)).trans (hBA a b t k).symm⟩

/-- Behavioral associativity modulo `StageSame 0` collapses every higher stage back to stage 0. -/
theorem behavioralAssocCollapsesStages (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    (hBA : BehavioralAssoc meet obs G₀) :
    ∀ n s t, StageSame meet obs G₀ n s t ↔ StageSame meet obs G₀ 0 s t := fun n s t =>
  ⟨stageSameToZero meet obs G₀ n,
   sameOfClosed (StageSame meet obs G₀ 0) (fun _ _ e => sameNow e)
     (fun p q e act => match act with
       | .inl ⟨u, hu⟩ => (behavioralAssocPreservesGen meet obs G₀ hBA n u hu p q e).1
       | .inr ⟨u, hu⟩ => (behavioralAssocPreservesGen meet obs G₀ hBA n u hu p q e).2) s t⟩

/-- Literal associativity collapses every staged encounter closure. -/
theorem assocCollapsesStages (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    (hAssoc : ∀ a b c, meet (meet a b) c = meet a (meet b c)) :
    ∀ n s t, StageSame meet obs G₀ n s t ↔ StageSame meet obs G₀ 0 s t :=
  behavioralAssocCollapsesStages meet obs G₀ fun a b c =>
    Eq.subst (motive := fun z => StageSame meet obs G₀ 0 (meet (meet a b) c) z) (hAssoc a b c) (fun _ => Iff.rfl)

end Staged

inductive Tri where | z0 | z1 | z2

def triObs : Tri → Bool | .z0 => false | .z1 => true | .z2 => true

def triMeet : Tri → Tri → Tri
  | .z0, .z0 => .z0 | .z0, .z1 => .z1 | .z0, .z2 => .z1
  | .z1, .z0 => .z2 | .z1, .z1 => .z1 | .z1, .z2 => .z1
  | .z2, .z0 => .z2 | .z2, .z1 => .z1 | .z2, .z2 => .z1

/-- Minimal 3-state sharpness witness: literally non-associative, yet behaviorally associative. -/
theorem nonLiteralBehavioralAssocCollapseWitness :
    let G₀ : Tri → Prop := fun _ => True
    (triMeet (triMeet .z0 .z1) .z0 ≠ triMeet .z0 (triMeet .z1 .z0)) ∧
    BehavioralAssoc triMeet triObs G₀ ∧
    (¬ StageSame triMeet triObs G₀ 0 .z0 .z1) ∧
    (∀ n s t, StageSame triMeet triObs G₀ n s t ↔ StageSame triMeet triObs G₀ 0 s t) := by
  intro G₀
  have hOM : ∀ a b : Tri, triObs (triMeet a b) = (triObs a || triObs b) := fun a b => by cases a <;> cases b <;> rfl
  have hOf : ∀ s t : Tri, triObs s = triObs t → StageSame triMeet triObs G₀ 0 s t :=
    sameOfClosed (fun s t => triObs s = triObs t) (fun _ _ h => (contextEqObsAskIff triObs).mpr h)
      fun s t h act => match act with
        | .inl u => (hOM s u.1).trans ((congrArg (· || triObs u.1) h).trans (hOM t u.1).symm)
        | .inr u => (hOM u.1 s).trans ((congrArg (triObs u.1 || ·) h).trans (hOM u.1 t).symm)
  have hBA : BehavioralAssoc triMeet triObs G₀ := fun a b c =>
    hOf _ _ (by rw [hOM, hOM, hOM, hOM]; cases triObs a <;> cases triObs b <;> cases triObs c <;> rfl)
  exact ⟨fun h => Tri.noConfusion h, hBA,
         fun h => Bool.noConfusion ((contextEqObsAskIff triObs).mp (sameNow h)),
         behavioralAssocCollapsesStages triMeet triObs G₀ hBA⟩

/-- Three-line single-seed non-associative encounter on `Option Nat`.
Honest boundary: this construction is simultaneously an arithmetic combinatorial-junk generator. -/
def towerObs : Option Nat → Bool | none => true | some _ => false
def towerSeed : Option Nat → Prop := fun u => u = some 0

def towerMeet : Option Nat → Option Nat → Option Nat
  | none, _ => none | _, none => none
  | some a, some b => match Nat.beq a b, Nat.beq a (b + 1) with
    | true, _ => some (a + 1) | false, true => none | false, false => some a

private theorem natBeqRefl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl | n + 1 => natBeqRefl n

private theorem natBeqFalseOfNe : ∀ {a b : Nat}, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h | 0, _ + 1, _ => rfl | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natBeqFalseOfNe (a := a) (b := b) (fun e => h (congrArg Nat.succ e))

private theorem towerGenBound :
    ∀ n u, Gen towerMeet towerSeed n u → u = none ∨ Exists fun k => u = some k ∧ k ≤ n
  | 0, _, rfl => Or.inr ⟨0, rfl, Nat.le_refl 0⟩
  | n + 1, u, Or.inl h => (towerGenBound n u h).elim Or.inl fun ⟨k, hk, hl⟩ => Or.inr ⟨k, hk, Nat.le_succ_of_le hl⟩
  | n + 1, _, Or.inr ⟨a, b, ha, hb, heq⟩ => by
      cases heq
      match towerGenBound n a ha, towerGenBound n b hb with
      | Or.inl h, _ => cases h; exact Or.inl rfl
      | _, Or.inl h => cases h; cases a <;> exact Or.inl rfl
      | Or.inr ⟨ka, hka, hla⟩, Or.inr ⟨kb, hkb, _⟩ =>
        cases hka; cases hkb; dsimp only [towerMeet]
        cases Nat.beq ka kb with
        | true => exact Or.inr ⟨ka + 1, rfl, Nat.succ_le_succ hla⟩
        | false => cases Nat.beq ka (kb + 1) with
          | true => exact Or.inl rfl | false => exact Or.inr ⟨ka, rfl, Nat.le_succ_of_le hla⟩

private theorem towerGenSome : ∀ n, Gen towerMeet towerSeed n (some n)
  | 0 => rfl
  | n + 1 => Or.inr ⟨some n, some n, towerGenSome n, towerGenSome n, by dsimp only [towerMeet]; rw [natBeqRefl n]⟩

private theorem towerMeetSelf {a b : Nat} (h1 : a ≠ b) (h2 : a ≠ b + 1) :
    towerMeet (some a) (some b) = some a := by
  dsimp only [towerMeet]; rw [natBeqFalseOfNe h1, natBeqFalseOfNe h2]

/-- Single-seed non-associative encounter yields an infinite strict refinement tower (and
simultaneously demonstrates that staged encounter alone generates combinatorial junk). -/
theorem nonAssocInfiniteTowerWitness :
    ∀ n : Nat, Exists fun s => Exists fun t =>
      StageSame towerMeet towerObs towerSeed n s t ∧
      ¬ StageSame towerMeet towerObs towerSeed (n + 1) s t := by
  intro n
  have neLt : ∀ {a b : Nat}, a < b → a ≠ b := fun h e => Nat.lt_irrefl _ (e ▸ h)
  refine ⟨some (n + 2), some (n + 3), ?_, ?_⟩
  · refine sameOfClosed (fun p q => p = q ∨ (p = some (n + 2) ∧ q = some (n + 3)))
      (fun p q h => h.elim (fun e => e ▸ fun _ => Iff.rfl)
        (fun ⟨hp, hq⟩ => by cases hp; cases hq; exact (contextEqObsAskIff towerObs).mpr rfl))
      ?_ (some (n + 2)) (some (n + 3)) (Or.inr ⟨rfl, rfl⟩)
    intro p q h act
    cases h with
    | inl e => cases e; exact Or.inl rfl
    | inr hp =>
      cases hp.1; cases hp.2
      cases act with
      | inl u =>
        rcases u with ⟨u, hu⟩
        match towerGenBound n u hu with
        | Or.inl e => cases e; exact Or.inl rfl
        | Or.inr ⟨k, hk, hl⟩ =>
          cases hk
          have h1 : k + 1 < n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le hl)
          have h2 : k + 1 < n + 3 := Nat.lt_trans h1 (Nat.lt_succ_self _)
          exact Or.inr ⟨towerMeetSelf (fun e => neLt (Nat.lt_trans (Nat.lt_succ_self k) h1) e.symm) (fun e => neLt h1 e.symm),
                        towerMeetSelf (fun e => neLt (Nat.lt_trans (Nat.lt_succ_self k) h2) e.symm) (fun e => neLt h2 e.symm)⟩
      | inr u =>
        rcases u with ⟨u, hu⟩
        match towerGenBound n u hu with
        | Or.inl e => cases e; exact Or.inl rfl
        | Or.inr ⟨k, hk, hl⟩ =>
          cases hk
          have h1 : k < n + 2 := Nat.lt_trans (Nat.lt_succ_of_le hl) (Nat.lt_succ_self _)
          have h2 : k < n + 3 := Nat.lt_trans h1 (Nat.lt_succ_self _)
          exact Or.inl ((towerMeetSelf (neLt h1) (neLt (Nat.lt_trans h1 (Nat.lt_succ_self _)))).trans
            (towerMeetSelf (neLt h2) (neLt (Nat.lt_trans h2 (Nat.lt_succ_self _)))).symm)
  · intro h
    have hobs := (contextEqObsAskIff towerObs).mp (sameNow (sameStep h (.inl ⟨some (n + 1), towerGenSome (n + 1)⟩)))
    dsimp only [stageStep] at hobs
    have hL : towerMeet (some (n + 2)) (some (n + 1)) = none := by
      dsimp only [towerMeet]
      rw [natBeqFalseOfNe (fun e => neLt (Nat.lt_succ_self (n + 1)) e.symm), natBeqRefl (n + 2)]
    have hR := towerMeetSelf (a := n + 3) (b := n + 1)
      (fun e => neLt (Nat.lt_trans (Nat.lt_succ_self (n + 1)) (Nat.lt_succ_self (n + 2))) e.symm)
      (fun e => neLt (Nat.lt_succ_self (n + 2)) e.symm)
    rw [hL, hR] at hobs; exact Bool.noConfusion hobs

/-! ## 2. Multi-party factor resets, fault-tolerant persistence, and Iron Walls I-a / I-b -/

abbrev FactorState {I : Type u} (V : I → Type v) := ∀ i : I, V i

/-- Constructive coordinatewise apartness (avoids function extensionality). -/
def FactorApart {I : Type u} {V : I → Type v} (s t : FactorState V) : Prop :=
  Exists fun i : I => s i ≠ t i

def memList {α : Type u} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | b :: bs => match decEq a b with | isTrue _ => true | isFalse _ => memList a bs

private theorem memListTrueIff {α : Type u} [DecidableEq α] (a : α) :
    ∀ L : List α, memList a L = true ↔ a ∈ L
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | b :: bs => by
    dsimp only [memList]
    cases decEq a b with
    | isTrue h => exact ⟨fun _ => Eq.subst (motive := fun z => a ∈ z :: bs) h (List.Mem.head bs), fun _ => rfl⟩
    | isFalse hne => exact ⟨fun hm => List.Mem.tail b ((memListTrueIff a bs).mp hm),
        fun hm => by cases hm with | head => exact absurd rfl hne | tail _ ht => exact (memListTrueIff a bs).mpr ht⟩

/-- Synchronous pair lift of a single-state recovery relation. -/
def pairRel {S : Type u} (R : S → S → Prop) (p q : S × S) : Prop := R p.1 q.1 ∧ R p.2 q.2

section Factor
variable {I : Type u} {V : I → Type v} [DecidableEq I]

def coordReset (C : List I) (blank s : FactorState V) : FactorState V :=
  fun i => match memList i C with | true => blank i | false => s i

private theorem coordResetNotMem {C : List I} {blank s : FactorState V} {i : I} (h : i ∉ C) :
    coordReset C blank s i = s i := by
  dsimp only [coordReset]; cases hm : memList i C with
  | true => exact absurd ((memListTrueIff i C).mp hm) h | false => rfl

def wipeK (k : Nat) (blank : FactorState V) (p m : FactorState V × FactorState V) : Prop :=
  m = p ∨ Exists fun C : List I => C.length ≤ k ∧ m = (coordReset C blank p.1, coordReset C blank p.2)

def factorGuard (k : Nat) (blank : FactorState V) (recover : FactorState V → FactorState V → Prop)
    (p : FactorState V × FactorState V) : Prop :=
  FactorApart p.1 p.2 ∧ ∀ m, wipeK k blank p m → FactorApart m.1 m.2 ∧ Exists fun q => pairRel recover m q

/-- Fault-tolerant persistence under `≤ k` coordinate resets, explicitly defined via `BestSound`. -/
def FactorSediment (k : Nat) (blank : FactorState V) (recover : FactorState V → FactorState V → Prop)
    (s t : FactorState V) : Prop :=
  BestSound (seqRel (wipeK k blank) (pairRel recover)) (factorGuard k blank recover) (s, t)

theorem factorSediment_irrefl (k : Nat) (blank : FactorState V)
    (recover : FactorState V → FactorState V → Prop) (s : FactorState V) :
    ¬ FactorSediment k blank recover s s :=
  fun h => match ((bestSoundFor _ _).2 (s, s) h).1 with | ⟨_, hne⟩ => hne rfl

private theorem wipeKSwap {k : Nat} {blank : FactorState V} {s t m₁ m₂ : FactorState V}
    (h : wipeK k blank (s, t) (m₁, m₂)) : wipeK k blank (t, s) (m₂, m₁) :=
  match h with
  | Or.inl e => by cases e; exact Or.inl rfl
  | Or.inr ⟨C, hl, e⟩ => by cases e; exact Or.inr ⟨C, hl, rfl⟩

theorem factorSediment_symm (k : Nat) (blank : FactorState V)
    (recover : FactorState V → FactorState V → Prop) {s t : FactorState V}
    (h : FactorSediment k blank recover s t) : FactorSediment k blank recover t s := by
  have b := bestSoundFor (seqRel (wipeK k blank) (pairRel recover)) (factorGuard k blank recover)
  have cert : SoundFor (seqRel (wipeK k blank) (pairRel recover))
      (fun p => FactorSediment k blank recover p.2 p.1) (factorGuard k blank recover) :=
    ⟨fun p hp q ⟨m, hw, hr⟩ => b.1 (p.2, p.1) hp (q.2, q.1) ⟨(m.2, m.1), wipeKSwap hw, hr.2, hr.1⟩,
     fun p hp =>
       have hg := b.2 (p.2, p.1) hp
       ⟨match hg.1 with | ⟨i, hne⟩ => ⟨i, fun e => hne e.symm⟩,
        fun m hw =>
          have hm := hg.2 (m.2, m.1) (wipeKSwap hw)
          ⟨match hm.1 with | ⟨i, hne⟩ => ⟨i, fun e => hne e.symm⟩,
           match hm.2 with | ⟨q, hq⟩ => ⟨(q.2, q.1), hq.2, hq.1⟩⟩⟩⟩
  exact cert.withinBest (t, s) h

/-- Differing coordinates covered by a list `C` of length `≤ k` collapse in one reset round. -/
theorem hammingSupportLowerBound (k : Nat) (blank : FactorState V)
    (recover : FactorState V → FactorState V → Prop) {s t : FactorState V}
    (C : List I) (hLen : C.length ≤ k) (hCover : ∀ i, i ∉ C → s i = t i) :
    ¬ FactorSediment k blank recover s t := by
  intro h
  have ⟨i, hne⟩ := (((bestSoundFor _ _).2 (s, t) h).2 (coordReset C blank s, coordReset C blank t) (Or.inr ⟨C, hLen, rfl⟩)).1
  dsimp only [coordReset] at hne
  cases hm : memList i C with
  | true => rw [hm] at hne; exact hne rfl
  | false => rw [hm] at hne; exact hne (hCover i fun hi => Bool.noConfusion (((memListTrueIff i C).mpr hi).symm.trans hm))

/-- Constructively, cotransitivity on `K` makes `¬ FactorSediment` an equivalence relation on `K`. -/
theorem cotransitiveMakesQuotient (k : Nat) (blank : FactorState V)
    (recover : FactorState V → FactorState V → Prop) (K : FactorState V → Prop)
    (hCo : ∀ a b c, K a → K b → K c →
      FactorSediment k blank recover a c → FactorSediment k blank recover a b ∨ FactorSediment k blank recover b c) :
    (∀ a, K a → ¬ FactorSediment k blank recover a a) ∧
    (∀ a b, K a → K b → ¬ FactorSediment k blank recover a b → ¬ FactorSediment k blank recover b a) ∧
    (∀ a b c, K a → K b → K c →
      ¬ FactorSediment k blank recover a b → ¬ FactorSediment k blank recover b c → ¬ FactorSediment k blank recover a c) :=
  ⟨fun a _ => factorSediment_irrefl k blank recover a,
   fun _ _ _ _ hab hba => hab (factorSediment_symm k blank recover hba),
   fun a b c ha hb hc hab hbc hac => (hCo a b c ha hb hc hac).elim hab hbc⟩

/-- Under decidability of `FactorSediment`, cotransitivity on `K` is equivalent to transitivity of `¬ FactorSediment`. -/
theorem cotransitiveIffQuotientDecidable (k : Nat) (blank : FactorState V)
    (recover : FactorState V → FactorState V → Prop)
    [decSed : ∀ a b, Decidable (FactorSediment k blank recover a b)] (K : FactorState V → Prop) :
    (∀ a b c, K a → K b → K c →
      FactorSediment k blank recover a c → FactorSediment k blank recover a b ∨ FactorSediment k blank recover b c) ↔
    (∀ a b c, K a → K b → K c →
      ¬ FactorSediment k blank recover a b → ¬ FactorSediment k blank recover b c → ¬ FactorSediment k blank recover a c) :=
  ⟨fun h => (cotransitiveMakesQuotient k blank recover K h).2.2,
   fun hTr a b c ha hb hc hac => match decSed a b with
     | isTrue h => Or.inl h
     | isFalse hab => match decSed b c with
       | isTrue h => Or.inr h | isFalse hbc => absurd hac (hTr a b c ha hb hc hab hbc)⟩

end Factor

/-! ### Majority-vote replication (Iron Wall I-a and 3-state saddle witness) -/

private theorem memConsElim {α : Type u} {a b : α} {L : List α} (h : a ∈ b :: L) : a = b ∨ a ∈ L := by
  cases h with | head => exact Or.inl rfl | tail _ ht => exact Or.inr ht

private def predList {n : Nat} : List (Fin (n + 1)) → List (Fin n)
  | [] => [] | ⟨0, _⟩ :: xs => predList xs | ⟨m + 1, hm⟩ :: xs => ⟨m, Nat.lt_of_succ_lt_succ hm⟩ :: predList xs

private theorem predListLen {n : Nat} :
    ∀ L : List (Fin (n + 1)), (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∈ L → (predList L).length < L.length
  | [], h => nomatch h
  | ⟨0, _⟩ :: xs, _ =>
    have hle : ∀ M : List (Fin (n + 1)), (predList M).length ≤ M.length := fun M => by
      induction M with | nil => exact Nat.le_refl 0 | cons a _ ih => cases a with | mk v _ => cases v with | zero => exact Nat.le_succ_of_le ih | succ _ => exact Nat.succ_le_succ ih
    Nat.lt_succ_of_le (hle xs)
  | ⟨_ + 1, _⟩ :: xs, h => (memConsElim h).elim
      (fun e => Nat.noConfusion (congrArg Fin.val e))
      (fun ht => Nat.succ_lt_succ (predListLen xs ht))

private theorem predListMem {n : Nat} {j : Fin n} : ∀ {L : List (Fin (n + 1))}, Fin.succ j ∈ L → j ∈ predList L
  | [], h => nomatch h
  | ⟨0, _⟩ :: _, h => (memConsElim h).elim (fun e => Nat.noConfusion (congrArg Fin.val e)) predListMem
  | ⟨m + 1, hm⟩ :: _, h => (memConsElim h).elim
      (fun e => (Fin.ext (Nat.succ.inj (congrArg Fin.val e)) : j = ⟨m, Nat.lt_of_succ_lt_succ hm⟩) ▸ List.Mem.head _)
      (fun ht => List.Mem.tail _ (predListMem ht))

private theorem existsFinNotMem : ∀ (n : Nat) (L : List (Fin n)), L.length < n → Exists fun i : Fin n => i ∉ L
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, L, h => match hm : memList (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) L with
    | false => ⟨⟨0, Nat.zero_lt_succ n⟩, fun hmem => Bool.noConfusion (((memListTrueIff _ L).mpr hmem).symm.trans hm)⟩
    | true =>
      have ⟨j, hj⟩ := existsFinNotMem n (predList L) (Nat.lt_of_lt_of_le (predListLen L ((memListTrueIff _ L).mp hm)) (Nat.le_of_lt_succ h))
      ⟨Fin.succ j, fun hmem => hj (predListMem hmem)⟩

def diag {H : Type u} (k : Nat) (h : H) : FactorState (fun _ : Fin (2 * k + 1) => H) := fun _ => h

def HasMajority {H : Type u} (k : Nat) (s : Fin (2 * k + 1) → H) (h : H) : Prop :=
  Exists fun C : List (Fin (2 * k + 1)) => C.length ≤ k ∧ ∀ i, i ∉ C → s i = h

def majStep {H : Type u} (k : Nat) (s t : FactorState (fun _ : Fin (2 * k + 1) => H)) : Prop :=
  Exists fun h => HasMajority k s h ∧ t = diag k h

private theorem memAppendLeft {α : Type u} {a : α} : ∀ {L₁ : List α} (L₂ : List α), a ∈ L₁ → a ∈ L₁ ++ L₂
  | [], _, h => nomatch h
  | _ :: _, L₂, h => by cases h with | head => exact .head _ | tail _ ht => exact .tail _ (memAppendLeft L₂ ht)

private theorem memAppendRight {α : Type u} {a : α} : ∀ (L₁ : List α) {L₂ : List α}, a ∈ L₂ → a ∈ L₁ ++ L₂
  | [], _, h => h
  | _ :: as, _, h => .tail _ (memAppendRight as h)

private theorem lenAppend {α : Type u} : ∀ (L₁ L₂ : List α), (L₁ ++ L₂).length = L₁.length + L₂.length
  | [], L₂ => (Nat.zero_add L₂.length).symm
  | _ :: as, L₂ => (congrArg Nat.succ (lenAppend as L₂)).trans (Nat.succ_add as.length L₂.length).symm

theorem majStepDeterministic {H : Type u} (k : Nat) {s t₁ t₂ : FactorState (fun _ : Fin (2 * k + 1) => H)}
    (h₁ : majStep k s t₁) (h₂ : majStep k s t₂) : t₁ = t₂ := by
  rcases h₁ with ⟨a, ⟨C₁, hL₁, ha⟩, rfl⟩; rcases h₂ with ⟨b, ⟨C₂, hL₂, hb⟩, rfl⟩
  have h2k : k + k + 1 = 2 * k + 1 := congrArg Nat.succ (Nat.two_mul k).symm
  have hLen : (C₁ ++ C₂).length < 2 * k + 1 :=
    Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (lenAppend C₁ C₂ ▸ Nat.add_le_add hL₁ hL₂)) h2k
  have ⟨i, hi⟩ := existsFinNotMem (2 * k + 1) (C₁ ++ C₂) hLen
  exact congrArg (diag k) ((ha i fun h => hi (memAppendLeft C₂ h)).symm.trans (hb i fun h => hi (memAppendRight C₁ h)))

/-- Iron Wall I-a: `(2k + 1)`-fold diagonal replication with majority vote makes every `h₁ ≠ h₂`
pass `FactorSediment` (physical persistence is blind to replicated hash junk). -/
theorem replicatedHashPassesFactorSediment {H : Type u} (h₀ : H) (k : Nat) {h₁ h₂ : H} (hne : h₁ ≠ h₂) :
    FactorSediment k (diag k h₀) (majStep k) (diag k h₁) (diag k h₂) := by
  have h2k : k + k + 1 = 2 * k + 1 := congrArg Nat.succ (Nat.two_mul k).symm
  have hLt : ∀ C : List (Fin (2 * k + 1)), C.length ≤ k → C.length < 2 * k + 1 := fun C hL =>
    Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (Nat.le_trans hL (Nat.le_add_right k k))) h2k
  have cert : SoundFor (seqRel (wipeK k (diag k h₀)) (pairRel (majStep k)))
      (fun p => Exists fun a => Exists fun b => a ≠ b ∧ p.1 = diag k a ∧ p.2 = diag k b)
      (factorGuard k (diag k h₀) (majStep k)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p₁, p₂⟩ ⟨a, b, hab, hp1, hp2⟩ q ⟨m, hw, hr1, hr2⟩
      cases hp1; cases hp2
      cases hw with
      | inl e => cases e; exact ⟨a, b, hab, majStepDeterministic k hr1 ⟨a, ⟨[], Nat.zero_le k, fun _ _ => rfl⟩, rfl⟩,
          majStepDeterministic k hr2 ⟨b, ⟨[], Nat.zero_le k, fun _ _ => rfl⟩, rfl⟩⟩
      | inr hC => rcases hC with ⟨C, hL, e⟩; cases e; exact ⟨a, b, hab,
          majStepDeterministic k hr1 ⟨a, ⟨C, hL, fun _ hn => coordResetNotMem (s := diag k a) hn⟩, rfl⟩,
          majStepDeterministic k hr2 ⟨b, ⟨C, hL, fun _ hn => coordResetNotMem (s := diag k b) hn⟩, rfl⟩⟩
    · rintro ⟨p₁, p₂⟩ ⟨a, b, hab, hp1, hp2⟩; cases hp1; cases hp2
      refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩, hab⟩, fun m hw => ?_⟩
      cases hw with
      | inl e => cases e; exact ⟨⟨⟨0, Nat.zero_lt_succ _⟩, hab⟩,
          ⟨(diag k a, diag k b), ⟨a, ⟨[], Nat.zero_le k, fun _ _ => rfl⟩, rfl⟩, ⟨b, ⟨[], Nat.zero_le k, fun _ _ => rfl⟩, rfl⟩⟩⟩
      | inr hC => rcases hC with ⟨C, hL, e⟩; cases e
                  have ⟨i, hi⟩ := existsFinNotMem (2 * k + 1) C (hLt C hL)
                  exact ⟨⟨i, by dsimp only; rw [coordResetNotMem hi, coordResetNotMem hi]; exact hab⟩,
                    ⟨(diag k a, diag k b), ⟨a, ⟨C, hL, fun _ hn => coordResetNotMem (s := diag k a) hn⟩, rfl⟩,
                     ⟨b, ⟨C, hL, fun _ hn => coordResetNotMem (s := diag k b) hn⟩, rfl⟩⟩⟩
  exact cert.withinBest (diag k h₁, diag k h₂) ⟨h₁, h₂, hne, rfl, rfl⟩

/-- Three-state saddle witness on `Fin 3 → Bool`: `¬ FactorSediment` is not transitive. -/
theorem saddleRefutesTransitivity :
    let blank : Fin 3 → Bool := diag 1 false
    let s : Fin 3 → Bool := diag 1 false
    let y : Fin 3 → Bool := fun i => match i.val with | 0 => true | 1 => true | _ => false
    let z : Fin 3 → Bool := diag 1 true
    FactorSediment 1 blank (majStep 1) s z ∧
    ¬ FactorSediment 1 blank (majStep 1) s y ∧ ¬ FactorSediment 1 blank (majStep 1) y z := by
  intro blank s y z
  refine ⟨replicatedHashPassesFactorSediment false 1 Bool.noConfusion, ?_, ?_⟩
  · intro hsy
    have b := bestSoundFor (seqRel (wipeK 1 blank) (pairRel (majStep 1))) (factorGuard 1 blank (majStep 1))
    let C0 : List (Fin 3) := [⟨0, by decide⟩]
    have hyMaj : majStep 1 (coordReset C0 blank y) (diag 1 false) :=
      ⟨false, ⟨[⟨1, by decide⟩], Nat.le_refl 1, fun ⟨v, hv⟩ hnot => by
        cases v with | zero => rfl | succ v => cases v with
          | zero => exact absurd (List.Mem.head []) hnot
          | succ v => cases v with | zero => rfl | succ w =>
            exact absurd hv (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le w)))))⟩, rfl⟩
    exact factorSediment_irrefl 1 blank (majStep 1) (diag 1 false)
      (b.1 (s, y) hsy (diag 1 false, diag 1 false)
        ⟨(coordReset C0 blank s, coordReset C0 blank y), Or.inr ⟨C0, Nat.le_refl 1, rfl⟩,
         ⟨false, ⟨C0, Nat.le_refl 1, fun _ hn => (coordResetNotMem hn : coordReset C0 blank s _ = false)⟩, rfl⟩, hyMaj⟩)
  · exact hammingSupportLowerBound 1 blank (majStep 1) [⟨2, by decide⟩] (Nat.le_refl 1)
      fun ⟨v, hv⟩ hnot => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with
          | zero => exact absurd (List.Mem.head []) hnot
          | succ w => exact absurd hv (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le w)))))

/-! ### Self-filtering `Lfp`/`Gfp` dilemma (Iron Wall I-b) -/

def selfFilterApartOp {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (blank : U)
    (A : U × U → Prop) (p : U × U) : Prop :=
  obs p.1 ≠ obs p.2 ∨ Exists fun u => A (u, blank) ∧ (A (meet p.1 u, meet p.2 u) ∨ A (meet u p.1, meet u p.2))

/-- Iron Wall I-b: bare self-filtering is monotone, yet `Gfp` admits every isolated parasitic
clique while `Lfp` collapses to `obs x ≠ obs y` when initial `obs`-seeds are absorbing. -/
theorem selfFilterLfpGfpDilemma {U : Type u} {O : Type v} (meet : U → U → U) (obs : U → O) (blank : U) :
    MonotoneOp (selfFilterApartOp meet obs blank) ∧
    (∀ C : U × U → Prop,
      (∀ p, C p → Exists fun u => C (u, blank) ∧ (C (meet p.1 u, meet p.2 u) ∨ C (meet u p.1, meet u p.2))) →
      ∀ p, C p → Gfp (selfFilterApartOp meet obs blank) p) ∧
    ((∀ u, obs u ≠ obs blank → ∀ s t, meet s u = meet t u ∧ meet u s = meet u t) →
      ∀ p, Lfp (selfFilterApartOp meet obs blank) p ↔ obs p.1 ≠ obs p.2) :=
  have hMono : MonotoneOp (selfFilterApartOp meet obs blank) := fun _ _ hSub _ h =>
    h.elim Or.inl fun ⟨u, hu, hs⟩ => Or.inr ⟨u, hSub _ hu, hs.elim (fun h1 => Or.inl (hSub _ h1)) (fun h2 => Or.inr (hSub _ h2))⟩
  ⟨hMono, fun C hCl _ hp => ⟨C, fun q hq => Or.inr (hCl q hq), hp⟩, fun hAbs p =>
    ⟨lfpLeast (K := fun q => obs q.1 ≠ obs q.2) (fun q hq => hq.elim id fun ⟨u, hu, hs⟩ =>
      have ⟨hR, hL⟩ := hAbs u hu q.1 q.2
      hs.elim (fun h1 => absurd (congrArg obs hR) h1) (fun h2 => absurd (congrArg obs hL) h2)) p,
     fun hObs => lfpPrefixed hMono p (Or.inl hObs)⟩⟩

def dilemmaMeet : Tri → Tri → Tri
  | .z1, .z0 => .z1 | .z1, .z1 => .z1 | .z1, .z2 => .z1
  | .z0, .z1 => .z1 | .z2, .z1 => .z1
  | .z2, .z2 => .z2 | .z2, .z0 => .z2
  | .z0, .z0 => .z0 | .z0, .z2 => .z0

def dilemmaObs : Tri → Bool | .z0 => false | .z1 => true | .z2 => false

theorem selfFilterDilemmaWitness :
    (dilemmaObs .z1 ≠ dilemmaObs .z0) ∧ (dilemmaObs .z2 = dilemmaObs .z0) ∧
    Gfp (selfFilterApartOp dilemmaMeet dilemmaObs .z0) (.z2, .z0) ∧
    (∀ p, Lfp (selfFilterApartOp dilemmaMeet dilemmaObs .z0) p ↔ dilemmaObs p.1 ≠ dilemmaObs p.2) ∧
    ¬ Lfp (selfFilterApartOp dilemmaMeet dilemmaObs .z0) (.z2, .z0) :=
  have hDil := selfFilterLfpGfpDilemma dilemmaMeet dilemmaObs .z0
  have hLfp := hDil.2.2 fun u hu s t => by
    cases u with | z0 => exact absurd rfl hu | z2 => exact absurd rfl hu | z1 => cases s <;> cases t <;> exact ⟨rfl, rfl⟩
  ⟨Bool.noConfusion, rfl,
   hDil.2.1 (fun q => q = (.z2, .z0)) (fun _ hp => by cases hp; exact ⟨.z2, rfl, Or.inl rfl⟩) _ rfl,
   hLfp, fun h => (hLfp (.z2, .z0)).mp h rfl⟩

/-! ## 3. Total agent reset and exact external anchor characterization -/

/-- Wiping every coordinate of a closed agent eliminates all internal `FactorSediment` distinctions. -/
theorem totalResetEliminatesAllInternalDistinctions {I : Type u} {V : I → Type v} [DecidableEq I]
    (k : Nat) (blank : FactorState V) (recover : FactorState V → FactorState V → Prop)
    (allCoords : List I) (hAll : ∀ i, i ∈ allCoords) (hLen : allCoords.length ≤ k) (s t : FactorState V) :
    ¬ FactorSediment k blank recover s t :=
  hammingSupportLowerBound k blank recover allCoords hLen (fun i hn => absurd (hAll i) hn)

section TotalReset
variable {A : Type u} {E : Type v}

def wipeAgent (blank : A) (s : A × E) : A × E := (blank, s.2)

def resetSync (blank : A) (recover : A × E → A × E → Prop) (p q : (A × E) × (A × E)) : Prop :=
  recover (wipeAgent blank p.1) q.1 ∧ recover (wipeAgent blank p.2) q.2

def ExtAnchorStep (blank : A) (recover : A × E → A × E → Prop) (p q : E × E) : Prop :=
  (Exists fun a₁' => recover (blank, p.1) (a₁', q.1)) ∧ (Exists fun a₂' => recover (blank, p.2) (a₂', q.2))

def ExtImprintApart (blank : A) (recover : A × E → A × E → Prop) (p : E × E) : Prop :=
  (Exists fun t₁ => recover (blank, p.1) t₁) ∧ (Exists fun t₂ => recover (blank, p.2) t₂) ∧
  (∀ t₁ t₂, recover (blank, p.1) t₁ → recover (blank, p.2) t₂ → t₁.1 ≠ t₂.1)

def TotalResetSediment (blank : A) (recover : A × E → A × E → Prop) (s₁ s₂ : A × E) : Prop :=
  BestSound (resetSync blank recover) (fun p => p.1.1 ≠ p.2.1 ∧ ExtImprintApart blank recover (p.1.2, p.2.2)) (s₁, s₂)

def ExternalAnchored (blank : A) (recover : A × E → A × E → Prop) (e₁ e₂ : E) : Prop :=
  BestSound (ExtAnchorStep blank recover) (ExtImprintApart blank recover) (e₁, e₂)

/-- Exact external-anchor characterization of recovery across total agent reset (`e₁ ≠ e₂` necessary). -/
theorem totalResetRecoveryIffExternalAnchor (blank : A) (recover : A × E → A × E → Prop)
    (a₁ a₂ : A) (e₁ e₂ : E) :
    (TotalResetSediment blank recover (a₁, e₁) (a₂, e₂) ↔ a₁ ≠ a₂ ∧ ExternalAnchored blank recover e₁ e₂) ∧
    (ExternalAnchored blank recover e₁ e₂ → e₁ ≠ e₂) :=
  have bT := bestSoundFor (resetSync blank recover) (fun p => p.1.1 ≠ p.2.1 ∧ ExtImprintApart blank recover (p.1.2, p.2.2))
  have bE := bestSoundFor (ExtAnchorStep blank recover) (ExtImprintApart blank recover)
  ⟨⟨fun h => ⟨(bT.2 ((a₁, e₁), (a₂, e₂)) h).1,
      SoundFor.withinBest
        (S := fun pe => Exists fun x₁ => Exists fun x₂ => TotalResetSediment blank recover (x₁, pe.1) (x₂, pe.2))
        ⟨fun pe ⟨x₁, x₂, hx⟩ qe ⟨⟨a₁', h₁⟩, ⟨a₂', h₂⟩⟩ =>
           ⟨a₁', a₂', bT.1 ((x₁, pe.1), (x₂, pe.2)) hx ((a₁', qe.1), (a₂', qe.2)) ⟨h₁, h₂⟩⟩,
         fun pe ⟨x₁, x₂, hx⟩ => (bT.2 ((x₁, pe.1), (x₂, pe.2)) hx).2⟩ (e₁, e₂) ⟨a₁, a₂, h⟩⟩,
    fun ⟨hne, hExt⟩ =>
      SoundFor.withinBest (S := fun p => p.1.1 ≠ p.2.1 ∧ ExternalAnchored blank recover p.1.2 p.2.2)
        ⟨fun p ⟨_, hpE⟩ q ⟨hq1, hq2⟩ =>
           ⟨(bE.2 (p.1.2, p.2.2) hpE).2.2 q.1 q.2 hq1 hq2,
            bE.1 (p.1.2, p.2.2) hpE (q.1.2, q.2.2) ⟨⟨q.1.1, hq1⟩, ⟨q.2.1, hq2⟩⟩⟩,
         fun p ⟨hpne, hpE⟩ => ⟨hpne, bE.2 (p.1.2, p.2.2) hpE⟩⟩ ((a₁, e₁), (a₂, e₂)) ⟨hne, hExt⟩⟩,
   fun hExt heq => by cases heq; have ⟨⟨t₁, ht₁⟩, _, hAp⟩ := bE.2 (e₁, e₁) hExt; exact hAp t₁ t₁ ht₁ ht₁ rfl⟩

end TotalReset

theorem externalAnchorWitness :
    let imprint : Bool × Bool → Bool × Bool → Prop := fun s t => t = (s.2, s.2)
    TotalResetSediment false imprint (true, true) (false, false) ∧
    ¬ TotalResetSediment false imprint (true, true) (false, true) := by
  intro imprint
  have cert : SoundFor (ExtAnchorStep false imprint) (fun p => p.1 ≠ p.2) (ExtImprintApart false imprint) :=
    ⟨fun ⟨_, _⟩ hne ⟨_, _⟩ ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ => by
       have e1 := congrArg Prod.snd h₁; have e2 := congrArg Prod.snd h₂
       dsimp only at e1 e2; rw [e1, e2]; exact hne,
     fun p hne => ⟨⟨(p.1, p.1), rfl⟩, ⟨(p.2, p.2), rfl⟩,
       fun ⟨_, _⟩ ⟨_, _⟩ h₁ h₂ => by
         have e1 := congrArg Prod.fst h₁; have e2 := congrArg Prod.fst h₂
         dsimp only at e1 e2; rw [e1, e2]; exact hne⟩⟩
  exact ⟨(totalResetRecoveryIffExternalAnchor false imprint true false true false).1.mpr
      ⟨Bool.noConfusion, cert.withinBest (true, false) Bool.noConfusion⟩,
    fun h => (totalResetRecoveryIffExternalAnchor false imprint true false true true).2
      ((totalResetRecoveryIffExternalAnchor false imprint true false true true).1.mp h).2 rfl⟩

/-! ## 4. Dynamic external parasite isomorphism wall and scale relativity -/

structure DualExteriorSys (A : Type u) (E : Type v) (Act : Type w) where
  stepA  : A → E → E → Act → Act → A → Prop
  stepE₁ : E → A → Act → E → Prop
  stepE₂ : E → A → Act → E → Prop

def DualExteriorSys.toProcess {A : Type u} {E : Type v} {Act : Type w} (M : DualExteriorSys A E Act) :
    Process (A × E × E) (Act × Act) where
  step s act t := M.stepA s.1 s.2.1 s.2.2 act.1 act.2 t.1 ∧ M.stepE₁ s.2.1 s.1 act.1 t.2.1 ∧ M.stepE₂ s.2.2 s.1 act.2 t.2.2

def DualExteriorSys.SymmetricExterior {A : Type u} {E : Type v} {Act : Type w} (M : DualExteriorSys A E Act) : Prop :=
  (∀ a e₁ e₂ c₁ c₂ a', M.stepA a e₁ e₂ c₁ c₂ a' ↔ M.stepA a e₂ e₁ c₂ c₁ a') ∧
  (∀ e a c e', M.stepE₁ e a c e' ↔ M.stepE₂ e a c e')

def swapExt {A : Type u} {E : Type v} (s : A × E × E) : A × E × E := (s.1, s.2.2, s.2.1)
def swapAct {Act : Type w} (act : Act × Act) : Act × Act := (act.2, act.1)
def extDist₁ {A : Type u} {E : Type v} (s s' : A × E × E) : Prop := s.2.1 ≠ s'.2.1
def extDist₂ {A : Type u} {E : Type v} (s s' : A × E × E) : Prop := s.2.2 ≠ s'.2.2

structure ProcessAuto {S : Type u} {Act : Type v} (P : Process S Act) where
  fwd      : S → S
  inv      : S → S
  actFwd   : Act → Act
  actInv   : Act → Act
  leftInv  : ∀ s, inv (fwd s) = s
  rightInv : ∀ s, fwd (inv s) = s
  actLeft  : ∀ a, actInv (actFwd a) = a
  actRight : ∀ a, actFwd (actInv a) = a
  stepIff  : ∀ s a t, P.step (fwd s) (actFwd a) (fwd t) ↔ P.step s a t

def DualExteriorSys.swapAuto {A : Type u} {E : Type v} {Act : Type w}
    (M : DualExteriorSys A E Act) (hSym : M.SymmetricExterior) : ProcessAuto M.toProcess where
  fwd := swapExt
  inv := swapExt
  actFwd := swapAct
  actInv := swapAct
  leftInv _ := rfl
  rightInv _ := rfl
  actLeft _ := rfl
  actRight _ := rfl
  stepIff _ _ _ :=
    ⟨fun ⟨hA, h1, h2⟩ => ⟨(hSym.1 _ _ _ _ _ _).mpr hA, (hSym.2 _ _ _ _).mpr h2, (hSym.2 _ _ _ _).mp h1⟩,
     fun ⟨hA, h1, h2⟩ => ⟨(hSym.1 _ _ _ _ _ _).mp hA, (hSym.2 _ _ _ _).mpr h2, (hSym.2 _ _ _ _).mp h1⟩⟩

/-- Iron Wall II: symmetric dual exteriors preserve transitions, `CanStep`, `CanKeep`, total agent
reset, equivariant fixed points, and equate `extDist₁` and `extDist₂` under any automorphism-invariant `Sed`. -/
theorem externalParasiteIsomorphismWall {A : Type u} {E : Type v} {Act : Type w}
    (M : DualExteriorSys A E Act) (hSym : M.SymmetricExterior) (blank : A) :
    (∀ s act t, M.toProcess.step (swapExt s) (swapAct act) (swapExt t) ↔ M.toProcess.step s act t) ∧
    (∀ s, CanStep M.toProcess (swapExt s) ↔ CanStep M.toProcess s) ∧
    (∀ {O : Type u} (T : Triple (A × E × E) (Act × Act) O), T.proc = M.toProcess →
      (∀ s, T.guard (swapExt s) ↔ T.guard s) →
      (∀ s r, T.window (swapExt s) = T.window (swapExt r) ↔ T.window s = T.window r) →
      ∀ s, CanKeep T (swapExt s) ↔ CanKeep T s) ∧
    (∀ s : A × E × E, wipeAgent blank (swapExt s) = swapExt (wipeAgent blank s)) ∧
    (∀ s₁ s₂, TotalResetSediment blank (stepRel M.toProcess) (swapExt s₁) (swapExt s₂) ↔
      TotalResetSediment blank (stepRel M.toProcess) s₁ s₂) ∧
    (∀ (F : ((A × E × E) → Prop) → ((A × E × E) → Prop)),
      (∀ P s, F (fun z => P (swapExt z)) (swapExt s) ↔ F P s) →
      (∀ s, Gfp F (swapExt s) ↔ Gfp F s) ∧ (∀ s, Lfp F (swapExt s) ↔ Lfp F s)) ∧
    (∀ (Sed : ((A × E × E) → (A × E × E) → Prop) → Prop),
      (∀ (φ : ProcessAuto M.toProcess) D, Sed (fun s s' => D (φ.fwd s) (φ.fwd s')) ↔ Sed D) →
      (Sed extDist₁ ↔ Sed extDist₂)) := by
  let φ := M.swapAuto hSym
  have hSR : ∀ s t, stepRel M.toProcess (swapExt s) (swapExt t) ↔ stepRel M.toProcess s t :=
    fun s t => ⟨fun ⟨a, hs⟩ => ⟨swapAct a, (φ.stepIff s (swapAct a) t).mp hs⟩,
                fun ⟨a, hs⟩ => ⟨swapAct a, (φ.stepIff s a t).mpr hs⟩⟩
  have hCK : ∀ {O : Type u} (T : Triple (A × E × E) (Act × Act) O), T.proc = M.toProcess →
      (∀ s, T.guard (swapExt s) ↔ T.guard s) →
      (∀ s r, T.window (swapExt s) = T.window (swapExt r) ↔ T.window s = T.window r) →
      ∀ s, CanKeep T (swapExt s) ↔ CanKeep T s := fun T hP hG hW =>
    have hDir : ∀ s, CanKeep T (swapExt s) → CanKeep T s := fun s hs =>
      (canKeepIff T s).mpr ⟨fun z => CanKeep T (swapExt z), hs, fun r hr =>
        have ⟨act, ok⟩ := (gfpFixed (chooseOpMono T) (swapExt r)).mp hr
        ⟨swapAct act, fun z ez =>
          have hox := ok (swapExt z) ((hW r z).mpr ez)
          ⟨(hG z).mp hox.1,
           match hox.2.1 with | ⟨t, hst⟩ => ⟨swapExt t, by rw [hP] at hst ⊢; exact (φ.stepIff z (swapAct act) (swapExt t)).mp hst⟩,
           fun t hst => hox.2.2 (swapExt t) (by rw [hP] at hst ⊢; exact (φ.stepIff z (swapAct act) t).mpr hst)⟩⟩⟩
    fun s => ⟨hDir s, fun hs => hDir (swapExt s) hs⟩
  have hTotDir : ∀ s₁ s₂, TotalResetSediment blank (stepRel M.toProcess) (swapExt s₁) (swapExt s₂) →
      TotalResetSediment blank (stepRel M.toProcess) s₁ s₂ := fun s₁ s₂ h => by
    have b := bestSoundFor (resetSync blank (stepRel M.toProcess))
      (fun p => p.1.1 ≠ p.2.1 ∧ ExtImprintApart blank (stepRel M.toProcess) (p.1.2, p.2.2))
    have cert : SoundFor (resetSync blank (stepRel M.toProcess))
        (fun p => TotalResetSediment blank (stepRel M.toProcess) (swapExt p.1) (swapExt p.2))
        (fun p => p.1.1 ≠ p.2.1 ∧ ExtImprintApart blank (stepRel M.toProcess) (p.1.2, p.2.2)) :=
      ⟨fun p hp q ⟨hq1, hq2⟩ => b.1 (swapExt p.1, swapExt p.2) hp (swapExt q.1, swapExt q.2)
         ⟨(hSR (wipeAgent blank p.1) q.1).mpr hq1, (hSR (wipeAgent blank p.2) q.2).mpr hq2⟩,
       fun p hp =>
         have ⟨hne, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, hAp⟩ := b.2 (swapExt p.1, swapExt p.2) hp
         ⟨hne, ⟨swapExt t₁, (hSR (wipeAgent blank p.1) (swapExt t₁)).mp ht₁⟩,
          ⟨swapExt t₂, (hSR (wipeAgent blank p.2) (swapExt t₂)).mp ht₂⟩,
          fun u₁ u₂ hu₁ hu₂ => hAp (swapExt u₁) (swapExt u₂)
            ((hSR (wipeAgent blank p.1) u₁).mpr hu₁) ((hSR (wipeAgent blank p.2) u₂).mpr hu₂)⟩⟩
    exact cert.withinBest (s₁, s₂) h
  exact ⟨φ.stepIff,
    fun s => ⟨fun ⟨a, t, hs⟩ => ⟨swapAct a, swapExt t, (φ.stepIff s (swapAct a) (swapExt t)).mp hs⟩,
              fun ⟨a, t, hs⟩ => ⟨swapAct a, swapExt t, (φ.stepIff s a t).mpr hs⟩⟩,
    hCK, fun _ => rfl, fun s₁ s₂ => ⟨hTotDir s₁ s₂, fun h => hTotDir (swapExt s₁) (swapExt s₂) h⟩,
    fun F hEq =>
      ⟨fun _ => ⟨fun ⟨K, hP, hs⟩ => ⟨fun z => K (swapExt z), fun z hz => (hEq (fun y => K (swapExt y)) z).mp (hP (swapExt z) hz), hs⟩,
                 fun ⟨K, hP, hs⟩ => ⟨fun z => K (swapExt z), fun z hz => (hEq (fun y => K (swapExt y)) z).mp (hP (swapExt z) hz), hs⟩⟩,
       fun _ => ⟨fun hL K hPre => hL (fun z => K (swapExt z)) (fun z hf => hPre (swapExt z) ((hEq (fun y => K (swapExt y)) z).mpr hf)),
                 fun hL K hPre => hL (fun z => K (swapExt z)) (fun z hf => hPre (swapExt z) ((hEq (fun y => K (swapExt y)) z).mpr hf))⟩⟩,
    fun _ hInv => (hInv φ extDist₁).symm⟩

/-- 2-bit witness: `E₁` and `E₂` both gate `Enabled` and survive total agent reset via XOR imprint. -/
def parasiteSys : DualExteriorSys Bool Bool Bool where
  stepA _ e₁ e₂ c₁ c₂ a' := c₁ = e₁ ∧ c₂ = e₂ ∧ a' = (e₁ != e₂)
  stepE₁ e _ _ e' := e' = e
  stepE₂ e _ _ e' := e' = e

theorem parasiteTwoBitWitness :
    parasiteSys.SymmetricExterior ∧
    (∀ s act, Enabled parasiteSys.toProcess s act ↔ act.1 = s.2.1 ∧ act.2 = s.2.2) ∧
    TotalResetSediment false (stepRel parasiteSys.toProcess) (true, (true, false)) (false, (false, false)) ∧
    TotalResetSediment false (stepRel parasiteSys.toProcess) (true, (false, true)) (false, (false, false)) := by
  have hSym : parasiteSys.SymmetricExterior :=
    ⟨fun _ e₁ e₂ _ _ _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.trans (by cases e₁ <;> cases e₂ <;> rfl)⟩,
                           fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.trans (by cases e₁ <;> cases e₂ <;> rfl)⟩⟩,
     fun _ _ _ _ => Iff.rfl⟩
  have hReset : ∀ (a₁ a₂ e₁ e₂ f₁ f₂ : Bool), a₁ ≠ a₂ → (e₁ != e₂) ≠ (f₁ != f₂) →
      TotalResetSediment false (stepRel parasiteSys.toProcess) (a₁, (e₁, e₂)) (a₂, (f₁, f₂)) := by
    intro a₁ a₂ e₁ e₂ f₁ f₂ hne hxor
    refine (totalResetRecoveryIffExternalAnchor false (stepRel parasiteSys.toProcess) a₁ a₂ (e₁, e₂) (f₁, f₂)).1.mpr ⟨hne, ?_⟩
    have cert : SoundFor (ExtAnchorStep false (stepRel parasiteSys.toProcess))
        (fun p => (p.1.1 != p.1.2) ≠ (p.2.1 != p.2.2))
        (ExtImprintApart false (stepRel parasiteSys.toProcess)) :=
      ⟨fun _ hp _ ⟨⟨_, _, _, h1, h2⟩, ⟨_, _, _, h3, h4⟩⟩ => by
         dsimp only [parasiteSys] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]; exact hp,
       fun p hp =>
         ⟨⟨((p.1.1 != p.1.2), p.1), ⟨(p.1.1, p.1.2), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩,
          ⟨((p.2.1 != p.2.2), p.2), ⟨(p.2.1, p.2.2), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩,
          fun _ _ ⟨_, ⟨_, _, ha1⟩, _, _⟩ ⟨_, ⟨_, _, ha2⟩, _, _⟩ => by rw [ha1, ha2]; exact hp⟩⟩
    exact cert.withinBest ((e₁, e₂), (f₁, f₂)) hxor
  exact ⟨hSym,
   fun s act => ⟨fun ⟨_, ⟨h1, h2, _⟩, _, _⟩ => ⟨h1, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨((s.2.1 != s.2.2), s.2.1, s.2.2), ⟨h1, h2, rfl⟩, rfl, rfl⟩⟩,
   hReset true false true false false false Bool.noConfusion Bool.noConfusion,
   hReset true false false true false false Bool.noConfusion Bool.noConfusion⟩

def swapLift {A : Type u} {E : Type v} {Env : Type w} (z : (A × E × E) × Env) : (A × E × E) × Env :=
  (swapExt z.1, z.2)

/-- Positive scale expansion: separating `w` and `swapLift w` by `CanStep` or invariant reachability
rules out `swapLift` as the state map of any `ProcessAuto P_exp`. -/
theorem scaleExpansionBreaksLocalParasite {A : Type u} {E : Type v} {Env : Type w} {ActE : Type x}
    (P_exp : Process ((A × E × E) × Env) ActE) (w : (A × E × E) × Env)
    (hSep : (CanStep P_exp w ∧ ¬ CanStep P_exp (swapLift w)) ∨
      Exists fun T : ((A × E × E) × Env) → Prop =>
        (∀ s, T (swapLift s) ↔ T s) ∧ (Exists fun s' => Reach P_exp w s' ∧ T s') ∧
        ¬ (Exists fun s' => Reach P_exp (swapLift w) s' ∧ T s')) :
    ¬ Exists fun φ : ProcessAuto P_exp => φ.fwd = swapLift := by
  rintro ⟨φ, hfwd⟩
  have hStep : ∀ s t, stepRel P_exp s t → stepRel P_exp (swapLift s) (swapLift t) :=
    fun s t ⟨a, hs⟩ => ⟨φ.actFwd a, hfwd ▸ (φ.stepIff s a t).mpr hs⟩
  have hTrace : ∀ {s t as}, Trace P_exp s as t → Reach P_exp (swapLift s) (swapLift t) := by
    intro s t as htr; induction htr with
    | nil _ => exact Reach.refl P_exp _
    | cons hst _ ih => have ⟨_, ha⟩ := hStep _ _ ⟨_, hst⟩; exact Reach.trans (Reach.ofStep ha) ih
  cases hSep with
  | inl hCS => rcases hCS.1 with ⟨a, t, hs⟩; have ⟨b, hb⟩ := hStep w t ⟨a, hs⟩; exact hCS.2 ⟨b, swapLift t, hb⟩
  | inr hR => rcases hR with ⟨T, hT, ⟨s', ⟨_, htr⟩, hts⟩, hno⟩; exact hno ⟨swapLift s', hTrace htr, (hT s').mpr hts⟩

/-- Witness (a): cross-environment control where `E₂` is absent at `env = true` while `E₁` still gates survival. -/
def crossEnvProc : Process ((Bool × Bool × Bool) × Bool) (Bool × Bool) where
  step s act t := t.2 = s.2 ∧ match s.2 with
    | false => parasiteSys.toProcess.step s.1 act t.1
    | true => s.1.2.1 = true ∧ act.1 = true ∧ t.1 = s.1

theorem crossEnvControlWitness :
    (∀ s act t, crossEnvProc.step (s, false) act (t, false) ↔ parasiteSys.toProcess.step s act t) ∧
    (CanStep crossEnvProc ((false, true, false), true) ∧ ¬ CanStep crossEnvProc (swapLift ((false, true, false), true))) ∧
    ¬ Exists fun φ : ProcessAuto crossEnvProc => φ.fwd = swapLift :=
  have hCan : CanStep crossEnvProc ((false, true, false), true) := ⟨(true, false), ((false, true, false), true), rfl, rfl, rfl, rfl⟩
  have hNot : ¬ CanStep crossEnvProc (swapLift ((false, true, false), true)) := fun ⟨_, _, _, h, _, _⟩ => Bool.noConfusion h
  ⟨fun _ _ _ => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩, ⟨hCan, hNot⟩,
   scaleExpansionBreaksLocalParasite crossEnvProc ((false, true, false), true) (Or.inl ⟨hCan, hNot⟩)⟩

/-- Witness (b): independent third partner `E₃` kept open by `E₁` and exclusively locked out by `E₂`. -/
def thirdPartnerProc : Process ((Bool × Bool × Bool) × Bool) ((Bool × Bool) ⊕ PUnit.{1}) where
  step s act t := match act with
    | .inl ab => parasiteSys.toProcess.step s.1 ab t.1 ∧ t.2 = s.2
    | .inr () => s.1.2.1 = true ∧ s.1.2.2 = false ∧ t.1 = s.1 ∧ t.2 = true

theorem thirdPartnerOpennessWitness :
    (∀ s act t e₃, thirdPartnerProc.step (s, e₃) (.inl act) (t, e₃) ↔ parasiteSys.toProcess.step s act t) ∧
    (Exists fun s' => Reach thirdPartnerProc ((false, true, false), false) s' ∧ s'.2 = true) ∧
    (∀ s', Reach thirdPartnerProc (swapLift ((false, true, false), false)) s' → s'.2 = false) ∧
    ¬ Exists fun φ : ProcessAuto thirdPartnerProc => φ.fwd = swapLift :=
  have hOpen : Exists fun s' => Reach thirdPartnerProc ((false, true, false), false) s' ∧ s'.2 = true :=
    ⟨((false, true, false), true), Reach.ofStep (a := .inr ()) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  have hLock : ∀ s', Reach thirdPartnerProc (swapLift ((false, true, false), false)) s' → s'.2 = false :=
    fun _ hr => (Invariant.reach (I := fun z => z.1.2.2 = true ∧ z.2 = false)
      (fun _ act _ hstep ⟨he2, he3⟩ => match act with
        | .inl _ => ⟨hstep.1.2.2.trans he2, hstep.2.trans he3⟩
        | .inr () => absurd (he2.symm.trans hstep.2.1) Bool.noConfusion) hr ⟨rfl, rfl⟩).2
  ⟨fun _ _ _ _ => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩, hOpen, hLock,
   scaleExpansionBreaksLocalParasite thirdPartnerProc ((false, true, false), false)
     (Or.inr ⟨fun z => z.2 = true, fun _ => Iff.rfl, hOpen,
       fun ⟨s', hr, ht⟩ => Bool.noConfusion ((hLock s' hr).symm.trans ht)⟩)⟩

/-- Negative scale-closure regress wall: any closed scale `A_L` with a coextensive symmetric
`DualExteriorSys` reproduces the wall and reduces normative selection to `ParamIndep.entailsIffUniversal`. -/
theorem scaleClosureRegressWall {A_L : Type u} {E_L : Type v} {Act_L : Type w}
    (M : DualExteriorSys A_L E_L Act_L) (hSym : M.SymmetricExterior) (Target : Bool → Prop) :
    (∀ (Sed : ((A_L × E_L × E_L) → (A_L × E_L × E_L) → Prop) → Prop),
      (∀ (φ : ProcessAuto M.toProcess) D, Sed (fun s s' => D (φ.fwd s) (φ.fwd s')) ↔ Sed D) →
      (Sed extDist₁ ↔ Sed extDist₂)) ∧
    ((∀ (M' : DualExteriorSys A_L E_L Act_L) (v' : Bool), M'.SymmetricExterior → Target v') ↔
      ∀ v' : Bool, Target v') ∧
    ¬ (∀ (M' : DualExteriorSys A_L E_L Act_L) (v' : Bool), M'.SymmetricExterior → v' = false) :=
  let hInd : ParamIndep (fun (M' : DualExteriorSys A_L E_L Act_L) (_ : Bool) => M'.SymmetricExterior) :=
    paramIndepOfDynamics (fun M' : DualExteriorSys A_L E_L Act_L => M'.SymmetricExterior)
  ⟨fun _ hInv => (hInv (M.swapAuto hSym) extDist₁).symm,
   hInd.entailsIffUniversal (d := M) (v := false) hSym,
   hInd.cannotEntail (Target := fun v => v = false) (d := M) (v := false) hSym (v₀ := true) Bool.noConfusion⟩

end Dao.Core.Structure.EncounterSediment
