import GoalOrder
import RequiredQuestion

/-!
# Which finite questions suffice for persistent ends?

A finitary question distinguishing two states may lose its truth after
one more step. What matters for this class of ends is separation by a
finitary question whose truth persists on *all* allowed steps.
-/
set_option autoImplicit false
namespace StableSyntax

open EvidenceClosure FiniteEvidence GoalLanguage GoalOrder RequiredQuestion DisclosedEnds
open Dao.Core.Unfolding Dao.Core.JointKernel
open Intrinsic (Inquiry)

universe u v w i z
variable {S : Type u} {A : Type v} {C : Type w} {I : Type i} {X : Type z}
    (P : Process S A) (F : Inquiry S C I)

def Short (p : S → Prop) := Invariant P p ∧ F.Finitary p

theorem full {p : S → Prop} (h : Short P F p) : End P F p :=
  ⟨h.1,F.generated_of_finitary h.2⟩

theorem lattice : Lattice (Short P F) where
  top := ⟨fun _ _ _ _ _ => trivial,.top⟩
  bottom := ⟨fun _ _ _ _ h => h,F.finitary_bot⟩
  meet a b := ⟨fun s k t e h => ⟨a.1 s k t e h.1,b.1 s k t e h.2⟩,.conj a.2 b.2⟩
  join a b := ⟨fun s k t e h => h.imp (a.1 s k t e) (b.1 s k t e),F.finitary_disj a.2 b.2⟩

theorem endIff (p : S → Prop) :
    End P F p ↔ Up (Reach (withJumps P F.state)) p := by
  rw [← stableIff]
  exact ⟨fun h _ _ path => holds P _ h path,
    fun up => ⟨fun _ a _ step => up _ _ (.ofStep (a := some a) step),
      fun _ h _ same => up _ _ (.ofStep (a := none) same) h⟩⟩

def Separates :=
  ∀ s t, ¬ Reach (withJumps P F.state) s t → ∃ p, Short P F p ∧ p s ∧ ¬ p t

theorem orderIff :
    Separates P F ↔ Implies (Short P F) = Reach (withJumps P F.state) := by
  constructor
  · intro sep
    funext s t
    apply propext
    constructor
    · intro imp
      apply Classical.byContradiction
      intro no
      obtain ⟨p,v,yes,n⟩ := sep _ _ no
      exact n (imp p v yes)
    · exact fun path p v => (endIff P F p).mp (full P F v) s t path
  · intro eq s t no
    rw [← eq] at no
    exact Classical.byContradiction fun missing => no fun p v hit =>
      Classical.byContradiction fun miss => missing ⟨p,v,hit,miss⟩

theorem fragmentsIff (sep : Separates P F) {W : X → S → Prop}
    (fin : ∀ x, Intrinsic.FinitePred (W x)) (E N : X → X → Prop) :
    EveryFragment (Short P F) (Hits W) E N ↔ Fits (End P F) (Hits W) E N := by
  have eq : End P F = Up (Reach (withJumps P F.state)) :=
    funext fun p => propext (endIff P F p)
  rw [fragments (lattice P F) fin,(orderIff P F).mp sep,eq]

/-- A binary choice, including a confirmed exclusion. -/
def Record (ok : (S → Prop) → Prop) (W : Bool → S → Prop) :=
  Fits ok (Hits W) (Listed [(true,false)]) (Listed [(false,true)])

theorem recordIff (ok : (S → Prop) → Prop) (W : Bool → S → Prop) :
    Record ok W ↔ ∃ p, ok p ∧ Hits W true p ∧ ¬ Hits W false p := by
  constructor
  · intro h
    obtain ⟨p,valid,yes,no⟩ := witnesses.mp h false true (.head _)
    exact ⟨p,valid.1,yes,no⟩
  · rintro ⟨p,v,yes,no⟩
    apply witnesses.mpr
    intro x y n
    cases List.mem_singleton.mp n
    refine ⟨p,⟨v,?_⟩,yes,no⟩
    intro a b h
    cases List.mem_singleton.mp h
    exact fun _ => yes

def pair (s t : S) (b : Bool) (r : S) := r = if b then s else t

theorem pairIff (ok : (S → Prop) → Prop) (s t : S) :
    Record ok (pair s t) ↔ ∃ p, ok p ∧ p s ∧ ¬ p t := by
  rw [recordIff]
  simp [Hits,pair]

theorem pairFull (s t : S) :
    Record (End P F) (pair s t) ↔ ¬ Reach (withJumps P F.state) s t := by
  rw [pairIff]
  exact ⟨fun ⟨p,v,yes,no⟩ path => no ((endIff P F p).mp v s t path yes),
    fun no => ⟨_,(endIff P F _).mpr (fun _ _ r h => Reach.trans h r),.refl _ _,no⟩⟩

/-- The separation condition is exact. Necessity needs only single-outcome
options, one positive comparison, and its explicit reverse denial. -/
theorem binaryIff :
    Separates P F ↔ ∀ s t, Record (End P F) (pair s t) → Record (Short P F) (pair s t) := by
  simp only [Separates,pairFull]
  simp only [pairIff]

theorem listedIff (sep : Separates P F) {W : X → S → Prop}
    (fin : ∀ x, Intrinsic.FinitePred (W x)) (es ns : List (X × X)) :
    Fits (Short P F) (Hits W) (Listed es) (Listed ns) ↔
      Fits (End P F) (Hits W) (Listed es) (Listed ns) := by
  rw [← fragmentsIff P F sep fin]
  exact ⟨allFragments,fun h => h es ns (fun _ _ m => m) (fun _ _ m => m)⟩

/-- Finitely many positive comparisons suffice. The number of denials
can be arbitrary because each needs its own compatible witness only. -/
theorem finitePositive (sep : Separates P F) {W : X → S → Prop}
    (fin : ∀ x, Intrinsic.FinitePred (W x)) (es : List (X × X)) (N : X → X → Prop) :
    Fits (Short P F) (Hits W) (Listed es) N ↔ Fits (End P F) (Hits W) (Listed es) N := by
  rw [← fragmentsIff P F sep fin]
  refine ⟨allFragments,?_⟩
  intro pieces
  apply GoalLanguage.witnesses.mpr
  intro x y n
  have one : Part [(x,y)] N := by
    intro a b m
    cases List.mem_singleton.mp m
    exact n
  exact GoalLanguage.witnesses.mp (pieces es _ (fun _ _ m => m) one) x y (.head _)

/-- A finite state space suffices, without assuming finite action
sets or finite collections of atomic questions. -/
theorem finiteState (ss : List S) (all : ∀ s, s ∈ ss) :
    End P F = Short P F := by
  have support : F.Supported := by
    intro i x
    refine ⟨ss,?_⟩
    intro p q same
    have e : p = q := funext fun s => propext (same s (all s))
    rw [e]
  funext p
  apply propext
  refine ⟨?_,full P F⟩
  intro h
  have stable : Intrinsic.Invariant F.FinSame p :=
    fun s t same => (F.finSame_eq_same_of_supported support s t).mp same p h.2
  obtain ⟨q,v,e⟩ := F.finitary_interpolate stable ss
  have eq : q = p := funext fun s => propext (e s (all s))
  exact ⟨h.1,eq ▸ v⟩

#print axioms full
#print axioms lattice
#print axioms endIff
#print axioms orderIff
#print axioms fragmentsIff
#print axioms recordIff
#print axioms pairIff
#print axioms pairFull
#print axioms binaryIff
#print axioms listedIff
#print axioms finitePositive
#print axioms finiteState

end StableSyntax
