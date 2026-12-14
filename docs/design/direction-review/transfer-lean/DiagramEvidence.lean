import SmallCover
import SharedUse

/-!
# Choice evidence on open-input diagrams with sharing

An elementary opportunity is the joint feasibility of all nodes.
Every open port of one experiment uses one and the same supplied
value. A different experiment may use a different value.
-/
set_option autoImplicit false
namespace DiagramEvidence

open ContinuationChoice (Test usable supplies menuCover)
open Intrinsic.Formation ChoiceTests EvidenceClosure
universe u v
variable {S : Type u} {P : S → Type u} {V : Type u} {H : Type v}
  {R : Law P V} {X : H → V → Prop} {U : H → Prop} {x : H}

def part (R : Law P V) (X : H → V → Prop) (x : H) (t : FiniteExperiment P) :=
  t.answer R (X x)

def joint (X : H → V → Prop) (U : H → Prop) (w : V) := ∃ a, U a ∧ X a w

/-- A union of supplies allows choosing one member for the *entire*
experiment. It does not allow splicing values from different members. -/
theorem pool {N : Type u} (D : Diagram (OpenPorts P) N) :
    MayUse R (joint X U) D ↔ ∃ a, U a ∧ MayUse R (X a) D :=
  ⟨fun ⟨w,⟨a,m,b⟩,h⟩ => ⟨a,m,w,b,h⟩,fun ⟨a,m,w,b,h⟩ => ⟨w,⟨a,m,b⟩,h⟩⟩

theorem fullIff :
    Covers (usable R X) U x ↔
      ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
        MayUse R (X x) D → MayUse R (joint X U) D :=
  ⟨fun h N D wf m => (pool D).mpr (h ⟨N,D,wf⟩ m),
    fun h t m => (pool t.graph).mp (h _ _ t.wf m)⟩

theorem partIff :
    Covers (part R X) U x ↔ FiniteTransfer R (X x) (joint X U) :=
  ⟨fun h N D wf fin m => (pool D).mpr (h ⟨N,D,wf,fin⟩ m),
    fun h t m => (pool t.diag).mp (h _ _ t.wf t.covered m)⟩


/-- A finite list of actual representatives suffices, in the direction
that preserves every feasible use. The list may contain unused entries. -/
def Basis (R : Law P V) (Y : V → Prop) :=
  ∃ vs : List V, ∀ v, Y v → ∃ w ∈ vs, Y w ∧ Relabels R v w

theorem basis (R : Law P V) {Y : V → Prop} (supply : Covered Y) : Basis R Y := by
  obtain ⟨vs,mem⟩ := supply
  exact ⟨vs,fun v p => ⟨v,mem v p,p,relabels_refl _ _⟩⟩

theorem reduce {Y : V → Prop} (base : Basis R Y) :
    ∃ Z : V → Prop, Covered Z ∧ (∀ v, Z v → Y v) ∧ ∀ (N : Type u)
      (D : Diagram (OpenPorts P) N), WellFounded D.Earlier → MayUse R Y D → MayUse R Z D := by
  obtain ⟨vs,f⟩ := base
  let Z := fun v => v ∈ vs ∧ Y v
  refine ⟨Z,⟨vs,fun _ h => h.1⟩,fun _ h => h.2,(mayUse_imp_iff _ _ _).mpr ?_⟩
  intro v p
  obtain ⟨w,m,h,s⟩ := f v p
  exact ⟨w,⟨m,h⟩,s⟩

theorem poolBasis (fin : Intrinsic.FinitePred U) (supply : ∀ y, U y → Basis R (X y)) :
    Basis R (joint X U) := by
  obtain ⟨xs,all⟩ := fin
  have localPool (a : H) : Basis R (fun w => U a ∧ X a w) := by
    by_cases m : U a
    · obtain ⟨ys,p⟩ := supply _ m
      refine ⟨ys,fun v q => ?_⟩
      obtain ⟨w,i,h,s⟩ := p v q.2
      exact ⟨w,i,⟨m,h⟩,s⟩
    · exact ⟨[],fun _ q => (m q.1).elim⟩
  let words := fun a => Classical.choose (localPool a)
  refine ⟨xs.flatMap words,?_⟩
  rintro v ⟨a,m,h⟩
  obtain ⟨w,i,p,s⟩ := Classical.choose_spec (localPool a) _ ⟨m,h⟩
  exact ⟨w,List.mem_flatMap.mpr ⟨a,all a m,i⟩,⟨a,p⟩,s⟩

theorem smallIff (ports : FinitePorts P) (out : FiniteOutputs R)
    (fin : Intrinsic.FinitePred U) (supply : ∀ y, U y → Basis R (X y)) :
    Covers (part R X) U x ↔ Covers (usable R X) U x := by
  rw [partIff,fullIff]
  obtain ⟨Z,finite,sub,send⟩ := reduce (poolBasis fin supply)
  constructor
  · intro cov N D wf hit
    have h := (finiteTransfer_iff_all R (X x) Z ports out finite).mp
      (fun L d w m yes => send L d w (cov L d w m yes)) N D wf hit
    obtain ⟨v,p,run⟩ := h
    exact ⟨v,sub v p,run⟩
  · exact fun h N D w _ => h N D w

/-- Full diagrams can always replay finite ones. -/
theorem includeFinite (K : Concern.History H) :
    Accounts (part R X) K → Accounts (usable R X) K := by
  refine ChoiceTests.allIff.mpr ?_ K
  intro _ t h _
  exact ⟨⟨t.Node,t.diag,t.wf⟩,h,fun _ p => p⟩

/-- Exact condition for arbitrary, including infinite, collections.
The hypothesis for one competing source does not suffice here. -/
theorem allRows :
    (∀ K, Accounts (usable R X) K → Accounts (part R X) K) ↔
    ∀ U : H → Prop, (∃ a, U a) → ∀ x, FiniteTransfer R (X x) (joint X U) →
      ∀ v, X x v → ∃ a, U a ∧ supplies R X a v := by
  rw [ChoiceTests.allIff,← Coverage.transferIff,Coverage.coverIff]
  exact ⟨fun h A n a c => (menuCover R X A a).mp (h A n a (partIff.mpr c)),
    fun h A n a c => (menuCover R X A a).mpr (h A n a (partIff.mp c))⟩

#print axioms pool
#print axioms fullIff
#print axioms partIff
#print axioms basis
#print axioms reduce
#print axioms poolBasis
#print axioms smallIff
#print axioms includeFinite
#print axioms allRows

end DiagramEvidence
