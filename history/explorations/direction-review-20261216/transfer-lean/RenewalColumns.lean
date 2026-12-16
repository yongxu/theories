import CommonUse
import CommonBasis
import RenewalProfile

/-!
# All observable success patterns of the stock and return law
-/
set_option autoImplicit false
namespace RenewalColumns

open CommonUse FailureCover RenewalLaw RenewalProfile UseLine Intrinsic.Formation
open DiagramEvidence ContinuationChoice CommonTest ChoiceTests EvidenceClosure GoalOrder
universe u
variable {H : Type u} {f : H → State} {p : H → Prop}

theorem top (f : H → State) : Greatest law (source f) := by
  intro a
  refine ⟨_,produced (f a),fun v h => ?_⟩
  rw [unique (f a) v _ h (produced _)]
  exact relabels_refl _ _

/-- All common implications already hold due to one premise. For a dry
target of stock n use a store and n+2 uses. A latent target fails the
first immediate use. A working renewable target accepts every transferable use. -/
theorem principal (f : H → State) : Principal law (source f) := by
  rintro U ⟨x,m⟩ y cov
  by_cases z : (f y).2 = 0
  · let t := test .store ((f y).1+3)
    have failsY : ¬ part law (source f) y t := by
      rw [show t = test .store ((f y).1+3) from rfl, storesIff ((f y).1+2)]
      omega
    obtain ⟨a,u,no⟩ := cov ⟨_,t.diag,t.wf⟩ failsY
    have h : ¬ part law (source f) a t := no
    have le := mt (storesIff (f := f) (a := a) ((f y).1+2)).mpr h
    exact ⟨a,u,transferIff.mpr ⟨by omega,by omega,by omega⟩⟩
  by_cases b : (f y).1 = 0
  · let t := test .use 1
    have failsY : ¬ part law (source f) y t := mt (usesIff (f := f) (a := y) 1).mp (by omega)
    obtain ⟨a,u,no⟩ := cov ⟨_,t.diag,t.wf⟩ failsY
    have le := mt (usesIff (f := f) (a := a) 1).mpr no
    exact ⟨a,u,transferIff.mpr ⟨by omega,by omega,by omega⟩⟩
  exact ⟨x,m,transferIff.mpr ⟨by omega,by omega,by omega⟩⟩

theorem whole (some : ∃ a, p a) :
    (∃ D, ∀ a, usable law (source f) a D ↔ p a) ↔ Up (TransferOn law (source f)) p := by
  refine ⟨?_,realizes (top f) (principal f) some⟩
  rintro ⟨D,eq⟩ a b sub h
  exact (eq _).mp (sub _ _ D.wf ((eq a).mpr h))

theorem oneDiagram (K : Concern.History H) :
    Accounts (usable law (source f)) K ↔ Raw (usable law (source f)) K :=
  ⟨(CommonUse.exact (top f)).mpr (principal f) K,expand⟩

theorem completed : Exact law (source f) :=
  (boundary finitePorts finiteOutputs (top f)).mpr (CommonUse.compact (principal f))

/-- The stock bound need only hold for failing dry options. -/
def Below (f : H → State) (p : H → Prop) :=
  ∃ n, ∀ a, ¬ p a → (f a).2 = 0 → (f a).1 ≤ n

theorem badBasis (some : ∃ a, p a) (up : Up (TransferOn law (source f)) p)
    (low : Below f p) : Basis law (joint (source f) (fun a => ¬ p a)) := by
  obtain ⟨u,h⟩ := some
  obtain ⟨n,b⟩ := low
  let dry := (List.range (n+1)).map (fun k => (k,0))
  let Y := joint (source f) (fun a => ¬ p a)
  have pool : ∃ vs : List State, ∀ v, Y v → v.1 = 0 → 0 < v.2 →
      ∃ w ∈ vs, Y w ∧ Relabels law v w := by
    by_cases live : ∃ w, Y w ∧ w.1 = 0 ∧ 0 < w.2
    · obtain ⟨w,m,_,pos⟩ := live
      refine ⟨[w],fun v _ start _ => ⟨w,.head _,m,relabel ?_⟩⟩
      exact ⟨by omega,by omega,by omega⟩
    · exact ⟨[],fun v m z yes => (live ⟨v,m,z,yes⟩).elim⟩
  obtain ⟨vs,all⟩ := pool
  refine ⟨dry ++ vs,?_⟩
  rintro v ⟨a,m,q⟩
  rw [unique (f a) v _ q (produced _)]
  have mem : Y (f a) := ⟨a,m,produced _⟩
  by_cases z : (f a).2 = 0
  · have small := b a m z
    refine ⟨f a,List.mem_append.mpr (.inl ?_),mem,relabels_refl _ _⟩
    exact List.mem_map.mpr ⟨(f a).1,List.mem_range.mpr (by omega),by rw [← z]⟩
  have none : (f a).1 = 0 :=
    Nat.eq_zero_of_not_pos fun start =>
      m (up u a (transferIff.mpr ⟨by omega,by omega,by omega⟩) h)
  obtain ⟨w,i,g,t⟩ := all _ mem none (by omega)
  exact ⟨w,List.mem_append.mpr (.inr i),g,t⟩

theorem finite (some : ∃ a, p a) :
    (∃ t, ∀ a, part law (source f) a t ↔ p a) ↔
      Up (TransferOn law (source f)) p ∧ Below f p := by
  constructor
  · rintro ⟨t,eq⟩
    obtain ⟨x,hit⟩ := some
    obtain ⟨k,h⟩ := finiteBound t
    refine ⟨(whole ⟨x,hit⟩).mp ⟨⟨_,t.diag,t.wf⟩,eq⟩,k,fun a m _ => ?_⟩
    exact Nat.le_of_not_lt fun l => m ((eq _).mp ((available _).mpr
      (h _ _ (Nat.le_of_lt l) ((available _).mp ((eq x).mpr hit)))))
  · rintro ⟨up,low⟩
    obtain ⟨D,eq⟩ := (whole some).mpr up
    have bad : Basis law (joint (source f) (fun a => True ∧ ¬ usable law (source f) a D)) := by
      have pred : (fun a => True ∧ ¬ usable law (source f) a D) = (fun a => ¬ p a) :=
        funext fun a => (true_and _).trans (propext (not_congr (eq a)))
      rw [pred]
      exact badBasis some up low
    obtain ⟨t,m⟩ := DiagramMatch.reproduce finitePorts finiteOutputs D bad
    exact ⟨t,fun a => (m a trivial).trans (eq a)⟩

theorem oneFinite (K : Concern.History H) :
    Accounts (part law (source f)) K ↔ Raw (part law (source f)) K := by
  refine ⟨?_,expand⟩
  suffices all : ∀ J, Accounts (part law (source f)) J → Raw (part law (source f)) J from all K
  apply CommonTest.unionIff.mpr
  rintro g some _
  refine (finite some).mpr ⟨?_,?_⟩
  · rintro a b sub ⟨t,m,p⟩
    exact ⟨t,sub _ _ t.wf m,p⟩
  · obtain ⟨x,t,hit,ok⟩ := some
    obtain ⟨k,h⟩ := finiteBound t
    exact ⟨k,fun a m _ => Nat.le_of_not_lt fun l =>
      m ⟨t,(available _).mpr (h _ _ (Nat.le_of_lt l) ((available _).mp hit)),ok⟩⟩

/-- The same limit result now holds for options with several possible
products, including those for which there is no greatest product. -/
theorem common (A : State → Prop) : CommonBasis.Common law A := by
  let f : {s // A s} → State := Subtype.val
  have e : CommonBasis.atom A = source f := by
    funext i v
    exact propext ⟨fun eq => (show f i = v from eq) ▸ produced (f i),
      fun h => unique (f i) _ v (produced _) h⟩
  unfold CommonBasis.Common
  rw [e]
  exact CommonUse.compact (principal f)

theorem alternatives {X : H → State → Prop} (supply : ∀ a, Basis law (X a)) :
    Exact law X :=
  CommonBasis.explains finitePorts finiteOutputs (common (fun _ => True)) (fun _ _ _ => trivial) supply

theorem rawRecords :
    (∀ K, Raw (usable law (source f)) K → Raw (part law (source f)) K) ↔
      Bare f ∨ Bounded f := by
  simp only [← oneDiagram,← oneFinite]
  exact records

#print axioms top
#print axioms principal
#print axioms whole
#print axioms oneDiagram
#print axioms completed
#print axioms badBasis
#print axioms finite
#print axioms oneFinite
#print axioms common
#print axioms alternatives
#print axioms rawRecords

end RenewalColumns
