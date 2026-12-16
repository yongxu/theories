import FailureCover
import GoalOrder

/-!
# The law-level criterion when output is not uniquely determined

Take failure covers on actual individual products. The same condition
then works for every supply admitting a finite substitution basis, even
when no one product can do everything the option can do.
-/
set_option autoImplicit false
namespace CommonBasis

open FailureCover SingleCompletion EvidenceClosure FiniteEvidence PatternClosure
open DiagramEvidence ContinuationChoice Intrinsic.Formation
universe u v
variable {H : Type v} {S : Type u} {P : S → Type u} {V : Type u}
  {A : V → Prop} {R : Law P V} {X : H → V → Prop}

def atom (A : V → Prop) (i : {v // A v}) := Eq i.val

def Common (R : Law P V) (A : V → Prop) :=
  FiniteCovers (fails (usable R (atom A)))

def SupportedBy (A : V → Prop) (X : H → V → Prop) :=
  ∀ a v, X a v → A v

theorem individual (R : Law P V) (A : V → Prop) : Greatest R (atom A) := by
  intro i
  exact ⟨i.val,rfl,fun w h => (show i.val = w from h) ▸ relabels_refl R i.val⟩

def Realized (R : Law P V) (A : V → Prop) (q : {v // A v} → Prop) :=
  ∃ D : Test P, ∀ v, usable R (atom A) v D ↔ q v

theorem complete (closed : Common R A) {q : {v // A v} → Prop}
    (p : Approx (Realized R A) read q) (some : ∃ v, q v) : Realized R A q := by
  by_cases misses : ∃ v, ¬ q v
  · refine (dualIff (individual R A)).mpr closed q ?_ some misses
    intro xs
    obtain ⟨r,⟨D,e⟩,m⟩ := p xs
    exact ⟨D,trivial,fun v h => (e v).trans (m _ h)⟩
  · refine ⟨⟨_,openUnit P,openUnit_wf P⟩,fun v => ?_⟩
    exact ⟨fun _ => Classical.byContradiction fun n => misses ⟨v,n⟩,
      fun _ => (mayUse_openUnit_iff _ _).mpr ⟨v.val,rfl⟩⟩

theorem presentation (base : ∀ a, Basis R (X a)) (inside : SupportedBy A X) :
    ∃ W : H → {v // A v} → Prop, (∀ a, Covered (W a)) ∧
      ∀ D : Test P, ∀ a, usable R X a D ↔ Hits W a (fun v => usable R (atom A) v D) := by
  classical
  have sources (a : H) := DiagramEvidence.reduce (base a)
  let W := fun a (i : {v // A v}) => Classical.choose (sources a) i.val
  have spec (a : H) := Classical.choose_spec (sources a)
  refine ⟨W,?_,fun D a => ?_⟩
  · intro a
    obtain ⟨vs,m⟩ := (spec a).1
    let pick (v : V) := if h : A v then some (⟨v,h⟩ : {v // A v}) else none
    refine ⟨vs.filterMap pick,fun i p => List.mem_filterMap.mpr ⟨i.val,m _ p,?_⟩⟩
    simp [pick,i.property]
  · constructor
    · intro h
      obtain ⟨v,m,ok⟩ := (spec a).2.2 _ _ D.wf h
      exact ⟨⟨v,inside a v ((spec a).2.1 v m)⟩,m,v,rfl,ok⟩
    · rintro ⟨i,m,w,h,run⟩
      exact ⟨i.val,(spec a).2.1 i.val m,(show i.val = w from h).symm ▸ run⟩

theorem lift (closed : Common R A) (inside : SupportedBy A X) (base : ∀ a, Basis R (X a)) :
    Complete (usable R X) (usable R X) := by
  obtain ⟨W,small,view⟩ := presentation base inside
  rintro p approx ⟨x,yes⟩ _
  have hit : Approx (Realized R A) (Hits W) p := by
    intro xs
    obtain ⟨D,_,same⟩ := approx xs
    exact ⟨_,⟨D,fun _ => Iff.rfl⟩,fun a m => (view D a).symm.trans (same a m)⟩
  obtain ⟨q,limit,eq⟩ := (GoalOrder.commute small _).mp hit
  obtain ⟨v,_,ok⟩ := (eq x).mpr yes
  obtain ⟨D,same⟩ := complete closed limit ⟨v,ok⟩
  refine ⟨D,fun a => (view D a).trans (Iff.trans ?_ (eq a))⟩
  exact ⟨fun ⟨w,m,p⟩ => ⟨w,m,(same w).mp p⟩,fun ⟨w,m,p⟩ => ⟨w,m,(same w).mpr p⟩⟩

theorem explains (ports : FinitePorts P) (out : FiniteOutputs R)
    (closed : Common R A) (inside : SupportedBy A X) (base : ∀ a, Basis R (X a)) : Exact R X :=
  (exactIff ports out base).mpr (lift closed inside base)

/-- Uniform over all option types in the product universe. Sufficiency
above also allows other universes. Necessity uses only singleton supplies. -/
theorem universal (ports : FinitePorts P) (out : FiniteOutputs R) :
    (∀ (I : Type u) (Y : I → V → Prop), SupportedBy A Y →
      (∀ a, Basis R (Y a)) → Exact R Y) ↔ Common R A :=
  ⟨fun all => (boundary ports out (individual R A)).mp (all _ (atom A)
      (fun i v h => (show i.val = v from h) ▸ i.property) (small (individual R A))),
    fun h _ _ inside base => explains ports out h inside base⟩

theorem generated (ports : FinitePorts P) (out : FiniteOutputs R)
    (closed : Common R (fun v => ∃ t, Builds R t v)) : Exact R (Builds R) :=
  explains ports out closed (fun t _ h => ⟨t,h⟩) fun a => basis R (builds_covered ports out a)

#print axioms individual
#print axioms complete
#print axioms presentation
#print axioms lift
#print axioms explains
#print axioms universal
#print axioms generated

end CommonBasis
