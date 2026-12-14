import RouteReadings

/-!
# When finite future regions suffice for a single evolving record

Using the existing basis theorem, reduce the exact size condition
to choosing a subset of the regions. This counts which regions are
needed, rather than merely bounding them by the width of the world.
-/
set_option autoImplicit false
namespace RegionTest

open Intrinsic Intrinsic.System Possibility CommonOrigin Ongoing Fulfillment
open ReadingRoute ReadingSize SeparateEnds FutureRegions EvidenceSize Incompatible

universe u
variable {S : Type u} {D : System S} (s : Sequence D)
    {us zs : List S} {k : Nat} {p : S → Prop}

def Selects (us zs : List S) :=
  (∀ z ∈ zs, z ∈ us ∧ Ready s (D.Reach z)) ∧
    ∀ x, Union (visit s) x → ∃ z ∈ zs, ¬ D.Bounded x z

theorem one (finite : Complete D us) (live : Usable s p) :
    ∃ z ∈ us, Ready s (D.Reach z) ∧ ∀ x, D.Bounded x z → May D x p := by
  let helps := fun z => ∀ x, D.Bounded x z → May D x p
  let test := fun z t => D.Reach z t ∧ helps z
  apply Classical.byContradiction
  intro never
  have none : ∀ z ∈ us, ¬ Ready s (test z) := by
    intro z m h
    obtain ⟨_,_,_,uses⟩ := h 0
    apply never
    refine ⟨z,m,?_,uses⟩
    intro n
    obtain ⟨u,r,t,_⟩ := h n
    exact ⟨u,r,t⟩
  obtain ⟨n,no⟩ := cutoff s us test none
  obtain ⟨z,⟨u,r,h⟩,works⟩ := (FutureRegions.basis finite).witness _ live.1 _ (live.2 n)
  exact no z.val z.property ⟨u,r,h,works⟩

theorem selected (finite : Complete D us) (k : Nat) :
    Goals s k ↔ ∃ zs : List S, zs.length ≤ k ∧ Selects s us zs := by
  constructor
  · classical
    rintro ⟨ps,len,h⟩
    obtain ⟨gs,l,ok⟩ := trim s (ps := ps) h fun _ m => m
    let z := fun p => if m : p ∈ gs then Classical.choose (one s finite (ok.1 p m))
      else s.atTime 0
    have good : ∀ p ∈ gs, z p ∈ us ∧ Ready s (D.Reach (z p)) ∧
        ∀ x, D.Bounded x (z p) → May D x p := by
      intro p m
      unfold z
      rw [dif_pos m]
      exact Classical.choose_spec (one s finite (ok.1 p m))
    refine ⟨gs.map z,?_,?_,?_⟩
    · rw [List.length_map]
      exact Nat.le_trans l len
    · intro t m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact ⟨(good p h).1,(good p h).2.1⟩
    · intro x bad
      obtain ⟨p,h,no⟩ := ok.2 x bad
      exact ⟨z p,List.mem_map.mpr ⟨p,h,rfl⟩,fun b => no ((good p h).2.2 x b)⟩
  · rintro ⟨zs,len,ok,miss⟩
    have enough : Justifies s (zs.map D.Reach) := by
      constructor
      · intro p m
        obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
        exact ⟨fun _ _ r a => a.trans r,(ok z h).2⟩
      · intro x bad
        obtain ⟨z,h,d⟩ := miss x bad
        exact ⟨_,List.mem_map.mpr ⟨z,h,rfl⟩,d⟩
    exact ⟨_,by rw [List.length_map]; exact len,sound s enough⟩

theorem fromWidth (width : Width D k) (ok : Together (visit s)) :
    ReadingSize.Alphabet s (k+1) := by
  classical
  obtain ⟨us,len,h⟩ := (FutureRegions.sizeIff D k).mp width
  apply (ReadingSize.sizeIff s k).mpr
  apply (selected s h k).mpr
  refine ⟨us.filter (fun t => decide (Ready s (D.Reach t))),
    Nat.le_trans (List.length_filter_le ..) len,?_,?_⟩
  · intro t m
    obtain ⟨k,g⟩ := List.mem_filter.mp m
    exact ⟨k,of_decide_eq_true g⟩
  · intro x m
    obtain ⟨f,fit⟩ := DelayTest.bare s ok
    obtain ⟨p,_,v,_,l,no⟩ := reason s id fit m
    obtain ⟨z,mem,ready,good⟩ := one s h (p := p) ⟨v,l⟩
    exact ⟨z,List.mem_filter.mpr ⟨mem,decide_eq_true ready⟩,fun b => no (good x b)⟩

/-- Repeated exclusions and an account in which every goal is
eventually met force a fan *made of the rejected alternatives*.
No bound on the number of steps needed for separation is presumed. -/
theorem fan (many : Repeated s) (free : ¬ DelayTest.ForcedDelay s id) :
    ∃ w : Nat → S, (∀ i, ∃ n, i ≤ n ∧ s.reject n (w i)) ∧
      ∀ i j, i < j → ¬ D.Bounded (w i) (w j) := by
  have step (n : Nat) :
      ∃ p : S × Nat, (∃ i, n ≤ i ∧ s.reject i p.1) ∧
        n < p.2 ∧ ¬ D.Bounded p.1 (s.atTime p.2) := by
    obtain ⟨i,le,x,b⟩ := many n
    have hit : Hit s (Avoid D id x) := Classical.byContradiction fun no =>
      free ((DelayTest.forcedIff s id).mpr ⟨x,(unionIff s _).mpr ⟨i,b⟩,no⟩)
    obtain ⟨m,u⟩ := hit
    exact ⟨(x,max m (n+1)),⟨i,le,b⟩,Nat.le_max_right ..,
      RouteOpportunity.persists D x (Ongoing.later s (Nat.le_max_left ..)) (underlying.mp u)⟩
  let select := fun n => Classical.choose (step n)
  let atN := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => (select n).2)
  have inc (i : Nat) : atN i < atN (i+1) := (Classical.choose_spec (step (atN i))).2.1
  have large (i : Nat) : i ≤ atN i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (inc i)
  have mono {i j : Nat} (l : i ≤ j) : atN i ≤ atN j := by
    induction l with
    | refl => exact Nat.le_refl _
    | @step j _ h => exact Nat.le_trans h (Nat.le_of_lt (inc j))
  refine ⟨fun i => (select (atN i)).1,?_,?_⟩
  · intro i
    obtain ⟨n,l,h⟩ := (Classical.choose_spec (step (atN i))).1
    exact ⟨n,Nat.le_trans (large i) l,h⟩
  · rintro i j lt ⟨t,x,y⟩
    obtain ⟨n,l,h⟩ := (Classical.choose_spec (step (atN j))).1
    have path := (Ongoing.later s (Nat.le_trans (mono lt) l)).tail (s.available n _ h)
    exact (Classical.choose_spec (step (atN i))).2.2 ⟨t,x,path.trans y⟩

theorem forced (many : Repeated s) (compact : FiniteEvidence.FiniteCovers D.Bounded) :
    DelayTest.ForcedDelay s id := by
  apply Classical.byContradiction
  intro free
  obtain ⟨w,h,d⟩ := fan s many free
  apply (Incompatible.fanIff.mp compact)
  refine ⟨s.atTime 0,w,?_,d⟩
  intro i
  obtain ⟨n,_,m⟩ := h i
  exact (Ongoing.later s (Nat.zero_le n)).tail (s.available _ _ m)

#print axioms one
#print axioms selected
#print axioms fromWidth
#print axioms fan
#print axioms forced

end RegionTest
