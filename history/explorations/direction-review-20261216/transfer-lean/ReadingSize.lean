import SeparateEnds

/-!
# How many readings do the comparisons force?

An alphabet bound concerns values used to state goal truth, not
memory cells in a controller. We can change the reading, but the
physical process and every signed comparison have to stay fixed.
-/
set_option autoImplicit false
namespace ReadingSize

open Intrinsic Intrinsic.System Possibility Ongoing Fulfillment CommonOrigin ReadingRoute
open SeparateEnds

universe u v
variable {S : Type u} {V : Type v} {D : System S} (s : Sequence D)
  {q : S → V} {f : (S → Prop) → Prop} {k : Nat}

def Goals (k : Nat) :=
  ∃ ps : List (S → Prop), ps.length ≤ k ∧ ExplainsAll s (fun p => p ∈ ps)

def Alphabet (k : Nat) := ∃ q : S → Fin k, Possible s q

/-- Require all members of f that hold at a state of reading b.
This keeps the same readout, even if f was infinite. -/
def ClassGoal (q : S → V) (f : (S → Prop) → Prop) (b : V) (t : S) :=
  ∀ p, f p → (∃ y, q y = b ∧ p y) → p t

theorem stable (ok : Fits s q f) (b : V) :
    Persistent D (ClassGoal q f b) ∧ Visible q (ClassGoal q f b) := by
  constructor
  · exact fun _ _ r g p m h => (readIff.mp (ok.1 0)).1 p m r (g p m h)
  · exact fun _ g _ eq p m h => ok.2 p m _ (g p m h) _ eq

theorem current (ok : Fits s q f) (t : S) : ClassGoal q f (q t) t :=
  fun p m ⟨y,eq,yes⟩ => ok.2 p m y yes t eq

/-- Readings besides the initial one need only cover physically
reachable states. A cofinally attainable value witnesses the same
denial at all times. Its physical realization may change. -/
theorem fromReading (ok : Fits s q f) (values : List V)
    (cover : ∀ t, D.Reach (s.atTime 0) t → q t ≠ q (s.atTime 0) → q t ∈ values) :
    ∃ ps : List (S → Prop), ps.length ≤ values.length ∧ Justifies s ps ∧
      ∀ p ∈ ps, Visible q p := by
  classical
  let cofinal := fun b => decide (Ready s (ClassGoal q f b))
  let ps := (values.filter cofinal).map (ClassGoal q f)
  refine ⟨ps,?_,⟨?_,?_⟩,?_⟩
  · unfold ps
    rw [List.length_map]
    exact List.length_filter_le ..
  · intro p m
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
    exact ⟨(stable s ok b).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  · intro x bad
    obtain ⟨p,m,v,r,ready,miss⟩ := reason s q ok bad
    obtain ⟨i,h⟩ := (unionIff s x).mp bad
    have absent : ¬ p (s.atTime 0) :=
      fun start => miss ⟨x,.refl _,v ((later s (Nat.zero_le i)).tail (s.available _ _ h)) start⟩
    let test := fun b t => q t = b ∧ p t
    have frequent : ∃ b ∈ values, Ready s (test b) := by
      apply Classical.byContradiction
      intro none
      obtain ⟨n,stop⟩ := cutoff s values test (fun b z l => none ⟨b,z,l⟩)
      obtain ⟨t,rt,hit⟩ := ready n
      have member := cover t ((later s (Nat.zero_le n)).trans rt)
        (fun eq => absent (r t hit _ eq))
      exact stop (q t) member ⟨t,rt,rfl,hit⟩
    obtain ⟨b,bv,hb⟩ := frequent
    have live : Ready s (ClassGoal q f b) := by
      intro n
      obtain ⟨t,rt,e,_⟩ := hb n
      exact ⟨t,rt,e ▸ current s ok t⟩
    refine ⟨_,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨bv,decide_eq_true live⟩,rfl⟩,?_⟩
    rintro ⟨u,ru,done⟩
    obtain ⟨t,_,yes⟩ := hb 0
    exact miss ⟨u,ru,done p m ⟨t,yes⟩⟩
  · intro p m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact (stable s ok b).2

theorem fewer (read : Alphabet s (k+1)) : Goals s k := by
  obtain ⟨q,f,ok⟩ := read
  let vs := (List.finRange (k+1)).erase (q (s.atTime 0))
  obtain ⟨ps,len,fit,_⟩ := fromReading s ok vs (fun t _ ne =>
    (List.mem_erase_of_ne ne).mpr (List.mem_finRange _))
  have size : vs.length = k := by
    unfold vs
    rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
    rfl
  exact ⟨ps,size ▸ len,sound s fit⟩

/-- One value for each disjoint goal plus one for the rest.
The reading is not required to be an online computable sensor. -/
theorem encode (ps : List (S → Prop)) (disjoint : Separate ps) :
    ∃ q : S → Fin (ps.length+1), ∀ p ∈ ps, Visible q p := by
  classical
  induction ps with
  | nil => exact ⟨fun _ => 0,fun _ h => nomatch h⟩
  | cons p ps ih =>
    obtain ⟨q,seen⟩ := ih fun a ma b mb =>
      disjoint a (.tail p ma) b (.tail p mb)
    let r : S → Fin (ps.length+1+1) := fun x => if p x then 0 else (q x).succ
    refine ⟨r,?_⟩
    intro g m x gx y eq
    change r x = r y at eq
    by_cases hx : p x
    · have same := disjoint p (.head _) g m x hx gx
      by_cases hy : p y
      · exact same ▸ hy
      · simp [r,hx,hy] at eq
        exact (Fin.succ_ne_zero _ eq.symm).elim
    · by_cases hy : p y
      · simp [r,hx,hy] at eq
        exact (Fin.succ_ne_zero _ eq).elim
      · have same : q x = q y := by simpa [r,hx,hy] using eq
        cases m with
        | head => exact (hx gx).elim
        | tail _ k => exact seen _ k x gx y same

theorem more (goals : Goals s k) : Alphabet s (k+1) := by
  obtain ⟨ps,len,h⟩ := goals
  obtain ⟨gs,l,g⟩ := trim s (ps := ps) h fun _ m => m
  obtain ⟨us,k',disj,v⟩ := reduce s g
  obtain ⟨q,seen⟩ := encode us disj
  have le := Nat.succ_le_succ (Nat.le_trans k' (Nat.le_trans l len))
  refine ⟨fun t => Fin.castLE le (q t),_,sound s v,?_⟩
  intro p m x px y eq
  exact seen p m x px y (Fin.ext (congrArg (@Fin.val (k+1)) eq))

theorem sizeIff (k : Nat) : Alphabet s (k+1) ↔ Goals s k := ⟨fewer s,more s⟩

#print axioms stable
#print axioms current
#print axioms fromReading
#print axioms fewer
#print axioms encode
#print axioms more
#print axioms sizeIff

end ReadingSize
