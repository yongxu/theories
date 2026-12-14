import Build

namespace Composite.Two
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} (fr : d.Free)

include fr

theorem Free.home_card (P : Finset Nat) : (d.home P).card = P.card + 2 := by
  have ne : d.a ≠ d.b := by simpa only [zero,one] using fr.diff (by decide : 0 ≠ 1)
  have ds : Disjoint d.seed (P.image d.mark) := by
    rw [Finset.disjoint_left]
    intro x hx
    rw [seed,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · simpa using fr.far (P := P) 0
    · simpa using fr.far (P := P) 1
  rw [home,card_union_of_disjoint ds,card_image_of_injective _ fr.mark_inj,seed,card_pair ne,Nat.add_comm]

theorem Free.home_insert {i : Nat} {P : Finset Nat} (fresh : i ∉ P) :
    d.home (insert i P) = flip (d.mark i) (d.home P) := by
  rw [flip,if_neg (mt (fr.read P i).mp fresh)]
  ext x
  simp [home]

/-- No build instruction takes a stored product as an operand, hence
creating or deleting that product commutes with the whole preparation. -/
theorem Free.frame (s : State G) (k i : Nat) :
    run (flip (d.mark i) s) (d.build k) = flip (d.mark i) (run s (d.build k)) := by
  have a (j : Nat) : d.f j ≠ d.mark i := fr.separate _ _
  induction k with
  | zero =>
    have x := a 0
    have y := a 1
    rw [zero] at x
    rw [one] at y
    exact disjoint_flip s y x
  | succ k ih =>
    have ne : d.r ≠ d.mark i := by
      intro e
      have q := fr (show d.r^1 = d.r^(i+2) by rw [pow_one]; exact e)
      omega
    rw [build,append,append,ih]
    exact disjoint_flip _ ne (a (k+1))

theorem Free.place (P : Finset Nat) {i k : Nat} (fresh : i ∉ P) (limit : i < k) :
    enabled (d.stage P k) (d.f (i+2)) d.a ∧
    step (d.stage P k) (d.f (i+2)) d.a = d.stage (insert i P) k := by
  have fs := (fr.ready P k).2.2.1
  have a := fs 0
  rw [zero] at a
  have on : enabled (d.stage P k) (d.f (i+2)) d.a :=
    ⟨(fs _).mpr (by omega),a.mpr (by omega),fr.odd (by omega)⟩
  refine ⟨on,?_⟩
  rw [step,if_pos on,extract,stage,stage,fr.home_insert fresh,fr.frame]
  rfl

theorem Free.fill (P : Finset Nat) (k : Nat) (limit : ∀ i ∈ P, i < k) :
    ∃ L : Script G, L.length = P.card ∧ Live (d.stage ∅ k) L ∧
      run (d.stage ∅ k) L = d.stage P k := by
  induction P using Finset.induction_on with
  | empty => exact ⟨[],rfl,trivial,rfl⟩
  | @insert i P fresh ih =>
    obtain ⟨L,e,h,g⟩ := ih fun j m => limit j (mem_insert_of_mem m)
    obtain ⟨on,out⟩ := fr.place P fresh (limit i (mem_insert_self _ _))
    refine ⟨L ++ [(d.f (i+2),d.a)],?_,?_,?_⟩
    · simp [e,card_insert_of_notMem fresh]
    · rw [live_append,g]; exact ⟨h,on,trivial⟩
    · rw [append,g]; exact out

/-- All calls including the removal of the preparation are active. -/
theorem Free.write (P : Finset Nat) (k : Nat) (limit : ∀ i ∈ P, i < k) :
    ∃ L : Script G, L.length = 2*(k+1) + P.card ∧ Live d.seed L ∧ run d.seed L = d.home P := by
  obtain ⟨L,e,h,g⟩ := fr.fill P k limit
  have h1 := (fr.ready ∅ k).1
  have h2 := live_reverse (fr.ready P k).1
  change Live (d.stage P k) _ at h2
  rw [← g] at h2
  refine ⟨d.build k ++ L ++ (d.build k).reverse,?_,?_,?_⟩
  · rw [List.length_append,List.length_append,List.length_reverse,length,e]; omega
  · rw [← d.empty,live_append,live_append,append]
    exact ⟨⟨h1,h⟩,h2⟩
  · rw [← d.empty,append,append]
    change run (run (d.stage ∅ k) L) _ = _
    rw [g,stage,rewind]

/-- A stored product can be switched with no collateral effects. -/
theorem Free.edit (P : Finset Nat) {i k : Nat} (fresh : i ∉ P) (limit : i < k) :
    let L := d.build k ++ [(d.f (i+2),d.a)] ++ (d.build k).reverse
    Live (d.home P) L ∧ run (d.home P) L = d.home (insert i P) := by
  intro L
  obtain ⟨on,out⟩ := fr.place P fresh limit
  have rev := live_reverse (fr.ready (insert i P) k).1
  unfold L
  simp only [live_append,append]
  change ((_ ∧ enabled (d.stage P k) _ _ ∧ True) ∧
    Live (step (d.stage P k) (d.f (i+2)) d.a) _) ∧
    run (step (d.stage P k) (d.f (i+2)) d.a) _ = _
  rw [out]
  exact ⟨⟨⟨(fr.ready P k).1,on,trivial⟩,rev⟩,rewind _ _⟩

end Composite.Two
