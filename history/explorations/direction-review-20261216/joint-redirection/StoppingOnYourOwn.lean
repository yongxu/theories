import NecessaryFirstContact

/-! The declared budget in 'finish' truncates a policy. If a later
procedure has to stop of its own accord, the bit conveyed by this
truncation is no longer available. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures
open JointDecision.Hidden.Delivery
variable {s t : State M} {a b : M} {p : Plan M} {i : Bool}

def stops (s : State M) (n : ℕ) (p : Plan M) :=
  path s (n+1) p = path s n p

theorem earlyTouch : ∀ x ∈ enlarged, ∀ y ∈ enlarged,
    x*y ∈ partners → x ∈ stock ∧ y ∈ stock := by decide

theorem wholePair : ∀ sign : Bool, ∀ x ∈ larger sign, ∀ y ∈ larger sign,
    ¬enabled enlarged x y → x*y ∈ partners → larger sign ⊆ insert x (insert y stock) := by
  decide

theorem stopsWhenMissing (sub : stock ⊆ s) (ma : a ∈ partners)
    (gone : a ∉ finish enlarged 1 p) (halt : stops enlarged 1 p) : stops s 1 p := by
  have has : a ∈ enlarged := (by decide : partners ⊆ enlarged) ma
  cases p with
  | stop => rfl
  | ask x y hit miss =>
    obtain ⟨on,e⟩ := productOfDrop (x := x) (y := y) has gone
    obtain ⟨l,r⟩ := earlyTouch x on.1 y on.2.1 (e.symm ▸ ma)
    have now : enabled s x y := ⟨sub l,sub r,on.2.2⟩
    unfold stops at halt ⊢
    rw [path,path,if_pos on] at halt
    rw [path,path,if_pos now]
    cases hit <;> simp [path] at halt ⊢

/-- A first hit is possible only on the entire larger delivery.
On a miss the next call must work even from the original stock. -/
theorem haltsElsewhere (sub : stock ⊆ s) (small : s.card ≤ 8)
    (ma : a ∈ partners) (mb : b ∈ partners) (ne : a ≠ b)
    (l : finish (larger i) 2 p = enlarged.erase a)
    (r : finish enlarged 2 p = enlarged.erase b)
    (big : stops (larger i) 2 p) (plain : stops enlarged 2 p) :
    stops s 2 p := by
  have inc : partners ⊆ enlarged := by decide
  have out : direction i ∉ enlarged := by cases i <;> decide
  cases p with
  | stop => rfl
  | ask x y hit miss =>
    rw [finish,path,run] at l r
    obtain ⟨on,off,e⟩ := mustSeparate (x := x) (y := y) out (inc mb) (inc ma)
      (notMem_erase _ _) (fun h => out (erase_subset _ _ h)) (notMem_erase _ _)
      (mem_erase.mpr ⟨ne,inc ma⟩) (fun h => out (erase_subset _ _ h))
      ⟨_,size _ 1 _,l⟩ ⟨_,size _ 1 _,r⟩
    by_cases here : enabled s x y
    · have fits := wholePair i x on.1 y on.2.1 off (e.symm ▸ ma)
      have eq := eq_of_subset_of_card_le
        (fits.trans (insert_subset here.1 (insert_subset here.2.1 sub)))
        (small.trans (by cases i <;> decide))
      exact eq ▸ big
    rw [if_neg off,step,if_neg off] at r
    have gone : b ∉ finish enlarged 1 miss := by rw [finish,r];exact notMem_erase _ _
    unfold stops at plain ⊢
    rw [path,path,if_neg off,step,if_neg off] at plain
    rw [path,path,if_neg here,step,if_neg here]
    exact congrArg (List.cons (x,y))
      (stopsWhenMissing sub mb gone (List.cons.inj plain).2)


def decidesWhen (s t : State M) (take : Bool → Plan M) (n : ℕ) :=
  ∀ choice, stops s n (take choice) ∧ stops t n (take choice)

theorem finishOfSmall {j : Bool} (ma : a ∈ partners) (mb : b ∈ partners) (ne : a ≠ b)
    (h : differentEnds (larger j) enlarged a b p 2) :
    finish enlarged 2 p = enlarged.erase b := by
  have inc : partners ⊆ enlarged := by decide
  have sub : enlarged ⊆ larger j := subset_insert ..
  exact ((missedStart (sub (inc ma)) (sub (inc mb)) (inc ma) (inc mb) ne h).resolve_left
    fun bad => bad.2 sub).1

theorem bothStop {take : Bool → Plan M} (a : action (larger i) enlarged take 2)
    (halt : decidesWhen (larger i) enlarged take 2) (sub : stock ⊆ s) (small : s.card ≤ 8) :
    ∀ choice, stops s 2 (take choice) := by
  have way := (real i).1.1.linked
  have l := finishOfSmall (by decide) (by decide) (by decide) a.1
  have r := finishOfSmall (by decide) (by decide) (by decide) a.2.1
  have left := (equalOfHits ((connected.after (take true) 2).symm.trans
    (way.trans (connected.after (take false) 2)))).mp a.2.2.1
  have right := (equalOfHits ((connected.after (take true) 2).symm.trans
    (way.symm.trans (connected.after (take false) 2)))).mp a.2.2.2
  intro choice
  cases choice
  · exact haltsElsewhere sub small (by decide) (by decide) (by decide)
      (right.symm.trans l) r (halt false).1 (halt false).2
  exact haltsElsewhere sub small (by decide) (by decide) (by decide)
    (left.trans r) l (halt true).1 (halt true).2

theorem noThirdCall {u v : State M} {take : Bool → Plan M}
    (shape : side s t (direction i)) (act : action s t take 2)
    (halt : decidesWhen s t take 2) (built : builds u v)
    (lu : stock ⊆ u) (lv : stock ⊆ v) :
    decidesWhen u v take 2 := by
  obtain ⟨x,y⟩ := atMostEight built
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let flip (j : Bool) := take (!j)
    have a' : action (larger i) enlarged flip 2 :=
      ⟨⟨act.2.1.2,act.2.1.1⟩,⟨act.1.2,act.1.1⟩,
       fun _ _ => (act.2.2.1 _ _).symm,fun _ _ => (act.2.2.2 _ _).symm⟩
    have t' : decidesWhen (larger i) enlarged flip 2 := fun j => (halt (!j)).symm
    intro j
    have h : stops u 2 (flip (!j)) ∧ stops v 2 (flip (!j)) :=
      ⟨bothStop a' t' lu x _,bothStop a' t' lv y _⟩
    simpa [flip] using h
  exact fun j => ⟨bothStop act halt lu x j,bothStop act halt lv y j⟩

theorem sameAtTwo {take : Bool → Plan M} (halt : decidesWhen s t take 2)
    (act : action s t take 3) : action s t take 2 := by
  have e (j : Bool) : finish s 3 (take j) = finish s 2 (take j) := congrArg (run s) (halt j).1
  have f (j : Bool) : finish t 3 (take j) = finish t 2 (take j) := congrArg (run t) (halt j).2
  unfold action differentEnds at act
  rw [e,f,e,f] at act
  exact act

end InTime.Arrivals.Remainder
