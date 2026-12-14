import Spent

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag j m : Nat} {r a b : Round edge x y}
  {h : Memory S} {prev : List Nat}

/-- In the last l rounds, at most min l k sites remain occupied.
    k counts elapsed rounds since the empty window. -/
def Budget (k : Nat) (prev : List Nat) := ∀ l, load l prev ≤ min l k

theorem zero_load (l j : Nat) : load l (List.replicate j 0) = 0 := by
  simp [load]

theorem fresh (j : Nat) : Budget 0 (List.replicate j 0) := by
  intro l
  simp [zero_load]

theorem extend {k v : Nat} (small : v ≤ 1) (prior : Budget k prev) :
    Budget (k+1) (v::prev) := by
  intro l
  cases l with
  | zero => simp [load]
  | succ l =>
    have h := prior l
    simp only [load,List.take_succ_cons,List.sum_cons] at *
    omega

/-- As long as the old lead suffices and the current round fits, at most
    one return is left unbound, regardless of who delivered. -/
theorem protected_step (lead : (w : Int) < diff (read x y h))
    (room : target x y h w ≤ free n lag prev) (r : Round edge x y) (life : Nat) :
    ∃ k v, tick n lag o life w ⟨h,prev⟩ r = ⟨k,v::prev⟩ ∧
      Write o life r.first h k ∧ v ≤ 1 := by
  let p := contest w o r h true
  let u := min (free n lag prev) (demand p)
  let z := leftOver p u
  have ran : Early (free n lag prev) p u z := early_iff.mpr ⟨rfl,rfl⟩
  have fit : demand p ≤ free n lag prev := by
    unfold p
    rw [right_demand lead,right_count]
    unfold target at room
    split <;> omega
  have first := ((access_iff ran).2 fit).1.mpr (dominant lead r o)
  have quietR : z.r = 0 := by
    have stop : ¬ Both z := fun b => Nat.not_lt_of_le fit ((joint_mark ran).1 b)
    unfold Both at stop
    omega
  refine ⟨capture o life r z h,hold (frame o life w r h) u z,rfl,?_,?_⟩
  · apply (writes_iff ..).2
    simp [capture,save,first,quietR,timely]
  · have pos : z.l ≠ 0 := by omega
    simp [hold,frame,unbound,pos]
    split <;> omega

/-- Through the stated horizon every actual schedule literally replays
    an old history. A change of opponent, route, or ordering is allowed. -/
theorem replay {k : Nat} (ne : x ≠ y) (lead : (w : Int) < diff (read x y h))
    (prior : Budget k prev) (room : target x y h w + min lag (k+m) ≤ n)
    (rs : List (Round edge x y)) (time : rs.length ≤ m+1) :
    Series w o life rs h (play n lag o life w ⟨h,prev⟩ rs).book := by
  induction rs generalizing h prev k m with
  | nil => exact .nil _
  | cons r rs ih =>
    have bound := prior lag
    have fit : target x y h w ≤ free n lag prev := by unfold free; omega
    obtain ⟨mid,v,eq,step,small⟩ := protected_step (o := o) lead fit r life
    have same : target x y mid w = target x y h w := by
      rw [(writes_iff ..).1 step]
      split
      · simp [target,OldUse.read,evoke,pool,mix,matchPair,ne]
      · rfl
    have next : (w : Int) < diff (read x y mid) := by
      rw [write_first (r := r) ne step]
      split <;> omega
    simp only [play,List.foldl_cons,eq]
    refine .cons (.first (dominant lead r o) step) ?_
    cases m with
    | zero =>
      have empty : rs = [] := by simpa using time
      subst rs
      exact .nil _
    | succ m =>
      exact ih (m := m) next (extend small prior) (by rw [same]; omega)
        (by simpa using time)

end Concern.Reaction.Window
