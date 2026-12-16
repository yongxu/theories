import Protection

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag j m : Nat} {r a b : Round edge x y}
  {h : Memory S} {prev : List Nat}

theorem play_append (s : State S) (rs ts : List (Round edge x y)) :
    play n lag o life w s (rs ++ ts) = play n lag o life w (play n lag o life w s rs) ts :=
  List.foldl_append

theorem play_repeat (s : State S) (r : Round edge x y) (k : Nat) :
    play n lag o life w s (List.replicate (k+1) r) =
    tick n lag o life w (play n lag o life w s (List.replicate k r)) r := by
  rw [List.replicate_succ',play_append]
  rfl

theorem occupancy (clear : Budget 0 prev) (l k : Nat) :
    load l (List.replicate k 1 ++ prev) = min l k := by
  induction l generalizing k with
  | zero => simp [load]
  | succ l ih =>
    cases k with
    | zero => simpa using clear (l+1)
    | succ k =>
      have eq := ih k
      simp only [load,List.replicate_succ,List.cons_append,List.take_succ_cons,List.sum_cons] at *
      omega

/-- Up to and including the last rejection the entire book is unchanged.
    No initial busy site is supplied to the process. -/
theorem rejected (lead : (w : Int) < diff (read x y h)) (two : SecondOnly o life r)
    (clear : Budget 0 prev) (k : Nat) (count : target x y h w + k ≤ n + 1) :
    play n lag o life w ⟨h,prev⟩ (List.replicate k r) =
      ⟨h,List.replicate k 1 ++ prev⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [play_repeat,ih (by omega),live_tick lead two,if_pos, List.replicate_succ]
    · rfl
    · unfold free
      rw [occupancy clear]
      omega

/-- When already overloaded no buildup is necessary. Otherwise it takes
    n - target + 1 rejected contacts, each tying up exactly one site. -/
def delay (n d : Nat) := n+1-d

theorem admission (lead : (w : Int) < diff (read x y h)) (two : SecondOnly o life r)
    (clear : Budget 0 prev) (openAt : n < target x y h w + lag) :
    play n lag o life w ⟨h,prev⟩ (List.replicate (delay n (target x y h w) + 1) r) =
      ⟨((),y)::h,0::(List.replicate (delay n (target x y h w)) 1 ++ prev)⟩ := by
  rw [play_repeat]
  by_cases room : target x y h w ≤ n
  · rw [rejected lead two clear _ (by unfold delay; omega),live_tick lead two,if_neg]
    unfold free
    rw [occupancy clear]
    have base : 0 < target x y h w := by unfold target; omega
    unfold delay
    omega
  · have now : delay n (target x y h w) = 0 := by unfold delay; omega
    rw [now]
    change tick n lag o life w ⟨h,prev⟩ r = _
    rw [live_tick lead two,if_neg]
    · rfl
    · unfold free; omega

/-- Sharp even against arbitrary schedules. In the positive direction
    a single available round, repeated, attains the earliest possible loss.
    In the negative direction the previous proof of protection applies. -/
theorem by_when (ne : x ≠ y) (positive : 0 < w) (lead : (w : Int) < diff (read x y h))
    (two : SecondOnly o life r) (clear : Budget 0 prev) (n lag m : Nat) :
    (∃ rs : List (Round edge x y), rs.length ≤ m+1 ∧
      diff (read x y (play n lag o life w ⟨h,prev⟩ rs).book) < diff (read x y h)) ↔
    n < target x y h w + min lag m := by
  constructor
  · rintro ⟨rs,time,loss⟩
    apply Nat.lt_of_not_ge
    intro room
    have old := replay (o := o) (life := life) (lag := lag) (n := n) (m := m)
      ne lead clear (by simpa using room) rs time
    rw [above ne positive (by omega) old] at loss
    omega
  · intro room
    refine ⟨List.replicate (delay n (target x y h w) + 1) r,?_,?_⟩
    · rw [List.length_replicate]; unfold delay; omega
    · rw [admission lead two clear (by omega)]
      simp only [written ne]
      omega

end Concern.Reaction.Window
