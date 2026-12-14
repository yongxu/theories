import Admission

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag j m : Nat} {r a b : Round edge x y}
  {h : Memory S} {prev : List Nat}

/-- A return can now make a mark even if the old lead has disappeared.
    One site's worth of free capacity is the most that can be recovered
    in one round along the constructed histories. -/
def Single (prev : List Nat) := ∀ v ∈ prev, v ≤ 1

theorem recover (single : Single prev) (lag n : Nat) :
    free n lag (0::prev) ≤ free n lag prev + 1 := by
  have loss (l : Nat) (p : List Nat) (one : Single p) :
      load (l+1) p ≤ load l p + 1 := by
    induction l generalizing p with
    | zero =>
      cases p with
      | nil => simp [load]
      | cons v vs => simpa [load] using one v (.head _)
    | succ l ih =>
      cases p with
      | nil => simp [load]
      | cons v vs =>
        have rest := ih vs (fun a ha => one a (.tail _ ha))
        simp only [load,List.take_succ_cons,List.sum_cons] at *
        omega
  cases lag with
  | zero => simp [free,load]
  | succ l =>
    have eq : load (l+1) (0::prev) = load l prev := by simp [load]
    have bound := loss l prev single
    unfold free
    rw [eq]
    omega

theorem keep_writing (two : SecondOnly o life r) (high : free n lag prev < target x y h w) :
    tick n lag o life w ⟨h,prev⟩ r = ⟨((),y)::h,0::prev⟩ := by
  let p := contest w o r h true
  let u := min (free n lag prev) (demand p)
  have dr : p.r = target x y h w := by
    unfold p target
    rw [right_count,if_pos two.1.1]
  have pos : 0 < p.r - u := by unfold u; omega
  have nonzero : p.r - u ≠ 0 := by omega
  change post o life w r ⟨h,prev⟩ u (leftOver p u) = _
  simp [post,frame,hold,unbound,capture,save,leftOver,timely,two.1.1,two.1.2,two.2,pos,nonzero]

theorem sustained_writes (ne : x ≠ y) (two : SecondOnly o life r)
    (high : free n lag prev < target x y h w) (single : Single prev) (m : Nat) :
    let s := play n lag o life w ⟨h,prev⟩ (List.replicate m r)
    diff (read x y s.book) = diff (read x y h) - m ∧
    (read x y s.book).l = (read x y h).l ∧ s.busy = List.replicate m 0 ++ prev := by
  induction m generalizing prev h with
  | zero => simp [play]
  | succ m ih =>
    rw [List.replicate_succ]
    simp only [play,List.foldl_cons,keep_writing two high]
    have growth : target x y (((),y)::h) w = target x y h w + 1 := by
      simp [target,OldUse.read,evoke,pool,mix,matchPair]
      omega
    have more : free n lag (0::prev) < target x y (((),y)::h) w := by
      have bound := recover single lag n
      omega
    have still : Single (0::prev) := by simpa [Single] using single
    obtain ⟨loss,same,cleared⟩ := ih more still
    rw [written ne] at loss
    simp only [play] at loss same cleared
    refine ⟨by omega,?_,?_⟩
    · rw [same]
      simp [OldUse.read,evoke,pool,mix,matchPair,Ne.symm ne]
    · rw [cleared,List.replicate_succ',List.append_assoc]
      rfl

/-- From an empty window, sustained repetition can drive the lead as far
    below zero as desired. The original use and the deadline stay fixed. -/
theorem after_delay (ne : x ≠ y) (lead : (w : Int) < diff (read x y h))
    (two : SecondOnly o life r) (initial : target x y h w ≤ n)
    (room : n < target x y h w + lag) (j m : Nat) :
    let k := delay n (target x y h w)
    let s := play n lag o life w ⟨h,List.replicate j 0⟩
      (List.replicate k r ++ List.replicate m r)
    diff (read x y s.book) = diff (read x y h) - m ∧
    (read x y s.book).l = (read x y h).l ∧ s.busy = List.replicate m 0 ++ (List.replicate k 1 ++ List.replicate j 0) := by
  intro k
  have bound : target x y h w + k ≤ n + 1 := by unfold k delay; omega
  rw [play_append,rejected lead two (fresh j) k bound]
  apply sustained_writes ne two
  · unfold free
    rw [occupancy (fresh j)]
    have base : 0 < target x y h w := by unfold target; omega
    unfold k delay
    omega
  · intro v hv
    simp only [List.mem_append,List.mem_replicate] at hv
    omega

end Concern.Reaction.Window
