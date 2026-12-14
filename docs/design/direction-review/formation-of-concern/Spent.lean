import LocalMarks

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag : Nat} {r : Round edge x y}
  {h : Memory S} {prev : List Nat}

def play (n lag : Nat) (o : S) (life w : Nat) (s : State S)
    (rounds : List (Round edge x y)) := rounds.foldl (tick n lag o life w) s

def target (x y : S) (h : Memory S) (w : Nat) := (read x y h).r + w + 2

theorem right_count (o : S) (w : Nat) (h : Memory S) (r : Round edge x y) :
    (contest w o r h true).r =
      (read x y h).r + (if r.second.stop = o then w else 0) + 2 := by
  by_cases ok : r.second.stop = o <;>
    simp [contest,assay,quiet,route,pass,mix,zero,supply,ok] <;> omega

theorem dominant (lead : (w : Int) < diff (read x y h)) (r : Round edge x y) (o : S) :
    Left (contest w o r h true) := by
  apply (left_iff ..).2
  rw [margin]
  have bound := (live_bound w o r).1
  omega

theorem right_demand (lead : (w : Int) < diff (read x y h)) (r : Round edge x y) (o : S) :
    demand (contest w o r h true) = (contest w o r h true).r := by
  have pos := (left_iff ..).1 (dominant lead r o)
  unfold diff at pos
  unfold demand
  omega

/-- If only the weaker side delivered, delivery itself is insufficient
    for a trace. The entire effect of the old record, occupancy and time
    is exposed. A deadline miss neither writes nor binds a site. -/
theorem weak_tick (lead : (w : Int) < diff (read x y h))
    (miss : r.first.stop ≠ o) (hit : r.second.stop = o) (n lag life : Nat) (prev : List Nat) :
    tick n lag o life w ⟨h,prev⟩ r =
      if r.second.ticks < life then
        if target x y h w ≤ free n lag prev then ⟨h,1::prev⟩
        else ⟨((),y)::h,0::prev⟩
      else ⟨h,0::prev⟩ := by
  let p := contest w o r h true
  have high : p.r < p.l := by
    have pos := (left_iff ..).1 (dominant lead r o)
    unfold diff at pos
    unfold p
    omega
  have dr : p.r = target x y h w := by
    unfold p target
    rw [right_count,if_pos hit]
  have pos : 0 < p.r := by rw [dr]; unfold target; omega
  have dem : demand p = p.r := by unfold demand; omega
  change post o life w r ⟨h,prev⟩ (min (free n lag prev) (demand p))
    (leftOver p (min (free n lag prev) (demand p))) = _
  rw [dem,← dr]
  by_cases early : r.second.ticks < life
  · rw [if_pos early]
    by_cases fit : p.r ≤ free n lag prev
    · rw [if_pos fit,Nat.min_eq_right fit]
      have cap : min p.r 1 = 1 := by omega
      simp [post,capture,save,frame,hold,unbound,timely,miss,hit,early,leftOver,cap]
    · rw [if_neg fit,Nat.min_eq_left (by omega)]
      have openR : 0 < p.r - free n lag prev := by omega
      have ne : p.r - free n lag prev ≠ 0 := by omega
      simp [post,capture,save,frame,hold,unbound,timely,miss,hit,early,leftOver,openR,ne]
  · simp [post,capture,save,frame,hold,unbound,timely,miss,hit,early]

theorem live_tick (lead : (w : Int) < diff (read x y h))
    (weak : SecondOnly o life r) (n lag : Nat) (prev : List Nat) :
    tick n lag o life w ⟨h,prev⟩ r =
      if target x y h w ≤ free n lag prev then ⟨h,1::prev⟩
      else ⟨((),y)::h,0::prev⟩ := by
  rw [weak_tick lead weak.2 weak.1.1,if_pos weak.1.2]

theorem late_tick (lead : (w : Int) < diff (read x y h))
    (miss : r.first.stop ≠ o) (hit : r.second.stop = o) (late : life ≤ r.second.ticks)
    (n lag : Nat) (prev : List Nat) :
    tick n lag o life w ⟨h,prev⟩ r = ⟨h,0::prev⟩ := by
  rw [weak_tick lead miss hit,if_neg (Nat.not_lt.mpr late)]

theorem written (ne : x ≠ y) (h : Memory S) :
    diff (read x y (((),y)::h)) = diff (read x y h) - 1 := by
  simp [OldUse.read,evoke,pool,matchPair,mix,diff,Ne.symm ne]
  omega

end Concern.Reaction.Window
