import Origin

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag j m : Nat} {r a b : Round edge x y}
  {h : Memory S} {prev : List Nat}

/-- Exclusive eligibility at the actual marking time, for every next
    pair of routes, before any remaining cancellation. -/
def OnlyRight (edge : S → S → Prop) (o x y : S) (w n lag : Nat) (s : State S) :=
  ∀ (q : Round edge x y) u z,
    Early (free n lag s.busy) (contest w o q s.book true) u z → z.l = 0 ∧ 0 < z.r

theorem left_count (o : S) (w : Nat) (h : Memory S) (r : Round edge x y) :
    (contest w o r h true).l =
      (read x y h).l + (if r.first.stop = o then w else 0) + 2 := by
  by_cases ok : r.first.stop = o <;>
    simp [contest,assay,quiet,route,pass,mix,zero,supply,ok] <;> omega

theorem only_iff (one : FirstOnly o life a) (s : State S) :
    OnlyRight edge o x y w n lag s ↔
      diff (read x y s.book) < -(w : Int) ∧ (read x y s.book).l + w + 2 ≤ free n lag s.busy := by
  constructor
  · intro only
    obtain ⟨u,z,e⟩ := execute (free n lag s.busy) (contest w o a s.book true)
    obtain ⟨none,yes⟩ := only a u z e
    obtain ⟨eq,rfl⟩ := production e
    simp only [leftOver,demand,left_count,right_count,if_pos one.1.1,if_neg one.2,diff] at *
    omega
  · rintro ⟨margin,cap⟩ q u z e
    obtain ⟨eq,rfl⟩ := production e
    simp only [leftOver,demand,left_count,right_count,diff] at *
    by_cases f : q.first.stop = o <;> by_cases s : q.second.stop = o <;>
      simp only [f,s,if_true,if_false] at eq ⊢ <;> omega

theorem retained (s : State S) (rs : List (Round edge x y)) :
    (read x y s.book).l ≤ (read x y (play n lag o life w s rs).book).l := by
  induction rs generalizing s with
  | nil => exact Nat.le_refl _
  | cons a rs ih =>
    apply Nat.le_trans _ (ih (tick n lag o life w s a))
    have save_more {i : S} (trip : Trip edge i) (m : Nat) (h : Memory S) :
        (read x y h).l ≤ (read x y (save o life trip m h)).l := by
      unfold save
      split
      · simp [OldUse.read,evoke,pool,mix]
      · exact Nat.le_refl _
    simp only [tick,post,capture]
    exact Nat.le_trans (save_more ..) (save_more ..)

theorem recovered (many : lag ≤ m) (prev : List Nat) :
    load lag (List.replicate m 0 ++ prev) = 0 := by
  induction lag generalizing m with
  | zero => simp [load]
  | succ l ih =>
    cases m with
    | zero => omega
    | succ m => simpa [load,List.replicate_succ] using ih (m := m) (by omega)

/-- Reversal can, but need not, produce exclusive access even in the
    original finite system. The lower bound comes from the surviving
    book, the upper bound from what a rejected encounter can change. -/
theorem exclusive_iff (ne : x ≠ y) (one : FirstOnly o life a) (two : SecondOnly o life r)
    (gain : 0 < w) (enough : w < j) (fits : w + 2 ≤ n) (lag : Nat) :
    let start := play n lag o life w ⟨[],[]⟩ (List.replicate j a)
    (∃ rs : List (Round edge x y), OnlyRight edge o x y w n lag
      (play n lag o life w start rs)) ↔ j+w+2 ≤ n ∧ n < w+2+lag := by
  intro start
  have reached : start = ⟨stock x j,List.replicate j 0⟩ := grow ne one gain (by omega) lag j
  rw [reached]
  have old : diff (read x y (stock x j)) = j := by simp [amount ne,diff]
  have size : target x y (stock x j) w = w + 2 := by simp [target,amount ne]
  have lead : (w : Int) < diff (read x y (stock x j)) := by omega
  constructor
  · rintro ⟨rs,only⟩
    obtain ⟨rev,cap⟩ := (only_iff one _).1 only
    have bound := (by_when ne gain lead two (fresh j) n lag rs.length).1
      ⟨rs,by omega,by omega⟩
    have keep := retained (n := n) (lag := lag) (o := o) (life := life) (w := w)
      ⟨stock x j,List.replicate j 0⟩ rs
    simp only [amount ne] at keep
    unfold free at cap
    omega
  · rintro ⟨capacity,room⟩
    let len := j+w+1+lag
    have change := after_delay ne lead two (n := n) (lag := lag) (by omega)
      (by omega) j len
    refine ⟨List.replicate (delay n (target x y (stock x j) w)) r ++
      List.replicate len r,(only_iff one _).2 ?_⟩
    dsimp only at change
    unfold free
    rw [change.1,change.2.1,change.2.2,recovered (show lag ≤ len by unfold len; omega)]
    rw [amount ne] at old ⊢
    simp only [Nat.sub_zero]
    unfold len
    simp [diff,capacity]
    omega

end Concern.Reaction.Window
