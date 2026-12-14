import Origin

set_option autoImplicit false
namespace Concern.Reaction.Window
open OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w n lag j m : Nat} {r a b : Round edge x y}
  {h : Memory S} {prev : List Nat}

/-- One more timely return versus one expired return at the same load.
    The first difference in the book occurs only on the common next trip. -/
theorem one_return {t : Nat} (lead : (w : Int) < diff (read x y h))
    (two : SecondOnly o life r) (miss : b.first.stop ≠ o) (hit : b.second.stop = o)
    (late : life ≤ b.second.ticks) (clear : Budget 0 prev) (time : t < lag) :
    let step := tick (target x y h w + t) lag o life w (edge := edge) (x := x) (y := y)
    let s := play (target x y h w + t) lag o life w ⟨h,prev⟩ (List.replicate t r)
    s.book = h ∧ contest w o r s.book = contest w o b s.book ∧
    Left (contest w o r s.book true) ∧
    (step s r).book = h ∧ (step s b).book = h ∧
    (step (step s r) r).book = ((),y)::h ∧ (step (step s b) r).book = h := by
  intro step s
  have base : 0 < target x y h w := by unfold target; omega
  have past : s = ⟨h,List.replicate t 1 ++ prev⟩ := rejected lead two clear t (by omega)
  rw [past]
  have room : target x y h w ≤ free (target x y h w + t) lag (List.replicate t 1 ++ prev) := by
    unfold free
    rw [occupancy clear]; omega
  have lateRoom : target x y h w ≤
      free (target x y h w + t) lag (0 :: (List.replicate t 1 ++ prev)) := by
    cases lag with
    | zero => omega
    | succ l =>
      have eq : load (l+1) (0 :: (List.replicate t 1 ++ prev)) = min l t := by
        simpa [load] using occupancy clear l t
      unfold free
      rw [eq]; omega
  have full : ¬ target x y h w ≤
      free (target x y h w + t) lag (1 :: (List.replicate t 1 ++ prev)) := by
    have eq : load lag (1 :: (List.replicate t 1 ++ prev)) = min lag (t+1) :=
      by simpa only [List.replicate_succ,List.cons_append] using occupancy clear lag (t+1)
    unfold free
    rw [eq]; omega
  refine ⟨rfl,?_,dominant lead r o,?_⟩
  · simp [contest,supply,two.1.1,two.2,miss,hit]
  · unfold step
    rw [live_tick lead two,if_pos room,late_tick lead miss hit late,
      live_tick lead two,if_neg full,live_tick lead two,if_pos lateRoom]
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- Outward legs and the whole return graph are the same. Replace just
    one one-hop return by two hops in this graph. The shared prefix
    already includes every round that built the old direction. -/
theorem from_empty {away i : S} {t : Nat} (ne : x ≠ y) (miss : away ≠ o)
    (xo : edge x o) (yo : edge y o) (xa : edge x away) (ya : edge y away)
    (yi : edge y i) (io : edge i o) (gain : 0 < w) (enough : w < j) (time : t < lag) :
    let first : Round edge x y := ⟨hop xo,hop ya⟩
    let fast : Round edge x y := ⟨hop xa,hop yo⟩
    let slow : Round edge x y := ⟨hop xa,⟨o,1,.step (.stay _) yo,fun c d => edge d c,
      2,retrace (.step (.step (.stay _) yi) io)⟩⟩
    let step := tick (w+2+t) lag o 2 w (edge := edge) (x := x) (y := y)
    let s := play (w+2+t) lag o 2 w ⟨[],[]⟩ (List.replicate j first ++ List.replicate t fast)
    s.book = stock x j ∧ contest w o fast s.book = contest w o slow s.book ∧
    Left (contest w o fast s.book true) ∧
    (step s fast).book = s.book ∧ (step s slow).book = s.book ∧
    (step (step s fast) fast).book = ((),y)::s.book ∧ (step (step s slow) fast).book = s.book := by
  intro first fast slow step s
  have one : FirstOnly o 2 first := ⟨⟨rfl,by exact Nat.lt_succ_self 1⟩,miss⟩
  have two : SecondOnly o 2 fast := ⟨⟨rfl,by exact Nat.lt_succ_self 1⟩,miss⟩
  have lead : (w : Int) < diff (read x y (stock x j)) := by
    simp [amount ne,diff,enough]
  have size : target x y (stock x j) w = w + 2 := by simp [target,amount ne]
  have fork := one_return (b := slow) lead two miss rfl (Nat.le_refl 2) (fresh j) time
  dsimp only at fork
  rw [size] at fork
  unfold s step
  rw [play_append,grow ne one gain (by omega)]
  rw [fork.1] at *
  exact fork

end Concern.Reaction.Window
