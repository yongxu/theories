import LocalRivals

/-!
# Which first shot can separate every pair of old interpretations?
-/
set_option autoImplicit false
namespace BlindTrial

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale AssayMarks LocalRivals SpareFlight

theorem lowerSide (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (wide : ¬ Narrow w (gap x y s.book))
    (low : (free N lag s.busy : Int) ≠ cut x y w s.book)
    (high : (free N lag s.busy : Int) ≠ cut x y w s.book + w)
    (q : Round edge x y) (side : q.second.stop = o → q.first.stop = o) :
    let a := level x y w s.book
    shot N lag o life w s (rival x y s.book a) q .invert =
      shot N lag o life w s (rival x y s.book (a+1)) q .invert := by
  intro a
  let p := pulses (rival x y s.book a) o w s.book q .invert
  let b := pulses (rival x y s.book (a+1)) o w s.book q .invert
  have m := bottom pos lead wide
  have f := inverse (rival x y s.book a) o w s.book q
  have g := inverse (rival x y s.book (a+1)) o w s.book q
  rw [amount m.1] at f
  rw [amount m.2.1] at g
  dsimp only [a] at f g
  have n := room pos lead wide
  have neg : diff p < 0 ∧ diff b < 0 ∧ 2 ≤ demand p ∧ 2 ≤ demand b := by
    simp only [gap,diff,demand,p,b,a] at n ⊢
    by_cases e : q.second.stop = o
    · simp only [e,side e,if_true] at f g
      omega
    · simp only [e,if_false] at f g
      split at f <;> rename_i i <;> simp only [i,if_true,if_false] at g <;> omega
  have sameL : free N lag s.busy < p.l ↔ free N lag s.busy < b.l := by
    unfold cut at low high
    dsimp only [p,b,a]
    by_cases e : q.second.stop = o <;> simp only [e,if_true,if_false] at f g <;> omega
  have eq := AssayMarks.same (N := N) (lag := lag) (o := o) (life := life)
    (w := w) (s := s) (p := p) (b := b) q
    (by unfold left; omega) (by unfold right; omega) (.inr neg.2.2)
  exact Prod.ext (show sign (diff p) = sign (diff b) by
    simp [sign,neg.1,neg.2.1,show ¬0 < diff p by omega,show ¬0 < diff b by omega]) eq

theorem upperSide (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (wide : ¬ Narrow w (gap x y s.book))
    (low : (free N lag s.busy : Int) ≠ cut x y w s.book)
    (q : Round edge x y) (miss : q.first.stop ≠ o) (hit : q.second.stop = o) :
    let a := gap x y s.book - level x y w s.book
    shot N lag o life w s (rival x y s.book a) q .invert =
      shot N lag o life w s (rival x y s.book (a-1)) q .invert := by
  intro a
  let p := pulses (rival x y s.book a) o w s.book q .invert
  let b := pulses (rival x y s.book (a-1)) o w s.book q .invert
  have m := top pos lead wide
  have f := inverse (rival x y s.book a) o w s.book q
  have g := inverse (rival x y s.book (a-1)) o w s.book q
  rw [amount m.1] at f
  rw [amount m.2.1] at g
  have n := room pos lead wide
  simp only [a,hit,miss,if_true,if_false,gap,diff] at f g n
  have gt : 0 < diff p ∧ 0 < diff b ∧ 2 ≤ demand p ∧ 2 ≤ demand b := by
    simp only [demand,p,b,a,gap,diff]
    omega
  have sameR : free N lag s.busy < p.r ↔ free N lag s.busy < b.r := by
    unfold cut at low
    simp only [p,b,a,gap,diff]
    omega
  have eq := AssayMarks.same (N := N) (lag := lag) (o := o) (life := life)
    (w := w) (s := s) (p := p) (b := b) q
    (by unfold left; omega) (by unfold right; omega) (.inr gt.2.2)
  exact Prod.ext (show sign (diff p) = sign (diff b) by simp [sign,gt.1,gt.2.1]) eq

theorem inverted (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (hard : ¬ easy x y w s.book (free N lag s.busy)) (q : Round edge x y) :
    ∃ a b, border x y w s.book a b ∧
      shot N lag o life w s (rival x y s.book a) q .invert =
      shot N lag o life w s (rival x y s.book b) q .invert := by
  simp only [easy,not_or] at hard
  by_cases side : q.second.stop = o → q.first.stop = o
  · exact ⟨_,_,bottom pos lead hard.1,lowerSide pos lead hard.1 hard.2.1 hard.2.2 q side⟩
  · have hit : q.second.stop = o := by
      by_cases a : q.second.stop = o
      · exact a
      · exact (side (fun m => (a m).elim)).elim
    exact ⟨_,_,top pos lead hard.1,
      upperSide pos lead hard.1 hard.2.1 q (fun a => side (fun _ => a)) hit⟩

theorem collision (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book)
    (hard : ¬ easy x y w s.book (free N lag s.busy)) (q : Round edge x y) (gate : Gate) :
    ∃ a b, border x y w s.book a b ∧
      shot N lag o life w s (rival x y s.book a) q gate =
      shot N lag o life w s (rival x y s.book b) q gate := by
  have wide : ¬ Narrow w (gap x y s.book) := fun n => hard (.inl n)
  have m := top pos lead wide
  cases gate with
  | live => exact ⟨_,_,m,by rw [live,live]⟩
  | off =>
    have bounds := room pos lead wide
    exact ⟨_,_,m,off m.1 m.2.1 (by omega) (by omega) q⟩
  | invert => exact inverted pos lead hard q

#print axioms lowerSide
#print axioms upperSide
#print axioms inverted
#print axioms collision

end BlindTrial
