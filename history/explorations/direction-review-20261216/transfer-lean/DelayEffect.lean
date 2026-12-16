import FlightEnds

/-!
# The same delivery, different opportunities to use its aftermath

Changing one return path can give a previously excluded option the ability
to make every same signed difference as its rival. Independently we
compute how it alters the next observation budget if used in training.
-/
set_option autoImplicit false
namespace DelayEffect

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse AssaySize ProbeCount FlightCount
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w v : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

open Reopening EffectReading FlightEnds

/-- The second option receives one additional possible round t. -/
def routes (r s t : Round edge x y) (b : Bool) (q : Round edge x y) :=
  if b then q = r else q = s ∨ q = t

omit [DecidableEq S] in
theorem rights (one : FirstOnly o life r) (two : SecondOnly o life s) (t : Round edge x y) :
    (exclusive (routes r s t) o life true ↔ ¬ timely o life t.first) ∧
    exclusive (routes r s t) o life false := by
  have left : ¬ timely o life s.first := fun e => two.2 e.1
  have right : ¬ timely o life r.second := fun e => one.2 e.1
  simp [exclusive,contact,routes,or_and_right,exists_or,one.1,two.1,left,right]

theorem rival (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < w) (probe : 0 < v) {j : Nat} (time : 0 < j)
    (high : (w : Int) ≤ diff (read x y h)) (seen : (v : Int) ≤ diff (read x y h))
    (t : Round edge x y) :
    viable (uses (routes r s t) o life w h j) edge o x y v h ↔
      ¬ timely o life t.first := by
  rw [criterion _ one two probe]
  have leading : direction (diff (read x y h)) = true := decide_eq_true (by omega)
  constructor
  · intro e
    have own := locked (routes r s t) ne time pos (h := h) (by omega) e.2
    rw [leading] at own
    exact (rights one two t).1.mp own
  · intro late
    have both : ∀ b, exclusive (routes r s t) o life b := by
      intro b
      cases b
      · exact (rights one two t).2
      · exact (rights one two t).1.mpr late
    exact ⟨by omega,persists ne time w h both (by omega)⟩

/-- The outgoing walk, the network for the return and the companion
trip are fixed. Only the actual return walk is replaced. -/
def rerun (r : Round edge x y) {ticks : Nat} (q : Walk r.first.back r.first.stop x ticks) :
    Round edge x y :=
  ⟨{ r.first with ticks := ticks, home := q }, r.second⟩

theorem change (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < w) (probe : 0 < v) {j : Nat} (time : 0 < j)
    (high : (w : Int) ≤ diff (read x y h)) (seen : (v : Int) ≤ diff (read x y h))
    {ticks : Nat} (q : Walk r.first.back r.first.stop x ticks) :
    (∀ (f : Split x y) g, wire f quiet h (supply v o (rerun r q)) g =
        wire f quiet h (supply v o r) g) ∧
    ¬ viable (uses (routes r s r) o life w h j) edge o x y v h ∧
    (viable (uses (routes r s (rerun r q)) o life w h j) edge o x y v h ↔ life ≤ ticks) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · exact fun e => (rival ne one two pos probe time high seen r).mp e one.1
  · rw [rival ne one two pos probe time high seen]
    simp [timely,rerun,one.1.1]

/-- Past the threshold the lead cannot shrink. At strength two, and
only there, the number of signs needed can still alternate. -/
theorem changes (ne : x ≠ y) (pos : 0 < w) (high : (w : Int) ≤ diff (read x y h))
    (next : Series w o life rs h k) :
    count w (diff (read x y k)) ≠ count w (diff (read x y h)) ↔
      w = 2 ∧ returns o life rs % 2 = 1 := by
  rw [above ne pos high next]
  unfold count
  split
  · omega
  · split <;> split <;> first | omega | split <;> omega

theorem later (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < w) (high : (w : Int) ≤ diff (read x y h))
    {ticks : Nat} (q : Walk r.first.back r.first.stop x ticks)
    (f : Split x y) (done : HistoryWith (wiredAt f w o) o life [rerun r q] h k) :
    (budget edge o x y w h 1 ↔ budget edge o x y w k 1) ↔ (w ≠ 2 ∨ life ≤ ticks) := by
  have next := (hidden_series f).mp done
  have note := changes ne pos high next
  have old : 1 ≤ count w (diff (read x y h)) ∧ count w (diff (read x y h)) ≤ 2 := by
    unfold count
    split
    · omega
    · split <;> omega
  have new : 1 ≤ count w (diff (read x y k)) ∧ count w (diff (read x y k)) ≤ 2 := by
    have lead := above ne pos high next
    unfold count
    split
    · omega
    · split <;> omega
  rw [ProbeCount.exact one two pos,ProbeCount.exact one two pos]
  by_cases t : ticks < life <;> simp [returns,timely,rerun,one.1.1,t] at note <;> omega

#print axioms rights
#print axioms rival
#print axioms change
#print axioms changes
#print axioms later

end DelayEffect
