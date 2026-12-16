import AssaySize

/-!
# Least number of sign probes for any trained memory

All alternatives are fixed admissible wiring hypotheses on the same
memory. Each list uses one gate per probe, chosen independently of that
unknown hypothesis. The two-probe lower bound also excludes a one-step
adaptive decision, since such a decision has no previous answers.
-/
set_option autoImplicit false
namespace ProbeCount

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse AssaySize
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w : Nat} {h : Memory S} {r s t : Round edge x y}

abbrev Query (edge : S → S → Prop) (x y : S) := Round edge x y × Gate

def enough (o : S) (w : Nat) (h : Memory S) (qs : List (Query edge x y)) :=
  ∀ f j : Split x y, (∀ u ∈ qs,
    Same (wire f quiet h (supply w o u.1) u.2) (wire j quiet h (supply w o u.1) u.2)) →
      AgreesOn edge o w h f j

def budget (edge : S → S → Prop) (o x y : S) (w : Nat) (h : Memory S) (k : Nat) :=
  ∃ qs : List (Query edge x y), qs.length ≤ k ∧ enough o w h qs

def count (w : Nat) (n : Int) : Nat :=
  if n.natAbs < w then 0 else if w = 1 ∨ (w = 2 ∧ n % 2 = 0) then 1 else 2

/-- Both paths already exist. No new route is postulated. -/
def both (r s : Round edge x y) : Round edge x y := ⟨r.first,s.second⟩

def plan (w : Nat) (n : Int) (r s : Round edge x y) : List (Query edge x y) :=
  if n.natAbs < w then []
  else if w = 1 ∨ (w = 2 ∧ n % 2 = 0) then [(both r s,.invert)]
  else [(r,.invert),(s,.invert)]

omit [DecidableEq S] in
theorem length (w : Nat) (n : Int) (r s : Round edge x y) :
    (plan w n r s).length = count w n := by
  unfold plan count
  split
  · rfl
  · split <;> rfl

theorem works (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) (h : Memory S) :
    enough o w h (plan w (diff (read x y h)) r s) := by
  unfold plan
  split
  · rename_i small
    exact fun f j _ => (noQuery one two positive h).mpr small f j
  · split
    · rename_i narrow
      have joint : timely o life (both r s).first ∧ timely o life (both r s).second :=
        ⟨one.1,two.1⟩
      exact fun f j same => neutral one two joint narrow f j (same _ (.head _))
    · exact fun f j same => twoEnough one two f j (same _ (.head _)) (same _ (.tail _ (.head _)))

theorem least (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) {qs : List (Query edge x y)} (ok : enough o w h qs) :
    count w (diff (read x y h)) ≤ qs.length := by
  unfold count
  split
  · exact Nat.zero_le _
  rename_i notSmall
  have large := Nat.le_of_not_lt notSmall
  cases qs with
  | nil =>
    exact (notSmall ((noQuery one two positive h).mp
      fun f j => ok f j (fun _ m => nomatch m))).elim
  | cons u us =>
    cases us with
    | nil =>
      split
      · exact Nat.le_refl _
      · rename_i wide
        apply False.elim
        apply obstruction one two positive large wide u.1 u.2
        intro f j same
        exact ok f j fun v m => by rw [List.mem_singleton.mp m]; exact same
    | cons v vs =>
      rw [List.length_cons,List.length_cons]
      split <;> omega

theorem exact (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) (h : Memory S) (k : Nat) :
    budget edge o x y w h k ↔ count w (diff (read x y h)) ≤ k := by
  constructor
  · rintro ⟨qs,size,ok⟩
    exact Nat.le_trans (least one two positive ok) size
  · exact fun le => ⟨_,by rw [length]; exact le,works one two positive h⟩

#guard count 2 1 == 0
#guard count 2 2 == 1
#guard count 2 3 == 2
#guard count 2 4 == 1
#guard count 2 (-3) == 2
#guard count 3 3 == 2
#guard count 1 (-1) == 1

#print axioms length
#print axioms works
#print axioms least
#print axioms exact

end ProbeCount
