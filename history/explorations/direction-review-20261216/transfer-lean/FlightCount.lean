import Reinforcement
import ProbeCount

/-!
# From traversals with expiring returns to the least next observation

The arithmetic below is derived from ActWith, cancellation and Write.
It uses only endpoints, actual return times, and the preceding difference.
It neither reads the winners nor prescribes an order on the alternatives.
-/
set_option autoImplicit false
namespace FlightCount

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse AssaySize ProbeCount
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

def advance (w : Nat) (o : S) (life : Nat) (n : Int) (r : Round edge x y) :=
  let d := n + diff (supply w o r)
  if 0 < d ∧ timely o life r.first then n+1
  else if d < 0 ∧ timely o life r.second then n-1
  else n

def total (w : Nat) (o : S) (life : Nat) (rs : List (Round edge x y)) :=
  rs.foldl (advance w o life) 0

theorem step (ne : x ≠ y) {side : Option Bool}
    (act : ActWith (contest w o) o life r h side k) :
    diff (read x y k) = advance w o life (diff (read x y h)) r := by
  unfold advance
  cases act with
  | first win mark =>
    have pos := (left_iff _).mp win
    rw [margin] at pos
    rw [write_first (r := r) ne mark]
    have notNeg := Int.not_lt_of_ge (Int.le_of_lt pos)
    by_cases m : timely o life r.first <;> simp [pos,notNeg,m]
  | second win mark =>
    have neg := (right_iff _).mp win
    rw [margin] at neg
    rw [write_second (r := r) ne mark]
    have notPos := Int.not_lt_of_ge (Int.le_of_lt neg)
    by_cases m : timely o life r.second <;> simp [neg,notPos,m]
  | silent same =>
    have tie := (silent_iff _).mp same
    rw [margin] at tie
    simp [tie]

theorem replay (ne : x ≠ y) (done : Series w o life rs h k) :
    diff (read x y k) = rs.foldl (advance w o life) (diff (read x y h)) := by
  induction done with
  | nil => rfl
  | cons act _ ih => rw [List.foldl_cons,← step ne act,ih]

theorem formed (f : Split x y) (ne : x ≠ y)
    (done : HistoryWith (wiredAt f w o) o life rs [] h) :
    diff (read x y h) = total w o life rs :=
  replay ne ((hidden_series f).mp done)

/-- The same projected difference recovers the earlier expression
by counting timely deliveries at strength one. -/
theorem unit (o : S) (life : Nat) (rs : List (Round edge x y)) (ne : x ≠ y) :
    total 1 o life rs = net o life rs := by
  obtain ⟨k,h⟩ := feasible o life rs []
  exact (replay (w := 1) ne h).symm.trans (from_flights ne h)

theorem budgetIff (f : Split x y) (ne : x ≠ y)
    (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) (done : HistoryWith (wiredAt f w o) o life rs [] h) (k : Nat) :
    budget edge o x y w h k ↔ count w (total w o life rs) ≤ k := by
  rw [ProbeCount.exact one two positive,formed f ne done]

theorem schedule (f : Split x y) (ne : x ≠ y)
    (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) (done : HistoryWith (wiredAt f w o) o life rs [] h) :
    enough o w h (plan w (total w o life rs) r s) := by
  rw [← formed f ne done]
  exact works one two positive h

theorem law (edge : S → S → Prop) (x y : S) (w : Nat) (o : S) (life : Nat) :
    Reinforcement.Law (advance (edge := edge) (x := x) (y := y) w o life) := by
  constructor
  · intro n a
    simp only [advance]
    split
    · omega
    · split <;> omega
  · intro n a
    simp only [advance]
    split
    · rename_i up
      rw [if_pos ⟨by omega,up.2⟩]
      omega
    · split
      · rename_i down
        rw [if_neg (fun h => by omega),if_pos ⟨by omega,down.2⟩]
        omega
      · rfl

/-- P is any repertoire of repeatable flights. A route is chosen once
for the entire family of hidden splits, before any of them is known. -/
def Trained (P : Round edge x y → Prop) (w : Nat) (o : S) (life : Nat)
    (h : Memory S) (z : Int) (k : Nat) :=
  ∃ (rs : List (Round edge x y)) (last : Memory S), rs.length ≤ k ∧
    (∀ a ∈ rs, P a) ∧ (∀ f : Split x y, HistoryWith (wiredAt f w o) o life rs h last) ∧
    diff (read x y last) = z

theorem access (P : Round edge x y → Prop) (ne : x ≠ y)
    (w : Nat) (o : S) (life : Nat) (h : Memory S) (z : Int) (k : Nat) :
    Trained P w o life h z k ↔
      Reinforcement.Possible (advance w o life) P (diff (read x y h)) z k := by
  rw [← Reinforcement.reach (law edge x y w o life)]
  constructor
  · rintro ⟨rs,last,le,all,ok,rfl⟩
    exact ⟨rs,le,all,(replay ne ((hidden_series _).mp (ok (bypassAll x y)))).symm⟩
  · rintro ⟨rs,le,all,rfl⟩
    obtain ⟨last,path⟩ := feasible_with (contest w o) o life rs h
    exact ⟨rs,last,le,all,fun f => (hidden_series f).mpr path,replay ne path⟩

theorem directions (w : Nat) (o : S) (life : Nat) (n : Int) (r : Round edge x y) :
    (n < advance w o life n r ↔
      (-(w : Int) < n ∧ FirstOnly o life r) ∨ (0 < n ∧ timely o life r.first)) ∧
    (advance w o life n r < n ↔
      (n < (w : Int) ∧ SecondOnly o life r) ∨ (n < 0 ∧ timely o life r.second)) := by
  have cond :
      (n < advance w o life n r ↔ 0 < n + diff (supply w o r) ∧ timely o life r.first) ∧
      (advance w o life n r < n ↔ n + diff (supply w o r) < 0 ∧ timely o life r.second) := by
    by_cases a : timely o life r.first <;> by_cases b : timely o life r.second <;>
      simp [advance,a,b] <;> split <;> first | omega | split <;> omega
  rw [cond.1,cond.2]
  by_cases a : r.first.stop = o <;> by_cases b : r.second.stop = o <;>
    simp [supply,diff,FirstOnly,SecondOnly,timely,a,b] <;> omega

theorem blank (positive : 0 < w) (o : S) (life : Nat) (r : Round edge x y) :
    (0 < advance w o life 0 r ↔ FirstOnly o life r) ∧
    (advance w o life 0 r < 0 ↔ SecondOnly o life r) := by
  rw [(directions w o life 0 r).1,(directions w o life 0 r).2]
  simp [positive]

theorem origin (positive : 0 < w) (o : S) (life : Nat) (rs : List (Round edge x y)) :
    (total w o life rs).natAbs ≤ rs.length ∧
    (0 < total w o life rs → ∃ r ∈ rs, FirstOnly o life r) ∧
    (total w o life rs < 0 → ∃ r ∈ rs, SecondOnly o life r) := by
  simpa only [Reinforcement.Possible,total,Int.sub_zero,(blank positive o life _).1,
    (blank positive o life _).2] using
      Reinforcement.bound (law edge x y w o life).1 rs 0

/-- A sharp preparation bound. Choose the flights first. One reached
memory works for every channel arrangement, including all counterexamples
used in the lower bound for the next probe. -/
theorem attainable (edge : S → S → Prop) (o : S) (life : Nat) (ne : x ≠ y)
    (positive : 0 < w) (n : Int) (k : Nat) :
    (∃ (rs : List (Round edge x y)) (h : Memory S), rs.length ≤ k ∧
      (∀ f : Split x y, HistoryWith (wiredAt f w o) o life rs [] h) ∧
      diff (read x y h) = n) ↔
    n.natAbs ≤ k ∧
    (0 < n → ∃ r : Round edge x y, FirstOnly o life r) ∧
    (n < 0 → ∃ s : Round edge x y, SecondOnly o life s) := by
  have eq := access (fun _ : Round edge x y => True) ne w o life [] n k
  have z : diff (read x y []) = 0 := rfl
  simpa [Trained,Reinforcement.Possible,z,(blank positive o life _).1,
    (blank positive o life _).2] using eq

theorem fullRange (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (positive : 0 < w) (h : Memory S) (z : Int) (k : Nat) :
    Trained (fun _ : Round edge x y => True) w o life h z k ↔
      (z - diff (read x y h)).natAbs ≤ k ∧
      (diff (read x y h) < z → -(w : Int) < diff (read x y h)) ∧
      (z < diff (read x y h) → diff (read x y h) < (w : Int)) := by
  rw [access _ ne]
  let n := diff (read x y h)
  constructor
  · rintro ⟨le,up,down⟩
    refine ⟨le,?_,?_⟩
    · intro g
      obtain ⟨a,_,m⟩ := up g
      have e := (directions w o life n a).1.mp m
      rcases e with e|e <;> omega
    · intro g
      obtain ⟨a,_,m⟩ := down g
      have e := (directions w o life n a).2.mp m
      rcases e with e|e <;> omega
  · rintro ⟨le,up,down⟩
    exact ⟨le,fun g => ⟨r,trivial,(directions w o life n r).1.mpr (.inl ⟨up g,one⟩)⟩,
      fun g => ⟨s,trivial,(directions w o life n s).2.mpr (.inl ⟨down g,two⟩)⟩⟩

#print axioms step
#print axioms replay
#print axioms formed
#print axioms unit
#print axioms budgetIff
#print axioms schedule
#print axioms law
#print axioms access
#print axioms directions
#print axioms blank
#print axioms origin
#print axioms attainable
#print axioms fullRange

end FlightCount
