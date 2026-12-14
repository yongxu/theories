import Rays

/-!
Two south changes separated by arbitrary space. The west boundary starts
with a change x, then has an arbitrary stream of weaker changes, including
gaps. No instruction names an encounter or its time.
-/
namespace Contact.Square
variable {G : Type*} [Group G] {w : Net G} {r : G → Nat}
variable {s t : Nat → G} {b c x : G} {k : Nat}

/-- A gap of k-1 between the two nontrivial inputs (k positive). -/
def pair (b c : G) (k i : Nat) : G :=
  if i = 0 then b else if i = k then c else 1

def leading (x : G) (tail : Nat → G) : Nat → G
  | 0 => x
  | n+1 => tail n

/-- Conjugating a transported operation preserves its weight. -/
def Invariant (r : G → Nat) := ∀ g u, r (carry g u) = r u

theorem ranks (p : Evolves r s t w) (inv : Invariant r) (i j : Nat) :
    r (w.h i j) = r (s i) ∧ r (w.v i j) = r (t j) := by
  obtain ⟨⟨g,e⟩, ⟨u,f⟩⟩ := p.rays i j
  rw [e, f, inv, inv]
  exact ⟨rfl,rfl⟩

theorem north_fixed (p : Evolves r s t w) (inv : Invariant r) (i j : Nat)
    (weight : r (t j) ≤ r (s i)) :
    w.h i (j+1) = w.h i j ∧ w.v (i+1) j = carry (w.h i j) (w.v i j) := by
  have h : r (w.v i j) ≤ r (w.h i j) := by rw [(ranks p inv i j).1, (ranks p inv i j).2]; exact weight
  rw [p.up, p.across, solve, if_pos h]
  exact ⟨rfl,rfl⟩

theorem west_fixed (p : Evolves r s t w) (inv : Invariant r) (i j : Nat)
    (weight : r (s i) < r (t j)) :
    w.h i (j+1) = carry (w.v i j) (w.h i j) ∧ w.v (i+1) j = w.v i j := by
  have h : r (w.h i j) < r (w.v i j) := by rw [(ranks p inv i j).1, (ranks p inv i j).2]; exact weight
  rw [p.up, p.across, solve, if_neg (Nat.not_le.mpr h)]
  exact ⟨rfl,rfl⟩

/-- This describes initial data, not a circuit or a schedule. -/
structure Band (r : G → Nat) (b c x : G) (t : Nat → G) (k : Nat) : Prop where
  room : 0 < k
  heavy : r x ≤ r b
  middle : r c < r x
  later : ∀ n, r (t n) ≤ r c

variable (p : Evolves r (pair b c k) (leading x t) w) (inv : Invariant r)
  (bd : Band r b c x t k)
include p inv bd

theorem first_line (j : Nat) : w.h 0 j = b := by
  induction j with
  | zero => rw [p.bottom]; simp [pair]
  | succ j ih =>
    have e : r (leading x t j) ≤ r (pair b c k 0) := by
      simp only [pair]
      cases j with
      | zero => exact bd.heavy
      | succ n => exact (bd.later n).trans (bd.middle.le.trans bd.heavy)
    exact (north_fixed p inv 0 j e).1.trans ih

theorem arrival (j : Nat) : w.v k j = carry b (leading x t j) := by
  have gap : ∀ i, 1 ≤ i → i < k → pair b c k i = 1 := by
    intro i lo hi
    simp [pair, Nat.ne_of_gt lo, Nat.ne_of_lt hi]
  rw [p.free_v j bd.room gap, p.across 0, first_line p inv bd, p.left]
  have e : r (leading x t j) ≤ r b := by
    cases j with
    | zero => exact bd.heavy
    | succ n => exact (bd.later n).trans (bd.middle.le.trans bd.heavy)
  rw [solve, if_pos e]

/-- The pulse that has passed b passes the next line without being altered there.
The *other* line now carries the record. This is the conjugation from Trace.write. -/
theorem imprint :
    w.h k 1 = carry (carry b x) c ∧ w.v (k+1) 0 = carry b x := by
  have e : r (pair b c k k) < r (leading x t 0) := by
    simpa [pair, Nat.ne_of_gt bd.room, leading] using bd.middle
  have h := west_fixed p inv k 0 e
  rw [arrival p inv bd, p.bottom] at h
  simpa [pair, Nat.ne_of_gt bd.room, leading] using h

theorem persists (n : Nat) : w.h k (n+1) = carry (carry b x) c := by
  induction n with
  | zero => exact (imprint p inv bd).1
  | succ n ih =>
    have e : r (leading x t (n+1)) ≤ r (pair b c k k) := by
      simpa [pair, Nat.ne_of_gt bd.room, leading] using bd.later n
    exact (north_fixed p inv k (n+1) e).1.trans ih

theorem incident (n : Nat) :
    Hit w k (n+1) ↔ ¬Commute (carry (carry b x) c) (carry b (t n)) := by
  rw [p.hit, persists p inv bd, arrival p inv bd, leading]

theorem outgoing (n : Nat) :
    w.v (k+1) (n+1) = carry (carry (carry b x) c) (carry b (t n)) := by
  have e : r (leading x t (n+1)) ≤ r (pair b c k k) := by
    simpa [pair, Nat.ne_of_gt bd.room, leading] using bd.later n
  rw [(north_fixed p inv k (n+1) e).2, persists p inv bd, arrival p inv bd, leading]

omit inv bd in
theorem exit (j i : Nat) (hi : k < i) : w.v i j = w.v (k+1) j := by
  refine p.free_v j hi ?_
  intro l hl _
  simp [pair, show l ≠ 0 by omega, show l ≠ k by omega]

/-- Empty sites do not require waiting for any prescribed duration. -/
theorem delivered (i n : Nat) (hi : k < i) :
    w.v i (n+1) = carry (carry (carry b x) c) (carry b (t n)) := by
  rw [exit p _ _ hi, outgoing p inv bd]

omit p inv bd in
theorem distinct_iff (u v y : G) :
    carry u y ≠ carry v y ↔ ¬Commute (v⁻¹ * u) y := by
  rw [← fixed, compose]
  exact not_congr ⟨fun e => by rw [e, undo], fun e => by
    have h := congrArg (carry v) e
    rw [← compose, mul_inv_cancel] at h
    simpa [carry] using h⟩

/-- Test the actual data that reach beyond the whole preparation.
This holds even if every later input is different. -/
theorem transmission {x' : G} {w' : Net G}
    (q : Evolves r (pair b c k) (leading x' t) w') (bd' : Band r b c x' t k)
    (i n : Nat) (hi : k < i) :
    w.v i (n+1) ≠ w'.v i (n+1) ↔
      ¬Commute ((carry (carry b x') c)⁻¹ * carry (carry b x) c) (carry b (t n)) := by
  rw [delivered p inv bd _ _ hi, delivered q inv bd' _ _ hi, distinct_iff]

end Contact.Square
