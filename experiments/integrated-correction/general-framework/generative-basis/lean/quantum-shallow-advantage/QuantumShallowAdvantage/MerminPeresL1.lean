/-
Copyright (c) 2026 Theories Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Mermin-Peres Magic Square Deterministic L1 Ceiling (Pure `Init`, 0 Axioms)

Formalizes the finite `3 x 3` Mermin-Peres Magic Square non-local game over
pure `Init` with zero Mathlib imports and zero Lean axioms:

1. `MPIdx`: the three row/column indices (`zero`, `one`, `two`).
2. `DetMPStrategy`: an arbitrary classical deterministic strategy assigning
   binary outcomes (`+1` as `false`, `-1` as `true`) for each of Alice's
   three rows and Bob's three columns (18 independent binary entries).
3. `mp_det_no_all_nine`: no classical deterministic strategy can satisfy
   all three even-parity row constraints, both even-parity first two column
   constraints, the odd-parity third column constraint, and all nine shared
   cell consistency equations simultaneously.
4. `mp_det_win_count_le_eight`: every deterministic strategy wins on at most
   8 of the 9 `(row, col)` queries.
5. `mp_det_tight_eight`: explicit witness `mpEightWinStrategy` winning
   exactly 8 of 9 queries (`<= 8/9` ceiling is tight).
-/

namespace QuantumShallowAdvantage

/-- Index for the 3 rows and 3 columns of the Mermin-Peres Magic Square. -/
inductive MPIdx : Type
  | zero
  | one
  | two

/-- All three `MPIdx` values in canonical order. -/
def mpIdxList : List MPIdx :=
  [MPIdx.zero, MPIdx.one, MPIdx.two]

/-- Canonical enumeration of all 9 `(row, col)` queries in the Magic Square. -/
def allMPQueries : List (MPIdx × MPIdx) :=
  [ (MPIdx.zero, MPIdx.zero), (MPIdx.zero, MPIdx.one), (MPIdx.zero, MPIdx.two)
  , (MPIdx.one,  MPIdx.zero), (MPIdx.one,  MPIdx.one), (MPIdx.one,  MPIdx.two)
  , (MPIdx.two,  MPIdx.zero), (MPIdx.two,  MPIdx.one), (MPIdx.two,  MPIdx.two)
  ]

/-- Deterministic classical strategy in the Mermin-Peres game.
    Binary convention: `false` encodes `+1` and `true` encodes `-1`,
    so group multiplication of `{+1, -1}` is `Bool.xor`. -/
structure DetMPStrategy : Type where
  r00 : Bool
  r01 : Bool
  r02 : Bool
  r10 : Bool
  r11 : Bool
  r12 : Bool
  r20 : Bool
  r21 : Bool
  r22 : Bool
  c00 : Bool
  c10 : Bool
  c20 : Bool
  c01 : Bool
  c11 : Bool
  c21 : Bool
  c02 : Bool
  c12 : Bool
  c22 : Bool

/-- Alice's assigned binary outcome at `(row, col)`. -/
def mpRowEntry (s : DetMPStrategy) (r c : MPIdx) : Bool :=
  match r, c with
  | MPIdx.zero, MPIdx.zero => s.r00
  | MPIdx.zero, MPIdx.one  => s.r01
  | MPIdx.zero, MPIdx.two  => s.r02
  | MPIdx.one,  MPIdx.zero => s.r10
  | MPIdx.one,  MPIdx.one  => s.r11
  | MPIdx.one,  MPIdx.two  => s.r12
  | MPIdx.two,  MPIdx.zero => s.r20
  | MPIdx.two,  MPIdx.one  => s.r21
  | MPIdx.two,  MPIdx.two  => s.r22

/-- Bob's assigned binary outcome at `(row, col)`. -/
def mpColEntry (s : DetMPStrategy) (r c : MPIdx) : Bool :=
  match r, c with
  | MPIdx.zero, MPIdx.zero => s.c00
  | MPIdx.one,  MPIdx.zero => s.c10
  | MPIdx.two,  MPIdx.zero => s.c20
  | MPIdx.zero, MPIdx.one  => s.c01
  | MPIdx.one,  MPIdx.one  => s.c11
  | MPIdx.two,  MPIdx.one  => s.c21
  | MPIdx.zero, MPIdx.two  => s.c02
  | MPIdx.one,  MPIdx.two  => s.c12
  | MPIdx.two,  MPIdx.two  => s.c22

/-- Decidable Boolean equality without typeclass overhead. -/
def mpBoolEq (a b : Bool) : Bool :=
  match a, b with
  | false, false => true
  | false, true  => false
  | true,  false => false
  | true,  true  => true

theorem mpBoolEq_true_eq {a b : Bool} (h : mpBoolEq a b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem mpBoolAnd_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

theorem mpBoolAnd_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

theorem mpXor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem mpXor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Row parity constraint: every row triple must multiply to `+1` (`false` under `xor`). -/
def mpRowParityOk (s : DetMPStrategy) (r : MPIdx) : Bool :=
  mpBoolEq
    (xor (mpRowEntry s r MPIdx.zero)
      (xor (mpRowEntry s r MPIdx.one) (mpRowEntry s r MPIdx.two)))
    false

/-- Required column product parity: cols 0 and 1 require `+1` (`false`), col 2 requires `-1` (`true`). -/
def mpColTargetParity : MPIdx → Bool
  | MPIdx.zero => false
  | MPIdx.one  => false
  | MPIdx.two  => true

/-- Column parity constraint for Bob on column `c`. -/
def mpColParityOk (s : DetMPStrategy) (c : MPIdx) : Bool :=
  mpBoolEq
    (xor (mpColEntry s MPIdx.zero c)
      (xor (mpColEntry s MPIdx.one c) (mpColEntry s MPIdx.two c)))
    (mpColTargetParity c)

/-- Winning predicate on query `(r, c)`: row parity holds, column parity holds,
    and Alice and Bob output the same value on the intersecting cell `(r, c)`. -/
def mpDetWins (s : DetMPStrategy) (r c : MPIdx) : Bool :=
  mpRowParityOk s r &&
    (mpColParityOk s c && mpBoolEq (mpRowEntry s r c) (mpColEntry s r c))

theorem mpXor_pair3 (a0 b0 c0 a12 b12 c12 : Bool) :
    xor (xor a0 a12) (xor (xor b0 b12) (xor c0 c12)) =
    xor (xor a0 (xor b0 c0)) (xor a12 (xor b12 c12)) := by
  cases a0 <;> cases b0 <;> cases c0 <;> cases a12 <;> cases b12 <;> cases c12 <;> rfl

/-- Reassociation of the 9-cell row XOR sum into the 9-cell column XOR sum. -/
theorem mp_nine_xor_row_eq_col (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Bool) :
    xor (xor x00 (xor x01 x02))
      (xor (xor x10 (xor x11 x12)) (xor x20 (xor x21 x22))) =
    xor (xor x00 (xor x10 x20))
      (xor (xor x01 (xor x11 x21)) (xor x02 (xor x12 x22))) := by
  rw [mpXor_pair3 x00 x10 x20 (xor x01 x02) (xor x11 x12) (xor x21 x22)]
  rw [mpXor_pair3 x01 x11 x21 x02 x12 x22]

/-- Core Mermin-Peres algebraic impossibility: no deterministic strategy can win
    all 9 queries simultaneously. -/
theorem mp_det_no_all_nine (s : DetMPStrategy)
    (hall : ∀ r c, mpDetWins s r c = true) : False := by
  have hr0 : xor s.r00 (xor s.r01 s.r02) = false :=
    mpBoolEq_true_eq (mpBoolAnd_left (hall MPIdx.zero MPIdx.zero))
  have hr1 : xor s.r10 (xor s.r11 s.r12) = false :=
    mpBoolEq_true_eq (mpBoolAnd_left (hall MPIdx.one MPIdx.zero))
  have hr2 : xor s.r20 (xor s.r21 s.r22) = false :=
    mpBoolEq_true_eq (mpBoolAnd_left (hall MPIdx.two MPIdx.zero))
  have hc0 : xor s.c00 (xor s.c10 s.c20) = false :=
    mpBoolEq_true_eq (mpBoolAnd_left (mpBoolAnd_right (hall MPIdx.zero MPIdx.zero)))
  have hc1 : xor s.c01 (xor s.c11 s.c21) = false :=
    mpBoolEq_true_eq (mpBoolAnd_left (mpBoolAnd_right (hall MPIdx.zero MPIdx.one)))
  have hc2 : xor s.c02 (xor s.c12 s.c22) = true :=
    mpBoolEq_true_eq (mpBoolAnd_left (mpBoolAnd_right (hall MPIdx.zero MPIdx.two)))
  have e00 : s.r00 = s.c00 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.zero MPIdx.zero)))
  have e01 : s.r01 = s.c01 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.zero MPIdx.one)))
  have e02 : s.r02 = s.c02 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.zero MPIdx.two)))
  have e10 : s.r10 = s.c10 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.one MPIdx.zero)))
  have e11 : s.r11 = s.c11 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.one MPIdx.one)))
  have e12 : s.r12 = s.c12 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.one MPIdx.two)))
  have e20 : s.r20 = s.c20 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.two MPIdx.zero)))
  have e21 : s.r21 = s.c21 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.two MPIdx.one)))
  have e22 : s.r22 = s.c22 :=
    mpBoolEq_true_eq (mpBoolAnd_right (mpBoolAnd_right (hall MPIdx.two MPIdx.two)))
  have hrowSum :
      xor (xor s.r00 (xor s.r01 s.r02))
        (xor (xor s.r10 (xor s.r11 s.r12)) (xor s.r20 (xor s.r21 s.r22))) = false := by
    rw [hr0, hr1, hr2] <;> rfl
  have hcolSum :
      xor (xor s.c00 (xor s.c10 s.c20))
        (xor (xor s.c01 (xor s.c11 s.c21)) (xor s.c02 (xor s.c12 s.c22))) = true := by
    rw [hc0, hc1, hc2] <;> rfl
  have hbridge := mp_nine_xor_row_eq_col s.r00 s.r01 s.r02 s.r10 s.r11 s.r12 s.r20 s.r21 s.r22
  rw [hrowSum, e00, e01, e02, e10, e11, e12, e20, e21, e22, hcolSum] at hbridge
  exact Bool.noConfusion hbridge

/-- Conjunction over a list of Booleans. -/
def mpAllTrue : List Bool → Bool
  | [] => true
  | x :: xs => x && mpAllTrue xs

/-- Count of `true` entries in a list of Booleans. -/
def mpCountTrue : List Bool → Nat
  | [] => 0
  | true :: xs => mpCountTrue xs + 1
  | false :: xs => mpCountTrue xs

theorem mpCountTrue_le_length : ∀ xs : List Bool, mpCountTrue xs ≤ xs.length
  | [] => Nat.le_refl 0
  | true :: xs => Nat.succ_le_succ (mpCountTrue_le_length xs)
  | false :: xs => Nat.le_succ_of_le (mpCountTrue_le_length xs)

theorem mpCountTrue_lt_of_not_allTrue :
    ∀ xs : List Bool, mpAllTrue xs = false → mpCountTrue xs + 1 ≤ xs.length
  | [], h => False.elim (Bool.noConfusion h)
  | false :: xs, _ => Nat.succ_le_succ (mpCountTrue_le_length xs)
  | true :: xs, h => Nat.succ_le_succ (mpCountTrue_lt_of_not_allTrue xs h)

/-- Number of queries won by deterministic strategy `s` across all 9 queries. -/
def mpDetWinCount (s : DetMPStrategy) : Nat :=
  mpCountTrue (allMPQueries.map (fun qc => mpDetWins s qc.1 qc.2))

theorem mp_det_not_all_nine_bool (s : DetMPStrategy) :
    mpAllTrue (allMPQueries.map (fun qc => mpDetWins s qc.1 qc.2)) = false := by
  have hall :
      mpAllTrue (allMPQueries.map (fun qc => mpDetWins s qc.1 qc.2)) = true → False := by
    intro h
    have w00 : mpDetWins s MPIdx.zero MPIdx.zero = true := mpBoolAnd_left h
    have r1 := mpBoolAnd_right h
    have w01 : mpDetWins s MPIdx.zero MPIdx.one = true := mpBoolAnd_left r1
    have r2 := mpBoolAnd_right r1
    have w02 : mpDetWins s MPIdx.zero MPIdx.two = true := mpBoolAnd_left r2
    have r3 := mpBoolAnd_right r2
    have w10 : mpDetWins s MPIdx.one MPIdx.zero = true := mpBoolAnd_left r3
    have r4 := mpBoolAnd_right r3
    have w11 : mpDetWins s MPIdx.one MPIdx.one = true := mpBoolAnd_left r4
    have r5 := mpBoolAnd_right r4
    have w12 : mpDetWins s MPIdx.one MPIdx.two = true := mpBoolAnd_left r5
    have r6 := mpBoolAnd_right r5
    have w20 : mpDetWins s MPIdx.two MPIdx.zero = true := mpBoolAnd_left r6
    have r7 := mpBoolAnd_right r6
    have w21 : mpDetWins s MPIdx.two MPIdx.one = true := mpBoolAnd_left r7
    have w22 : mpDetWins s MPIdx.two MPIdx.two = true := mpBoolAnd_left (mpBoolAnd_right r7)
    apply mp_det_no_all_nine s
    intro r c
    cases r <;> cases c
    · exact w00
    · exact w01
    · exact w02
    · exact w10
    · exact w11
    · exact w12
    · exact w20
    · exact w21
    · exact w22
  cases hm : mpAllTrue (allMPQueries.map (fun qc => mpDetWins s qc.1 qc.2))
  · rfl
  · exact False.elim (hall hm)

/-- Every deterministic classical strategy wins at most 8 of the 9 Mermin-Peres queries. -/
theorem mp_det_win_count_le_eight (s : DetMPStrategy) : mpDetWinCount s ≤ 8 := by
  have hlt :=
    mpCountTrue_lt_of_not_allTrue
      (allMPQueries.map (fun qc => mpDetWins s qc.1 qc.2))
      (mp_det_not_all_nine_bool s)
  exact Nat.le_of_succ_le_succ hlt

/-- Tight deterministic witness: fills every entry with `+1` (`false`) except `c22 = -1` (`true`),
    winning 8 of the 9 queries and missing only `(2, 2)`. -/
def mpEightWinStrategy : DetMPStrategy :=
  { r00 := false, r01 := false, r02 := false
  , r10 := false, r11 := false, r12 := false
  , r20 := false, r21 := false, r22 := false
  , c00 := false, c10 := false, c20 := false
  , c01 := false, c11 := false, c21 := false
  , c02 := false, c12 := false, c22 := true
  }

/-- Exact 8/9 classical optimality witness. -/
theorem mp_det_tight_eight : mpDetWinCount mpEightWinStrategy = 8 :=
  rfl

end QuantumShallowAdvantage
