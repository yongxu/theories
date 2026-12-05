import Mathlib.Tactic
import Becoming.Gluing
import Becoming.FieldElimination
import ComplexityBarriers.PolymorphismAndReductions
import OverlapGapGluing.OverlapGapCore

/-!
# The XOR-SAT jump wall (`OverlapGapGluing.XorSatJumpWall`)

**Question.** The overlap-gap trap (`stable_evolution_hits_overlap_gap`) says that a solver moving
at most `δ` bits per step cannot cross a band wider than `δ`. Does an overlap gap therefore mean a
problem family is hard?

**Result.** No. On `GF(2)` the solution sets of XOR equations are closed under the Maltsev
operation `x ⊕ y ⊕ z` (`boolXor3_is_maltsev`, `xorSat_maltsev_closed`): that closure is the
algebraic reason Gaussian elimination solves them. The concrete family `twoIslandSystem n t`,
`t = 0 … 2n`, keeps the `n - 1` chain equations `x_i ⊕ x_{i+1} = 0` at every step (so every solution
is all-false or all-true, `chain_island`), first drops the pins `x_i = 0` one by one, then adds the
pins `x_i = 1` one by one. Along the whole path the solutions have the overlap gap `(0, n)` with the
all-false word (`twoIslandXorSat_has_overlap_gap`); step `0` has only the all-false solution, step
`2n` only the all-true one. So every solver correct at both ends and moving `δ < n` bits per step
is wrong somewhere on the path (`twoIslandXorSat_traps_every_stable_algorithm`), while the global
jump solver (`gaussianJumpSolver`, what elimination returns) is correct at every step
(`gaussianJumpSolver_valid_everywhere`) by jumping all `n` bits at once between steps `n` and
`n + 1` (`gaussianJumpSolver_jumps_n`). Both hold on one family (`ogp_and_poly_solver_coexist`):
the gap is a wall for step-stable solvers, not a wall for every efficient solver.
-/

namespace OverlapGapGluing

/-! ## 1. `GF(2)` and the Maltsev operation -/

/-- The three-argument XOR on a row `(a, b, c)`. -/
theorem boolXor3_tri (a b c : Bool) :
    ComplexityBarriers.boolXor3 (ComplexityBarriers.tri a b c) = Bool.xor (Bool.xor a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **XOR is a Maltsev operation:** `x ⊕ y ⊕ y = x` and `y ⊕ y ⊕ x = x`. -/
theorem boolXor3_is_maltsev : ComplexityBarriers.IsMaltsev ComplexityBarriers.boolXor3 := by
  intro x y
  cases x <;> cases y <;> exact ⟨rfl, rfl⟩

/-- An XOR equation: the listed variables XOR to `rhs`. -/
structure XorEquation (n : Nat) where
  lhs : List (Fin n)
  rhs : Bool

/-- Whether a word meets an XOR equation. -/
def xorEval {n : Nat} (e : XorEquation n) (x : Word n) : Bool :=
  List.foldl Bool.xor false (e.lhs.map x) == e.rhs

/-- A system of XOR equations. -/
abbrev XorSatSystem (n : Nat) := List (XorEquation n)

/-- A word meets every equation of the system. -/
def XorSatSystem.Sat {n : Nat} (sys : XorSatSystem n) (x : Word n) : Prop :=
  ∀ e ∈ sys, xorEval e x = true

/-- XOR-folding a pointwise XOR of three words splits into the three folds. -/
theorem foldl_xor3 {n : Nat} (x y z : Word n) (l : List (Fin n)) :
    ∀ a b c : Bool,
      List.foldl Bool.xor (Bool.xor (Bool.xor a b) c)
          (l.map fun i => Bool.xor (Bool.xor (x i) (y i)) (z i)) =
        Bool.xor (Bool.xor (List.foldl Bool.xor a (l.map x)) (List.foldl Bool.xor b (l.map y)))
          (List.foldl Bool.xor c (l.map z)) := by
  induction l with
  | nil => intro a b c; rfl
  | cons i l ih =>
    intro a b c
    have key : Bool.xor (Bool.xor (Bool.xor a b) c) (Bool.xor (Bool.xor (x i) (y i)) (z i)) =
        Bool.xor (Bool.xor (Bool.xor a (x i)) (Bool.xor b (y i))) (Bool.xor c (z i)) := by
      cases a <;> cases b <;> cases c <;> cases x i <;> cases y i <;> cases z i <;> rfl
    simp only [List.map_cons, List.foldl_cons]
    rw [key]
    exact ih (Bool.xor a (x i)) (Bool.xor b (y i)) (Bool.xor c (z i))

/-- **One XOR equation is closed under the Maltsev operation.** -/
theorem xorEval_maltsev_closed {n : Nat} (e : XorEquation n) {x y z : Word n}
    (hx : xorEval e x = true) (hy : xorEval e y = true) (hz : xorEval e z = true) :
    xorEval e (fun i => ComplexityBarriers.boolXor3 (ComplexityBarriers.tri (x i) (y i) (z i))) =
      true := by
  have hx' : List.foldl Bool.xor false (e.lhs.map x) = e.rhs := eq_of_beq hx
  have hy' : List.foldl Bool.xor false (e.lhs.map y) = e.rhs := eq_of_beq hy
  have hz' : List.foldl Bool.xor false (e.lhs.map z) = e.rhs := eq_of_beq hz
  have hw : (fun i => ComplexityBarriers.boolXor3 (ComplexityBarriers.tri (x i) (y i) (z i))) =
      fun i => Bool.xor (Bool.xor (x i) (y i)) (z i) :=
    funext fun i => boolXor3_tri (x i) (y i) (z i)
  have h3 : List.foldl Bool.xor false (e.lhs.map fun i => Bool.xor (Bool.xor (x i) (y i)) (z i)) =
      Bool.xor (Bool.xor e.rhs e.rhs) e.rhs :=
    (foldl_xor3 x y z e.lhs false false false).trans (by rw [hx', hy', hz'])
  have hgoal :
      xorEval e (fun i => ComplexityBarriers.boolXor3 (ComplexityBarriers.tri (x i) (y i) (z i))) =
        (Bool.xor (Bool.xor e.rhs e.rhs) e.rhs == e.rhs) :=
    (congrArg (xorEval e) hw).trans (congrArg (fun b => b == e.rhs) h3)
  exact hgoal.trans (by cases e.rhs <;> rfl)

/-- **The solutions of an XOR system are closed under the Maltsev operation.** -/
theorem xorSat_maltsev_closed {n : Nat} {sys : XorSatSystem n} {x y z : Word n}
    (hx : XorSatSystem.Sat sys x) (hy : XorSatSystem.Sat sys y) (hz : XorSatSystem.Sat sys z) :
    XorSatSystem.Sat sys
      (fun i => ComplexityBarriers.boolXor3 (ComplexityBarriers.tri (x i) (y i) (z i))) :=
  fun e he => xorEval_maltsev_closed e (hx e he) (hy e he) (hz e he)

/-! ## 2. The two-island XOR family -/

/-- The chain equations `x_i ⊕ x_{i+1} = 0`, for `i + 1 < n`. -/
def chainEqs (n : Nat) : List (XorEquation n) :=
  (List.finRange n).filterMap fun i =>
    if h : i.val + 1 < n then
      some ({ lhs := [i, ⟨i.val + 1, h⟩], rhs := false } : XorEquation n)
    else none

/-- The pins `x_i = b` for `lo ≤ i < hi`. -/
def pinEqs (n lo hi : Nat) (b : Bool) : List (XorEquation n) :=
  ((List.finRange n).filter fun i => decide (lo ≤ i.val ∧ i.val < hi)).map
    fun i => ({ lhs := [i], rhs := b } : XorEquation n)

/-- Step `t` of the family: the chain, the pins `x_i = 0` for `t ≤ i < n`, and the pins `x_i = 1`
for `i < t - n`. -/
def twoIslandSystem (n t : Nat) : XorSatSystem n :=
  chainEqs n ++ pinEqs n t n false ++ pinEqs n 0 (t - n) true

/-- The XOR systems read as an overlap-gap system. -/
def xorSatOGP (n : Nat) : OGPSystem (XorSatSystem n) n where
  valid := fun sys x => XorSatSystem.Sat sys x

/-- The path `twoIslandSystem n 0, …, twoIslandSystem n (2 n)`. -/
def twoIslandPath (n : Nat) : InterpolationPath (XorSatSystem n) (2 * n) where
  step := fun t => twoIslandSystem n t.val

theorem chain_sub (n t : Nat) : ∀ e ∈ chainEqs n, e ∈ twoIslandSystem n t :=
  fun e he => List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (show e ∈ chainEqs n from he))))

theorem mem_pinEqs {n lo hi : Nat} (b : Bool) {i : Nat} (hin : i < n) (h1 : lo ≤ i) (h2 : i < hi) :
    ({ lhs := [⟨i, hin⟩], rhs := b } : XorEquation n) ∈ pinEqs n lo hi b :=
  List.mem_map.2 ⟨⟨i, hin⟩, List.mem_filter.2 ⟨List.mem_finRange ⟨i, hin⟩,
    decide_eq_true ⟨h1, h2⟩⟩, rfl⟩

theorem mem_pinEqs_cases {n lo hi : Nat} {b : Bool} {e : XorEquation n}
    (he : e ∈ pinEqs n lo hi b) :
    ∃ i : Fin n, lo ≤ i.val ∧ i.val < hi ∧ e = { lhs := [i], rhs := b } := by
  simp only [pinEqs, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨i, ⟨hmem, h1, h2⟩, rfl⟩ := he
  exact ⟨i, h1, h2, rfl⟩

theorem falsePin_mem {n t i : Nat} (hi : i < n) (ht : t ≤ i) :
    ({ lhs := [⟨i, hi⟩], rhs := false } : XorEquation n) ∈ twoIslandSystem n t :=
  List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (mem_pinEqs false hi ht hi))))

theorem truePin_mem {n t i : Nat} (hi : i < n) (ht : i < t - n) :
    ({ lhs := [⟨i, hi⟩], rhs := true } : XorEquation n) ∈ twoIslandSystem n t :=
  List.mem_append.2 (Or.inr (mem_pinEqs true hi (Nat.zero_le i) ht))

/-- A pin read back as a value. -/
theorem pin_val {a b : Bool} (h : (Bool.xor false a == b) = true) : a = b := by
  revert h; cases a <;> cases b <;> decide

/-- A chain equation read back as equal neighbours. -/
theorem xor_pair_val {a b : Bool} (h : (Bool.xor (Bool.xor false a) b == false) = true) :
    b = a := by
  revert h; cases a <;> cases b <;> decide

/-- A chain equation forces neighbours equal. -/
theorem chain_step {n : Nat} {sys : XorSatSystem n} {x : Word n}
    (hSub : ∀ e ∈ chainEqs n, e ∈ sys) (hSat : XorSatSystem.Sat sys x)
    (i : Nat) (h : i + 1 < n) : x ⟨i + 1, h⟩ = x ⟨i, Nat.lt_of_succ_lt h⟩ := by
  have hm : ({ lhs := [⟨i, Nat.lt_of_succ_lt h⟩, ⟨i + 1, h⟩], rhs := false } : XorEquation n) ∈
      chainEqs n :=
    List.mem_filterMap.2 ⟨⟨i, Nat.lt_of_succ_lt h⟩, List.mem_finRange ⟨i, Nat.lt_of_succ_lt h⟩,
      dif_pos h⟩
  exact xor_pair_val (a := x ⟨i, Nat.lt_of_succ_lt h⟩) (b := x ⟨i + 1, h⟩) (hSat _ (hSub _ hm))

/-- Along the chain every bit equals the first. -/
theorem chain_const {n : Nat} {sys : XorSatSystem n} {x : Word n}
    (hSub : ∀ e ∈ chainEqs n, e ∈ sys) (hSat : XorSatSystem.Sat sys x) (k : Nat) :
    ∀ hk : k < n, x ⟨k, hk⟩ = x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k) hk⟩ := by
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    exact (chain_step hSub hSat k hk).trans (ih (Nat.lt_of_succ_lt hk))

/-- **The chain leaves two islands:** every solution is all-true or all-false. -/
theorem chain_island {n : Nat} {sys : XorSatSystem n} {x : Word n}
    (hSub : ∀ e ∈ chainEqs n, e ∈ sys) (hSat : XorSatSystem.Sat sys x) :
    (∀ i, x i = true) ∨ (∀ i, x i = false) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact Or.inl fun i => i.elim0
  · have hc : ∀ i : Fin n, x i = x ⟨0, hpos⟩ := fun i => chain_const hSub hSat i.val i.isLt
    cases h : x ⟨0, hpos⟩ with
    | false => exact Or.inr fun i => (hc i).trans h
    | true => exact Or.inl fun i => (hc i).trans h

theorem overlap_allFalse_of_all_false {n : Nat} {w : Word n} (hF : ∀ i, w i = false) :
    overlapCount (allFalseWord n) w = n :=
  (countWhere_eq_length (p := fun i => beqB false (w i))
    (fun i => congrArg (beqB false) (hF i)) (finList n)).trans (finList_length n)

theorem overlap_allFalse_of_all_true {n : Nat} {w : Word n} (hT : ∀ i, w i = true) :
    overlapCount (allFalseWord n) w = 0 :=
  countWhere_eq_zero (p := fun i => beqB false (w i))
    (fun i => congrArg (beqB false) (hT i)) (finList n)

/-- **The gap holds along the whole path:** every solution at every step has overlap `0` or `n`
with the all-false word. -/
theorem twoIslandXorSat_has_overlap_gap (n : Nat) :
    HasOverlapGap (xorSatOGP n) (twoIslandPath n) (allFalseWord n) 0 n :=
  fun t w (hv : XorSatSystem.Sat (twoIslandSystem n t.val) w) =>
    match chain_island (chain_sub n t.val) hv with
    | .inl hT => .inl (Nat.le_of_eq (overlap_allFalse_of_all_true hT))
    | .inr hF => .inr (Nat.le_of_eq (overlap_allFalse_of_all_false hF).symm)

/-- At step `0` the only solution is the all-false word. -/
theorem twoIslandSystem_start_all_false {n : Nat} {w : Word n} (hn : 0 < n)
    (hSat : XorSatSystem.Sat (twoIslandSystem n 0) w) : ∀ i, w i = false := by
  have h0 : w ⟨0, hn⟩ = false :=
    pin_val (a := w ⟨0, hn⟩) (b := false) (hSat _ (falsePin_mem hn (Nat.le_refl 0)))
  rcases chain_island (chain_sub n 0) hSat with hT | hF
  · exact absurd ((hT ⟨0, hn⟩).symm.trans h0) (by decide)
  · exact hF

/-- At step `2n` the only solution is the all-true word. -/
theorem twoIslandSystem_end_all_true {n : Nat} {w : Word n} (hn : 0 < n)
    (hSat : XorSatSystem.Sat (twoIslandSystem n (2 * n)) w) : ∀ i, w i = true := by
  have h0 : w ⟨0, hn⟩ = true :=
    pin_val (a := w ⟨0, hn⟩) (b := true) (hSat _ (truePin_mem hn (by omega)))
  rcases chain_island (chain_sub n (2 * n)) hSat with hT | hF
  · exact hT
  · exact absurd ((hF ⟨0, hn⟩).symm.trans h0) (by decide)

/-- **The trap.** Every solver correct at step `0` and at step `2n` that moves at most `δ < n` bits
per step is wrong at some step of the path. -/
theorem twoIslandXorSat_traps_every_stable_algorithm {n δ : Nat}
    (A : XorSatSystem n → Word n) (hδ : δ < n)
    (hStable : IsStepStable (twoIslandPath n) A δ)
    (hA0 : XorSatSystem.Sat (twoIslandSystem n 0) (A (twoIslandSystem n 0)))
    (hAT : XorSatSystem.Sat (twoIslandSystem n (2 * n)) (A (twoIslandSystem n (2 * n)))) :
    ∃ t : Fin (2 * n + 1),
      ¬ XorSatSystem.Sat (twoIslandSystem n t.val) (A (twoIslandSystem n t.val)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le δ) hδ
  exact stable_evolution_hits_overlap_gap (xorSatOGP n) (twoIslandPath n) (allFalseWord n) A
    (twoIslandXorSat_has_overlap_gap n) hStable (by omega)
    (Nat.le_of_eq (overlap_allFalse_of_all_false (twoIslandSystem_start_all_false hn hA0)).symm)
    (Nat.le_of_eq (overlap_allFalse_of_all_true (twoIslandSystem_end_all_true hn hAT)))

/-! ## 3. The global jump solver -/

/-- What elimination returns along the path: all-false while the false pins are consistent with
it, then all-true. -/
def gaussianJumpSolver (n t : Nat) : Word n :=
  if t ≤ n then allFalseWord n else allTrueWord n

theorem gaussianJumpSolver_of_le {n t : Nat} (h : t ≤ n) :
    gaussianJumpSolver n t = allFalseWord n :=
  if_pos h

theorem gaussianJumpSolver_of_gt {n t : Nat} (h : n < t) :
    gaussianJumpSolver n t = allTrueWord n :=
  if_neg (Nat.not_le.2 h)

theorem xorEval_congr {n : Nat} (e : XorEquation n) {x y : Word n} (hxy : x = y)
    (hy : xorEval e y = true) : xorEval e x = true := by
  subst hxy; exact hy

/-- Both constant words meet every chain equation. -/
theorem chainEqs_island {n : Nat} {x : Word n} (hx : x = allFalseWord n ∨ x = allTrueWord n) :
    ∀ e ∈ chainEqs n, xorEval e x = true := by
  intro e he
  simp only [chainEqs, List.mem_filterMap] at he
  obtain ⟨i, hmem, hi⟩ := he
  split at hi
  · cases hi
    rcases hx with rfl | rfl <;> rfl
  · cases hi

/-- **The jump solver is correct at every step** (no bound on `t` or `n` is needed). -/
theorem gaussianJumpSolver_valid_everywhere (n t : Nat) :
    XorSatSystem.Sat (twoIslandSystem n t) (gaussianJumpSolver n t) := by
  intro e he
  rcases List.mem_append.1 he with he' | hq
  · rcases List.mem_append.1 he' with hc | hp
    · have hx : gaussianJumpSolver n t = allFalseWord n ∨
          gaussianJumpSolver n t = allTrueWord n := by
        by_cases h : t ≤ n
        · exact Or.inl (gaussianJumpSolver_of_le h)
        · exact Or.inr (gaussianJumpSolver_of_gt (by omega))
      exact chainEqs_island hx e hc
    · obtain ⟨i, h1, h2, rfl⟩ := mem_pinEqs_cases hp
      have hle : t ≤ n := by omega
      exact xorEval_congr { lhs := [i], rhs := false } (gaussianJumpSolver_of_le hle) rfl
  · obtain ⟨i, h1, h2, rfl⟩ := mem_pinEqs_cases hq
    have hgt : n < t := by omega
    exact xorEval_congr { lhs := [i], rhs := true } (gaussianJumpSolver_of_gt hgt) rfl

/-- **The jump:** between steps `n` and `n + 1` the solver moves all `n` bits. -/
theorem gaussianJumpSolver_jumps_n (n : Nat) :
    hammingDist (gaussianJumpSolver n n) (gaussianJumpSolver n (n + 1)) = n := by
  rw [gaussianJumpSolver_of_le (Nat.le_refl n), gaussianJumpSolver_of_gt (Nat.lt_succ_self n)]
  exact (countWhere_eq_length (p := fun i => !beqB (allFalseWord n i) (allTrueWord n i))
    (fun i => show (!beqB (allFalseWord n i) (allTrueWord n i)) = true from rfl)
    (finList n)).trans (finList_length n)

/-- **The gap and an efficient solver coexist.** For `δ < n`, on the same family: every `δ`-stable
solver correct at both ends fails somewhere; the jump solver is correct everywhere; and it does so
by an `n`-bit jump. -/
theorem ogp_and_poly_solver_coexist {n δ : Nat} (hδ : δ < n) :
    (∀ A : XorSatSystem n → Word n, IsStepStable (twoIslandPath n) A δ →
        XorSatSystem.Sat (twoIslandSystem n 0) (A (twoIslandSystem n 0)) →
        XorSatSystem.Sat (twoIslandSystem n (2 * n)) (A (twoIslandSystem n (2 * n))) →
        ∃ t : Fin (2 * n + 1),
          ¬ XorSatSystem.Sat (twoIslandSystem n t.val) (A (twoIslandSystem n t.val))) ∧
      (∀ t : Nat, XorSatSystem.Sat (twoIslandSystem n t) (gaussianJumpSolver n t)) ∧
      hammingDist (gaussianJumpSolver n n) (gaussianJumpSolver n (n + 1)) = n :=
  ⟨fun A hS h0 hT => twoIslandXorSat_traps_every_stable_algorithm A hδ hS h0 hT,
   gaussianJumpSolver_valid_everywhere n, gaussianJumpSolver_jumps_n n⟩

end OverlapGapGluing
