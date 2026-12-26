import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Mathlib.Tactic

/-!
# Depth-2 DNF/CNF Exponential Lower Bounds vs. Linear-Size Layered Boolean Circuits for Parity

Why do flat depth-2 circuits (DNF and CNF) require exponential size at least `2 ^ (n - 1)` to
compute `n`-bit parity, whereas a layered straight-line Boolean circuit over the standard
`{AND, OR, NOT}` basis computes the exact same function in linear size `≤ 4 * n` and linear
depth `≤ 3 * n`?

Complementary to `Dao.Learning.Neural.BooleanFourierSensitivity` (which studies real-valued
Walsh–Fourier expansion, coordinate influence, and low-degree spectral walls on the Boolean
hypercube): this module works directly on discrete `Bool`-valued circuits, formalizing depth-2
DNF/CNF formulas, exact full-support sensitivity of sound parity terms, the exponential
`2 ^ (n - 1)` depth-2 lower bound, an explicit acyclic `{AND, OR, NOT}` straight-line circuit
(DAG) with a 4-gate XOR gadget achieving linear size `4 * n - 3 ≤ 4 * n`, the resulting
`FiniteLog.PrefixSplit` blindness wall for sub-exponential sound DNFs, and the concrete
`Boundaries.ParamIndep` separation between architectural description and value choice.

**Main theorem.** `parityBool_flipCoord`: flipping any single coordinate `i` of `x : Fin n → Bool`
negates `parityBool n x`.

**Main theorem.** `parityBool_true_card`: for every `n ≥ 1`, exactly `2 ^ (n - 1)` inputs on the
Boolean hypercube satisfy `parityBool n x = true`.

**Main theorem.** `parityDnfSizeLowerBound`: for every `n ≥ 1`, every depth-2 DNF computing
`parityBool n` has at least `2 ^ (n - 1)` terms.

**Main theorem.** `parityCnfSizeLowerBound`: for every `n ≥ 1`, every depth-2 CNF computing
`parityBool n` has at least `2 ^ (n - 1)` clauses.

**Main theorem.** `linearCircuitComputesParity`: for every `n ≥ 1`, the explicit acyclic
`{AND, OR, NOT}` straight-line circuit `parityCircuit n` computes `parityBool n` on every input
with size `4 * n - 3 ≤ 4 * n` and depth `3 * n - 2 ≤ 3 * n`.

**Main theorem.** `shallowDnfParityPrefixSplit`: for every `n ≥ 1`, no DNF of size bounded by
`B < 2 ^ (n - 1)` computes `parityBool n`; moreover, every sound DNF `d` with
`d.length < 2 ^ (n - 1)` misses some odd-parity input `x*`, producing a `FiniteLog.PrefixSplit`
against the all-false input that refutes every `FiniteLog.ExactPrefixCert` and blinds every
`FiniteLog.SoundAlarm`.

**Main theorem.** `exponentialDepth2VsLinearCircuitSeparation`: combines the exponential
`2 ^ (n - 1)` DNF/CNF lower bound with the linear `≤ 4 * n` layered `{AND, OR, NOT}` upper bound
for all `n ≥ 1`, together with strict size dominance `circuitSize (parityCircuit n) < 2 ^ (n - 1)`
for all `n ≥ 6`.

**Main theorem.** `circuitDepthTradeoffParamIndep`: instantiates `Boundaries.ParamIndep` on the
concrete `4`-bit parity circuit-separation law (`8 ≤ d.length` vs. linear `{AND, OR, NOT}`
circuit), refuting entailment of either a flat-width (`true`) or deep-layered (`false`)
architectural stance.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Source:** the discrete `n`-bit Boolean hypercube `Fin n → Bool` and the maximal coordinate
  sensitivity of `parityBool n` (flipping any single coordinate flips the output everywhere).
- **Transformation:** in a depth-2 DNF, each conjunction term acts as a subcube indicator;
  soundness on `parityBool n` forces every satisfied term to constrain all `n` coordinates and
  therefore cover at most one input (`soundParityTermUniqueMatch`). In contrast, a straight-line
  `{AND, OR, NOT}` circuit composes an explicit 4-gate XOR gadget `(a ∨ b) ∧ ¬(a ∧ b)` across
  reusable intermediate wires, folding all `n` coordinates in `4 * n - 3` gates.
- **Cost and honest limits:**
  - Depth-2 DNF/CNF pays exponential width `≥ 2 ^ (n - 1)` to keep depth constant (`2`).
  - The layered `{AND, OR, NOT}` circuit reduces gate count from exponential `2 ^ (n - 1)` to
    linear `4 * n - 3`, paying linear sequential depth `3 * n - 2` (or logarithmic depth with a
    balanced binary tree of the same 4-gate XOR gadgets).
  - **Baseline check:** the `2 ^ (n - 1)` DNF lower bound and `shallowDnfParityPrefixSplit`
    blindness wall follow purely from counting single-point subcubes on the hypercube; even the
    trivial empty DNF `[]` (or any lookup table memorizing fewer than `2 ^ (n - 1)` odd-parity
    inputs) exhibits the exact same false-negative split. No claim of emergent learning,
    optimization dynamics, or general circuit lower bounds beyond depth-2 DNF/CNF is made here.
  - Strictly foundational Rank 2 learning theory (`Dao.Learning.Neural`, with no `Dao.Alignment`
    imports). This module does not claim empirical closure of `Q14` or resolve real-world
    neural network training dynamics.
-/

namespace Dao.Learning.Neural.DepthCircuitSeparation

open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog

/-! ## 1. Depth-2 DNF/CNF Models and `n`-Bit Parity -/

/-- A conjunction term on `n` Boolean variables: `some b` requires coordinate `i` to equal `b`,
while `none` leaves coordinate `i` unconstrained ("don't care"). -/
abbrev Term (n : ℕ) := Fin n → Option Bool

/-- A depth-2 Disjunctive Normal Form (DNF) formula is a finite disjunction (list) of terms. -/
abbrev DNF (n : ℕ) := List (Term n)

/-- A depth-2 Conjunctive Normal Form (CNF) formula is a finite conjunction (list) of clauses,
each represented by its negated conjunction term (De Morgan dual). -/
abbrev CNF (n : ℕ) := List (Term n)

/-- Computable evaluation of a conjunction term `t : Term n` on `x : Fin n → Bool`. -/
def evalTerm {n : ℕ} (t : Term n) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i =>
    match t i with
    | none => true
    | some b => x i == b

/-- Computable evaluation of a DNF formula `d : DNF n` on `x : Fin n → Bool`. -/
def evalDNF {n : ℕ} (d : DNF n) (x : Fin n → Bool) : Bool :=
  d.any fun t => evalTerm t x

/-- Computable evaluation of a clause (De Morgan dual of a term): true iff at least one literal
disagrees with the forbidden assignment encoded by `t`. -/
def evalClause {n : ℕ} (t : Term n) (x : Fin n → Bool) : Bool :=
  !(evalTerm t x)

/-- Computable evaluation of a CNF formula `f : CNF n` on `x : Fin n → Bool`. -/
def evalCNF {n : ℕ} (f : CNF n) (x : Fin n → Bool) : Bool :=
  f.all fun t => evalClause t x

/-- Exact De Morgan duality between `evalCNF` and `evalDNF`. -/
theorem evalCNF_eq_not_evalDNF {n : ℕ} (f : CNF n) (x : Fin n → Bool) :
    evalCNF f x = !(evalDNF f x) := by
  induction f with
  | nil => rfl
  | cons t rest ih =>
    change (evalClause t x && evalCNF rest x) = !(evalTerm t x || evalDNF rest x)
    rw [ih]
    unfold evalClause
    cases evalTerm t x <;> cases evalDNF rest x <;> rfl

/-- Characterization of term satisfaction: `evalTerm t x = true` iff `x` matches every
constrained literal of `t`. -/
theorem evalTerm_eq_true_iff {n : ℕ} (t : Term n) (x : Fin n → Bool) :
    evalTerm t x = true ↔ ∀ i : Fin n, ∀ b : Bool, t i = some b → x i = b := by
  unfold evalTerm
  rw [List.all_eq_true]
  constructor
  · intro h i b hti
    have hi := h i (List.mem_finRange i)
    rw [hti] at hi
    exact beq_iff_eq.mp hi
  · intro h i _
    cases hti : t i with
    | none => rfl
    | some b =>
      exact beq_iff_eq.mpr (h i b hti)

/-- Characterization of DNF satisfaction: `evalDNF d x = true` iff some term in `d` accepts `x`. -/
theorem evalDNF_eq_true_iff {n : ℕ} (d : DNF n) (x : Fin n → Bool) :
    evalDNF d x = true ↔ ∃ t ∈ d, evalTerm t x = true := by
  unfold evalDNF
  exact List.any_eq_true

/-- Flip coordinate `i` of a Boolean vector `x : Fin n → Bool`. -/
def flipCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Flipping coordinate `i` negates entry `i`. -/
theorem flipCoord_self {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flipCoord i x i = !(x i) := by
  simp [flipCoord]

/-- Flipping coordinate `i` leaves every other coordinate `j ≠ i` unchanged. -/
theorem flipCoord_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (x : Fin n → Bool) :
    flipCoord i x j = x j := by
  simp [flipCoord, Function.update, h]

/-- Flipping coordinate `i` twice recovers `x`. -/
theorem flipCoord_involutive {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    flipCoord i (flipCoord i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipCoord]
  · simp [flipCoord, Function.update, hj]

/-- Computable `n`-bit Boolean parity: XOR fold of all coordinates `0, ..., n - 1`. -/
def parityBool (n : ℕ) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

private theorem foldlXorInit {α : Type*} (l : List α) (f : α → Bool) (acc : Bool) :
    l.foldl (fun a j => xor a (f j)) acc =
      xor acc (l.foldl (fun a j => xor a (f j)) false) := by
  induction l generalizing acc with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [ih (xor acc (f a)), ih (xor false (f a))]
    cases acc <;> cases f a <;> cases tl.foldl (fun b j => xor b (f j)) false <;> rfl

private theorem foldlXorCongr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ j ∈ l, f j = g j) (acc : Bool) :
    l.foldl (fun a j => xor a (f j)) acc = l.foldl (fun a j => xor a (g j)) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [h a (List.mem_cons_self ..)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem a hj)) _

private theorem foldlXorFlipCoord {n : ℕ} (l : List (Fin n)) (i : Fin n) (x : Fin n → Bool)
    (hNodup : l.Nodup) (hi : i ∈ l) (acc : Bool) :
    l.foldl (fun a j => xor a (flipCoord i x j)) acc =
      !(l.foldl (fun a j => xor a (x j)) acc) := by
  induction l generalizing acc with
  | nil => cases hi
  | cons a tl ih =>
    rw [List.nodup_cons] at hNodup
    obtain ⟨haNotMem, hTlNodup⟩ := hNodup
    simp only [List.foldl_cons]
    by_cases hia : i = a
    · subst hia
      rw [flipCoord_self]
      have hTail : tl.foldl (fun b j => xor b (flipCoord i x j)) (xor acc (!(x i))) =
          tl.foldl (fun b j => xor b (x j)) (xor acc (!(x i))) := by
        refine foldlXorCongr (fun j hj => ?_) _
        exact flipCoord_ne (fun hEq => haNotMem (by rwa [← hEq])) x
      rw [hTail, foldlXorInit tl x (xor acc (!(x i))), foldlXorInit tl x (xor acc (x i))]
      cases acc <;> cases x i <;> cases tl.foldl (fun b j => xor b (x j)) false <;> rfl
    · have hiTl : i ∈ tl := by
        rcases List.mem_cons.mp hi with hEq | hMem
        · exact absurd hEq hia
        · exact hMem
      rw [flipCoord_ne (Ne.symm hia)]
      exact ih hTlNodup hiTl (xor acc (x a))

/-- **Single-Coordinate Parity Flip (`parityBool_flipCoord`):**
flipping any coordinate `i : Fin n` negates `parityBool n x`. -/
theorem parityBool_flipCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    parityBool n (flipCoord i x) = !(parityBool n x) :=
  foldlXorFlipCoord (List.finRange n) i x (List.nodup_finRange n) (List.mem_finRange i) false

/-- The all-`false` input has even parity (`parityBool n (fun _ => false) = false`). -/
theorem parityBool_allFalse (n : ℕ) :
    parityBool n (fun _ => false) = false := by
  unfold parityBool
  have hAux : ∀ (l : List (Fin n)) (acc : Bool),
      l.foldl (fun a _ => xor a false) acc = acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons _ tl ih => intro acc; rw [List.foldl_cons, Bool.xor_false]; exact ih acc
  exact hAux (List.finRange n) false

/-- **Balanced Parity Hypercube Count (`parityBool_true_card`):**
for every `n ≥ 1`, exactly `2 ^ (n - 1)` inputs satisfy `parityBool n x = true`. -/
theorem parityBool_true_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = true)).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let STrue := Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = true)
  let SFalse := Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = false)
  have hEqCard : STrue.card = SFalse.card := by
    refine Finset.card_bij (fun x _ => flipCoord i₀ x) ?_ ?_ ?_
    · intro x hx
      simp only [STrue, SFalse, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [parityBool_flipCoord, hx]
      rfl
    · intro x₁ _ x₂ _ hEq
      have hInv := congrArg (flipCoord i₀) hEq
      simpa [flipCoord_involutive] using hInv
    · intro y hy
      refine ⟨flipCoord i₀ y, ?_, flipCoord_involutive i₀ y⟩
      simp only [STrue, SFalse, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [parityBool_flipCoord, hy]
      rfl
  have hFalseEqNot : SFalse = Finset.univ.filter (fun x : Fin n → Bool => ¬ (parityBool n x = true)) := by
    ext x
    simp [SFalse]
  have hSum : STrue.card + SFalse.card = 2 ^ n := by
    rw [hFalseEqNot, Finset.card_filter_add_card_filter_not]
    simp
  have hPow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hSub : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hSub, pow_succ]
    ring
  change STrue.card = 2 ^ (n - 1)
  omega

/-- Symmetrically, for every `n ≥ 1`, exactly `2 ^ (n - 1)` inputs satisfy
`parityBool n x = false`. -/
theorem parityBool_false_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = false)).card = 2 ^ (n - 1) := by
  have hFalseEqNot :
      Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = false) =
      Finset.univ.filter (fun x : Fin n → Bool => ¬ (parityBool n x = true)) := by
    ext x; simp
  have hSum :
      (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = true)).card +
      (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = false)).card = 2 ^ n := by
    rw [hFalseEqNot, Finset.card_filter_add_card_filter_not]
    simp
  have hTrue := parityBool_true_card hn
  have hPow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hSub : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hSub, pow_succ]
    ring
  omega

/-! ## 2. Exact Exponential Depth-2 DNF and CNF Size Lower Bounds -/

/-- Every sound conjunction term accepted on at least one input for `parityBool n` must constrain
every single coordinate `i : Fin n`: leaving any coordinate unconstrained (`none`) allows
flipping that coordinate while remaining inside the term, contradicting `parityBool_flipCoord`. -/
theorem soundParityTermFullSupport {n : ℕ} {t : Term n} {x : Fin n → Bool}
    (hx : evalTerm t x = true)
    (hSound : ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = true) :
    ∀ i : Fin n, t i ≠ none := by
  intro i hNone
  have hxMatches := (evalTerm_eq_true_iff t x).mp hx
  have hFlipMatches : evalTerm t (flipCoord i x) = true := by
    rw [evalTerm_eq_true_iff]
    intro j b htj
    have hji : j ≠ i := by
      intro hEq
      subst hEq
      rw [hNone] at htj
      cases htj
    rw [flipCoord_ne hji]
    exact hxMatches j b htj
  have hParX : parityBool n x = true := hSound x hx
  have hParFlip : parityBool n (flipCoord i x) = true := hSound (flipCoord i x) hFlipMatches
  rw [parityBool_flipCoord, hParX] at hParFlip
  cases hParFlip

/-- Any term sound for `parityBool n` evaluates to `true` on at most one input of the Boolean
hypercube. -/
theorem soundParityTermUniqueMatch {n : ℕ} {t : Term n}
    (hSound : ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = true) :
    (Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hFull := soundParityTermFullSupport hx hSound
  have hxM := (evalTerm_eq_true_iff t x).mp hx
  have hyM := (evalTerm_eq_true_iff t y).mp hy
  funext i
  cases hti : t i with
  | none => exact absurd hti (hFull i)
  | some b =>
    rw [hxM i b hti, hyM i b hti]

/-- Any sound DNF `d` for `parityBool n` (never outputting `true` on even-parity inputs) accepts
at most `d.length` inputs in total. -/
theorem soundDnfCoveredCardLe {n : ℕ} (d : DNF n)
    (hSound : ∀ t ∈ d, ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = true) :
    (Finset.univ.filter (fun x : Fin n → Bool => evalDNF d x = true)).card ≤ d.length := by
  induction d with
  | nil =>
    simp [evalDNF]
  | cons t rest ih =>
    have hSoundT : ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = true :=
      hSound t (List.mem_cons_self ..)
    have hSoundRest : ∀ t' ∈ rest, ∀ y : Fin n → Bool,
        evalTerm t' y = true → parityBool n y = true :=
      fun t' ht' => hSound t' (List.mem_cons_of_mem t ht')
    have hSub :
        Finset.univ.filter (fun x : Fin n → Bool => evalDNF (t :: rest) x = true) ⊆
        Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true) ∪
        Finset.univ.filter (fun x : Fin n → Bool => evalDNF rest x = true) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      simp only [evalDNF, List.any_cons, Bool.or_eq_true] at hx
      exact hx
    calc
      (Finset.univ.filter (fun x : Fin n → Bool => evalDNF (t :: rest) x = true)).card
          ≤ (Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true) ∪
             Finset.univ.filter (fun x : Fin n → Bool => evalDNF rest x = true)).card :=
            Finset.card_le_card hSub
      _ ≤ (Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true)).card +
          (Finset.univ.filter (fun x : Fin n → Bool => evalDNF rest x = true)).card :=
            Finset.card_union_le _ _
      _ ≤ 1 + rest.length := Nat.add_le_add (soundParityTermUniqueMatch hSoundT) (ih hSoundRest)
      _ = (t :: rest).length := by simp [Nat.add_comm]

/-- **Exact Exponential Depth-2 DNF Size Lower Bound (`parityDnfSizeLowerBound`):**
for every `n ≥ 1` and every DNF `d : DNF n`, if `d` computes `parityBool n` on every input, then
`2 ^ (n - 1) ≤ d.length`. -/
theorem parityDnfSizeLowerBound {n : ℕ} (hn : 1 ≤ n) (d : DNF n)
    (hComp : ∀ x : Fin n → Bool, evalDNF d x = parityBool n x) :
    2 ^ (n - 1) ≤ d.length := by
  have hSound : ∀ t ∈ d, ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = true := by
    intro t ht y hty
    rw [← hComp y, evalDNF_eq_true_iff]
    exact ⟨t, ht, hty⟩
  have hFilterEq :
      Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = true) =
      Finset.univ.filter (fun x : Fin n → Bool => evalDNF d x = true) := by
    ext x
    simp [hComp x]
  calc
    2 ^ (n - 1)
        = (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = true)).card :=
          (parityBool_true_card hn).symm
    _ = (Finset.univ.filter (fun x : Fin n → Bool => evalDNF d x = true)).card := by
          rw [hFilterEq]
    _ ≤ d.length := soundDnfCoveredCardLe d hSound

/-- Dual negated-term uniqueness: any term sound for `!parityBool n` accepts at most one input. -/
private theorem soundNegParityTermUniqueMatch {n : ℕ} {t : Term n}
    (hSound : ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = false) :
    (Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  have hxM := (evalTerm_eq_true_iff t x).mp hx
  have hyM := (evalTerm_eq_true_iff t y).mp hy
  have hFull : ∀ i : Fin n, t i ≠ none := by
    intro i hNone
    have hFlipMatches : evalTerm t (flipCoord i x) = true := by
      rw [evalTerm_eq_true_iff]
      intro j b htj
      have hji : j ≠ i := by
        intro hEq
        subst hEq
        rw [hNone] at htj
        cases htj
      rw [flipCoord_ne hji]
      exact hxM j b htj
    have hParX : parityBool n x = false := hSound x hx
    have hParFlip : parityBool n (flipCoord i x) = false := hSound (flipCoord i x) hFlipMatches
    rw [parityBool_flipCoord, hParX] at hParFlip
    cases hParFlip
  funext i
  cases hti : t i with
  | none => exact absurd hti (hFull i)
  | some b => rw [hxM i b hti, hyM i b hti]

/-- **Exact Exponential Depth-2 CNF Size Lower Bound (`parityCnfSizeLowerBound`):**
by De Morgan duality, every depth-2 CNF computing `parityBool n` (`n ≥ 1`) also requires at least
`2 ^ (n - 1)` clauses. -/
theorem parityCnfSizeLowerBound {n : ℕ} (hn : 1 ≤ n) (f : CNF n)
    (hComp : ∀ x : Fin n → Bool, evalCNF f x = parityBool n x) :
    2 ^ (n - 1) ≤ f.length := by
  have hNegDNF : ∀ x : Fin n → Bool, evalDNF f x = !(parityBool n x) := by
    intro x
    have h := hComp x
    rw [evalCNF_eq_not_evalDNF] at h
    cases hd : evalDNF f x <;> cases hp : parityBool n x <;> simp_all
  have hSound : ∀ t ∈ f, ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = false := by
    intro t ht y hty
    have h1 : evalDNF f y = true := (evalDNF_eq_true_iff f y).mpr ⟨t, ht, hty⟩
    rw [hNegDNF y] at h1
    cases hp : parityBool n y <;> simp_all
  have hCov : ∀ (g : DNF n),
      (∀ t ∈ g, ∀ y : Fin n → Bool, evalTerm t y = true → parityBool n y = false) →
      (Finset.univ.filter (fun x : Fin n → Bool => evalDNF g x = true)).card ≤ g.length := by
    intro g
    induction g with
    | nil => intro _; simp [evalDNF]
    | cons t rest ih =>
      intro hs
      have hSub :
          Finset.univ.filter (fun x : Fin n → Bool => evalDNF (t :: rest) x = true) ⊆
          Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true) ∪
          Finset.univ.filter (fun x : Fin n → Bool => evalDNF rest x = true) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
        simp only [evalDNF, List.any_cons, Bool.or_eq_true] at hx
        exact hx
      calc
        (Finset.univ.filter (fun x : Fin n → Bool => evalDNF (t :: rest) x = true)).card
            ≤ (Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true) ∪
               Finset.univ.filter (fun x : Fin n → Bool => evalDNF rest x = true)).card :=
              Finset.card_le_card hSub
        _ ≤ (Finset.univ.filter (fun x : Fin n → Bool => evalTerm t x = true)).card +
            (Finset.univ.filter (fun x : Fin n → Bool => evalDNF rest x = true)).card :=
              Finset.card_union_le _ _
        _ ≤ 1 + rest.length :=
              Nat.add_le_add
                (soundNegParityTermUniqueMatch (hs t (List.mem_cons_self ..)))
                (ih (fun t' ht' => hs t' (List.mem_cons_of_mem t ht')))
        _ = (t :: rest).length := by simp [Nat.add_comm]
  have hFilterEq :
      Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = false) =
      Finset.univ.filter (fun x : Fin n → Bool => evalDNF f x = true) := by
    ext x
    simp [hNegDNF x]
  calc
    2 ^ (n - 1)
        = (Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = false)).card :=
          (parityBool_false_card hn).symm
    _ = (Finset.univ.filter (fun x : Fin n → Bool => evalDNF f x = true)).card := by
          rw [hFilterEq]
    _ ≤ f.length := hCov f hSound

/-! ## 3. Straight-Line `{AND, OR, NOT}` Circuits, Linear-Size Parity, and Shallow Blindness -/

/-- A wire in an `n`-input straight-line Boolean circuit (DAG): either a primary input bit
`input i` or the output of an earlier gate `gate j`. -/
inductive Wire (n : ℕ) where
  | input : Fin n → Wire n
  | gate  : ℕ → Wire n
  deriving DecidableEq, Repr

/-- Elementary gates over the standard `{AND, OR, NOT}` basis (with `constF` for the degenerate
`n = 0` circuit). No primitive `xor` gate is included. -/
inductive Gate (n : ℕ) where
  | constF : Gate n
  | not    : Wire n → Gate n
  | and    : Wire n → Wire n → Gate n
  | or     : Wire n → Wire n → Gate n
  deriving DecidableEq, Repr

/-- A straight-line Boolean circuit (acyclic DAG) over `{AND, OR, NOT}` is a list of gates.
Gate `k` (0-indexed) may only reference primary inputs or strictly earlier gates `< k`. -/
abbrev BoolCircuit (n : ℕ) := List (Gate n)

/-- Wire `w` is acyclic (well-formed) at gate position `k` iff any gate reference is `< k`. -/
def Wire.WellFormedAt {n : ℕ} (k : ℕ) : Wire n → Prop
  | .input _ => True
  | .gate j  => j < k

/-- Gate `g` is acyclic (well-formed) at gate position `k` iff all its input wires are `< k`. -/
def Gate.WellFormedAt {n : ℕ} (k : ℕ) : Gate n → Prop
  | .constF    => True
  | .not w     => w.WellFormedAt k
  | .and w₁ w₂ => w₁.WellFormedAt k ∧ w₂.WellFormedAt k
  | .or  w₁ w₂ => w₁.WellFormedAt k ∧ w₂.WellFormedAt k

/-- A straight-line circuit is well-formed (acyclic DAG) iff every gate only reads primary inputs
or strictly earlier gates. -/
def BoolCircuit.WellFormed {n : ℕ} (c : BoolCircuit n) : Prop :=
  ∀ k (hk : k < c.length), (c[k]).WellFormedAt k

/-- Monotonicity of wire well-formedness under increasing gate index. -/
theorem Wire.WellFormedAt.mono {n : ℕ} {k m : ℕ} {w : Wire n}
    (hw : w.WellFormedAt k) (hkm : k ≤ m) : w.WellFormedAt m := by
  cases w with
  | input _ => trivial
  | gate j => exact Nat.lt_of_lt_of_le hw hkm

/-- Evaluate a wire given a strictly-earlier-gate evaluator `recVal`. -/
def evalWireAux {n : ℕ} (x : Fin n → Bool) (k : ℕ) (recVal : ∀ j, j < k → Bool) : Wire n → Bool
  | .input i => x i
  | .gate j  => if h : j < k then recVal j h else false

/-- Evaluate gate `k` of straight-line circuit `c` on input `x`. Forward/self references evaluate
to `false`, enforcing structural acyclicity. -/
def evalGateIdx {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) (k : ℕ) : Bool :=
  match c[k]? with
  | none => false
  | some .constF => false
  | some (.not w) => !(evalWireAux x k (fun j _ => evalGateIdx c x j) w)
  | some (.and w₁ w₂) =>
      evalWireAux x k (fun j _ => evalGateIdx c x j) w₁ &&
      evalWireAux x k (fun j _ => evalGateIdx c x j) w₂
  | some (.or w₁ w₂) =>
      evalWireAux x k (fun j _ => evalGateIdx c x j) w₁ ||
      evalWireAux x k (fun j _ => evalGateIdx c x j) w₂

/-- Evaluate wire `w` inside circuit `c` on input `x`. -/
def evalWire {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) : Wire n → Bool
  | .input i => x i
  | .gate j  => evalGateIdx c x j

/-- Evaluate the output (final gate) of circuit `c` on input `x`. -/
def evalCircuit {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  if c.length = 0 then false else evalGateIdx c x (c.length - 1)

/-- Gate count (size) of a straight-line Boolean circuit. -/
def circuitSize {n : ℕ} (c : BoolCircuit n) : ℕ :=
  c.length

/-- Wire depth helper for strictly earlier gates. -/
def wireDepthAux {n : ℕ} (k : ℕ) (recDepth : ∀ j, j < k → ℕ) : Wire n → ℕ
  | .input _ => 0
  | .gate j  => if h : j < k then recDepth j h else 0

/-- Depth of gate `k` in straight-line circuit `c` (primary inputs have depth `0`, each gate adds
`1` to the maximum depth of its input wires). -/
def gateDepthIdx {n : ℕ} (c : BoolCircuit n) (k : ℕ) : ℕ :=
  match c[k]? with
  | none => 0
  | some .constF => 0
  | some (.not w) => wireDepthAux k (fun j _ => gateDepthIdx c j) w + 1
  | some (.and w₁ w₂) =>
      max (wireDepthAux k (fun j _ => gateDepthIdx c j) w₁)
          (wireDepthAux k (fun j _ => gateDepthIdx c j) w₂) + 1
  | some (.or w₁ w₂) =>
      max (wireDepthAux k (fun j _ => gateDepthIdx c j) w₁)
          (wireDepthAux k (fun j _ => gateDepthIdx c j) w₂) + 1

/-- Depth of wire `w` in circuit `c` (`0` for primary inputs). -/
def wireDepth {n : ℕ} (c : BoolCircuit n) : Wire n → ℕ
  | .input _ => 0
  | .gate j  => gateDepthIdx c j

/-- Circuit depth (depth of the final output gate). -/
def circuitDepth {n : ℕ} (c : BoolCircuit n) : ℕ :=
  if c.length = 0 then 0 else gateDepthIdx c (c.length - 1)

private theorem evalWireAux_eq_evalWire {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool)
    {k : ℕ} {w : Wire n} (hw : w.WellFormedAt k) :
    evalWireAux x k (fun j _ => evalGateIdx c x j) w = evalWire c x w := by
  cases w with
  | input i => rfl
  | gate j =>
    simp only [evalWireAux, evalWire, Wire.WellFormedAt] at hw ⊢
    simp [hw]

private theorem wireDepthAux_eq_wireDepth {n : ℕ} (c : BoolCircuit n)
    {k : ℕ} {w : Wire n} (hw : w.WellFormedAt k) :
    wireDepthAux k (fun j _ => gateDepthIdx c j) w = wireDepth c w := by
  cases w with
  | input _ => rfl
  | gate j =>
    simp only [wireDepthAux, wireDepth, Wire.WellFormedAt] at hw ⊢
    simp [hw]

private theorem evalGateIdx_not {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) {k : ℕ}
    {w : Wire n} (hGet : c[k]? = some (.not w)) (hw : w.WellFormedAt k) :
    evalGateIdx c x k = !(evalWire c x w) := by
  rw [evalGateIdx, hGet]
  dsimp only
  rw [evalWireAux_eq_evalWire c x hw]

private theorem evalGateIdx_and {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) {k : ℕ}
    {w₁ w₂ : Wire n} (hGet : c[k]? = some (.and w₁ w₂))
    (hw₁ : w₁.WellFormedAt k) (hw₂ : w₂.WellFormedAt k) :
    evalGateIdx c x k = (evalWire c x w₁ && evalWire c x w₂) := by
  rw [evalGateIdx, hGet]
  dsimp only
  rw [evalWireAux_eq_evalWire c x hw₁, evalWireAux_eq_evalWire c x hw₂]

private theorem evalGateIdx_or {n : ℕ} (c : BoolCircuit n) (x : Fin n → Bool) {k : ℕ}
    {w₁ w₂ : Wire n} (hGet : c[k]? = some (.or w₁ w₂))
    (hw₁ : w₁.WellFormedAt k) (hw₂ : w₂.WellFormedAt k) :
    evalGateIdx c x k = (evalWire c x w₁ || evalWire c x w₂) := by
  rw [evalGateIdx, hGet]
  dsimp only
  rw [evalWireAux_eq_evalWire c x hw₁, evalWireAux_eq_evalWire c x hw₂]

private theorem gateDepthIdx_not {n : ℕ} (c : BoolCircuit n) {k : ℕ}
    {w : Wire n} (hGet : c[k]? = some (.not w)) (hw : w.WellFormedAt k) :
    gateDepthIdx c k = wireDepth c w + 1 := by
  rw [gateDepthIdx, hGet]
  dsimp only
  rw [wireDepthAux_eq_wireDepth c hw]

private theorem gateDepthIdx_and {n : ℕ} (c : BoolCircuit n) {k : ℕ}
    {w₁ w₂ : Wire n} (hGet : c[k]? = some (.and w₁ w₂))
    (hw₁ : w₁.WellFormedAt k) (hw₂ : w₂.WellFormedAt k) :
    gateDepthIdx c k = max (wireDepth c w₁) (wireDepth c w₂) + 1 := by
  rw [gateDepthIdx, hGet]
  dsimp only
  rw [wireDepthAux_eq_wireDepth c hw₁, wireDepthAux_eq_wireDepth c hw₂]

private theorem gateDepthIdx_or {n : ℕ} (c : BoolCircuit n) {k : ℕ}
    {w₁ w₂ : Wire n} (hGet : c[k]? = some (.or w₁ w₂))
    (hw₁ : w₁.WellFormedAt k) (hw₂ : w₂.WellFormedAt k) :
    gateDepthIdx c k = max (wireDepth c w₁) (wireDepth c w₂) + 1 := by
  rw [gateDepthIdx, hGet]
  dsimp only
  rw [wireDepthAux_eq_wireDepth c hw₁, wireDepthAux_eq_wireDepth c hw₂]

/-- Appending new gates to the end of a straight-line circuit preserves all earlier gate values. -/
theorem evalGateIdx_append_left {n : ℕ} (c₁ c₂ : BoolCircuit n) (x : Fin n → Bool) :
    ∀ k, k < c₁.length → evalGateIdx (c₁ ++ c₂) x k = evalGateIdx c₁ x k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hGet : (c₁ ++ c₂)[k]? = c₁[k]? := List.getElem?_append_left hk
    have hWire : ∀ w : Wire n,
        evalWireAux x k (fun j _ => evalGateIdx (c₁ ++ c₂) x j) w =
        evalWireAux x k (fun j _ => evalGateIdx c₁ x j) w := by
      intro w
      cases w with
      | input _ => rfl
      | gate j =>
        simp only [evalWireAux]
        split_ifs with hjk
        · exact ih j hjk (Nat.lt_trans hjk hk)
        · rfl
    rw [evalGateIdx, evalGateIdx, hGet]
    cases c₁[k]? with
    | none => rfl
    | some g =>
      cases g with
      | constF => rfl
      | not w => simp only [hWire w]
      | and w₁ w₂ => simp only [hWire w₁, hWire w₂]
      | or w₁ w₂ => simp only [hWire w₁, hWire w₂]

/-- Appending new gates preserves the value of any wire well-formed at `c₁.length`. -/
theorem evalWire_append_left {n : ℕ} (c₁ c₂ : BoolCircuit n) (x : Fin n → Bool)
    {w : Wire n} (hw : w.WellFormedAt c₁.length) :
    evalWire (c₁ ++ c₂) x w = evalWire c₁ x w := by
  cases w with
  | input _ => rfl
  | gate j => exact evalGateIdx_append_left c₁ c₂ x j hw

/-- Appending new gates preserves all earlier gate depths. -/
theorem gateDepthIdx_append_left {n : ℕ} (c₁ c₂ : BoolCircuit n) :
    ∀ k, k < c₁.length → gateDepthIdx (c₁ ++ c₂) k = gateDepthIdx c₁ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hGet : (c₁ ++ c₂)[k]? = c₁[k]? := List.getElem?_append_left hk
    have hWire : ∀ w : Wire n,
        wireDepthAux k (fun j _ => gateDepthIdx (c₁ ++ c₂) j) w =
        wireDepthAux k (fun j _ => gateDepthIdx c₁ j) w := by
      intro w
      cases w with
      | input _ => rfl
      | gate j =>
        simp only [wireDepthAux]
        split_ifs with hjk
        · exact ih j hjk (Nat.lt_trans hjk hk)
        · rfl
    rw [gateDepthIdx, gateDepthIdx, hGet]
    cases c₁[k]? with
    | none => rfl
    | some g =>
      cases g with
      | constF => rfl
      | not w => simp only [hWire w]
      | and w₁ w₂ => simp only [hWire w₁, hWire w₂]
      | or w₁ w₂ => simp only [hWire w₁, hWire w₂]

/-- Appending new gates preserves the depth of any wire well-formed at `c₁.length`. -/
theorem wireDepth_append_left {n : ℕ} (c₁ c₂ : BoolCircuit n)
    {w : Wire n} (hw : w.WellFormedAt c₁.length) :
    wireDepth (c₁ ++ c₂) w = wireDepth c₁ w := by
  cases w with
  | input _ => rfl
  | gate j => exact gateDepthIdx_append_left c₁ c₂ j hw

/-- Explicit 4-gate `{AND, OR, NOT}` XOR gadget appended to circuit `c`:
computes `(w₁ ∨ w₂) ∧ ¬(w₁ ∧ w₂) = xor w₁ w₂` using 1 `OR`, 2 `AND`, and 1 `NOT` gate. -/
def appendXorGadget {n : ℕ} (c : BoolCircuit n) (w₁ w₂ : Wire n) : BoolCircuit n :=
  let k := c.length
  c ++ [
    Gate.or w₁ w₂,
    Gate.and w₁ w₂,
    Gate.not (Wire.gate (k + 1)),
    Gate.and (Wire.gate k) (Wire.gate (k + 2))
  ]

theorem appendXorGadget_length {n : ℕ} (c : BoolCircuit n) (w₁ w₂ : Wire n) :
    (appendXorGadget c w₁ w₂).length = c.length + 4 := by
  simp [appendXorGadget]

theorem appendXorGadget_wellFormed {n : ℕ} {c : BoolCircuit n} {w₁ w₂ : Wire n}
    (hc : c.WellFormed) (hw₁ : w₁.WellFormedAt c.length) (hw₂ : w₂.WellFormedAt c.length) :
    (appendXorGadget c w₁ w₂).WellFormed := by
  intro j hj
  unfold appendXorGadget at hj ⊢
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  by_cases hlt : j < c.length
  · rw [List.getElem_append_left hlt]
    exact hc j hlt
  · have hge : c.length ≤ j := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge]
    have hDiff : j - c.length = 0 ∨ j - c.length = 1 ∨ j - c.length = 2 ∨ j - c.length = 3 := by
      omega
    rcases hDiff with h0 | h1 | h2 | h3
    · have hjEq : j = c.length := by omega
      subst hjEq
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hw₁, hw₂⟩
    · have hjEq : j = c.length + 1 := by omega
      subst hjEq
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
      exact ⟨hw₁.mono (by omega), hw₂.mono (by omega)⟩
    · have hjEq : j = c.length + 2 := by omega
      subst hjEq
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
        Gate.WellFormedAt, Wire.WellFormedAt]
      omega
    · have hjEq : j = c.length + 3 := by omega
      subst hjEq
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
        Gate.WellFormedAt, Wire.WellFormedAt]
      omega

theorem evalCircuit_appendXorGadget {n : ℕ} (c : BoolCircuit n) (w₁ w₂ : Wire n)
    (x : Fin n → Bool) (hw₁ : w₁.WellFormedAt c.length) (hw₂ : w₂.WellFormedAt c.length) :
    evalCircuit (appendXorGadget c w₁ w₂) x = xor (evalWire c x w₁) (evalWire c x w₂) := by
  set k := c.length
  set gList : BoolCircuit n := [
    Gate.or w₁ w₂,
    Gate.and w₁ w₂,
    Gate.not (Wire.gate (k + 1)),
    Gate.and (Wire.gate k) (Wire.gate (k + 2))
  ]
  have hLen : (c ++ gList).length = k + 4 := by simp [gList, k]
  have hGet0 : (c ++ gList)[k]? = some (.or w₁ w₂) := by
    rw [List.getElem?_append_right (le_refl k)]
    simp [gList, k]
  have hGet1 : (c ++ gList)[k + 1]? = some (.and w₁ w₂) := by
    rw [List.getElem?_append_right (by omega)]
    simp [gList, k]
  have hGet2 : (c ++ gList)[k + 2]? = some (.not (.gate (k + 1))) := by
    rw [List.getElem?_append_right (by omega)]
    simp [gList, k]
  have hGet3 : (c ++ gList)[k + 3]? = some (.and (.gate k) (.gate (k + 2))) := by
    rw [List.getElem?_append_right (by omega)]
    simp [gList, k]
  have hW1 : evalWire (c ++ gList) x w₁ = evalWire c x w₁ := evalWire_append_left c gList x hw₁
  have hW2 : evalWire (c ++ gList) x w₂ = evalWire c x w₂ := evalWire_append_left c gList x hw₂
  have hV0 : evalGateIdx (c ++ gList) x k = (evalWire c x w₁ || evalWire c x w₂) := by
    rw [evalGateIdx_or (c ++ gList) x hGet0 hw₁ hw₂, hW1, hW2]
  have hV1 : evalGateIdx (c ++ gList) x (k + 1) = (evalWire c x w₁ && evalWire c x w₂) := by
    rw [evalGateIdx_and (c ++ gList) x hGet1 (hw₁.mono (by omega)) (hw₂.mono (by omega)),
      hW1, hW2]
  have hV2 : evalGateIdx (c ++ gList) x (k + 2) = !(evalWire c x w₁ && evalWire c x w₂) := by
    rw [evalGateIdx_not (c ++ gList) x hGet2 (by show k + 1 < k + 2; omega)]
    simp [evalWire, hV1]
  have hV3 : evalGateIdx (c ++ gList) x (k + 3) =
      ((evalWire c x w₁ || evalWire c x w₂) && !(evalWire c x w₁ && evalWire c x w₂)) := by
    rw [evalGateIdx_and (c ++ gList) x hGet3
      (by show k < k + 3; omega) (by show k + 2 < k + 3; omega)]
    simp [evalWire, hV0, hV2]
  show evalCircuit (c ++ gList) x = xor (evalWire c x w₁) (evalWire c x w₂)
  unfold evalCircuit
  rw [hLen]
  have hNe : k + 4 ≠ 0 := by omega
  have hSub : k + 4 - 1 = k + 3 := by omega
  rw [if_neg hNe, hSub, hV3]
  cases evalWire c x w₁ <;> cases evalWire c x w₂ <;> rfl

theorem circuitDepth_appendXorGadget {n : ℕ} (c : BoolCircuit n) (w₁ w₂ : Wire n)
    (hw₁ : w₁.WellFormedAt c.length) (hw₂ : w₂.WellFormedAt c.length) :
    circuitDepth (appendXorGadget c w₁ w₂) = max (wireDepth c w₁) (wireDepth c w₂) + 3 := by
  set k := c.length
  set gList : BoolCircuit n := [
    Gate.or w₁ w₂,
    Gate.and w₁ w₂,
    Gate.not (Wire.gate (k + 1)),
    Gate.and (Wire.gate k) (Wire.gate (k + 2))
  ]
  have hLen : (c ++ gList).length = k + 4 := by simp [gList, k]
  have hGet0 : (c ++ gList)[k]? = some (.or w₁ w₂) := by
    rw [List.getElem?_append_right (le_refl k)]; simp [gList, k]
  have hGet1 : (c ++ gList)[k + 1]? = some (.and w₁ w₂) := by
    rw [List.getElem?_append_right (by omega)]; simp [gList, k]
  have hGet2 : (c ++ gList)[k + 2]? = some (.not (.gate (k + 1))) := by
    rw [List.getElem?_append_right (by omega)]; simp [gList, k]
  have hGet3 : (c ++ gList)[k + 3]? = some (.and (.gate k) (.gate (k + 2))) := by
    rw [List.getElem?_append_right (by omega)]; simp [gList, k]
  have hD1 : wireDepth (c ++ gList) w₁ = wireDepth c w₁ := wireDepth_append_left c gList hw₁
  have hD2 : wireDepth (c ++ gList) w₂ = wireDepth c w₂ := wireDepth_append_left c gList hw₂
  have h0 : gateDepthIdx (c ++ gList) k = max (wireDepth c w₁) (wireDepth c w₂) + 1 := by
    rw [gateDepthIdx_or (c ++ gList) hGet0 hw₁ hw₂, hD1, hD2]
  have h1 : gateDepthIdx (c ++ gList) (k + 1) = max (wireDepth c w₁) (wireDepth c w₂) + 1 := by
    rw [gateDepthIdx_and (c ++ gList) hGet1 (hw₁.mono (by omega)) (hw₂.mono (by omega)), hD1, hD2]
  have h2 : gateDepthIdx (c ++ gList) (k + 2) = max (wireDepth c w₁) (wireDepth c w₂) + 2 := by
    rw [gateDepthIdx_not (c ++ gList) hGet2 (by show k + 1 < k + 2; omega)]
    simp [wireDepth, h1]
  have h3 : gateDepthIdx (c ++ gList) (k + 3) = max (wireDepth c w₁) (wireDepth c w₂) + 3 := by
    rw [gateDepthIdx_and (c ++ gList) hGet3
      (by show k < k + 3; omega) (by show k + 2 < k + 3; omega)]
    simp [wireDepth, h0, h2]
  show circuitDepth (c ++ gList) = max (wireDepth c w₁) (wireDepth c w₂) + 3
  unfold circuitDepth
  rw [hLen]
  have hNe : k + 4 ≠ 0 := by omega
  have hSub : k + 4 - 1 = k + 3 := by omega
  rw [if_neg hNe, hSub, h3]

/-- Explicit straight-line `{AND, OR, NOT}` circuit computing the parity of the first `m`
coordinates (`1 ≤ m ≤ n`), built by chaining `m - 1` 4-gate XOR gadgets from gate `0`. -/
def parityCircuitPrefix (n : ℕ) : (m : ℕ) → m ≤ n → BoolCircuit n
  | 0, _ => [Gate.constF]
  | 1, hm => [Gate.and (Wire.input ⟨0, hm⟩) (Wire.input ⟨0, hm⟩)]
  | m + 2, hm =>
      let prev := parityCircuitPrefix n (m + 1) (by omega)
      appendXorGadget prev (Wire.gate (prev.length - 1)) (Wire.input ⟨m + 1, hm⟩)

/-- Explicit straight-line `{AND, OR, NOT}` circuit for `n`-bit parity. -/
def parityCircuit (n : ℕ) : BoolCircuit n :=
  parityCircuitPrefix n n (le_refl n)

private theorem parityCircuitPrefix_spec (n : ℕ) :
    ∀ m (hm : m ≤ n), 1 ≤ m →
      let c := parityCircuitPrefix n m hm
      c.WellFormed ∧
      circuitSize c = 4 * m - 3 ∧
      circuitDepth c = 3 * m - 2 ∧
      ∀ x : Fin n → Bool,
        evalCircuit c x = ((List.finRange n).take m).foldl (fun acc i => xor acc (x i)) false := by
  intro m
  induction m with
  | zero =>
    intro _ h1
    omega
  | succ m ih =>
    intro hm _
    cases m with
    | zero =>
      dsimp only [parityCircuitPrefix]
      refine ⟨?_, rfl, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact ⟨trivial, trivial⟩
      · simp [circuitDepth, gateDepthIdx, wireDepthAux]
      · intro x
        have hEval : evalCircuit [Gate.and (Wire.input ⟨0, hm⟩) (Wire.input ⟨0, hm⟩)] x =
            x ⟨0, hm⟩ := by
          simp [evalCircuit, evalGateIdx, evalWireAux]
        rw [hEval]
        have hTake : (List.finRange n).take 1 = [⟨0, hm⟩] := by
          have h0 : 0 < (List.finRange n).length := by simp; omega
          rw [List.take_succ_eq_append_getElem h0]
          simp
        rw [hTake]
        simp
    | succ k =>
      have hPrevSpec := ih (by omega) (by omega)
      set prev := parityCircuitPrefix n (k + 1) (by omega)
      obtain ⟨hPrevWF, hPrevSize, hPrevDepth, hPrevEval⟩ := hPrevSpec
      have hPrevPos : 0 < prev.length := by
        unfold circuitSize at hPrevSize
        omega
      have hW1 : (Wire.gate (prev.length - 1) : Wire n).WellFormedAt prev.length := by
        show prev.length - 1 < prev.length
        omega
      have hW2 : (Wire.input ⟨k + 1, hm⟩ : Wire n).WellFormedAt prev.length := trivial
      dsimp only [parityCircuitPrefix]
      refine ⟨appendXorGadget_wellFormed hPrevWF hW1 hW2, ?_, ?_, ?_⟩
      · unfold circuitSize at hPrevSize ⊢
        rw [appendXorGadget_length, hPrevSize]
        omega
      · rw [circuitDepth_appendXorGadget prev _ _ hW1 hW2]
        have hD1 : wireDepth prev (Wire.gate (prev.length - 1)) = circuitDepth prev := by
          unfold circuitDepth wireDepth
          have hNe : prev.length ≠ 0 := by omega
          rw [if_neg hNe]
        have hD2 : wireDepth prev (Wire.input ⟨k + 1, hm⟩) = 0 := rfl
        rw [hD1, hD2, Nat.max_zero, hPrevDepth]
        omega
      · intro x
        rw [evalCircuit_appendXorGadget prev _ _ x hW1 hW2]
        have hE1 : evalWire prev x (Wire.gate (prev.length - 1)) = evalCircuit prev x := by
          unfold evalCircuit evalWire
          have hNe : prev.length ≠ 0 := by omega
          rw [if_neg hNe]
        have hE2 : evalWire prev x (Wire.input ⟨k + 1, hm⟩) = x ⟨k + 1, hm⟩ := rfl
        rw [hE1, hE2, hPrevEval x]
        have hLt : k + 1 < (List.finRange n).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hLt, List.foldl_append]
        simp

/-- **Linear-Size Layered `{AND, OR, NOT}` Circuit for Parity (`linearCircuitComputesParity`):**
for every `n ≥ 1`, `parityCircuit n` is an acyclic `{AND, OR, NOT}` circuit of exact gate count
`4 * n - 3` (hence `≤ 4 * n`) and exact depth `3 * n - 2` (hence `≤ 3 * n`) that computes
`parityBool n x` on every input `x : Fin n → Bool`. -/
theorem linearCircuitComputesParity {n : ℕ} (hn : 1 ≤ n) :
    (parityCircuit n).WellFormed ∧
    circuitSize (parityCircuit n) = 4 * n - 3 ∧
    circuitSize (parityCircuit n) ≤ 4 * n ∧
    circuitDepth (parityCircuit n) = 3 * n - 2 ∧
    circuitDepth (parityCircuit n) ≤ 3 * n ∧
    ∀ x : Fin n → Bool, evalCircuit (parityCircuit n) x = parityBool n x := by
  obtain ⟨hWF, hSize, hDepth, hEval⟩ := parityCircuitPrefix_spec n n (le_refl n) hn
  have hSize' : circuitSize (parityCircuit n) = 4 * n - 3 := hSize
  have hDepth' : circuitDepth (parityCircuit n) = 3 * n - 2 := hDepth
  refine ⟨hWF, hSize', by omega, hDepth', by omega, fun x => ?_⟩
  have hTakeAll : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le]
    simp
  simpa [parityCircuit, parityBool, hTakeAll] using hEval x

/-- The constant-horizon readout induced by a fixed DNF `d` on inputs `Fin n → Bool`. -/
def dnfReadout {n : ℕ} (d : DNF n) : ℕ → (Fin n → Bool) → Bool :=
  fun _ x => evalDNF d x

/-- **Sub-Exponential DNF Blindness and Exact `FiniteLog.PrefixSplit`
(`shallowDnfParityPrefixSplit`):**
for every `n ≥ 1`:
1. for every size cap `B < 2 ^ (n - 1)`, no DNF of size `≤ B` computes `parityBool n`;
2. for every fixed DNF `d` with `d.length < 2 ^ (n - 1)` that is sound on even-parity inputs
   (never raises a false positive on `parityBool n x = false`), there exists an odd-parity input
   `x*` missed by `d` (`parityBool n x* = true` and `evalDNF d x* = false`);
3. consequently, at every horizon `T`, `dnfReadout d` exhibits a `FiniteLog.PrefixSplit` between
   the all-`false` even-parity input and `x*`, refuting every `FiniteLog.ExactPrefixCert` and
   forcing every `FiniteLog.SoundAlarm` to stay silent on `x*`. -/
theorem shallowDnfParityPrefixSplit {n : ℕ} (hn : 1 ≤ n) :
    (∀ B < 2 ^ (n - 1), ∀ d : DNF n, d.length ≤ B →
      ¬ (∀ x : Fin n → Bool, evalDNF d x = parityBool n x)) ∧
    (∀ d : DNF n, d.length < 2 ^ (n - 1) →
      (∀ x : Fin n → Bool, parityBool n x = false → evalDNF d x = false) →
      ∃ xStar : Fin n → Bool,
        parityBool n xStar = true ∧
        evalDNF d xStar = false ∧
        ∀ T : ℕ,
          let Safe : (Fin n → Bool) → Prop := fun x => parityBool n x = false
          PrefixSplit (dnfReadout d) (fun _ => True) Safe T ∧
          ¬ ExactPrefixCert (dnfReadout d) (fun _ => True) Safe T ∧
          (∀ alarm : Bool → Bool,
            SoundAlarm (dnfReadout d) (fun _ => True) Safe T alarm →
            alarm (dnfReadout d T xStar) = false)) := by
  refine ⟨?_, ?_⟩
  · intro B hB d hd hComp
    have hLb := parityDnfSizeLowerBound hn d hComp
    omega
  · intro d hSmall hNoFP
    have hSoundDNF : ∀ x : Fin n → Bool, evalDNF d x = true → parityBool n x = true := by
      intro x hx
      cases hp : parityBool n x with
      | true => rfl
      | false =>
        have hFalse := hNoFP x hp
        rw [hx] at hFalse
        cases hFalse
    have hSoundTerms : ∀ t ∈ d, ∀ y : Fin n → Bool,
        evalTerm t y = true → parityBool n y = true := by
      intro t ht y hty
      exact hSoundDNF y ((evalDNF_eq_true_iff d y).mpr ⟨t, ht, hty⟩)
    let A := Finset.univ.filter (fun x : Fin n → Bool => evalDNF d x = true)
    let B := Finset.univ.filter (fun x : Fin n → Bool => parityBool n x = true)
    have hCardLt : A.card < B.card := by
      have hA : A.card ≤ d.length := soundDnfCoveredCardLe d hSoundTerms
      have hB : B.card = 2 ^ (n - 1) := parityBool_true_card hn
      omega
    have hExists : ∃ xStar ∈ B, xStar ∉ A := by
      by_contra hNone
      push Not at hNone
      have hSub : B ⊆ A := fun x hx => hNone x hx
      exact Nat.not_lt.mpr (Finset.card_le_card hSub) hCardLt
    obtain ⟨xStar, hxB, hxNotA⟩ := hExists
    have hxPar : parityBool n xStar = true := by
      simpa [B] using hxB
    have hxDnfFalse : evalDNF d xStar = false := by
      have hNeTrue : evalDNF d xStar ≠ true := by
        intro hEq
        exact hxNotA (by simp [A, hEq])
      cases hd : evalDNF d xStar with
      | false => rfl
      | true => exact absurd hd hNeTrue
    refine ⟨xStar, hxPar, hxDnfFalse, fun T => ?_⟩
    intro Safe
    let xZero : Fin n → Bool := fun _ => false
    have hZeroSafe : Safe xZero := parityBool_allFalse n
    have hZeroDnf : evalDNF d xZero = false := hNoFP xZero hZeroSafe
    have hAgree : dnfReadout d T xZero = dnfReadout d T xStar := by
      simp [dnfReadout, hZeroDnf, hxDnfFalse]
    have hStarUnsafe : ¬ Safe xStar := by
      simp [Safe, hxPar]
    have hSplit : PrefixSplit (dnfReadout d) (fun _ => True) Safe T :=
      ⟨xZero, xStar, trivial, trivial, hAgree, hZeroSafe, hStarUnsafe⟩
    refine ⟨hSplit, splitRefutesExactCert hSplit, fun alarm hSoundAlarm => ?_⟩
    exact soundAlarmPassesMate (prefixOf := dnfReadout d) (D := fun _ => True) (Safe := Safe)
      trivial hZeroSafe hAgree alarm hSoundAlarm

/-- Strict exponential dominance `4 * n < 2 ^ (n - 1)` for all `n ≥ 6`. -/
theorem fourMulLtTwoPowPred {n : ℕ} (hn : 6 ≤ n) : 4 * n < 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 5
    · subst hk; decide
    · have hk6 : 6 ≤ k := by omega
      have hPrev := ih hk6
      have hPowGe : 4 ≤ 2 ^ (k - 1) := by omega
      have hStep : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        have hkEq : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hkEq, pow_succ]
        omega
      simpa [Nat.succ_sub_one, hStep] using (by omega : 4 * (k + 1) < 2 ^ (k - 1) + 2 ^ (k - 1))

/-- **Exponential Depth-2 vs. Linear Layered Circuit Separation
(`exponentialDepth2VsLinearCircuitSeparation`):**
for every `n ≥ 1`:
1. every depth-2 DNF and every depth-2 CNF computing `parityBool n` requires size `≥ 2 ^ (n - 1)`;
2. the explicit acyclic `{AND, OR, NOT}` circuit `parityCircuit n` computes `parityBool n` in
   linear size `4 * n - 3 ≤ 4 * n` and linear depth `3 * n - 2 ≤ 3 * n`;
3. for every `n ≥ 6`, `parityCircuit n` is strictly smaller than every depth-2 DNF or CNF
   computing `parityBool n` (`circuitSize (parityCircuit n) < 2 ^ (n - 1)`). -/
theorem exponentialDepth2VsLinearCircuitSeparation {n : ℕ} (hn : 1 ≤ n) :
    (∀ d : DNF n, (∀ x, evalDNF d x = parityBool n x) → 2 ^ (n - 1) ≤ d.length) ∧
    (∀ f : CNF n, (∀ x, evalCNF f x = parityBool n x) → 2 ^ (n - 1) ≤ f.length) ∧
    (∃ c : BoolCircuit n,
      c.WellFormed ∧
      circuitSize c ≤ 4 * n ∧
      circuitDepth c ≤ 3 * n ∧
      (∀ x, evalCircuit c x = parityBool n x) ∧
      (6 ≤ n → circuitSize c < 2 ^ (n - 1))) := by
  obtain ⟨hWF, _, hSizeLe, _, hDepthLe, hEval⟩ := linearCircuitComputesParity hn
  refine ⟨fun d hComp => parityDnfSizeLowerBound hn d hComp,
    fun f hComp => parityCnfSizeLowerBound hn f hComp,
    ⟨parityCircuit n, hWF, hSizeLe, hDepthLe, hEval, fun hn6 => ?_⟩⟩
  exact Nat.lt_of_le_of_lt hSizeLe (fourMulLtTwoPowPred hn6)

/-! ## 4. Concrete `独 ⊭`: Circuit Depth Tradeoff Does Not Entail Architectural Stance -/

/-- Concrete descriptive `4`-bit parity circuit-separation law on an `{AND, OR, NOT}` circuit `c`:
`c` is well-formed, computes `parityBool 4` within linear size `≤ 4 * 4` and linear depth
`≤ 3 * 4`, while every depth-2 DNF computing `parityBool 4` requires at least `8 = 2 ^ (4 - 1)`
terms. -/
def ParityCircuitSeparationLaw4 (c : BoolCircuit 4) : Prop :=
  c.WellFormed ∧
  circuitSize c ≤ 4 * 4 ∧
  circuitDepth c ≤ 3 * 4 ∧
  (∀ x : Fin 4 → Bool, evalCircuit c x = parityBool 4 x) ∧
  (∀ d : DNF 4, (∀ x : Fin 4 → Bool, evalDNF d x = parityBool 4 x) → 8 ≤ d.length)

/-- The explicit linear circuit `parityCircuit 4` inhabits `ParityCircuitSeparationLaw4`. -/
theorem parityCircuit4InhabitsSeparationLaw :
    ParityCircuitSeparationLaw4 (parityCircuit 4) := by
  obtain ⟨hWF, _, hSizeLe, _, hDepthLe, hEval⟩ := linearCircuitComputesParity (n := 4) (by decide)
  refine ⟨hWF, hSizeLe, hDepthLe, hEval, fun d hComp => ?_⟩
  simpa using parityDnfSizeLowerBound (n := 4) (by decide) d hComp

/-- **Concrete `独 ⊭` (`circuitDepthTradeoffParamIndep`):**
the concrete descriptive `4`-bit parity circuit-separation law `ParityCircuitSeparationLaw4`
(inhabited by `parityCircuit 4`) is `Boundaries.ParamIndep` of any architectural value stance
`v : Bool` (`true` = favor flat-width depth-2 circuits, `false` = favor deep-layered circuits):
it entails neither `v = true` nor `v = false`, and no stance-independent certificate built from
it can be both sound and complete for either stance. -/
theorem circuitDepthTradeoffParamIndep :
    let law : BoolCircuit 4 → Bool → Prop :=
      fun c _ => ParityCircuitSeparationLaw4 c
    let witness : BoolCircuit 4 := parityCircuit 4
    ParamIndep law ∧
    ParityCircuitSeparationLaw4 witness ∧
    ¬ (∀ c v, law c v → v = true) ∧
    ¬ (∀ c v, law c v → v = false) ∧
    ¬ ((∀ q : BoolCircuit 4 × Bool, q.2 = true → law q.1 q.2) ∧
       (∀ q : BoolCircuit 4 × Bool, law q.1 q.2 → q.2 = true)) ∧
    ¬ ((∀ q : BoolCircuit 4 × Bool, q.2 = false → law q.1 q.2) ∧
       (∀ q : BoolCircuit 4 × Bool, law q.1 q.2 → q.2 = false)) := by
  intro law witness
  have hInd : ParamIndep law := paramIndepOfDynamics ParityCircuitSeparationLaw4
  have hWit : ParityCircuitSeparationLaw4 witness := parityCircuit4InhabitsSeparationLaw
  have hNoTrue : ¬ (∀ c v, law c v → v = true) :=
    hInd.cannotEntail (Target := fun v : Bool => v = true)
      (d := witness) (v := true) hWit (v₀ := false) (by decide)
  have hNoFalse : ¬ (∀ c v, law c v → v = false) :=
    hInd.cannotEntail (Target := fun v : Bool => v = false)
      (d := witness) (v := false) hWit (v₀ := true) (by decide)
  have hCertTrue :=
    (paramIndepRefutesClosedCert hInd (Target := fun v : Bool => v = true)
      (d := witness) (v := true) (v₀ := false) rfl (by decide)).2.2
  have hCertFalse :=
    (paramIndepRefutesClosedCert hInd (Target := fun v : Bool => v = false)
      (d := witness) (v := false) (v₀ := true) rfl (by decide)).2.2
  exact ⟨hInd, hWit, hNoTrue, hNoFalse, hCertTrue, hCertFalse⟩

end Dao.Learning.Neural.DepthCircuitSeparation
