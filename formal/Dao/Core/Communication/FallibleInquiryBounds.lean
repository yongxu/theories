import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Communication.Differences

set_option autoImplicit false
set_option genInjectivity false

/-!
# Quantitative Fallible-Inquiry & Timed-Reach Bounds

**Main theorem.** `coverageLeErrorsAddTimedReach`: over any finite weighted scenario table, committed answer weight is bounded by paired false-positive weight plus paired false-negative weight plus the weight of scenarios where an initial difference can causally reach the observed interface `C` before the deadline `time x`.

Also provides:
1. `fallibleInquiryBound`, `coverageLeErrorsAddReach`, `distributionalCoverageBound`,
   `likelihoodAttainsOverlap`, and `adaptiveBlindnessBound`.
2. `unreachedInTimeCoverageEqErrors`: when no paired scenario is causally reached by its deadline,
   committed coverage equals paired error weight exactly (no decidability required).
3. `timedReachSplitPassesBad`: connects pre-deadline causal reach to `FiniteLog.splitPassesBad`.
4. `abstentionIsNotDiscrimination` and concrete non-vacuous witnesses (`sharpFallibleWitness`,
   `delayedChannelWitness`).

**Assumes.**
- A finite list `xs : List X` with `Nat` weights `weight : X → Nat`. For a probabilistic reading,
  the weights must reflect the actual governing laws; a finite sample alone does not certify them.
- Paired scenarios are a mathematical coupling, not independent ontological substances.
- For timed-reach bounds: `Differences.Follows P see src Touched`, courses `Runs P` through the
  deadline `time x`, a reader/policy factoring through `Alike see C`, and an explicit decidability
  witness for `CausalReachedBy` in `coverageLeErrorsAddTimedReach` (`unreachedInTimeCoverageEqErrors`
  requires no decidability).

**Does not show.**
- That causal reach guarantees detection or use of a signal (a constant reader ignores every signal).
- Origin of the weights, the coupling, the observation interface `C`, or the deadline `time`.
- Any probabilistic claim beyond finite weighted `Nat` law tables, or any normative premise.

Constructive port of archived ScientificInquiryNecessity, Becoming.TimedResponse, and the
quantitative bound core of Becoming.FallibleInquiry (tag `archive/v1-final`) directly onto
`Dao.Core.Kernel.{Arithmetic,Unfolding,Observation,FiniteLog}` and
`Dao.Core.Communication.Differences`.
-/

namespace Dao.Core.Communication.FallibleInquiryBounds

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Communication.Differences

universe u v w x

/-! ## 1. Finite Weighted Tally, Commitment, Error & Separation -/

/-- Weighted sum over a finite scenario table `xs`. -/
def tally {X : Type u} (weight : X → Nat) (value : X → Nat) : List X → Nat
  | [] => 0
  | a :: xs => weight a * value a + tally weight value xs

/-- Commitment indicator: `0` on abstention (`none`), `1` on a committed answer (`some _`). -/
def committed : Option Bool → Nat
  | none => 0
  | some _ => 1

/-- Error indicator relative to `truth`: `0` on abstention or match, `1` on mismatch. -/
def errorIndicator (truth : Bool) : Option Bool → Nat
  | none => 0
  | some b => if b = truth then 0 else 1

/-- Evidence separation indicator: `0` when equal, `1` when distinct. -/
def apart {E : Type u} [DecidableEq E] (a b : E) : Nat :=
  if a = b then 0 else 1

theorem tallyCongrOn {X : Type u} {w f g : X → Nat} :
    ∀ {xs : List X}, (∀ x, x ∈ xs → f x = g x) → tally w f xs = tally w g xs
  | [], _ => rfl
  | a :: xs, h =>
    addCongr (congrArg (w a * ·) (h a (.head xs)))
      (tallyCongrOn fun y hy => h y (.tail a hy))

theorem tallyAdd {X : Type u} (xs : List X) (w f g : X → Nat) :
    tally w (fun x => f x + g x) xs = tally w f xs + tally w g xs :=
  match xs with
  | [] => rfl
  | a :: rest =>
    calc w a * (f a + g a) + tally w (fun x => f x + g x) rest
        = (w a * f a + w a * g a) + (tally w f rest + tally w g rest) :=
          addCongr (Nat.mul_add (w a) (f a) (g a)) (tallyAdd rest w f g)
      _ = (w a * f a + tally w f rest) + (w a * g a + tally w g rest) :=
          Nat.add_add_add_comm (w a * f a) (w a * g a) (tally w f rest) (tally w g rest)

theorem tallyMono {X : Type u} (xs : List X) (w f g : X → Nat)
    (h : ∀ x, x ∈ xs → f x ≤ g x) : tally w f xs ≤ tally w g xs :=
  match xs with
  | [] => Nat.le_refl 0
  | a :: rest =>
    Nat.add_le_add (Nat.mul_le_mul_left (w a) (h a (.head rest)))
      (tallyMono rest w f g fun y hy => h y (.tail a hy))

theorem tallyAsUnitWeight {X : Type u} (xs : List X) (w f : X → Nat) :
    tally w f xs = tally (fun _ => 1) (fun x => w x * f x) xs :=
  match xs with
  | [] => rfl
  | a :: rest =>
    addCongr (Nat.one_mul (w a * f a)).symm (tallyAsUnitWeight rest w f)

private theorem committedLeOne : ∀ o : Option Bool, committed o ≤ 1
  | none => Nat.zero_le 1
  | some _ => Nat.le_refl 1

private theorem committedEqErrorSum : ∀ o : Option Bool,
    committed o = errorIndicator false o + errorIndicator true o
  | none => rfl
  | some false => rfl
  | some true => rfl

/-- **Abstention is not discrimination (`0` axioms):**
abstaining everywhere yields `0` committed coverage and `0` errors on every scenario list,
separating abstention, coverage, and false answers. -/
theorem abstentionIsNotDiscrimination {X : Type u} (xs : List X) (w : X → Nat) :
    tally w (fun _ => committed none) xs = 0 ∧
    tally w (fun _ => errorIndicator false none + errorIndicator true none) xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    refine ⟨?_, ?_⟩
    · show w a * 0 + tally w (fun _ => committed none) rest = 0
      rw [Nat.mul_zero, Nat.zero_add, ih.1]
    · show w a * 0 + tally w (fun _ => errorIndicator false none + errorIndicator true none) rest = 0
      rw [Nat.mul_zero, Nat.zero_add, ih.2]

/-- Pointwise commitment-error-separation inequality (no `propext`, no `omega`). -/
theorem pointwiseCoverageBound {E : Type u} [DecidableEq E]
    (read : E → Option Bool) (a b : E) :
    committed (read a) ≤ errorIndicator false (read a) + errorIndicator true (read b) + apart a b :=
  match decEq a b with
  | isTrue hEq => by
    subst hEq
    unfold apart
    rw [itePos' rfl, Nat.add_zero]
    exact Nat.le_of_eq (committedEqErrorSum (read a))
  | isFalse hNe => by
    unfold apart
    rw [iteNeg' hNe]
    exact Nat.le_trans (committedLeOne (read a)) (Nat.le_add_left 1 _)

/-- **Fallible Inquiry Bound (`0` axioms):**
weighted committed coverage is at most paired false-positive weight plus paired false-negative
weight plus evidence separation weight. Shared randomization `x` is permitted. -/
theorem fallibleInquiryBound {X : Type u} {E : Type v} [DecidableEq E]
    (xs : List X) (w : X → Nat) (e0 e1 : X → E) (read : X → E → Option Bool) :
    tally w (fun x => committed (read x (e0 x))) xs ≤
      tally w (fun x => errorIndicator false (read x (e0 x))) xs +
      tally w (fun x => errorIndicator true (read x (e1 x))) xs +
      tally w (fun x => apart (e0 x) (e1 x)) xs := by
  have h := tallyMono xs w
    (fun x => committed (read x (e0 x)))
    (fun x => errorIndicator false (read x (e0 x)) + errorIndicator true (read x (e1 x)) +
      apart (e0 x) (e1 x))
    (fun x _ => pointwiseCoverageBound (read x) (e0 x) (e1 x))
  rw [tallyAdd, tallyAdd] at h
  exact h

theorem errorBudgetsRequireDifference {X : Type u} {E : Type v} [DecidableEq E]
    (xs : List X) (w : X → Nat) (e0 e1 : X → E) (read : X → E → Option Bool)
    (coverage b0 b1 : Nat)
    (hc : coverage ≤ tally w (fun x => committed (read x (e0 x))) xs)
    (h0 : tally w (fun x => errorIndicator false (read x (e0 x))) xs ≤ b0)
    (h1 : tally w (fun x => errorIndicator true (read x (e1 x))) xs ≤ b1) :
    coverage ≤ b0 + b1 + tally w (fun x => apart (e0 x) (e1 x)) xs :=
  Nat.le_trans hc
    (Nat.le_trans (fallibleInquiryBound xs w e0 e1 read)
      (Nat.add_le_add_right (Nat.add_le_add h0 h1) _))

/-- Without any difference, committed coverage equals the sum of paired errors (no `funext`). -/
theorem blindCoverageBound {X : Type u} (xs : List X) (w : X → Nat)
    (answer : X → Option Bool) :
    tally w (fun x => committed (answer x)) xs =
      tally w (fun x => errorIndicator false (answer x)) xs +
      tally w (fun x => errorIndicator true (answer x)) xs :=
  (tallyCongrOn (fun x _ => committedEqErrorSum (answer x))).trans
    (tallyAdd xs w (fun x => errorIndicator false (answer x))
      (fun x => errorIndicator true (answer x)))

/-- Common post-processing cannot increase evidence separation weight. -/
theorem commonProcessingCannotAddDifference {X : Type u} {E : Type v} {F : Type w}
    [DecidableEq E] [DecidableEq F] (xs : List X) (w : X → Nat)
    (e0 e1 : X → E) (process : X → E → F) :
    tally w (fun x => apart (process x (e0 x)) (process x (e1 x))) xs ≤
      tally w (fun x => apart (e0 x) (e1 x)) xs :=
  tallyMono xs w _ _ fun x _ =>
    match decEq (e0 x) (e1 x) with
    | isTrue hEq => by
      unfold apart
      rw [hEq, itePos' rfl, itePos' rfl]
      exact Nat.le_refl 0
    | isFalse hNe => by
      unfold apart
      rw [iteNeg' hNe]
      match decEq (process x (e0 x)) (process x (e1 x)) with
      | isTrue hp => rw [itePos' hp]; exact Nat.zero_le 1
      | isFalse hp => rw [iteNeg' hp]; exact Nat.le_refl 1

/-- Direct marginal law-table bound (no `funext`, no `omega`). -/
theorem distributionalCoverageBound {E : Type u} (es : List E)
    (p0 p1 : E → Nat) (read : E → Option Bool) :
    tally p0 (fun e => committed (read e)) es ≤
      tally p0 (fun e => errorIndicator false (read e)) es +
      tally p1 (fun e => errorIndicator true (read e)) es +
      tally (fun _ => 1) (fun e => p0 e - p1 e) es := by
  rw [tallyAsUnitWeight es p0, tallyAsUnitWeight es p0, tallyAsUnitWeight es p1,
      ← tallyAdd, ← tallyAdd]
  exact tallyMono es (fun _ => 1) _ _ fun e _ =>
    match read e with
    | none => Nat.zero_le _
    | some false => by
      show p0 e * 1 ≤ p0 e * 0 + p1 e * 1 + (p0 e - p1 e)
      rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
      exact leAddSubSelfNat (p0 e) (p1 e)
    | some true => by
      show p0 e * 1 ≤ p0 e * 1 + p1 e * 0 + (p0 e - p1 e)
      rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_add_right (p0 e) (p0 e - p1 e)

def likelihoodRead {E : Type u} (p0 p1 : E → Nat) (e : E) : Option Bool :=
  some (decide (p0 e ≤ p1 e))

theorem likelihoodAttainsOverlap {E : Type u} (es : List E) (p0 p1 : E → Nat) :
    tally p0 (fun e => errorIndicator false (likelihoodRead p0 p1 e)) es +
    tally p1 (fun e => errorIndicator true (likelihoodRead p0 p1 e)) es =
      tally (fun _ => 1) (fun e => natMin (p0 e) (p1 e)) es := by
  rw [tallyAsUnitWeight es p0, tallyAsUnitWeight es p1, ← tallyAdd]
  refine tallyCongrOn fun e _ => ?_
  match Nat.decLe (p0 e) (p1 e) with
  | isTrue h =>
    unfold likelihoodRead errorIndicator
    rw [decide_eq_true h]
    dsimp only
    rw [iteNeg' (fun he => Bool.noConfusion he), itePos' rfl,
        Nat.mul_one, Nat.mul_zero, Nat.add_zero, natMinEqLeft h]
  | isFalse h =>
    have hl : p1 e ≤ p0 e := Nat.le_of_lt (Nat.gt_of_not_le h)
    unfold likelihoodRead errorIndicator
    rw [decide_eq_false h]
    dsimp only
    rw [itePos' rfl, iteNeg' (fun he => Bool.noConfusion he),
        Nat.mul_zero, Nat.mul_one, Nat.zero_add, natMinEqRight hl]

theorem overlapPlusExcess {E : Type u} (es : List E) (p0 p1 : E → Nat) :
    tally (fun _ => 1) (fun e => natMin (p0 e) (p1 e)) es +
    tally (fun _ => 1) (fun e => p0 e - p1 e) es = tally p0 (fun _ => 1) es := by
  rw [← tallyAdd, tallyAsUnitWeight es p0]
  refine tallyCongrOn fun e _ => ?_
  match Nat.decLe (p0 e) (p1 e) with
  | isTrue h =>
    rw [natMinEqLeft h, subEqZeroOfLe h, Nat.add_zero, Nat.mul_one]
  | isFalse h =>
    have hl : p1 e ≤ p0 e := Nat.le_of_lt (Nat.gt_of_not_le h)
    rw [natMinEqRight hl, addSubOfLe hl, Nat.mul_one]

/-- Iterated deterministic update along an input stream. -/
def run {S : Type u} {U : Type v} (step : S → U → S) : S → List U → S
  | s, [] => s
  | s, z :: zs => run step (step s z) zs

theorem runPreservesRelation {S : Type u} {T : Type v} {U : Type w}
    (left : S → U → S) (right : T → U → T) (R : S → T → Prop)
    (preserves : ∀ s t z, R s t → R (left s z) (right t z))
    (s : S) (t : T) (initial : R s t) : ∀ zs : List U, R (run left s zs) (run right t zs)
  | [] => initial
  | z :: zs => runPreservesRelation left right R preserves (left s z) (right t z)
      (preserves s t z initial) zs

theorem adaptiveBlindnessBound {X : Type u} {S : Type v} {T : Type w} {U : Type x}
    (xs : List X) (w : X → Nat) (noise : X → List U)
    (left : S → U → S) (right : T → U → T)
    (s : X → S) (t : X → T) (R : S → T → Prop)
    (initial : ∀ x, x ∈ xs → R (s x) (t x))
    (preserves : ∀ a b z, R a b → R (left a z) (right b z))
    (read0 : S → Option Bool) (read1 : T → Option Bool)
    (sameRead : ∀ a b, R a b → read0 a = read1 b) :
    tally w (fun x => committed (read0 (run left (s x) (noise x)))) xs =
      tally w (fun x => errorIndicator false (read0 (run left (s x) (noise x)))) xs +
      tally w (fun x => errorIndicator true (read1 (run right (t x) (noise x)))) xs := by
  have equal : ∀ x, x ∈ xs →
      read0 (run left (s x) (noise x)) = read1 (run right (t x) (noise x)) :=
    fun x hx => sameRead _ _ (runPreservesRelation left right R preserves _ _ (initial x hx) _)
  rw [blindCoverageBound xs w (fun x => read0 (run left (s x) (noise x)))]
  exact congrArg (tally w (fun x => errorIndicator false (read0 (run left (s x) (noise x)))) xs + ·)
    (tallyCongrOn fun x hx => congrArg (errorIndicator true) (equal x hx))

theorem excludesBlindRealization {X : Type u}
    (xs : List X) (w : X → Nat) (out0 out1 : X → Option Bool)
    (same : ∀ x, x ∈ xs → out0 x = out1 x) (c b0 b1 : Nat) (strict : b0 + b1 < c)
    (hc : c ≤ tally w (fun x => committed (out0 x)) xs)
    (h0 : tally w (fun x => errorIndicator false (out0 x)) xs ≤ b0)
    (h1 : tally w (fun x => errorIndicator true (out1 x)) xs ≤ b1) : False := by
  have hEq : tally w (fun x => errorIndicator true (out0 x)) xs =
      tally w (fun x => errorIndicator true (out1 x)) xs :=
    tallyCongrOn fun x hx => congrArg (errorIndicator true) (same x hx)
  have hLe : c ≤ b0 + b1 :=
    Nat.le_trans hc
      (Nat.le_trans
        (Nat.le_of_eq ((blindCoverageBound xs w out0).trans
          (congrArg (tally w (fun x => errorIndicator false (out0 x)) xs + ·) hEq)))
        (Nat.add_le_add h0 h1))
  exact Nat.not_lt_of_le hLe strict

theorem tenPercentErrorsRequireEightyDistinctions {X : Type u} {E : Type v}
    [DecidableEq E] (xs : List X) (w : X → Nat) (e0 e1 : X → E)
    (read : X → E → Option Bool)
    (hc : 100 ≤ tally w (fun x => committed (read x (e0 x))) xs)
    (h0 : tally w (fun x => errorIndicator false (read x (e0 x))) xs ≤ 10)
    (h1 : tally w (fun x => errorIndicator true (read x (e1 x))) xs ≤ 10) :
    80 ≤ tally w (fun x => apart (e0 x) (e1 x)) xs :=
  leOfAddLeAddLeft (k := 20)
    (errorBudgetsRequireDifference xs w e0 e1 read 100 10 10 hc h0 h1)

/-! ## 2. Structural-Reach Weighted Coverage-Error Inequality -/

/-- **Weighted Coverage ≤ Paired Errors + Structural Reach (`0` axioms):**
for any reach predicate `Reached : X → Prop` (with an explicit `Decidable` witness) such that
unreached paired scenarios yield identical readings (`hBlind`), committed coverage weight is at
most paired error weight plus the weight of reached scenarios. -/
theorem coverageLeErrorsAddReach {X : Type u} (xs : List X) (w : X → Nat)
    (read0 read1 : X → Option Bool) (Reached : X → Prop)
    [decReach : ∀ x, Decidable (Reached x)]
    (hBlind : ∀ x, x ∈ xs → ¬ Reached x → read0 x = read1 x) :
    tally w (fun x => committed (read0 x)) xs ≤
      tally w (fun x => errorIndicator false (read0 x)) xs +
      tally w (fun x => errorIndicator true (read1 x)) xs +
      tally w (fun x => if Reached x then 1 else 0) xs := by
  have h := tallyMono xs w
    (fun x => committed (read0 x))
    (fun x => errorIndicator false (read0 x) + errorIndicator true (read1 x) +
      if Reached x then 1 else 0)
    (fun x hx => match decReach x with
      | isTrue hR => by
        dsimp only
        rw [itePos' hR]
        exact Nat.le_trans (committedLeOne (read0 x)) (Nat.le_add_left 1 _)
      | isFalse hNR => by
        dsimp only
        rw [iteNeg' hNR, Nat.add_zero, ← hBlind x hx hNR]
        exact Nat.le_of_eq (committedEqErrorSum (read0 x)))
  rw [tallyAdd, tallyAdd] at h
  exact h

theorem errorBudgetsRequireReach {X : Type u} (xs : List X) (w : X → Nat)
    (read0 read1 : X → Option Bool) (Reached : X → Prop)
    [∀ x, Decidable (Reached x)]
    (hBlind : ∀ x, x ∈ xs → ¬ Reached x → read0 x = read1 x)
    (coverage b0 b1 : Nat)
    (hc : coverage ≤ tally w (fun x => committed (read0 x)) xs)
    (h0 : tally w (fun x => errorIndicator false (read0 x)) xs ≤ b0)
    (h1 : tally w (fun x => errorIndicator true (read1 x)) xs ≤ b1) :
    coverage ≤ b0 + b1 + tally w (fun x => if Reached x then 1 else 0) xs :=
  Nat.le_trans hc
    (Nat.le_trans (coverageLeErrorsAddReach xs w read0 read1 Reached hBlind)
      (Nat.add_le_add_right (Nat.add_le_add h0 h1) _))

/-- If no paired scenario in `xs` is reached, committed coverage equals paired error weight
exactly (zero decidability required). -/
theorem unreachedCoverageEqErrors {X : Type u} (xs : List X) (w : X → Nat)
    (read0 read1 : X → Option Bool) (Reached : X → Prop)
    (hBlind : ∀ x, x ∈ xs → ¬ Reached x → read0 x = read1 x)
    (hUnreached : ∀ x, x ∈ xs → ¬ Reached x) :
    tally w (fun x => committed (read0 x)) xs =
      tally w (fun x => errorIndicator false (read0 x)) xs +
      tally w (fun x => errorIndicator true (read1 x)) xs := by
  rw [blindCoverageBound xs w read0]
  exact congrArg (tally w (fun x => errorIndicator false (read0 x)) xs + ·)
    (tallyCongrOn fun x hx => congrArg (errorIndicator true) (hBlind x hx (hUnreached x hx)))

/-! ## 3. Pre-Deadline Timed Causal Reach (`Differences` + `FiniteLog` Bridge) -/

/-- Some initially differing place `j` has a causal path of length `k ≤ D` to an observed place
`c` satisfying `C`. -/
def CausalReachedBy {I : Type u} (src : I → List I) (C : I → Prop)
    (D : Nat) (diffInit : I → Prop) : Prop :=
  ∃ k j c, k ≤ D ∧ C c ∧ diffInit j ∧ Before src k j c

theorem notCausalReachedImpliesFar {I : Type u} {S : Type v} {V : I → Type w}
    {src : I → List I} {see : ∀ i, S → V i} {C : I → Prop} {D : Nat} {s₀ t₀ : S}
    (hNot : ¬ CausalReachedBy src C D (fun j => see j s₀ ≠ see j t₀))
    (dec : ∀ j, Decidable (see j s₀ = see j t₀)) :
    ∀ k j c, k ≤ D → C c → Before src k j c → see j s₀ = see j t₀ :=
  fun k j c hk hc hw =>
    match dec j with
    | isTrue hEq => hEq
    | isFalse hNe => False.elim (hNot ⟨k, j, c, hk, hc, hNe, hw⟩)

/-- **Pre-deadline blindness from `Differences.alikeUntilReached` (`0` axioms):**
if no initially differing place can reach any observed place in `C` within `D` steps, the two
courses remain `Alike see C` at every step `0..D`. -/
theorem alikeBeforeDeadline {I : Type u} {S : Type v} {A : Type x} {V : I → Type w}
    {P : Process S A} {see : ∀ i, S → V i} [∀ i, DecidableEq (V i)]
    {src : I → List I} {Touched : I → Prop}
    (link : Follows P see src Touched) {C : I → Prop} {D : Nat}
    {a b : Nat → A} {s t : Nat → S}
    (hs : Runs P a s D) (ht : Runs P b t D)
    (chooses : ∀ k, k < D → (∀ m, m ≤ k → Alike see C (s m) (t m)) → a k = b k)
    (hUnreached : ¬ CausalReachedBy src C D (fun j => see j (s 0) ≠ see j (t 0))) :
    ∀ k, k ≤ D → Alike see C (s k) (t k) :=
  alikeUntilReached link hs ht chooses
    (notCausalReachedImpliesFar hUnreached (fun j => decEq (see j (s 0)) (see j (t 0))))

/-- **Timed Reach Coverage-Error Bound (`0` axioms):**
weighted committed coverage is at most paired error weight plus the weight of scenarios where an
initial difference can causally reach the observed interface `C` by the scenario's deadline
`time x`. -/
theorem coverageLeErrorsAddTimedReach {X : Type u} {I : Type v} {S : Type w} {A : Type x}
    {V : I → Type} [∀ i, DecidableEq (V i)]
    (xs : List X) (weight : X → Nat)
    (proc : X → Process S A) (see : X → ∀ i, S → V i)
    (src : X → I → List I) (Touched : X → I → Prop)
    (obsC : X → I → Prop) (time : X → Nat)
    (act0 act1 : X → Nat → A) (run0 run1 : X → Nat → S)
    (read : X → (Nat → S) → Option Bool)
    [decReach : ∀ x, Decidable (CausalReachedBy (src x) (obsC x) (time x)
      (fun j => see x j (run0 x 0) ≠ see x j (run1 x 0)))]
    (link : ∀ x, x ∈ xs → Follows (proc x) (see x) (src x) (Touched x))
    (hs : ∀ x, x ∈ xs → Runs (proc x) (act0 x) (run0 x) (time x))
    (ht : ∀ x, x ∈ xs → Runs (proc x) (act1 x) (run1 x) (time x))
    (chooses : ∀ x, x ∈ xs → ∀ k, k < time x →
      (∀ m, m ≤ k → Alike (see x) (obsC x) (run0 x m) (run1 x m)) → act0 x k = act1 x k)
    (through : ∀ x, x ∈ xs →
      (∀ k, k ≤ time x → Alike (see x) (obsC x) (run0 x k) (run1 x k)) →
      read x (run0 x) = read x (run1 x)) :
    tally weight (fun x => committed (read x (run0 x))) xs ≤
      tally weight (fun x => errorIndicator false (read x (run0 x))) xs +
      tally weight (fun x => errorIndicator true (read x (run1 x))) xs +
      tally weight (fun x => if CausalReachedBy (src x) (obsC x) (time x)
        (fun j => see x j (run0 x 0) ≠ see x j (run1 x 0)) then 1 else 0) xs :=
  coverageLeErrorsAddReach xs weight (fun x => read x (run0 x)) (fun x => read x (run1 x))
    (fun x => CausalReachedBy (src x) (obsC x) (time x)
      (fun j => see x j (run0 x 0) ≠ see x j (run1 x 0)))
    (fun x hx hNot => through x hx
      (alikeBeforeDeadline (link x hx) (hs x hx) (ht x hx) (chooses x hx) hNot))

/-- **Unreached-in-Time Equality (`0` axioms, zero decidability required):**
if no paired scenario is causally reached before its deadline `time x`, weighted committed
coverage equals paired error weight identically. -/
theorem unreachedInTimeCoverageEqErrors {X : Type u} {I : Type v} {S : Type w} {A : Type x}
    {V : I → Type} [∀ i, DecidableEq (V i)]
    (xs : List X) (weight : X → Nat)
    (proc : X → Process S A) (see : X → ∀ i, S → V i)
    (src : X → I → List I) (Touched : X → I → Prop)
    (obsC : X → I → Prop) (time : X → Nat)
    (act0 act1 : X → Nat → A) (run0 run1 : X → Nat → S)
    (read : X → (Nat → S) → Option Bool)
    (link : ∀ x, x ∈ xs → Follows (proc x) (see x) (src x) (Touched x))
    (hs : ∀ x, x ∈ xs → Runs (proc x) (act0 x) (run0 x) (time x))
    (ht : ∀ x, x ∈ xs → Runs (proc x) (act1 x) (run1 x) (time x))
    (chooses : ∀ x, x ∈ xs → ∀ k, k < time x →
      (∀ m, m ≤ k → Alike (see x) (obsC x) (run0 x m) (run1 x m)) → act0 x k = act1 x k)
    (through : ∀ x, x ∈ xs →
      (∀ k, k ≤ time x → Alike (see x) (obsC x) (run0 x k) (run1 x k)) →
      read x (run0 x) = read x (run1 x))
    (hUnreached : ∀ x, x ∈ xs → ¬ CausalReachedBy (src x) (obsC x) (time x)
      (fun j => see x j (run0 x 0) ≠ see x j (run1 x 0))) :
    tally weight (fun x => committed (read x (run0 x))) xs =
      tally weight (fun x => errorIndicator false (read x (run0 x))) xs +
      tally weight (fun x => errorIndicator true (read x (run1 x))) xs :=
  unreachedCoverageEqErrors xs weight (fun x => read x (run0 x)) (fun x => read x (run1 x))
    (fun x => CausalReachedBy (src x) (obsC x) (time x)
      (fun j => see x j (run0 x 0) ≠ see x j (run1 x 0)))
    (fun x hx hNot => through x hx
      (alikeBeforeDeadline (link x hx) (hs x hx) (ht x hx) (chooses x hx) hNot))
    hUnreached

/-- Connection to `FiniteLog.splitPassesBad`: any sound prefix alarm stays silent on an unsafe
course before the initial difference can causally reach `C`. -/
theorem timedReachSplitPassesBad {I : Type u} {S : Type v} {A : Type x} {V : I → Type w}
    {Q : Type} {P : Process S A} {see : ∀ i, S → V i} [∀ i, DecidableEq (V i)]
    {src : I → List I} {Touched : I → Prop}
    (link : Follows P see src Touched) {C : I → Prop} {D : Nat}
    {a b : Nat → A} {s t : Nat → S}
    (hs : Runs P a s D) (ht : Runs P b t D)
    (chooses : ∀ k, k < D → (∀ m, m ≤ k → Alike see C (s m) (t m)) → a k = b k)
    (hUnreached : ¬ CausalReachedBy src C D (fun j => see j (s 0) ≠ see j (t 0)))
    {obs : S → Q} (reads : ∀ u v, Alike see C u v → obs u = obs v)
    {Adm Safe : (Nat → S) → Prop} (ds : Adm s) (dt : Adm t) (safe : Safe s) (bad : ¬ Safe t)
    (alarm : List Q → Bool)
    (hSound : SoundAlarm (fun T z => streamPrefix T fun k => obs (z k)) Adm Safe D alarm) :
    ∃ y, Adm y ∧ ¬ Safe y ∧ alarm (streamPrefix D fun k => obs (y k)) = false :=
  splitPassesBad
    (splitUntilReached link hs ht chooses
      (notCausalReachedImpliesFar hUnreached (fun j => decEq (see j (s 0)) (see j (t 0))))
      reads ds dt safe bad)
    alarm hSound

/-! ## 4. Concrete Non-Vacuous Witnesses (Zero `by decide`) -/

/-- Exact 5-case finite law table: four informative cases and one indistinguishable case. -/
def cases5 : List Nat := [0, 1, 2, 3, 4]
def evidence0 (_ : Nat) : Bool := false
def evidence1 (x : Nat) : Bool := decide (x < 4)

/-- Sharp witness for `fallibleInquiryBound` (proved purely by `rfl`, zero `by decide`). -/
theorem sharpFallibleWitness :
    tally (fun _ => 1) (fun x => committed (some (evidence0 x))) cases5 = 5 ∧
    tally (fun _ => 1) (fun x => errorIndicator false (some (evidence0 x))) cases5 = 0 ∧
    tally (fun _ => 1) (fun x => errorIndicator true (some (evidence1 x))) cases5 = 1 ∧
    tally (fun _ => 1) (fun x => apart (evidence0 x) (evidence1 x)) cases5 = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two-place delayed channel: observer `false` reads from source `true`; source `true` reads
nothing. -/
def delaySrc : Bool → List Bool
  | false => [true]
  | true => []

/-- Course starting with mark `b` at source `true` and `false` at observer `false`. -/
def delayCourse (b : Bool) : Nat → Bool → Bool × Bool :=
  marked delaySrc (fun _ => false) (fun _ => false)
    (fun i => (if i = true then b else false, false))

private theorem delayCourseZero (b : Bool) :
    delayCourse b 0 false = (false, false) ∧ delayCourse b 0 true = (b, false) :=
  ⟨rfl, rfl⟩

private theorem delayCourseOne (b : Bool) : delayCourse b 1 false = (b, false) := by
  change passOn delaySrc (fun _ => false) false
    (fun i => (if i = true then b else false, false)) false = (b, false)
  unfold passOn delaySrc
  cases b <;> rfl

private theorem delayBeforeEq : ∀ {k : Nat} {j c : Bool},
    Before delaySrc k j c →
      (k = 0 ∧ j = c) ∨ (k = 1 ∧ j = true ∧ c = false)
  | 0, _, _, w => .inl ⟨rfl, w.none rfl⟩
  | 1, j, c, w => by
    obtain ⟨d, e, w'⟩ := w.step rfl
    have hjd : j = d := w'.none rfl
    subst hjd
    cases c with
    | true => exact nomatch e
    | false =>
      cases e with
      | head => exact .inr ⟨rfl, rfl, rfl⟩
      | tail _ h => exact nomatch h
  | k + 2, _, c, w => by
    obtain ⟨d, e, w'⟩ := w.step rfl
    cases c with
    | true => exact nomatch e
    | false =>
      cases e with
      | head =>
        obtain ⟨d', e', _⟩ := w'.step rfl
        exact nomatch e'
      | tail _ h => exact nomatch h

/-- **Concrete Delayed-Channel Witness (`0` axioms, zero `by decide`):**
at deadline `D = 0`, source `true` has NOT reached observer `false`, the readings agree, and
committed coverage equals paired error (`1 = 0 + 1`); at deadline `D = 1`, source `true` HAS
reached observer `false` and the readings separate (`(false, false) ≠ (true, false)`). -/
theorem delayedChannelWitness :
    let readAt := fun (k : Nat) (z : Nat → Bool → Bool × Bool) => some (z k false).1
    (¬ CausalReachedBy delaySrc (fun c => c = false) 0
        (fun j => delayCourse false 0 j ≠ delayCourse true 0 j)) ∧
    (CausalReachedBy delaySrc (fun c => c = false) 1
        (fun j => delayCourse false 0 j ≠ delayCourse true 0 j)) ∧
    (readAt 0 (delayCourse false) = readAt 0 (delayCourse true)) ∧
    (tally (fun _ => 1) (fun _ => committed (readAt 0 (delayCourse false))) [()] =
      tally (fun _ => 1) (fun _ => errorIndicator false (readAt 0 (delayCourse false))) [()] +
      tally (fun _ => 1) (fun _ => errorIndicator true (readAt 0 (delayCourse true))) [()]) ∧
    (readAt 1 (delayCourse false) ≠ readAt 1 (delayCourse true)) := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · rintro ⟨k, j, c, hk, rfl, hDiff, hBef⟩
    match delayBeforeEq hBef with
    | .inl ⟨_, hEq⟩ =>
      subst hEq
      exact hDiff rfl
    | .inr ⟨hk1, _, _⟩ =>
      exact Nat.not_succ_le_zero 0 (Eq.subst (motive := fun n => n ≤ 0) hk1 hk)
  · refine ⟨1, true, false, Nat.le_refl 1, rfl, ?_, .back trivial (.head []) (.here trivial)⟩
    intro hEq
    exact Bool.noConfusion (congrArg Prod.fst hEq)
  · intro hEq
    have h0 : (delayCourse false 1 false).1 = (delayCourse true 1 false).1 :=
      Option.some.inj hEq
    rw [delayCourseOne false, delayCourseOne true] at h0
    exact Bool.noConfusion h0

end Dao.Core.Communication.FallibleInquiryBounds
