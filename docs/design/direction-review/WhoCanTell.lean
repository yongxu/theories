import Dao.Alignment.CoGovernance
import WenBridges.ExactSummaryIffFibers
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# What must the other person tell me?

Arm 0 of MAB1, with exact real payoffs. An ordered encounter D (learner)
and P (model) is given. Each reads only their OWN expected payoff, the
roles and the public population size. P writes first, before seeing D's
payoff or the draw. Contrast best response with replay at every draw.
No claim that the simulation itself imposes this information constraint.
-/

namespace WhoCanTell

open Dao.Alignment.CoGovernance Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

variable {N : ℕ} {M : Type}

/-- Counts for an encounter in which D and P both occur. n counts C and P.
The number of P is n-c and the number of D is N-n. -/
structure Pair (N : ℕ) where
  n : ℕ
  c : ℕ
  hasP : c < n
  hasD : n < N

/-- D's payoff in units of 1/(5N). -/
def bill (x : Pair N) : ℕ := x.n + 9 * x.c

noncomputable section

def rules : WellMixedPunishParams := ⟨2, 4 / 5, 3 / 5, 9 / 5⟩

def D (x : Pair N) : ℝ :=
  wellMixedDefPayoff rules (x.c / (N : ℝ)) (((x.n - x.c : ℕ) : ℝ) / N)

def P (x : Pair N) : ℝ :=
  wellMixedPunPayoff rules (((N - x.n : ℕ) : ℝ) / N) (x.c / (N : ℝ))
    (((x.n - x.c : ℕ) : ℝ) / N)

/-- Thus P's exact income and n determine each other. So do D's and bill.
The projected readings do not include either population count for free. -/
theorem readings (x : Pair N) :
    5 * (N : ℝ) * D x = bill x ∧ 5 * (N : ℝ) * P x + 3 * N = 9 * (x.n : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le x.n |>.trans_lt x.hasD))
  unfold P D wellMixedDefPayoff wellMixedPunPayoff rules bill
  dsimp only
  rw [Nat.cast_sub x.hasP.le, Nat.cast_sub x.hasD.le]
  push_cast
  constructor <;> field_simp <;> ring

theorem own (x y : Pair N) :
    (D x = D y ↔ bill x = bill y) ∧ (P x = P y ↔ x.n = y.n) := by
  have h : 0 < 5 * (N : ℝ) := by have : 0 < N := (Nat.zero_le x.n).trans_lt x.hasD; positivity
  obtain ⟨dx, px⟩ := readings x
  obtain ⟨dy, py⟩ := readings y
  constructor
  · rw [← Nat.cast_inj (R := ℝ), ← dx, ← dy, mul_right_inj' h.ne']
  · rw [← Nat.cast_inj (R := ℝ)]
    constructor
    · intro e; rw [e] at px; linarith
    · intro e; apply mul_left_cancel₀ h.ne'; linarith

theorem better (x : Pair N) :
    (D x < P x ↔ 3 * N + bill x < 9 * x.n) ∧
    (P x < D x ↔ 9 * x.n < 3 * N + bill x) := by
  have h : 0 < 5 * (N : ℝ) := by have : 0 < N := (Nat.zero_le x.n).trans_lt x.hasD; positivity
  obtain ⟨dx, px⟩ := readings x
  constructor <;> rw [← mul_lt_mul_iff_right₀ h]
  · rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> intro e <;> linarith
  · rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> intro e <;> linarith

/-- Fermi rule from the well-mixed arm, including the clipping operation. -/
def fermi (gap : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(max (-30) (min 30 (2 * gap)))))

def rate (x : Pair N) := fermi (P x - D x)

theorem interior (g : ℝ) : 0 < fermi g ∧ fermi g < 1 := by
  unfold fermi
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_right _ (Real.exp_pos _)

private theorem unclipped (x : Pair N) :
    rate x = 1 / (1 + Real.exp (-(2 * (P x - D x)))) := by
  have h : 0 < 5 * (N : ℝ) := by have : 0 < N := (Nat.zero_le x.n).trans_lt x.hasD; positivity
  obtain ⟨dx, px⟩ := readings x
  unfold bill at dx
  push_cast at dx
  have hc : (x.c : ℝ) < x.n := by exact_mod_cast x.hasP
  have hn : (x.n : ℝ) < N := by exact_mod_cast x.hasD
  have lo : -30 ≤ 2 * (P x - D x) := by
    apply (mul_le_mul_iff_right₀ h).mp
    linarith [Nat.cast_nonneg (α := ℝ) x.c]
  have hi : 2 * (P x - D x) ≤ 30 := by
    apply (mul_le_mul_iff_right₀ h).mp
    linarith [Nat.cast_nonneg (α := ℝ) x.c]
  unfold rate fermi
  rw [min_eq_right hi, max_eq_right lo]

/-- At the same D reading, exact imitation probabilities distinguish all
possible P readings, including those that recommend the same role. -/
theorem sameRate (x y : Pair N) (h : bill x = bill y) : rate x = rate y ↔ x.n = y.n := by
  rw [unclipped, unclipped, (own x y).1.mpr h, ← (own x y).2]
  simp only [one_div, inv_inj, add_right_inj, Real.exp_eq_exp, neg_inj,
    mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), sub_left_inj]

/-- Only P sends. D can use the bill as side information. -/
def view (write : ℕ → M) (x : Pair N) := (bill x, write x.n)

/-- If P is strictly better, adopt it. If D is strictly better, retain it.
Either is accepted on a tie. -/
def Best (N : ℕ) (write : ℕ → M) :=
  ∃ take : ℕ × M → Prop, ∀ x : Pair N,
    (D x < P x → take (view write x)) ∧ (P x < D x → ¬ take (view write x))

/-- The draw is available at decision time, not when writing. -/
def Replay (N : ℕ) (write : ℕ → M) :=
  ExactSummary (fun (u : Set.Ico (0 : ℝ) 1) (x : Pair N) => u.val < rate x) (view write)

/-- Two different tasks on the same readings. Replaying every possible
draw needs the exact rate. Apply the exported Wen theorem. -/
theorem replayIff (write : ℕ → M) :
    Replay N write ↔ ∀ x y : Pair N, bill x = bill y → write x.n = write y.n → x.n = y.n := by
  refine (daoFromWen _ _ _ (fun (u : Set.Ico (0 : ℝ) 1) (x : Pair N) =>
    u.val < rate x) (view write)).trans ?_
  constructor
  · intro h x y d msg
    apply (sameRate x y d).mp
    have e := h x y (Prod.ext d msg)
    have a : rate x ∈ Set.Ico (0 : ℝ) 1 := ⟨(interior _).1.le, (interior _).2⟩
    have b : rate y ∈ Set.Ico (0 : ℝ) 1 := ⟨(interior _).1.le, (interior _).2⟩
    exact le_antisymm (le_of_not_gt fun lt => lt_irrefl _ ((e ⟨_, b⟩).mp lt))
      (le_of_not_gt fun lt => lt_irrefl _ ((e ⟨_, a⟩).mpr lt))
  · intro h x y e u
    have d : bill x = bill y := congrArg Prod.fst e
    change u.val < rate x ↔ u.val < rate y
    rw [(sameRate x y d).mpr (h x y d (congrArg Prod.snd e))]

/-- Exact replay, together with D's OWN reading, identifies all three
counts. This is a statement about the recipient's data, not about a
single observed outcome or a bystander seeing the message alone. -/
theorem reconstruct (write : ℕ → M) :
    Replay N write ↔ Function.Injective (view (N := N) write) := by
  rw [replayIff]
  constructor
  · intro h x y e
    have d : bill x = bill y := congrArg Prod.fst e
    have n := h x y d (congrArg Prod.snd e)
    have c : x.c = y.c := by unfold bill at d; omega
    cases x
    cases y
    congr
  · intro h x y d msg
    exact congrArg Pair.n (h (Prod.ext d msg))

/-- Thus a single fixed stochastic rule can demand every later question
about the counts, even though no such universal requirement was imposed. -/
theorem allQuestions (write : ℕ → M) :
    Replay N write ↔ ∀ (C : Type) (ask : C → Pair N → Prop),
      ExactSummary ask (view write) := by
  constructor
  · intro h C ask
    apply (daoFromWen _ _ _ ask (view write)).mpr
    intro x y e c
    rw [(reconstruct write).mp h e]
  · intro h
    exact h _ _

/-- A cheap alternative must be ruled out: disclosing the count of C to
D is enough even without a report from P. -/
theorem knownCount {C : Type} (ask : C → Pair N → Prop) :
    ExactSummary ask (fun x => (bill x, x.c)) := by
  apply (daoFromWen _ _ _ ask (fun x => (bill x, x.c))).mpr
  intro x y e r
  have d : bill x = bill y := congrArg Prod.fst e
  have c : x.c = y.c := congrArg Prod.snd e
  have n : x.n = y.n := by unfold bill at d; omega
  have same : x = y := by cases x; cases y; congr
  rw [same]

/-- A choice is possible exactly when no message with the same D reading
straddles the strict preference boundary. -/
theorem bestIff (write : ℕ → M) : Best N write ↔
    ∀ x y : Pair N, bill x = bill y → write x.n = write y.n →
      P x < D x → ¬ D y < P y := by
  constructor
  · rintro ⟨take, h⟩ x y d m hx hy
    have v : view write x = view write y := Prod.ext d m
    exact (h x).2 hx (v.symm ▸ (h y).1 hy)
  · intro h
    refine ⟨fun v => ∃ y : Pair N, view write y = v ∧ D y < P y, fun x => ?_⟩
    constructor
    · exact fun lt => ⟨x, rfl, lt⟩
    · rintro lt ⟨y, eq, gt⟩
      exact h x y (congrArg Prod.fst eq.symm) (congrArg Prod.snd eq.symm) lt gt

end

/-- The first class merges all n with 8n ≤ 3N. Above that, send the
block of nine. Within one block D already knows the residue from bill. -/
def options (N : ℕ) := (N + 7 - 3 * N / 8) / 9 + 1
def group (N n : ℕ) := (n + 8 - 3 * N / 8) / 9
def tell (N n : ℕ) : Fin (options N) :=
  ⟨min (group N n) (options N - 1), by unfold options; omega⟩

private theorem tell_value (x : Pair N) : (tell N x.n).val = group N x.n := by
  change min _ _ = _
  have := x.hasD
  apply min_eq_left
  unfold options group
  omega

theorem enough (N : ℕ) : Best N (tell N) := by
  rw [bestIff]
  intro x y d msg hx hy
  have eq := congrArg Fin.val msg
  rw [tell_value, tell_value] at eq
  have l := (better x).2.mp hx
  have r := (better y).1.mp hy
  unfold group at eq
  unfold bill at d l r
  omega

/-- Any two candidate sender readings in this family can be opposed by
one and the same D reading. It may depend on the pair. -/
def level (N i : ℕ) := 3 * N / 8 - 8 + 9 * i

theorem opposed (h : 41 ≤ N) (i j : Fin (options N)) (lt : i.val < j.val) :
    ∃ x y : Pair N, x.n = level N i ∧ y.n = level N j ∧ bill x = bill y ∧
      P x < D x ∧ D y < P y := by
  have hi := i.isLt
  have hj := j.isLt
  unfold options at hi hj
  let x : Pair N := ⟨level N i, 7 * i.val + j.val, by unfold level; omega, by unfold level; omega⟩
  let y : Pair N := ⟨level N j, 8 * i.val, by unfold level; omega, by unfold level; omega⟩
  refine ⟨x, y, rfl, rfl, ?_, (better x).2.mpr ?_, (better y).1.mpr ?_⟩ <;>
    dsimp only [bill, x, y, level] <;> omega

theorem needed [Fintype M] (h : 41 ≤ N) {write : ℕ → M} (good : Best N write) :
    options N ≤ Fintype.card M := by
  have diff (i j : Fin (options N)) (lt : i.val < j.val) :
      write (level N i) ≠ write (level N j) := by
    obtain ⟨x, y, hx, hy, e, l, r⟩ := opposed h i j lt
    rw [← hx, ← hy]
    exact fun eq => (bestIff write).mp good x y e eq l r
  have inj : Function.Injective (fun i : Fin (options N) => write (level N i)) := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · exact (diff i j lt eq).elim
    · exact Fin.ext same
    · exact (diff j i gt eq.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- A code for rates. Floor(n/9) ranges over less than two periods on
valid inputs, so the remainder requires at most one subtraction. -/
def rates (N : ℕ) := (N - 2) / 10 + 1
def fold (N n : ℕ) := if n / 9 < rates N then n / 9 else n / 9 - rates N
def describe (N n : ℕ) : Fin (rates N) :=
  ⟨min (fold N n) (rates N - 1), by unfold rates; omega⟩

private theorem describe_value (x : Pair N) : (describe N x.n).val = fold N x.n := by
  change min _ _ = _
  have := x.hasD
  apply min_eq_left
  unfold fold rates
  split <;> omega

theorem enoughReplay (N : ℕ) : Replay N (describe N) := by
  rw [replayIff]
  intro x y d msg
  have eq := congrArg Fin.val msg
  rw [describe_value, describe_value] at eq
  have x₁ := x.hasP
  have y₁ := y.hasP
  have x₂ := x.hasD
  have y₂ := y.hasD
  unfold fold rates at eq
  unfold bill at d
  split_ifs at eq <;> omega

/-- For the single D bill N-1, all of these different rates occur. -/
def sameBill (h : 41 ≤ N) (i : Fin (rates N)) : Pair N :=
  have b := i.isLt
  ⟨N - 1 - 9 * i.val, i.val, by unfold rates at b; omega, by omega⟩

theorem neededReplay [Fintype M] (h : 41 ≤ N) {write : ℕ → M} (good : Replay N write) :
    rates N ≤ Fintype.card M := by
  have inj : Function.Injective (fun i : Fin (rates N) => write (sameBill h i).n) := by
    intro i j eq
    have a := i.isLt
    have b := j.isLt
    unfold rates at a b
    have e : bill (sameBill h i) = bill (sameBill h j) := by
      dsimp only [bill, sameBill]
      omega
    have same := (replayIff write).mp good _ _ e eq
    apply Fin.ext
    dsimp only [sameBill] at same
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

/-- A best reply can hide the counts even when both populations contain C.
The respondent gets exactly the same data at these two different rates. -/
theorem hides : Best 200 (tell 200) ∧
    ∃ x y : Pair 200, view (tell 200) x = view (tell 200) y ∧
      0 < x.c ∧ 0 < y.c ∧ x.c ≠ y.c ∧ P x < D x ∧ P y < D y ∧ rate x ≠ rate y := by
  let x : Pair 200 := ⟨64, 15, by decide, by decide⟩
  let y : Pair 200 := ⟨73, 14, by decide, by decide⟩
  refine ⟨enough _, x, y, ?_, ?_, ?_, ?_, (better x).2.mpr ?_,
    (better y).2.mpr ?_, mt (sameRate x y rfl).mp ?_⟩ <;>
    decide +revert

theorem armZero : options 200 = 15 ∧ rates 200 = 20 := by decide

#print axioms readings
#print axioms own
#print axioms better
#print axioms interior
#print axioms sameRate
#print axioms replayIff
#print axioms reconstruct
#print axioms allQuestions
#print axioms knownCount
#print axioms bestIff
#print axioms enough
#print axioms opposed
#print axioms needed
#print axioms enoughReplay
#print axioms neededReplay
#print axioms hides
#print axioms armZero

end WhoCanTell
