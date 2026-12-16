import OddPaths

/-! A disjoint involution is irrelevant to the true two-step completion
but need not be irrelevant to scoring. No restriction to the sampled
worlds, and no requirement that the original score was close. -/
noncomputable section
namespace Composite.Invitation.Walk
open Equiv Rejoin

variable {A B : Type} {x k q : Perm A} {τ ρ : Perm B}

def channels (x k q : Perm A) (d : Bool) : Table A := fun i =>
  let p := propose x k q d
  if i = 0 then x else if i = 1 then p.1 else if i = 2 then p.2 else q

theorem same_problem (x k : Perm A) (d : Bool) (t : τ * τ = 1) :
    signal (sumCongr x (1 : Perm B)) (sumCongr k τ) d = sumCongr (signal x k d) 1 := by
  cases d <;> simp [signal,square,t]

theorem same_winner (x k q : Perm A) (d : Bool) (t : τ * τ = 1) (f : ρ * ρ = 1) :
    (square (sumCongr q ρ) = square (sumCongr k τ) ↔ square q = square k) ∧
    channels (sumCongr x 1) (sumCongr k τ) (sumCongr q ρ) d =
      extend (channels x k q d) (extra d ρ) := by
  constructor
  · simp only [square,Perm.sumCongr_mul,t,f]
    constructor
    · intro a
      have g : (q*q,(1 : Perm B)) = (k*k,1) := Perm.sumCongrHom_injective a
      exact congrArg Prod.fst g
    · intro e
      rw [e]
  · funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : Key, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases h with rfl|rfl|rfl|rfl <;> cases d <;>
      simp [channels,propose,put,extend,extra,moves,same_problem x k _ t]

theorem still_the_one (h : x * x = 1) (d : Bool) (t : τ * τ = 1) (f : ρ * ρ = 1)
    (n : square q ≠ square k) :
    deliver (sumCongr x 1) (sumCongr k τ) (sumCongr k τ) d =
      need (sumCongr x 1) (sumCongr k τ) ∧
    deliver (sumCongr x 1) (sumCongr k τ) (sumCongr q ρ) d ≠
      need (sumCongr x 1) (sumCongr k τ) := by
  have e : sumCongr x (1 : Perm B) * sumCongr x 1 = 1 := by simp [h]
  exact ⟨meets_need e _ _,fun a =>
    n ((same_winner x k q d t f).1.mp (congrArg square ((right_recipient e _ _ _).mp a)))⟩

/-- The same swaps give two opposite interventions without changing
the exact winner. -/
theorem wrong_ranking [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (x k q : Perm A) (d : Bool) {μ : Weights} (pos : ∀ w, 0 ≤ μ w)
    (t : τ * τ = 1) (f : ∀ i, τ i ≠ i)
    (many : mass μ * Fintype.card A < oddMass μ d * Fintype.card B) :
    score μ (channels (sumCongr x 1) (sumCongr k τ) (sumCongr k τ) d) <
      score μ (channels (sumCongr x 1) (sumCongr k τ) (sumCongr q 1) d) := by
  rw [(same_winner x k k d t t).2,(same_winner x k q d t (one_mul _)).2]
  exact reverses _ _ pos d t f many

def switches (r : ℕ) : Perm (Fin r × Bool) where
  toFun := fun p => (p.1,!p.2)
  invFun := fun p => (p.1,!p.2)
  left_inv := by rintro ⟨a,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases b <;> rfl

theorem enough {μ : Weights} (pos : ∀ w, 0 ≤ μ w) (nonzero : 0 < μ (3,0,0,0))
    (d : Bool) (n : ℕ) :
    ∃ r : ℕ, mass μ * n < oddMass μ d * Fintype.card (Fin r × Bool) := by
  have p := some_odd d pos nonzero
  obtain ⟨r,u⟩ := exists_nat_gt (mass μ * n / oddMass μ d)
  have h := (div_lt_iff₀ p).mp u
  refine ⟨r,?_⟩
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul]
  refine h.trans_le ?_
  rw [mul_comm (r : ℝ)]
  apply mul_le_mul_of_nonneg_left _ p.le
  exact le_mul_of_one_le_right (Nat.cast_nonneg r) (by norm_num)

/-- Any positive mass on KXXX suffices. This includes every product
of four strictly positive rows over the four letters. The same r
works against every competing candidate at the original size. -/
theorem always_breakable [Fintype A] [DecidableEq A] (x k : Perm A)
    {μ : Weights} (pos : ∀ w, 0 ≤ μ w) (nonzero : 0 < μ (3,0,0,0)) (d : Bool) :
    ∃ r, ∀ q : Perm A,
      score μ (channels (sumCongr x 1) (sumCongr k (switches r)) (sumCongr k (switches r)) d) <
      score μ (channels (sumCongr x 1) (sumCongr k (switches r)) (sumCongr q 1) d) := by
  obtain ⟨r,h⟩ := enough pos nonzero d (Fintype.card A)
  have t : switches r * switches r = 1 := by
    ext i <;> simp [Perm.mul_apply,switches]
  have f : ∀ i, switches r i ≠ i := by
    rintro ⟨a,b⟩
    cases b <;> simp [switches]
  exact ⟨r,fun q => wrong_ranking _ _ q d pos t f h⟩

end Composite.Invitation.Walk
