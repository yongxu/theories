import Feedback

/-!
# What can a later party actually do with the protected payment?

F may make arbitrary integer forecasts in blocks, adapting to all earlier
signs. All signs are possible. F settles once after the last block. No new
money arrives between blocks, and no cost for feedback is presumed here.
G pays its opening bill and makes a fixed fully funded forecast on a
fresh batch. The bound applies even to clairvoyantly favourable realized
signs. It does not bound a G that trades after intermediate feedback.
-/
namespace LastChance
open Stake

/-- A block may have any finite size. A policy may stop at different depths. -/
inductive Policy where
  | stop
  | post {k : ℕ} (a : Fin k → ℤ) (next : (Fin k → ℤ) → Policy)

/-- Potential numerator z after n blocks of the same job. -/
inductive Reach (S : ℕ) : Policy → ℕ → ℤ → Prop where
  | stop : Reach S .stop 0 0
  | post {k n : ℕ} {a y : Fin k → ℤ} {next : (Fin k → ℤ) → Policy} {z : ℤ}
      (allowed : signs y) (tail : Reach S (next y) n z) :
      Reach S (.post a next) (n+1) (numerator S a y + z)

/-- Even when the current action changes which continuation gets used,
one can always follow a nonprofitable continuation. -/
theorem adverseTail (S : ℕ) (p : Policy) : ∃ n z, Reach S p n z ∧ z ≤ 0 := by
  induction p with
  | stop => exact ⟨0, 0, .stop, le_rfl⟩
  | post a next ih =>
    obtain ⟨n, z, path, bad⟩ := ih (adverse a)
    obtain ⟨ok, eq⟩ := attained S a
    refine ⟨n+1, _, .post ok path, add_nonpos ?_ bad⟩
    rw [eq, neg_nonpos]
    unfold exposure
    exact Finset.sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg (by omega) (abs_nonneg _)) (sq_nonneg _)

/-- End protection alone restricts every intermediate opportunity.
No hypothesis about the stagewise spending rule is needed. -/
theorem growth {S n : ℕ} {p : Policy} {z w : ℤ}
    (path : Reach S p n z)
    (safe : ∀ m t, Reach S p m t → 0 ≤ w + t) :
    w + z ≤ 2^n * w := by
  induction path generalizing w with
  | stop => simp
  | @post k n a y next t hy rest ih =>
    obtain ⟨m, loss, bad, nonpos⟩ := adverseTail S (next (adverse a))
    obtain ⟨ok, eq⟩ := attained S a
    have limit := safe _ _ (.post ok bad)
    rw [eq] at limit
    have step : w + numerator S a y ≤ 2*w := by
      have h := Feedback.upper S a y hy
      omega
    rw [← add_assoc, pow_succ, mul_assoc]
    refine le_trans (ih (w := w + numerator S a y) ?_) ?_
    · intro i r tail
      rw [add_assoc]
      exact safe _ _ (.post hy tail)
    · exact mul_le_mul_of_nonneg_left step (pow_nonneg (by decide) _)

/-- r is the *smaller* wallet after F's fixed fees, minus G's fixed fee
per wallet. All path sums are settled only once, using ties-to-even. -/
def protects (S : ℕ) (p : Policy) (r : ℤ) :=
  ∀ m t, Reach S p m t → 0 ≤ r + income S t

theorem usable {S n : ℕ} (hs : 0 < S) {p : Policy} {z r : ℤ}
    (path : Reach S p n z) (safe : protects S p r) :
    allowance S (r + income S z) ≤ 2^n * allowance S r + (S : ℤ) + 1 := by
  have limit : allowance S r + z ≤ 2^n * allowance S r := by
    apply growth path
    intro i t tail
    have keep : -r ≤ income S t := by have := safe i t tail; omega
    rw [rounded_iff S hs, mul_neg] at keep
    unfold allowance
    omega
  have paid : income S z ≤ income S z := le_rfl
  rw [rounded_iff S hs] at paid
  unfold allowance at *
  rw [mul_add]
  omega

/-- The payoff of any fixed, solvent G forecast for any possible sign vector.
The bound survives when averaging those payoffs over any sign distribution. -/
theorem handoff {S n : ℕ} (hs : 0 < S) {p : Policy} {z r : ℤ}
    (path : Reach S p n z) (safe : protects S p r)
    {I : Type} [Fintype I] (a y : I → ℤ) (hy : signs y)
    (funded : ∀ u, signs u → 0 ≤ r + income S z + income S (numerator S a u)) :
    numerator S a y ≤ 2^n * allowance S r + (S : ℤ) + 1 := by
  refine (Feedback.upper S a y hy).trans (le_trans ?_ (usable hs path safe))
  have h : kept S a (r + income S z) (r + income S z) 0 0 :=
    fun u hu => ⟨funded u hu, funded u hu⟩
  simpa using (pair_iff S hs a _ _ _ _).mp h

/-- External replay supplies the parameter 2127. With a single F block,
even 0.05 improvement per G row is impossible on 256 rows. -/
theorem smallSlack {p : Policy} {z : ℤ}
    (path : Reach 1024 p 1 z) (safe : protects 1024 p 2127)
    (a y : Fin 256 → ℤ) (hy : signs y)
    (funded : ∀ u, signs u →
      0 ≤ 2127 + income 1024 z + income 1024 (numerator 1024 a u)) :
    20 * numerator 1024 a y < 256 * (1024:ℤ)^2 := by
  have bound := handoff (by decide) path safe a y hy funded
  norm_num [allowance] at bound ⊢
  omega

#print axioms adverseTail
#print axioms growth
#print axioms usable
#print axioms handoff
#print axioms smallSlack
end LastChance

namespace LastChance
open Stake

/-- H has r ticks in the smaller wallet after its fixed operating charges.
All later actions settle once, and H can react to earlier blocks of signs.
Even with this freedom, a guarantee at the end requires enough to prepay. -/
theorem postpone {S : ℕ} (hs : 0 < S) (p : Policy) (r fee : ℤ) :
    (∀ n z, Reach S p n z → fee ≤ r + income S z) ↔
      fee ≤ r ∧ protects S p (r - fee) := by
  constructor
  · intro later
    obtain ⟨n, z, path, nonpos⟩ := adverseTail S p
    have cannot : income S z ≤ 0 := by
      by_contra! h
      have paid : 1 ≤ income S z := by omega
      rw [rounded_iff S hs] at paid
      omega
    constructor
    · have := later n z path
      omega
    · intro i t reachable
      have := later i t reachable
      omega
  · rintro ⟨_, keptBack⟩ n z path
    have := keptBack n z path
    omega

/-- A single fixed H action. Even the most favorable feasible sign vector
cannot pay more (in numerator units) than the surplus permits. -/
theorem beforeMail {S : ℕ} (hs : 0 < S) {I : Type} [Fintype I]
    (a y : I → ℤ) (hy : signs y) (r fee : ℤ)
    (funded : ∀ u, signs u → fee ≤ r + income S (numerator S a u)) :
    numerator S a y ≤ allowance S (r - fee) := by
  have h : kept S a r r fee fee := fun u hu => ⟨funded u hu, funded u hu⟩
  exact (Feedback.upper S a y hy).trans (by simpa using (pair_iff S hs a _ _ _ _).mp h)

#print axioms postpone
#print axioms beforeMail
end LastChance
