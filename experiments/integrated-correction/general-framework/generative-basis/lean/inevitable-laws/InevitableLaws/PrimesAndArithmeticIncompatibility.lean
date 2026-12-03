import Becoming.Kernel.Diagonal
import Becoming.Kernel.Modal
import ProjectionAudit.Core
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Prime factors and residue observations

Prime exponents determine a positive integer uniquely. Reduction modulo a fixed positive
integer, on the other hand, identifies a prime with an explicit composite. The same
uniqueness of exponents lets us expand a finite Euler product as a sum over integers,
counting each integer once.
-/

namespace InevitableLaws

open scoped BigOperators Topology

/-- Every prime list for the same integer is a permutation of its canonical sorted list. -/
theorem primes_inevitable_fundamental_theorem (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : List ℕ, (∀ p ∈ L, Nat.Prime p) ∧ L.prod = n ∧ L.SortedLE ∧
      ∀ T : List ℕ, (∀ p ∈ T, Nat.Prime p) → T.prod = n →
        T.Perm L ∧ (T.SortedLE → T = L) := by
  refine ⟨n.primeFactorsList, fun _ => Nat.prime_of_mem_primeFactorsList,
    Nat.prod_primeFactorsList (by omega), Nat.primeFactorsList_sorted n, ?_⟩
  intro T hT hprod
  have hperm := Nat.primeFactorsList_unique hprod hT
  exact ⟨hperm, fun hsorted => List.Perm.eq_of_sortedLE hsorted (Nat.primeFactorsList_sorted n) hperm⟩

def CoveredByPrimes (L : List ℕ) (n : ℕ) : Prop := ∃ p ∈ L, p ∣ n

def euclidShift (L : List ℕ) : ℕ := L.prod + 1

/-- Every listed prime divides the product and hence cannot divide its successor. -/
theorem euclid_diagonal_escapes_finite_catalog (L : List ℕ) (hL : ∀ p ∈ L, Nat.Prime p) :
    2 ≤ euclidShift L ∧ ¬ CoveredByPrimes L (euclidShift L) ∧
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ euclidShift L ∧ q ∉ L := by
  have hpos := List.prod_pos (fun p hp => (hL p hp).pos)
  have htwo : 2 ≤ euclidShift L := Nat.succ_le_succ hpos
  have escape : ¬ CoveredByPrimes L (euclidShift L) := by
    rintro ⟨p, hp, hdvd⟩
    exact (hL p hp).not_dvd_one ((Nat.dvd_add_right (List.dvd_prod hp)).mp hdvd)
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd (n := euclidShift L) (by omega)
  exact ⟨htwo, escape, q, hq, hdvd, fun hmem => escape ⟨q, hmem, hdvd⟩⟩

/-- Euclid defeats each finite list of primes. Lawvere's diagonal defeats each
natural-number indexing of predicates on the naturals. -/
theorem prime_catalog_lawvere_incomplete (L : List ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
    (ψ : ℕ → ℕ → Prop) :
    (¬ ∀ n, 2 ≤ n → CoveredByPrimes L n) ∧
      ¬ ∀ g : ℕ → Prop, Becoming.Kernel.Diagonal.Says Iff ψ g := by
  obtain ⟨htwo, hmiss, _⟩ := euclid_diagonal_escapes_finite_catalog L hL
  exact ⟨fun hall => hmiss (hall _ htwo), Becoming.Kernel.Diagonal.claims_incomplete ψ⟩

/-- Addition fixes the slope at `f 1`, and multiplication makes that slope idempotent. -/
theorem nat_add_mul_hom_rigid (f : ℕ → ℕ)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b) :
    (∀ n, f n = 0) ∨ (∀ n, f n = n) := by
  have hzero : f 0 = 0 :=
    (Nat.add_left_cancel (show f 0 + 0 = f 0 + f 0 from hadd 0 0)).symm
  have hslope (n : ℕ) : f n = n * f 1 := by
    induction n with
    | zero => simpa using hzero
    | succ n ih => rw [hadd, ih, Nat.add_mul, one_mul]
  by_cases h : f 1 = 0
  · exact Or.inl fun n => by simp [hslope n, h]
  · have hid : f 1 * f 1 = f 1 := by simpa using (hmul 1 1).symm
    exact Or.inr fun n => by rw [hslope, (mul_eq_left₀ h).mp hid, mul_one]

/-- The two remainders, with their bounds in the codomain. -/
def primeResidues {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (n : ℕ) : Fin p × Fin q :=
  (⟨n % p, Nat.mod_lt _ hp.pos⟩, ⟨n % q, Nat.mod_lt _ hq.pos⟩)

/-- Each pair of residues occurs exactly once in a full period. -/
theorem distinct_primes_crt_fiber_independence {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) :
    Function.Surjective (primeResidues hp hq) ∧
    Function.Bijective (fun n : Fin (p * q) => primeResidues hp hq n) ∧
    ProjectionAudit.Situational (fun n : ℕ => n % p) (fun n => q ∣ n) := by
  have hco := (Nat.coprime_primes hp hq).mpr hpq
  have onto : Function.Surjective (fun n : Fin (p * q) => primeResidues hp hq n) := by
    rintro ⟨a, b⟩
    let c := Nat.chineseRemainder hco a b
    refine ⟨⟨c.val, Nat.chineseRemainder_lt_mul hco a b hp.ne_zero hq.ne_zero⟩,
      Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · exact Eq.trans c.prop.1 (Nat.mod_eq_of_lt a.isLt)
    · exact Eq.trans c.prop.2 (Nat.mod_eq_of_lt b.isLt)
  have inj : Function.Injective (fun n : Fin (p * q) => primeResidues hp hq n) := by
    intro a b h
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨congrArg (fun z : Fin p × Fin q => z.1.val) h,
       congrArg (fun z : Fin p × Fin q => z.2.val) h⟩
    exact Fin.ext (hmod.eq_of_lt_of_lt a.isLt b.isLt)
  refine ⟨fun z => (onto z).elim fun n hn => ⟨n.val, hn⟩, ⟨inj, onto⟩, 0, p, ?_, dvd_zero _, ?_⟩
  · simp
  · exact fun hdvd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm

/-- A prime beyond the period and its multiple have the same residue. Every residue-only
certificate must therefore fail completeness or soundness. -/
theorem periodic_additive_projection_blind_to_primality (M : ℕ) (hM : 1 ≤ M) :
    (∃ p : ℕ, M < p ∧ Nat.Prime p ∧ p % M = (p * (M + 1)) % M ∧ ¬ Nat.Prime (p * (M + 1))) ∧
    ProjectionAudit.Situational (fun n : ℕ => n % M) Nat.Prime ∧
    ¬ ProjectionAudit.VerbalInvariant (fun n : ℕ => n % M) Nat.Prime ∧
    ∀ cert : ℕ → Prop,
      ¬ ((∀ n, Nat.Prime n → cert (n % M)) ∧ (∀ n, cert (n % M) → Nat.Prime n)) := by
  obtain ⟨p, hgt, hp⟩ := Nat.exists_infinite_primes (M + 1)
  have heq : p % M = (p * (M + 1)) % M := by simp [Nat.mul_add]
  have hcomp := Nat.not_prime_mul hp.ne_one (show M + 1 ≠ 1 by omega)
  have hsplit : ProjectionAudit.Situational (fun n : ℕ => n % M) Nat.Prime :=
    ⟨p, p * (M + 1), heq, hp, hcomp⟩
  exact ⟨⟨p, hgt, hp, heq, hcomp⟩, hsplit, ProjectionAudit.situational_not_verbalInvariant hsplit,
    fun cert => (ProjectionAudit.situational_refutes_verbal_cert
      (verbal := fun n : ℕ => n % M) heq hp hcomp cert).2.2⟩

/-- The natural number represented by a bounded tuple of prime exponents. -/
def smoothVal (S : Finset ℕ) (K : ℕ) (e : S → Fin (K + 1)) : ℕ :=
  ∏ p : S, p.val ^ (e p).val

/-- Reading the multiplicity of a prime recovers its tuple coordinate. -/
theorem smoothVal_injective (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (K : ℕ) :
    Function.Injective (smoothVal S K) := by
  have recover (e : S → Fin (K + 1)) (p : S) :
      (smoothVal S K e).factorization p.val = (e p).val := by
    unfold smoothVal
    rw [Nat.factorization_prod_apply (fun (q : S) _ => pow_ne_zero _ (hS q q.property).ne_zero)]
    rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self (hS p p.property)
    · intro q _ hqp
      have hne : q.val ≠ p.val := fun h => hqp (Subtype.ext h)
      simp [Nat.factorization_pow, (hS q q.property).factorization, hne]
    · simp
  intro e f h
  funext p
  exact Fin.ext ((recover e p).symm.trans ((congrArg (fun n : ℕ => n.factorization p.val) h).trans
    (recover f p)))

noncomputable def truncEulerProd (S : Finset ℕ) (K : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ S, ∑ k ∈ Finset.range (K + 1), ((p : ℝ) ^ (-s)) ^ k

noncomputable def truncSmoothDirichlet (S : Finset ℕ) (K : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.univ.image (smoothVal S K), (n : ℝ) ^ (-s)

/-- Finite distributivity and unique factorization give the exact sum for every real exponent. -/
theorem finite_euler_product_exact (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (K : ℕ) (s : ℝ) :
    truncEulerProd S K s = truncSmoothDirichlet S K s := by
  classical
  unfold truncEulerProd truncSmoothDirichlet
  rw [← Finset.prod_coe_sort, Finset.sum_image (smoothVal_injective S hS K).injOn]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold smoothVal
  push_cast
  rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Real.rpow_mul_natCast (by positivity), mul_comm, Real.rpow_natCast_mul (by positivity)]

/-- At a fixed finite prime set only the exponent cap tends to infinity. Each geometric
series converges throughout the larger range `0 < s`, including `1 < s`. -/
theorem euler_product_infinite_limit (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (s : ℝ) (hs : 0 < s) :
    Filter.Tendsto (fun K => truncEulerProd S K s) Filter.atTop
      (𝓝 (∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹)) := by
  apply tendsto_finsetProd S
  intro p hp
  have hbase : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
  have hr := Real.rpow_lt_one_of_one_lt_of_neg hbase (neg_lt_zero.mpr hs)
  exact (hasSum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) _) hr).tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)

/-- Even together with further established arithmetic facts, the exact Euler identities
and primality splits permit both values of a freely assigned RH label. This concerns the
label and makes no assertion of logical independence for the analytic RH proposition. -/
theorem riemann_fluctuation_open_firewall (facts : Prop) (hfacts : facts) (verdict : Bool) :
    ¬ ∀ rh : Bool, (facts ∧
      (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ K s,
        truncEulerProd S K s = truncSmoothDirichlet S K s) ∧
      (∀ M : ℕ, 1 ≤ M → ¬ ProjectionAudit.VerbalInvariant (fun n : ℕ => n % M) Nat.Prime)) →
      rh = verdict := by
  have firewall (evidence : Prop) (known : evidence) :
      ¬ ∀ rh : Bool, evidence → rh = verdict := by
    let law (_ : Unit) (_ : Bool) := evidence
    have independent : Becoming.Kernel.Modal.ParamIndep law := fun _ _ _ h => h
    have opposite : (!verdict) ≠ verdict := by cases verdict <;> decide
    exact fun h => independent.cannot_entail (Target := fun rh => rh = verdict)
      (d := ()) (v := verdict) known opposite (fun _ => h)
  apply firewall
  exact ⟨hfacts, finite_euler_product_exact,
    fun M hM => (periodic_additive_projection_blind_to_primality M hM).2.2.1⟩

end InevitableLaws
