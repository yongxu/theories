import CompositionalDepth.KarchmerWigderson
import ProbabilityCore.DonskerVaradhan
import OperationalSpace.Base
import Becoming.Kernel.Enriched
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
A protocol partitions its input pairs without losing exponential mass. Conditioning
a branch costs at most its negative log prior mass divided by the tilt. A uniform
cap on monochromatic leaves thus bounds both leaf count and depth from below.

For iterated composition the depth recurrence is a hypothesis. Its slope controls
which logarithmic depth bounds it beats. The final example computes the dependence
created by conditioning two independent blocks on their majority bits disagreeing.
-/

namespace CompositionalDepth

open ProbabilityCore.DonskerVaradhan
open scoped BigOperators

noncomputable section

variable {U : Type*}

def subMass (T : Finset U) (π : U → ℝ) : ℝ := ∑ u ∈ T, π u

def condPrior (T : Finset U) (π : U → ℝ) (u : U) : ℝ := π u / subMass T π

theorem condPrior_isFullSupportPrior {S T : Finset U} {π : U → ℝ}
    (hTS : T ⊆ S) (hT : T.Nonempty) (hπ : IsFullSupportPrior S π) :
    0 < subMass T π ∧ IsFullSupportPrior T (condPrior T π) := by
  have hm : 0 < subMass T π := Finset.sum_pos (fun u hu => hπ.1 u (hTS hu)) hT
  refine ⟨hm, fun u hu => div_pos (hπ.1 u (hTS hu)) hm, ?_⟩
  simp only [condPrior, ← Finset.sum_div]
  exact div_self hm.ne'

theorem partitionFn_split_conservation [DecidableEq U] {S T₀ T₁ : Finset U}
    (π ℓ : U → ℝ) (θ : ℝ) (hS : S = T₀ ∪ T₁) (hd : Disjoint T₀ T₁) :
    partitionFn S π ℓ θ = partitionFn T₀ π ℓ θ + partitionFn T₁ π ℓ θ := by
  rw [hS]
  exact Finset.sum_union hd

theorem partitionFn_condPrior (T : Finset U) (π ℓ : U → ℝ) (θ : ℝ) :
    partitionFn T (condPrior T π) ℓ θ = partitionFn T π ℓ θ / subMass T π := by
  simp only [partitionFn, condPrior, div_mul_eq_mul_div, Finset.sum_div]

theorem dv_conditional_drift_bound {S T : Finset U} {π : U → ℝ} (ℓ : U → ℝ) {θ : ℝ}
    (hTS : T ⊆ S) (hT : T.Nonempty) (hπ : IsFullSupportPrior S π) (hθ : 0 < θ) :
    riskSensitiveValue T (condPrior T π) ℓ θ ≤
      riskSensitiveValue S π ℓ θ + (1 / θ) * Real.log (1 / subMass T π) := by
  obtain ⟨hm, hc⟩ := condPrior_isFullSupportPrior hTS hT hπ
  have hz : partitionFn T π ℓ θ ≤ partitionFn S π ℓ θ :=
    Finset.sum_le_sum_of_subset_of_nonneg hTS fun u hu _ =>
      mul_nonneg (hπ.1 u hu).le (Real.exp_pos _).le
  have hcZ := partitionFn_pos T (condPrior T π) ℓ θ hc
  rw [partitionFn_condPrior] at hcZ
  have hl := Real.log_le_log hcZ (div_le_div_of_nonneg_right hz hm.le)
  rw [Real.log_div (partitionFn_pos S π ℓ θ hπ).ne' hm.ne'] at hl
  simp only [riskSensitiveValue, partitionFn_condPrior, one_div,
    Real.log_inv, ← mul_add]
  exact mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hθ.le)

theorem dv_one_bit_branch_drift [DecidableEq U] {S T₀ T₁ : Finset U} {π : U → ℝ}
    (ℓ : U → ℝ) {θ : ℝ} (hS : S = T₀ ∪ T₁) (hd : Disjoint T₀ T₁)
    (h₀ : T₀.Nonempty) (h₁ : T₁.Nonempty) (hπ : IsFullSupportPrior S π) (hθ : 0 < θ) :
    ∃ T, (T = T₀ ∨ T = T₁) ∧ 1 / 2 ≤ subMass T π ∧
      riskSensitiveValue T (condPrior T π) ℓ θ ≤
        riskSensitiveValue S π ℓ θ + (1 / θ) * Real.log 2 := by
  have total : subMass T₀ π + subMass T₁ π = 1 := by
    simpa only [hS, Finset.sum_union hd, subMass] using hπ.2
  have branch {T : Finset U} (hs : T ⊆ S) (hne : T.Nonempty) (hm : 1 / 2 ≤ subMass T π) :
      riskSensitiveValue T (condPrior T π) ℓ θ ≤
        riskSensitiveValue S π ℓ θ + (1 / θ) * Real.log 2 := by
    have pos : 0 < subMass T π := lt_of_lt_of_le (by norm_num) hm
    apply (dv_conditional_drift_bound ℓ hs hne hπ hθ).trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hθ.le)
    exact Real.log_le_log (one_div_pos.mpr pos) ((div_le_iff₀ pos).mpr (by linarith))
  by_cases hm : 1 / 2 ≤ subMass T₀ π
  · exact ⟨T₀, Or.inl rfl, hm, branch (hS ▸ Finset.subset_union_left) h₀ hm⟩
  · have hm' : 1 / 2 ≤ subMass T₁ π := by linarith
    exact ⟨T₁, Or.inr rfl, hm', branch (hS ▸ Finset.subset_union_right) h₁ hm'⟩

/-! ## Accounting along a protocol -/

abbrev WordPair (n : Nat) := Word n × Word n

def leafRects {n : Nat} : KWProtocol n → Finset (WordPair n) → List (Finset (WordPair n))
  | .leaf _, S => [S]
  | .alice ask p₀ p₁, S =>
      leafRects p₀ (S.filter (fun z => ask z.1 = false)) ++
      leafRects p₁ (S.filter (fun z => ask z.1 = true))
  | .bob ask p₀ p₁, S =>
      leafRects p₀ (S.filter (fun z => ask z.2 = false)) ++
      leafRects p₁ (S.filter (fun z => ask z.2 = true))

theorem leafRects_length_eq {n} (p : KWProtocol n) (S : Finset (WordPair n)) :
    (leafRects p S).length = p.leaves := by
  induction p generalizing S with
  | leaf i => rfl
  | alice ask p₀ p₁ ih₀ ih₁ | bob ask p₀ p₁ ih₀ ih₁ =>
    simp [leafRects, KWProtocol.leaves, ih₀, ih₁]

theorem leafRects_length_le {n} (p : KWProtocol n) (S : Finset (WordPair n)) :
    (leafRects p S).length ≤ p.leaves := (leafRects_length_eq p S).le

theorem partitionFn_filter_bit (S : Finset U) (ask : U → Bool) (π ℓ : U → ℝ) (θ : ℝ) :
    partitionFn (S.filter fun u => ask u = false) π ℓ θ +
      partitionFn (S.filter fun u => ask u = true) π ℓ θ = partitionFn S π ℓ θ := by
  classical
  apply (partitionFn_split_conservation π ℓ θ ?_ ?_).symm
  · ext u
    cases h : ask u <;> simp [h]
  · exact Finset.disjoint_left.mpr fun u hu hv =>
      Bool.noConfusion ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)

theorem partitionFn_sum_leafRects_eq {n} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ) :
    ((leafRects p S).map (fun R => partitionFn R π ℓ θ)).sum = partitionFn S π ℓ θ := by
  induction p generalizing S with
  | leaf i => simp [leafRects]
  | alice ask p₀ p₁ ih₀ ih₁ | bob ask p₀ p₁ ih₀ ih₁ =>
    simp only [leafRects, List.map_append, List.sum_append, ih₀, ih₁]
    exact partitionFn_filter_bit S _ π ℓ θ

/-- Every input pair in a given leaf reaches the same output coordinate. -/
theorem leafRects_run_constant {n} (p : KWProtocol n) (S : Finset (WordPair n))
    {R : Finset (WordPair n)} (hR : R ∈ leafRects p S) :
    R ⊆ S ∧ ∃ i, ∀ z ∈ R, p.run z.1 z.2 = i := by
  induction p generalizing S with
  | leaf i =>
    simp only [leafRects, List.mem_singleton] at hR
    exact ⟨hR.le, i, fun _ _ => rfl⟩
  | alice ask p₀ p₁ ih₀ ih₁ | bob ask p₀ p₁ ih₀ ih₁ =>
    rcases List.mem_append.mp hR with hl | hr
    · obtain ⟨hsub, i, hi⟩ := ih₀ _ hl
      refine ⟨hsub.trans (Finset.filter_subset ..), i, fun z hz => ?_⟩
      simpa [KWProtocol.run, (Finset.mem_filter.mp (hsub hz)).2] using hi z hz
    · obtain ⟨hsub, i, hi⟩ := ih₁ _ hr
      refine ⟨hsub.trans (Finset.filter_subset ..), i, fun z hz => ?_⟩
      simpa [KWProtocol.run, (Finset.mem_filter.mp (hsub hz)).2] using hi z hz

def Monochromatic {n} (R : Finset (WordPair n)) : Prop :=
  ∃ i : Fin n, ∀ z ∈ R, z.1 i ≠ z.2 i

def IsCombRect {n} (R : Finset (WordPair n)) : Prop :=
  ∃ A B : Finset (Word n), R = A ×ˢ B

def IsMonoRect {n} (R : Finset (WordPair n)) : Prop := IsCombRect R ∧ Monochromatic R

theorem leafRects_subset {n} (p : KWProtocol n) (S : Finset (WordPair n)) :
    ∀ R ∈ leafRects p S, R ⊆ S := fun _ hR => (leafRects_run_constant p S hR).1

theorem leafRects_isCombRect {n} (p : KWProtocol n) (S : Finset (WordPair n))
    (hRect : IsCombRect S) : ∀ R ∈ leafRects p S, IsCombRect R := by
  induction p generalizing S with
  | leaf i => simpa [leafRects] using hRect
  | alice ask p₀ p₁ ih₀ ih₁ =>
    obtain ⟨A, B, rfl⟩ := hRect
    have split (b : Bool) : IsCombRect ((A ×ˢ B).filter fun z => ask z.1 = b) := by
      exact ⟨_, B, Finset.filter_product_left (fun x => ask x = b)⟩
    intro R hR
    exact (List.mem_append.mp hR).elim (ih₀ _ (split false) R) (ih₁ _ (split true) R)
  | bob ask p₀ p₁ ih₀ ih₁ =>
    obtain ⟨A, B, rfl⟩ := hRect
    have split (b : Bool) : IsCombRect ((A ×ˢ B).filter fun z => ask z.2 = b) := by
      exact ⟨A, _, Finset.filter_product_right (fun y => ask y = b)⟩
    intro R hR
    exact (List.mem_append.mp hR).elim (ih₀ _ (split false) R) (ih₁ _ (split true) R)

theorem leafRects_monochromatic {n} (p : KWProtocol n) (S : Finset (WordPair n))
    (solves : ∀ z ∈ S, z.1 (p.run z.1 z.2) ≠ z.2 (p.run z.1 z.2))
    {R : Finset (WordPair n)} (hR : R ∈ leafRects p S) : Monochromatic R := by
  obtain ⟨hsub, i, hi⟩ := leafRects_run_constant p S hR
  exact ⟨i, fun z hz => hi z hz ▸ solves z (hsub hz)⟩

theorem kw_protocol_dv_leaves_lower_bound {n} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hRect : IsCombRect S)
    (solves : ∀ z ∈ S, z.1 (p.run z.1 z.2) ≠ z.2 (p.run z.1 z.2))
    (cap : ∀ R ⊆ S, IsMonoRect R → partitionFn R π ℓ θ ≤ τ) :
    partitionFn S π ℓ θ ≤ (p.leaves : ℝ) * τ := by
  rw [← partitionFn_sum_leafRects_eq p]
  calc
    _ ≤ ((leafRects p S).map (fun _ => τ)).sum := by
      exact List.sum_le_sum fun R hR =>
        cap R (leafRects_subset p S R hR)
          ⟨leafRects_isCombRect p S hRect R hR, leafRects_monochromatic p S solves hR⟩
    _ = ((leafRects p S).length : ℝ) * τ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast leafRects_length_le p S) hτ.le

theorem kw_protocol_dv_depth_lower_bound {n} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hRect : IsCombRect S)
    (solves : ∀ z ∈ S, z.1 (p.run z.1 z.2) ≠ z.2 (p.run z.1 z.2))
    (cap : ∀ R ⊆ S, IsMonoRect R → partitionFn R π ℓ θ ≤ τ) :
    partitionFn S π ℓ θ ≤ (2 : ℝ) ^ p.depth * τ :=
  (kw_protocol_dv_leaves_lower_bound p S π ℓ θ hτ hRect solves cap).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast leaves_le_pow_depth p) hτ.le)

/-- A positive root mass gives the logarithmic depth bound directly. -/
theorem kw_protocol_dv_log_depth_lower_bound {n} (p : KWProtocol n) (S : Finset (WordPair n))
    (π ℓ : WordPair n → ℝ) (θ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hz : 0 < partitionFn S π ℓ θ)
    (hRect : IsCombRect S)
    (solves : ∀ z ∈ S, z.1 (p.run z.1 z.2) ≠ z.2 (p.run z.1 z.2))
    (cap : ∀ R ⊆ S, IsMonoRect R → partitionFn R π ℓ θ ≤ τ) :
    Real.log (partitionFn S π ℓ θ / τ) ≤ (p.depth : ℝ) * Real.log 2 := by
  have h := (div_le_iff₀ hτ).mpr (kw_protocol_dv_depth_lower_bound p S π ℓ θ hτ hRect solves cap)
  simpa only [Real.log_pow] using Real.log_le_log (div_pos hz hτ) h

/-! ## A four-state interpolation witness -/

def skewPrior : Fin 4 → ℝ := ![70 / 100, 15 / 100, 10 / 100, 5 / 100]

def skewLoss : Fin 4 → ℝ := ![0, 1, 2, 4]

theorem kw_dv_monotone_theta_witness :
    (∑ u, skewPrior u * skewLoss u) = 55 / 100 ∧
    (∑ u, skewPrior u * skewLoss u) < riskSensitiveValue Finset.univ skewPrior skewLoss 1 ∧
    riskSensitiveValue Finset.univ skewPrior skewLoss 1 ≤
      riskSensitiveValue Finset.univ skewPrior skewLoss 2 ∧
    riskSensitiveValue Finset.univ skewPrior skewLoss 2 < 4 := by
  have hπ : IsFullSupportPrior Finset.univ skewPrior := by
    constructor
    · intro u _
      fin_cases u <;> norm_num [skewPrior]
    · rw [Fin.sum_univ_four]
      change (70 / 100 + 15 / 100 + 10 / 100 + 5 / 100 : ℝ) = 1
      norm_num
  have mean : (∑ u, skewPrior u * skewLoss u) = 55 / 100 := by
    rw [Fin.sum_univ_four]
    change (70 / 100 * 0 + 15 / 100 * 1 + 10 / 100 * 2 + 5 / 100 * 4 : ℝ) = 55 / 100
    norm_num
  refine ⟨mean, ?_,
    riskSensitiveValue_mono_theta _ _ _ hπ (by norm_num) (by norm_num), ?_⟩
  · apply lt_of_le_of_ne (expected_le_riskSensitiveValue _ _ _ hπ (by norm_num))
    intro heq
    have hopt : dvObjective Finset.univ skewPrior skewLoss 1 skewPrior =
        riskSensitiveValue Finset.univ skewPrior skewLoss 1 := by
      simpa [dvObjective, ProbabilityCore.klDiv] using heq
    have fixed := (dvObjective_eq_riskSensitiveValue_iff _ _ _ _
      hπ (isSimplexDist_of_isFullSupportPrior hπ) (by norm_num)).mp hopt
    have hz := (eq_div_iff (partitionFn_pos _ _ skewLoss 1 hπ).ne').mp
      (fixed 0 (Finset.mem_univ _))
    have ho := (eq_div_iff (partitionFn_pos _ _ skewLoss 1 hπ).ne').mp
      (fixed 1 (Finset.mem_univ _))
    -- Equal prior and tilted weights would force the same exponential at 0 and 1.
    change skewPrior 0 * _ = skewPrior 0 * Real.exp (1 * skewLoss 0) at hz
    change skewPrior 1 * _ = skewPrior 1 * Real.exp (1 * skewLoss 1) at ho
    have hz' := mul_left_cancel₀ (hπ.1 0 (Finset.mem_univ _)).ne' hz
    have ho' := mul_left_cancel₀ (hπ.1 1 (Finset.mem_univ _)).ne' ho
    have eq := Real.exp_injective (hz'.symm.trans ho')
    norm_num [skewLoss] at eq
  · have upper : partitionFn Finset.univ skewPrior skewLoss 2 < Real.exp 8 := by
      calc
        _ < ∑ u, skewPrior u * Real.exp 8 := by
          apply Finset.sum_lt_sum
          · intro u hu
            apply mul_le_mul_of_nonneg_left _ (hπ.1 u hu).le
            apply Real.exp_le_exp.mpr
            fin_cases u <;> norm_num [skewLoss]
          · refine ⟨0, Finset.mem_univ _, mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
              (hπ.1 0 (Finset.mem_univ _))⟩
            norm_num [skewLoss]
        _ = _ := by rw [← Finset.sum_mul, hπ.2, one_mul]
    have hlog := Real.log_lt_log (partitionFn_pos _ _ _ _ hπ) upper
    rw [Real.log_exp] at hlog
    unfold riskSensitiveValue
    linarith

/-! ## Iterated KRW with an explicit depth margin -/

/-- `D k N` measures depth at iteration `k` and input size `N`. The law starts
with one copy and adds a copy of the fixed arity at each step. -/
def KRWAdditiveLaw (D : Nat → Nat → ℝ) (arity : Nat) (δ : ℝ) : Prop :=
  ∀ k : Nat, 1 ≤ k →
    D k (arity ^ k) + D 1 arity - δ ≤ D (k + 1) (arity ^ (k + 1))

theorem krw_iterated_depth_linear {D arity δ} (law : KRWAdditiveLaw D arity δ) (k : Nat) :
    D 1 arity + (k : ℝ) * (D 1 arity - δ) ≤ D (k + 1) (arity ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := law (k + 1) (by omega)
    push_cast
    linarith

/-- Each proposed logarithmic bound has its own strict margin premise. -/
theorem krw_conditional_escapes_nc1 {D arity δ} (law : KRWAdditiveLaw D arity δ)
    (ha : 2 ≤ arity) (c : ℝ)
    (margin : c * Real.log (arity : ℝ) / Real.log 2 < D 1 arity - δ) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, c * (Real.log ((arity ^ (k + 1) : Nat) : ℝ) / Real.log 2) <
      D (k + 1) (arity ^ (k + 1)) := by
  let slope := c * Real.log (arity : ℝ) / Real.log 2
  have gap : 0 < D 1 arity - δ - slope := sub_pos.mpr margin
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((slope - D 1 arity) / (D 1 arity - δ - slope))
  refine ⟨k₀, fun k hk => ?_⟩
  have overtakes := (div_lt_iff₀ gap).mp (hk₀.trans_le (Nat.cast_le.mpr hk))
  have ha' : (arity : ℝ) ≠ 0 := by exact_mod_cast (show arity ≠ 0 by omega)
  have logSize : Real.log ((arity ^ (k + 1) : Nat) : ℝ) =
      (k : ℝ) * Real.log arity + Real.log arity := by
    rw [Nat.cast_pow, pow_succ, Real.log_mul (pow_ne_zero _ ha') ha', Real.log_pow]
  rw [logSize]
  calc
    _ = (k : ℝ) * slope + slope := by unfold slope; ring
    _ < D 1 arity + (k : ℝ) * (D 1 arity - δ) := by linarith
    _ ≤ _ := krw_iterated_depth_linear law k

/-- If one depth function bounds the iterates witnessing every positive slope,
it exceeds every proposed eventual logarithmic upper bound. -/
theorem krw_superlog_escapes_every_nc1_constant (F : Nat → ℝ)
    (embeds : ∀ c : ℝ, 0 < c →
      ∃ (arity : Nat) (D : Nat → Nat → ℝ) (δ : ℝ),
        2 ≤ arity ∧ KRWAdditiveLaw D arity δ ∧
        c * (Real.log (arity : ℝ) / Real.log 2) < D 1 arity - δ ∧
        ∀ k, D (k + 1) (arity ^ (k + 1)) ≤ F (arity ^ (k + 1))) :
    ¬ ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧
      ∀ N, N₀ ≤ N → F N ≤ c * (Real.log (N : ℝ) / Real.log 2) := by
  rintro ⟨c, N₀, hc, hbound⟩
  obtain ⟨arity, D, δ, ha, law, margin, hle⟩ := embeds c hc
  obtain ⟨k₀, escapes⟩ := krw_conditional_escapes_nc1 law ha c (by rwa [mul_div_assoc])
  let k := max k₀ N₀
  have large : N₀ ≤ arity ^ (k + 1) := calc
    N₀ ≤ k + 1 := (le_max_right k₀ N₀).trans (Nat.le_succ k)
    _ ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    _ ≤ arity ^ (k + 1) := Nat.pow_le_pow_left ha _
  exact (escapes k (le_max_left k₀ N₀)).not_ge ((hle k).trans (hbound _ large))

/-- Two-bit parity attains depth two, exactly the coefficient-two threshold. -/
theorem krw_parity_two_threshold :
    IsLeast {d : Nat | ∃ φ : DeMorganFormula 2, φ.depth = d ∧ ∀ x, φ.eval x = parity 2 x} 2 ∧
      2 * (Real.log 2 / Real.log 2) = 2 := by
  refine ⟨⟨?_, ?_⟩, by rw [div_self (Real.log_pos (by norm_num)).ne', mul_one]⟩
  · refine ⟨.orF (.andF (.var 0) (.negVar 1)) (.andF (.negVar 0) (.var 1)), rfl, ?_⟩
    intro x
    change ((x 0 && !(x 1)) || (!(x 0) && x 1)) =
      (if x 0 then !(if x 1 then !false else false) else (if x 1 then !false else false))
    cases x 0 <;> cases x 1 <;> rfl
  · rintro d ⟨φ, rfl, computes⟩
    have bound := (parity_formula_leaves_quadratic (by decide) φ computes).2
    by_contra! small
    interval_cases φ.depth <;> norm_num at bound

/-! ## The cross-block correlation created by the outer XOR -/

/-- Majority of the three bits of the binary encoding of a block. -/
def blockMajority (x : Fin 8) : Bool :=
  let bit := x.val.testBit
  (bit 0 && bit 1) || (bit 0 && bit 2) || (bit 1 && bit 2)

def majorityXor (z : Fin 8 × Fin 8) : Bool := xor (blockMajority z.1) (blockMajority z.2)

def compatiblePairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun z => majorityXor z = true

/-- The prior on the 64 independent, equally likely block pairs. -/
def blockProductPrior (_ : Fin 8 × Fin 8) : ℝ := (1 / 8) * (1 / 8)

/-- Restrict the product prior to the event before normalizing it. -/
def conditionedBlocks (z : Fin 8 × Fin 8) : ℝ :=
  if majorityXor z then condPrior compatiblePairs blockProductPrior z else 0

def leftBlockMarginal (x : Fin 8) : ℝ := ∑ y, conditionedBlocks (x, y)

def rightBlockMarginal (y : Fin 8) : ℝ := ∑ x, conditionedBlocks (x, y)

theorem compatiblePairs_card : compatiblePairs.card = 32 := by decide

theorem conditionedBlocks_weight (z : Fin 8 × Fin 8) :
    conditionedBlocks z = if majorityXor z then 1 / 32 else 0 := by
  norm_num [conditionedBlocks, condPrior, subMass, blockProductPrior, compatiblePairs_card]

theorem blockMarginals_uniform :
    (∀ x, leftBlockMarginal x = 1 / 8) ∧ (∀ y, rightBlockMarginal y = 1 / 8) := by
  have rows : ∀ x : Fin 8, (Finset.univ.filter (fun y => majorityXor (x, y) = true)).card = 4 :=
    by decide
  have cols : ∀ y : Fin 8, (Finset.univ.filter (fun x => majorityXor (x, y) = true)).card = 4 :=
    by decide
  constructor
  · intro x
    simp only [leftBlockMarginal, conditionedBlocks_weight, ← Finset.sum_filter]
    norm_num [rows]
  · intro y
    simp only [rightBlockMarginal, conditionedBlocks_weight, ← Finset.sum_filter]
    norm_num [cols]

theorem krw_cross_block_correlation_wall :
    compatiblePairs.card = 32 ∧
    (∀ z, conditionedBlocks z = if majorityXor z then 1 / 32 else 0) ∧
    (∀ x, leftBlockMarginal x = 1 / 8) ∧ (∀ y, rightBlockMarginal y = 1 / 8) ∧
    (1 / 32 : ℝ) ≠ (1 / 8) * (1 / 8) ∧
    ProbabilityCore.klDiv Finset.univ conditionedBlocks
      (fun z => leftBlockMarginal z.1 * rightBlockMarginal z.2) = Real.log 2 ∧
    0 < Real.log 2 := by
  obtain ⟨left, right⟩ := blockMarginals_uniform
  refine ⟨compatiblePairs_card, conditionedBlocks_weight, left, right, by norm_num, ?_,
    Real.log_pos (by norm_num)⟩
  have ratio : Real.log (1 / 32) - Real.log ((1 / 8) * (1 / 8)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  unfold ProbabilityCore.klDiv
  calc
    _ = ∑ z : Fin 8 × Fin 8, if majorityXor z then (1 / 32) * Real.log 2 else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [conditionedBlocks_weight, left, right]
      cases majorityXor z with
      | false => exact zero_mul _
      | true => exact congrArg ((1 / 32 : ℝ) * ·) ratio
    _ = _ := by
      rw [← Finset.sum_filter]
      change (∑ _z ∈ compatiblePairs, (1 / 32 : ℝ) * Real.log 2) = _
      simp [compatiblePairs_card]

end

end CompositionalDepth
