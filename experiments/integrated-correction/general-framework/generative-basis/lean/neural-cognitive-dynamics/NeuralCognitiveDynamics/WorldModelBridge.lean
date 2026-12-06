import NeuralCognitiveDynamics.SuperpositionInterference
import WorldModelLanguage.NeuralToLanguage

/-!
# L1→L2 Embedding Bridge: `WorldModelLanguage.NeuralToLanguage` → `NeuralCognitiveDynamics.Superposition` (`Row WM7`)

Connects the discrete `import Init` integer-dictionary layer (`WorldModelLanguage.NeuralToLanguage`)
directly into the continuous finite-dimensional Euclidean geometry of
`NeuralCognitiveDynamics.Superposition` (`Fin d → ℝ`, standard 3 Mathlib axioms):

1. **`intVecToReal` & `scaledRealDict`:** Scales integer feature/dictionary vectors `v : Fin d → ℤ`
   by `1 / √S` into unit-norm real vectors (`PassThrough.eucSqNorm (intVecToReal S v) = 1` when
   `0 < S` and `dot v v = S`).
2. **`intCoherentDict_lifts_to_real_coherent`:** Lifts any integer `IsCoherentDict D S μ`
   (`0 < S`) directly to `IsCoherentDictionary (scaledRealDict S D) ((μ : ℝ) / (S : ℝ))`.
3. **`intSuperpose_embeds_to_real_superpose`:** Proves exact linearity preservation:
   `intVecToReal S (WML.superpose D a) = Superposition.superpose (scaledRealDict S D) (a · : ℝ)`.
4. **`real_sparse_readout_recovers_int_symbol_condensation`:** Invokes
   `Superposition.sparse_linear_readout_separates` by proof term to recover integer symbol
   condensation (`2 * δ < S * τ`) in `ℝᵈ`.
5. **`int_aliasing_embeds_to_real_blindness_wall`:** Embeds `WML.aliasDict` (`d = 2, M = 3`,
   `S = 25, μ = 15`) directly onto `Superposition.aliasDict` (`μ = 3/5`) and proves continuous
   `superposition_aliasing_blindness_wall` indistinguishability for all real probes.

Scope note: embeds discrete coherent integer dictionaries into continuous Euclidean `Fin d → ℝ`;
real-weight transformer superposition (`EX7`/`EX9`) remains bounded by empirical trials (`验 ⊭`),
and geometric separability never entails normative orientation (`独 ⊭`).
-/

namespace NeuralCognitiveDynamics.WorldModelBridge

open scoped BigOperators
open PassThrough
open NeuralCognitiveDynamics.Superposition

/-! ## §1. Exact Sum & Vector Scaling Embedding (`Fin d → ℤ` → `Fin d → ℝ`) -/

/-- Scale an integer vector `v : Fin d → ℤ` by `1 / √S` into `Fin d → ℝ`. -/
noncomputable def intVecToReal {d : ℕ} (S : ℤ) (v : Fin d → ℤ) : Fin d → ℝ :=
  fun k => (v k : ℝ) / Real.sqrt (S : ℝ)

/-- Scale an integer dictionary `D : Fin M → (Fin d → ℤ)` into `Fin M → (Fin d → ℝ)`. -/
noncomputable def scaledRealDict {M d : ℕ} (S : ℤ) (D : Fin M → Fin d → ℤ) : Fin M → (Fin d → ℝ) :=
  fun i => intVecToReal S (D i)

theorem wmlSumIdx_cast : ∀ (n : ℕ) (f : Fin n → ℤ),
    (WorldModelLanguage.NeuralToLanguage.sumIdx n f : ℝ) = ∑ i : Fin n, (f i : ℝ)
  | 0, _ => by simp [WorldModelLanguage.NeuralToLanguage.sumIdx]
  | n + 1, f => by
    change ((f ⟨0, Nat.zero_lt_succ n⟩ +
        WorldModelLanguage.NeuralToLanguage.sumIdx n (fun i => f i.succ) : ℤ) : ℝ) =
      ∑ i : Fin (n + 1), (f i : ℝ)
    rw [Int.cast_add, wmlSumIdx_cast n (fun i => f i.succ), Fin.sum_univ_succ]
    rfl

theorem absZ_cast (x : ℤ) : (WorldModelLanguage.NeuralToLanguage.absZ x : ℝ) = |(x : ℝ)| := by
  unfold WorldModelLanguage.NeuralToLanguage.absZ
  cases x with
  | ofNat n =>
    change ((n : ℤ) : ℝ) = |((n : ℤ) : ℝ)|
    rw [Int.cast_natCast]
    exact Eq.symm (abs_of_nonneg (Nat.cast_nonneg n))
  | negSucc n =>
    have hNeg : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      simp [Int.negSucc_eq]
    rw [hNeg, abs_neg]
    exact Eq.symm (abs_of_nonneg (by positivity))

theorem eucDot_intVecToReal {d : ℕ} {S : ℤ} (hS : 0 < S) (u v : Fin d → ℤ) :
    eucDot (intVecToReal S u) (intVecToReal S v) =
      ((WorldModelLanguage.NeuralToLanguage.dot u v : ℤ) : ℝ) / (S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have hSq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hS_pos)
  unfold eucDot intVecToReal WorldModelLanguage.NeuralToLanguage.dot
  rw [wmlSumIdx_cast]
  have hTerm : ∀ i : Fin d,
      ((u i : ℝ) / Real.sqrt (S : ℝ)) * ((v i : ℝ) / Real.sqrt (S : ℝ)) =
        ((u i * v i : ℤ) : ℝ) / (S : ℝ) := by
    intro i
    rw [div_mul_div_comm, hSq, Int.cast_mul]
  rw [Finset.sum_congr rfl fun i _ => hTerm i, ← Finset.sum_div]

theorem eucSqNorm_intVecToReal_unit {d : ℕ} {S : ℤ} (hS : 0 < S) (v : Fin d → ℤ)
    (hNorm : WorldModelLanguage.NeuralToLanguage.dot v v = S) :
    eucSqNorm (intVecToReal S v) = 1 := by
  have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hS)
  unfold eucSqNorm
  rw [eucDot_intVecToReal hS v v, hNorm, div_self hS_ne]

/-! ## §2. Lifting `IsCoherentDict` & Linear Superposition to `ℝᵈ` -/

/-- **Theorem 1 (`intCoherentDict_lifts_to_real_coherent`):**
Any coherent integer dictionary `IsCoherentDict D S μ` (`0 < S`) lifts directly under
`1 / √S`-normalization to `IsCoherentDictionary (scaledRealDict S D) ((μ : ℝ) / (S : ℝ))`. -/
theorem intCoherentDict_lifts_to_real_coherent {M d : ℕ}
    {D : Fin M → WorldModelLanguage.NeuralToLanguage.Vec d} {S μ : ℤ}
    (hCoh : WorldModelLanguage.NeuralToLanguage.IsCoherentDict D S μ) :
    IsCoherentDictionary (scaledRealDict S D) ((μ : ℝ) / (S : ℝ)) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hCoh.pos_diag
  refine ⟨fun i => eucSqNorm_intVecToReal_unit hCoh.pos_diag (D i) (hCoh.diag_eq i), ?_⟩
  intro i j hij
  unfold scaledRealDict
  rw [eucDot_intVecToReal hCoh.pos_diag (D i) (D j), abs_div, abs_of_pos hS_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hS_pos)
  rw [← absZ_cast]
  exact Int.cast_le.mpr (hCoh.off_bound i j (Fin.val_ne_of_ne hij))

/-- **Theorem 2 (`intSuperpose_embeds_to_real_superpose`):**
Integer linear superposition embeds identically into real Euclidean superposition in `Fin d → ℝ`. -/
theorem intSuperpose_embeds_to_real_superpose {M d : ℕ} (S : ℤ)
    (D : Fin M → WorldModelLanguage.NeuralToLanguage.Vec d) (a : Fin M → ℤ) :
    intVecToReal S (WorldModelLanguage.NeuralToLanguage.superpose D a) =
      superpose (scaledRealDict S D) (fun j => (a j : ℝ)) := by
  funext k
  unfold intVecToReal WorldModelLanguage.NeuralToLanguage.superpose
    superpose scaledRealDict
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [wmlSumIdx_cast, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, mul_div_assoc]
  rfl

/-! ## §3. Sparse Condensation Recovery in `ℝᵈ` & Continuous Aliasing Blindness Wall -/

private theorem offTargetMass_cast {M : ℕ} (a : Fin M → ℤ) (i : Fin M) :
    (WorldModelLanguage.NeuralToLanguage.offTargetMass a i : ℝ) =
      ∑ j ∈ Finset.univ.erase i, |(a j : ℝ)| := by
  unfold WorldModelLanguage.NeuralToLanguage.offTargetMass
  rw [wmlSumIdx_cast, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hSelf :
      (WorldModelLanguage.NeuralToLanguage.offDiagTerm i
        (fun j => WorldModelLanguage.NeuralToLanguage.absZ (a j)) i : ℝ) = 0 := by
    unfold WorldModelLanguage.NeuralToLanguage.offDiagTerm
    have hBeq : Nat.beq i.val i.val = true :=
      WorldModelLanguage.NeuralToLanguage.nat_beq_refl i.val
    rw [hBeq]
    simp
  rw [hSelf, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hBeqFalse : Nat.beq j.val i.val = false := by
    cases hB : Nat.beq j.val i.val
    · rfl
    · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hB)) hne
  unfold WorldModelLanguage.NeuralToLanguage.offDiagTerm
  rw [hBeqFalse]
  exact absZ_cast (a j)

/-- **Theorem 3 (`real_sparse_readout_recovers_int_symbol_condensation`):**
Lifts integer coherence (`2 * δ < S * τ`, `μ * offTargetMass a ≤ δ`) into `ℝᵈ` and invokes
`Superposition.sparse_linear_readout_separates` by direct proof term to separate inactive from
active embeddings across threshold `τ / 2`. -/
theorem real_sparse_readout_recovers_int_symbol_condensation {M d : ℕ}
    {D : Fin M → WorldModelLanguage.NeuralToLanguage.Vec d} {S μ τ δ : ℤ}
    (hCoh : WorldModelLanguage.NeuralToLanguage.IsCoherentDict D S μ)
    (i : Fin M) (a_pos a_neg : Fin M → ℤ)
    (hActive : τ ≤ a_pos i) (hInactive : a_neg i = 0)
    (hIntPos : μ * WorldModelLanguage.NeuralToLanguage.offTargetMass a_pos i ≤ δ)
    (hIntNeg : μ * WorldModelLanguage.NeuralToLanguage.offTargetMass a_neg i ≤ δ)
    (hMargin : 2 * δ < S * τ) :
    eucDot (scaledRealDict S D i)
        (intVecToReal S (WorldModelLanguage.NeuralToLanguage.superpose D a_neg)) < (τ : ℝ) / 2 ∧
    (τ : ℝ) / 2 <
      eucDot (scaledRealDict S D i)
        (intVecToReal S (WorldModelLanguage.NeuralToLanguage.superpose D a_pos)) := by
  have hCohR := intCoherentDict_lifts_to_real_coherent hCoh
  have hS_pos : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hCoh.pos_diag
  have hIntPosR : ((μ : ℝ) / (S : ℝ)) * ∑ j ∈ Finset.univ.erase i, |(a_pos j : ℝ)| ≤ (δ : ℝ) / (S : ℝ) := by
    rw [← offTargetMass_cast, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hS_pos)
    exact_mod_cast hIntPos
  have hIntNegR : ((μ : ℝ) / (S : ℝ)) * ∑ j ∈ Finset.univ.erase i, |(a_neg j : ℝ)| ≤ (δ : ℝ) / (S : ℝ) := by
    rw [← offTargetMass_cast, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hS_pos)
    exact_mod_cast hIntNeg
  have hMarginR : 2 * ((δ : ℝ) / (S : ℝ)) < (τ : ℝ) := by
    have hLt : (2 * δ : ℝ) < (S * τ : ℝ) := by exact_mod_cast hMargin
    rw [mul_div_assoc']
    exact (div_lt_iff₀ hS_pos).mpr (by linarith)
  have hSep := sparse_linear_readout_separates (scaledRealDict S D) ((μ : ℝ) / (S : ℝ))
    (τ : ℝ) ((δ : ℝ) / (S : ℝ)) hCohR i (fun j => (a_pos j : ℝ)) (fun j => (a_neg j : ℝ))
    (Int.cast_le.mpr hActive) (by simp [hInactive]) hIntPosR hIntNegR hMarginR
  rw [← intSuperpose_embeds_to_real_superpose S D a_neg,
    ← intSuperpose_embeds_to_real_superpose S D a_pos] at hSep
  exact hSep

/-- Exact identification of the embedded integer aliasing dictionary `WML.aliasDict` (`S = 25`)
with `Superposition.aliasDict` in `ℝ²`. -/
theorem scaled_wml_aliasDict_eq_real :
    scaledRealDict 25 WorldModelLanguage.NeuralToLanguage.aliasDict = aliasDict := by
  have hSqrt25 : Real.sqrt ((25 : ℤ) : ℝ) = 5 := by
    have h25 : ((25 : ℤ) : ℝ) = (5 : ℝ) ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  have h00 : WorldModelLanguage.NeuralToLanguage.aliasDict 0 0 = 5 := rfl
  have h01 : WorldModelLanguage.NeuralToLanguage.aliasDict 0 1 = 0 := rfl
  have h10 : WorldModelLanguage.NeuralToLanguage.aliasDict 1 0 = 3 := rfl
  have h11 : WorldModelLanguage.NeuralToLanguage.aliasDict 1 1 = 4 := rfl
  have h20 : WorldModelLanguage.NeuralToLanguage.aliasDict 2 0 = 3 := rfl
  have h21 : WorldModelLanguage.NeuralToLanguage.aliasDict 2 1 = -4 := rfl
  funext i k
  fin_cases i <;> fin_cases k
  · show (WorldModelLanguage.NeuralToLanguage.aliasDict 0 0 : ℝ) / Real.sqrt (25 : ℤ) = aliasDict 0 0
    rw [h00, hSqrt25]; norm_num [aliasDict]
  · show (WorldModelLanguage.NeuralToLanguage.aliasDict 0 1 : ℝ) / Real.sqrt (25 : ℤ) = aliasDict 0 1
    rw [h01]; norm_num [aliasDict]
  · show (WorldModelLanguage.NeuralToLanguage.aliasDict 1 0 : ℝ) / Real.sqrt (25 : ℤ) = aliasDict 1 0
    rw [h10, hSqrt25]; norm_num [aliasDict]
  · show (WorldModelLanguage.NeuralToLanguage.aliasDict 1 1 : ℝ) / Real.sqrt (25 : ℤ) = aliasDict 1 1
    rw [h11, hSqrt25]; norm_num [aliasDict]
  · show (WorldModelLanguage.NeuralToLanguage.aliasDict 2 0 : ℝ) / Real.sqrt (25 : ℤ) = aliasDict 2 0
    rw [h20, hSqrt25]; norm_num [aliasDict]
  · show (WorldModelLanguage.NeuralToLanguage.aliasDict 2 1 : ℝ) / Real.sqrt (25 : ℤ) = aliasDict 2 1
    rw [h21, hSqrt25]; norm_num [aliasDict]

/-- **Theorem 4 (`int_aliasing_embeds_to_real_blindness_wall`):**
Embeds `WorldModelLanguage.NeuralToLanguage.aliasDict` (`d = 2, M = 3`) directly into `ℝ²` as a
coherent continuous aliasing witness colliding identically across all real downstream probes. -/
theorem int_aliasing_embeds_to_real_blindness_wall :
    IsCoherentDictionary (scaledRealDict 25 WorldModelLanguage.NeuralToLanguage.aliasDict) (3 / 5) ∧
    intVecToReal 25 (WorldModelLanguage.NeuralToLanguage.superpose
        WorldModelLanguage.NeuralToLanguage.aliasDict
        (WorldModelLanguage.NeuralToLanguage.aliasWorldFeat true)) =
      intVecToReal 25 (WorldModelLanguage.NeuralToLanguage.superpose
          WorldModelLanguage.NeuralToLanguage.aliasDict
          (WorldModelLanguage.NeuralToLanguage.aliasWorldFeat false)) ∧
    (∀ probe : (Fin 2 → ℝ) → Prop,
      probe (intVecToReal 25 (WorldModelLanguage.NeuralToLanguage.superpose
          WorldModelLanguage.NeuralToLanguage.aliasDict
          (WorldModelLanguage.NeuralToLanguage.aliasWorldFeat true))) ↔
        probe (intVecToReal 25 (WorldModelLanguage.NeuralToLanguage.superpose
            WorldModelLanguage.NeuralToLanguage.aliasDict
            (WorldModelLanguage.NeuralToLanguage.aliasWorldFeat false)))) := by
  have hWall := superposition_aliasing_blindness_wall
  have hCohReal : IsCoherentDictionary
      (scaledRealDict 25 WorldModelLanguage.NeuralToLanguage.aliasDict) (3 / 5) := by
    rw [scaled_wml_aliasDict_eq_real]
    exact hWall.1
  have hEqVec :
      intVecToReal 25 (WorldModelLanguage.NeuralToLanguage.superpose
          WorldModelLanguage.NeuralToLanguage.aliasDict
          (WorldModelLanguage.NeuralToLanguage.aliasWorldFeat true)) =
      intVecToReal 25 (WorldModelLanguage.NeuralToLanguage.superpose
          WorldModelLanguage.NeuralToLanguage.aliasDict
          (WorldModelLanguage.NeuralToLanguage.aliasWorldFeat false)) := by
    funext k
    exact congrArg (fun z : ℤ => (z : ℝ) / Real.sqrt ((25 : ℤ) : ℝ))
      (WorldModelLanguage.NeuralToLanguage.aliasing_same_activation k)
  refine ⟨hCohReal, hEqVec, fun probe => by rw [hEqVec]⟩

end NeuralCognitiveDynamics.WorldModelBridge
