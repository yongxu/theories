import QuantumFrontierFoundations.AlgebraicQFTAndModularFlow
import UmegakiDPI.Corollaries
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Hyperfinite Powers `R_λ` Type `III_λ` Factors, Modular Flow, & Araki DPI (`CFP9AnalyticFrontiers.PowersTypeIIIFactors`)

Pillar `M1` of `CFP9b` (`CFP9AnalyticFrontiers`). Constructs the hyperfinite Powers `R_λ`
(`λ ∈ (0, 1)`) finite-cylinder matrix tensor algebra, direct-limit KMS state `ω_λ`, explicit
modular flow `σ_t^λ`, purified GNS representation and unbounded modular operator `Δ_λ^{it}` on
`L2Nat = ℓ²(ℕ, ℂ)`, `HasInfiniteIsometrySplit` / no-faithful-finite-trace obstructions contrasted
with Type I finite-slice traces, and Araki relative entropy data-processing contraction with
non-divergence vs. linear von Neumann entropy divergence:

1. **Finite-Cylinder Matrix Tensor Algebras & Direct-Limit State `ω_λ`:**
   - Single-site Powers weights `powersWeight lam i` (`1 / (1 + λ)` at `0`, `λ / (1 + λ)` at `1`),
     diagonal density `powersSingleSiteMat lam` (`IsPosDef` for `0 < λ`), and `n`-site product
     tensor algebras `Matrix (QubitConfig n) (QubitConfig n) ℂ` (`QubitConfig n := Fin n → Fin 2`)
     with `tensorProdMat : (Fin n → Matrix (Fin 2) (Fin 2) ℂ) → ...` preserving `1`, `*`, `ᴴ`,
     and `trace`.
   - Projective cylinder embeddings `embedCylinderMat {n m} (hnm : n ≤ m)` (`StarAlgHom`),
     inductive-limit core `PowersCylinderElem`, and direct-limit state `powersLimitExpect lam`
     proved invariant under stabilization (`powersCylinderExpect_embed`, `powersLimitExpect_embed`).
2. **Explicit Modular Flow `σ_t^λ`, Connes Period `2π / |log λ|`, & Exact `β = 1` KMS Balance:**
   - Modular Hamiltonian `powersModularGen lam n` and complex-time flow `sigmaFlow lam n z`
     via `QuantumFrontierFoundations.matrixFlow`.
   - Entrywise formula `sigmaFlow_entry`, direct-limit compatibility `sigmaFlow_embed`,
     sitewise tensor factorization `sigmaFlow_tensorProdMat`, Connes period
     `sigmaFlow_period` (`σ_{2π / (-log λ)} = id` for `0 < λ < 1`), and exact `β = 1` KMS balance
     (`powersCylinder_satisfies_kms` and `powersLimitExpect_kms`:
     `ω_λ(a * σ_i^λ(b)) = ω_λ(b * a)`).
3. **Purified GNS Representation on `L2Nat`, Unbounded `Δ_λ`, & Unitary Group `Δ_λ^{it}`:**
   - Explicit 4×4 single-site purification unitary `purifyU lam`, base-4 positional packing
     `splitModEquiv` / `fin4TupleEquiv`, and `StarAlgHom` embedding
     `gnsOp lam n : Matrix (QubitConfig n) (QubitConfig n) ℂ →⋆ₐ[ℂ] BoundedOpL2`
     satisfying `gnsOp_embed` and `inner ℂ (l2BasisVec 0) (gnsOp lam n A (l2BasisVec 0)) = ω_λ(A)`,
     defining `powersGNSVN lam : VonNeumannAlgebra L2Nat`.
   - Explicit modular unitary group `deltaPowIt lam t : BoundedOpL2` (`star * self = 1`,
     `self * star = 1`, fixes `l2BasisVec 0`, `deltaPowIt_add`), proved to implement `σ_t^λ` on
     every cylinder operator (`deltaPowIt_conj_gnsOp`), together with unboundedness of `Δ_λ`
     (`delta_unbounded_above` for `0 < λ < 1`) and linear growth of `‖powersModularGen lam n‖`.
4. **Infinite Isometry Splits, No Faithful Finite Trace (`Type III_λ`), & Type I Slice Contrast:**
   - Countable `HasInfiniteIsometrySplit` witnesses (`dyadicShift`) on `topVonNeumannAlgebra L2Nat`
     and `l2LeftVN` yielding `IsEmpty (FaithfulFiniteTrace _)` via
     `QuantumFrontierFoundations.typeIII_infinite_split_no_faithful_finite_trace`.
   - Direct `R_λ` (`λ ∈ (0, 1)`) obstructions: `powersLimitExpect_not_tracial` (`ω_λ(E01 * E10) ≠
     ω_λ(E10 * E01)`), `powers_no_kms_compatible_finite_trace` (any finite trace compatible with
     `β = 1` KMS forces `λ = 1`), and contrast with Type I finite-slice traces
     `powers_finite_slice_faithful_trace`.
5. **Araki Relative Entropy DPI Contraction & Non-Divergence vs. Linear Divergence:**
   - Tail partial-trace channel `partialTraceCylinderChannel` (`KrausChannel`), monotone
     finite-cylinder Umegaki relative entropy (`cylinderRelEnt_monotone` via `UmegakiDPI`),
     and Araki relative entropy `arakiRelEntENN` / `arakiRelEnt`.
   - Exact Araki DPI (`arakiRelEntENN_dpi`, `arakiRelEnt_dpi`) under cylinder-preserving CPTP
     `CylinderChannel`s.
   - Local-perturbation channel `appendPowersChannel` and `localPerturbSeq` proving constant
     non-divergent relative entropy (`localPerturb_relEnt_eq_const`, `arakiRelEnt_localPerturb_eq`),
     contrasted with linear divergence of finite-slice von Neumann entropy
     `vonNeumannEntropy (powersCylinderState lam h0 n) = n * S(ρ_λ^{(1)})`
     (`powersCylinder_vonNeumannEntropy_diverges`).

**Explicit Scope, Limitations & What Is Not Proved:**
- **No General Unbounded Tomita–Takesaki Construction:** Mathlib does not yet formalize general
  unbounded Tomita–Takesaki modular conjugation `J` and arbitrary-state `Δ^{it}` on general
  `VonNeumannAlgebra`s; modular flow and `Δ_λ^{it}` are constructed concretely on the hyperfinite
  Powers finite-cylinder core and its `L2Nat` GNS representation.
- **Strong-Operator Halving Limits Inside `powersGNSVN`:** Constructing the Murray–von Neumann /
  Powers halving isometries inside the weak-operator bicommutant `powersGNSVN lam` itself requires
  infinite strong-operator limits of typical-subspace partial isometries (AEP), which is NOT
  proved here; instead we give `HasInfiniteIsometrySplit` on `topVonNeumannAlgebra L2Nat` and
  `l2LeftVN`, plus direct algebraic `R_λ` non-traciality and no-KMS-trace obstructions for
  `λ ∈ (0, 1)`.
- **Model–World & Is–Ought Non-Entailments:** Finite cylinder logs `n ≤ N` never certify
  infinite-volume `Type III_λ` alignment (`powers_finite_prefix_not_entails_infinite_alignment`),
  and descriptive Powers / Araki dynamics never entail normative orientation
  (`powers_dynamics_not_entails_normative`). Never imports `UniversalKernel` or
  `CFP9DiscreteGaugeGravity`.
-/

namespace CFP9AnalyticFrontiers

open scoped BigOperators ENNReal NNReal Matrix Kronecker
open Filter Topology
open QuantumOperatorLayer
open UmegakiDPI
open InfiniteDimOperational
open OperationalSpace
open OperationalSpace.InfiniteDim
open QuantumFrontierFoundations
open Becoming.Kernel.Modal

/-! ## Section 1: Single-Site Powers State & Finite-Cylinder Matrix Tensor Algebra -/

section CylinderAlgebra

theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Single-site Powers weight `p_0 = 1 / (1 + λ)`, `p_1 = λ / (1 + λ)` on `Fin 2`. -/
noncomputable def powersWeight (lam : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 1 / (1 + lam) else lam / (1 + lam)

theorem powersWeight_zero (lam : ℝ) : powersWeight lam 0 = 1 / (1 + lam) := by
  simp [powersWeight]

theorem powersWeight_one (lam : ℝ) : powersWeight lam 1 = lam / (1 + lam) := by
  simp [powersWeight]

theorem powersWeight_pos {lam : ℝ} (h0 : 0 < lam) (i : Fin 2) : 0 < powersWeight lam i := by
  have hden : 0 < 1 + lam := by linarith
  unfold powersWeight
  split_ifs
  · exact div_pos one_pos hden
  · exact div_pos h0 hden

theorem powersWeight_lt_one {lam : ℝ} (h0 : 0 < lam) (i : Fin 2) : powersWeight lam i < 1 := by
  have hden : 0 < 1 + lam := by linarith
  unfold powersWeight
  split_ifs <;> rw [div_lt_one hden] <;> linarith

theorem powersWeight_sum {lam : ℝ} (h0 : 0 < lam) : (∑ i : Fin 2, powersWeight lam i) = 1 := by
  rw [Fin.sum_univ_two, powersWeight_zero, powersWeight_one]
  have hne : 1 + lam ≠ 0 := by linarith
  field_simp [hne]

theorem powersWeight_ratio {lam : ℝ} (h0 : 0 < lam) :
    powersWeight lam 1 / powersWeight lam 0 = lam := by
  rw [powersWeight_zero, powersWeight_one]
  have hne : 1 + lam ≠ 0 := by linarith
  field_simp [hne]

/-- Single-site diagonal density matrix `diag(1/(1+λ), λ/(1+λ))`. -/
noncomputable def powersSingleSiteMat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 => (powersWeight lam i : ℂ)

theorem powersSingleSiteMat_isPosDef {lam : ℝ} (h0 : 0 < lam) :
    IsPosDef (powersSingleSiteMat lam) :=
  IsPosDef.diagonal (powersWeight_pos h0)

/-- Single-site normalized `DensityState (Fin 2)` for parameter `0 < λ`. -/
noncomputable def powersSingleSiteState (lam : ℝ) (h0 : 0 < lam) : DensityState (Fin 2) where
  mat := powersSingleSiteMat lam
  psd := (powersSingleSiteMat_isPosDef h0).psd
  trace_one := by
    rw [powersSingleSiteMat, Matrix.trace_diagonal, ← Complex.ofReal_sum, powersWeight_sum h0,
      Complex.ofReal_one]

/-- Finite-cylinder qubit configuration index `Fin n → Fin 2`. -/
abbrev QubitConfig (n : ℕ) : Type := Fin n → Fin 2

/-- Tensor product of `n` single-qubit matrices `Fin n → Matrix (Fin 2) (Fin 2) ℂ` acting on
`QubitConfig n`. -/
def tensorProdMat {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, A i (x i) (y i)

theorem tensorProdMat_one (n : ℕ) :
    tensorProdMat (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tensorProdMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      apply hxy
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    obtain ⟨i₀, hi₀⟩ := hex
    rw [if_neg hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

theorem tensorProdMat_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorProdMat A * tensorProdMat B = tensorProdMat (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, tensorProdMat, Matrix.of_apply]
  calc
    ∑ y : QubitConfig n, (∏ i : Fin n, A i (x i) (y i)) * (∏ i : Fin n, B i (y i) (z i))
        = ∑ y : QubitConfig n, ∏ i : Fin n, A i (x i) (y i) * B i (y i) (z i) := by
      refine Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin n, ∑ s : Fin 2, A i (x i) s * B i s (z i) :=
      (Fintype.prod_sum fun i s => A i (x i) s * B i s (z i)).symm

theorem tensorProdMat_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorProdMat A)ᴴ = tensorProdMat (fun i => (A i)ᴴ) := by
  ext x y
  simp only [tensorProdMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem tensorProdMat_trace {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorProdMat A).trace = ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProdMat, Matrix.of_apply]
  exact (Fintype.prod_sum fun i s => A i s s).symm

theorem tensorProdMat_diagonal {n : ℕ} (d : Fin n → Fin 2 → ℂ) :
    tensorProdMat (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x : QubitConfig n => ∏ i : Fin n, d i (x i)) := by
  ext x y
  simp only [tensorProdMat, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      apply hxy
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    obtain ⟨i₀, hi₀⟩ := hex
    rw [if_neg hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- `n`-site diagonal product weight `∏ i, powersWeight lam (x i)`. -/
noncomputable def cylinderProdWeight (lam : ℝ) {n : ℕ} (x : QubitConfig n) : ℝ :=
  ∏ i : Fin n, powersWeight lam (x i)

theorem cylinderProdWeight_pos {lam : ℝ} (h0 : 0 < lam) {n : ℕ} (x : QubitConfig n) :
    0 < cylinderProdWeight lam x :=
  Finset.prod_pos fun i _ => powersWeight_pos h0 (x i)

theorem cylinderProdWeight_sum {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    (∑ x : QubitConfig n, cylinderProdWeight lam x) = 1 := by
  unfold cylinderProdWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : Fin 2) => powersWeight lam s)]
  exact Finset.prod_eq_one fun _ _ => powersWeight_sum h0

/-- `n`-site Powers product density matrix `ρ_λ^{⊗ n}`. -/
noncomputable def powersCylinderMat (lam : ℝ) (n : ℕ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  tensorProdMat (fun _ : Fin n => powersSingleSiteMat lam)

theorem powersCylinderMat_eq_diagonal (lam : ℝ) (n : ℕ) :
    powersCylinderMat lam n =
      Matrix.diagonal (fun x : QubitConfig n => (cylinderProdWeight lam x : ℂ)) := by
  unfold powersCylinderMat powersSingleSiteMat cylinderProdWeight
  rw [tensorProdMat_diagonal]
  congr 1
  funext x
  rw [Complex.ofReal_prod]

theorem powersCylinderMat_isPosDef {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    IsPosDef (powersCylinderMat lam n) := by
  rw [powersCylinderMat_eq_diagonal]
  exact IsPosDef.diagonal (cylinderProdWeight_pos h0)

/-- `n`-site Powers density state `ρ_λ^{(n)}`. -/
noncomputable def powersCylinderState (lam : ℝ) (h0 : 0 < lam) (n : ℕ) :
    DensityState (QubitConfig n) where
  mat := powersCylinderMat lam n
  psd := (powersCylinderMat_isPosDef h0 n).psd
  trace_one := by
    rw [powersCylinderMat_eq_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      cylinderProdWeight_sum h0 n, Complex.ofReal_one]

/-- Finite-cylinder expectation functional `ω_λ^{(n)}(A) = Tr(ρ_λ^{(n)} A)`. -/
noncomputable def powersCylinderExpect (lam : ℝ) (n : ℕ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ →ₗ[ℂ] ℂ where
  toFun A := (powersCylinderMat lam n * A).trace
  map_add' A B := by simp only [Matrix.mul_add, Matrix.trace_add]
  map_smul' c A := by simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem powersCylinderExpect_apply (lam : ℝ) (n : ℕ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    powersCylinderExpect lam n A = (powersCylinderMat lam n * A).trace :=
  rfl

theorem powersCylinderExpect_tensorProdMat (lam : ℝ) (n : ℕ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    powersCylinderExpect lam n (tensorProdMat A) =
      ∏ i : Fin n, (powersSingleSiteMat lam * A i).trace := by
  rw [powersCylinderExpect_apply, powersCylinderMat, tensorProdMat_mul, tensorProdMat_trace]

/-! ### Direct-Limit Cylinder Embeddings (`n ≤ m`) & Inductive Core `PowersCylinderElem` -/

/-- Tail indices `{ j : Fin m // n ≤ j.1 }` complementary to `Fin n` inside `Fin m`. -/
abbrev TailIdx (n m : ℕ) : Type := { j : Fin m // n ≤ j.1 }

/-- Restrict a configuration `x : QubitConfig m` to the first `n` sites (`hnm : n ≤ m`). -/
def restrictConfig {n m : ℕ} (hnm : n ≤ m) (x : QubitConfig m) : QubitConfig n :=
  fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩

/-- Extract the tail configuration on `{ j : Fin m // n ≤ j.1 }`. -/
def tailConfig {n m : ℕ} (x : QubitConfig m) : TailIdx n m → Fin 2 :=
  fun j => x j.1

/-- Join a prefix configuration and a tail configuration into `QubitConfig m`. -/
def joinConfig {n m : ℕ} (p : QubitConfig n × (TailIdx n m → Fin 2)) : QubitConfig m :=
  fun j => if hj : j.1 < n then p.1 ⟨j.1, hj⟩ else p.2 ⟨j, Nat.le_of_not_lt hj⟩

/-- Equivalence `QubitConfig m ≃ QubitConfig n × (TailIdx n m → Fin 2)` for `n ≤ m`. -/
def splitConfigEquiv {n m : ℕ} (hnm : n ≤ m) :
    QubitConfig m ≃ QubitConfig n × (TailIdx n m → Fin 2) where
  toFun x := (restrictConfig hnm x, tailConfig x)
  invFun := joinConfig
  left_inv x := by
    funext j
    dsimp only [joinConfig, restrictConfig, tailConfig]
    split_ifs with hj
    · exact congrArg x (Fin.ext rfl)
    · rfl
  right_inv p := by
    rcases p with ⟨x, t⟩
    ext i
    · dsimp only [restrictConfig, joinConfig]
      rw [dif_pos i.2]
    · dsimp only [tailConfig, joinConfig]
      rw [dif_neg (Nat.not_lt.mpr i.2)]

theorem joinConfig_restrict {n m : ℕ} (x : QubitConfig n) (t : TailIdx n m → Fin 2)
    (hnm : n ≤ m) :
    restrictConfig hnm (joinConfig (x, t)) = x :=
  congrArg Prod.fst ((splitConfigEquiv hnm).right_inv (x, t))

theorem joinConfig_tail {n m : ℕ} (x : QubitConfig n) (t : TailIdx n m → Fin 2)
    (hnm : n ≤ m) :
    tailConfig (joinConfig (x, t)) = t :=
  congrArg Prod.snd ((splitConfigEquiv hnm).right_inv (x, t))

/-- Equivalence splitting `Fin m` into `Fin n ⊕ TailIdx n m` for `n ≤ m`. -/
def splitFinEquiv {n m : ℕ} (hnm : n ≤ m) : Fin n ⊕ TailIdx n m ≃ Fin m where
  toFun
    | Sum.inl i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩
    | Sum.inr j => j.1
  invFun j := if hj : j.1 < n then Sum.inl ⟨j.1, hj⟩ else Sum.inr ⟨j, Nat.le_of_not_lt hj⟩
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only
      rw [dif_pos i.2]
    | inr j =>
      dsimp only
      rw [dif_neg (Nat.not_lt.mpr j.2)]
  right_inv j := by
    dsimp only
    split_ifs with hj <;> exact Fin.ext rfl

theorem cylinderProdWeight_split {lam : ℝ} {n m : ℕ} (hnm : n ≤ m) (x : QubitConfig m) :
    cylinderProdWeight lam x =
      cylinderProdWeight lam (restrictConfig hnm x) *
        ∏ j : TailIdx n m, powersWeight lam (tailConfig x j) := by
  unfold cylinderProdWeight restrictConfig tailConfig
  rw [← (splitFinEquiv hnm).prod_comp, Fintype.prod_sum_type]
  rfl

section
open Classical

/-- Unital `⋆`-embedding of level-`n` matrix observables into level `m ≥ n` (`M ↦ M ⊗ 1_{m-n}`). -/
noncomputable def embedCylinderMat {n m : ℕ} (hnm : n ≤ m)
    (M : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    Matrix (QubitConfig m) (QubitConfig m) ℂ :=
  Matrix.of fun x y =>
    if tailConfig (n := n) x = tailConfig (n := n) y then
      M (restrictConfig hnm x) (restrictConfig hnm y)
    else 0

end

theorem embedCylinderMat_one {n m : ℕ} (hnm : n ≤ m) :
    embedCylinderMat hnm (1 : Matrix (QubitConfig n) (QubitConfig n) ℂ) = 1 := by
  classical
  ext x y
  simp only [embedCylinderMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hneq : tailConfig (n := n) x ≠ tailConfig (n := n) y ∨
        restrictConfig hnm x ≠ restrictConfig hnm y := by
      by_contra hboth
      push Not at hboth
      apply hxy
      exact (splitConfigEquiv hnm).injective (Prod.ext hboth.2 hboth.1)
    rcases hneq with ht | hr
    · rw [if_neg ht, if_neg hxy]
    · simp [hr, hxy]

theorem embedCylinderMat_mul {n m : ℕ} (hnm : n ≤ m)
    (A B : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    embedCylinderMat hnm (A * B) = embedCylinderMat hnm A * embedCylinderMat hnm B := by
  classical
  ext x z
  simp only [embedCylinderMat, Matrix.of_apply, Matrix.mul_apply]
  rw [← (splitConfigEquiv hnm).symm.sum_comp]
  change _ = ∑ p : QubitConfig n × (TailIdx n m → Fin 2),
    (if tailConfig (n := n) x = tailConfig (joinConfig p) then
        A (restrictConfig hnm x) (restrictConfig hnm (joinConfig p)) else 0) *
      (if tailConfig (joinConfig p) = tailConfig z then
        B (restrictConfig hnm (joinConfig p)) (restrictConfig hnm z) else 0)
  simp_rw [joinConfig_restrict _ _ hnm, joinConfig_tail _ _ hnm]
  rw [Fintype.sum_prod_type]
  by_cases hxz : tailConfig (n := n) x = tailConfig (n := n) z
  · rw [if_pos hxz]
    calc
      ∑ y : QubitConfig n, A (restrictConfig hnm x) y * B y (restrictConfig hnm z)
          = ∑ y : QubitConfig n,
              ∑ t : TailIdx n m → Fin 2,
                (if tailConfig x = t then A (restrictConfig hnm x) y else 0) *
                  (if t = tailConfig z then B y (restrictConfig hnm z) else 0) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (tailConfig z)]
        · simp [hxz]
        · intro t _ ht
          simp [ht]
        · intro hmem
          exact absurd (Finset.mem_univ (tailConfig z)) hmem
      _ = _ := rfl
  · rw [if_neg hxz]
    symm
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : tailConfig x = t
    · have h2 : t ≠ tailConfig z := fun h => hxz (h1.trans h)
      simp [h1, h2]
    · simp [h1]

theorem embedCylinderMat_conjTranspose {n m : ℕ} (hnm : n ≤ m)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    (embedCylinderMat hnm A)ᴴ = embedCylinderMat hnm Aᴴ := by
  classical
  ext x y
  simp only [embedCylinderMat, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases hxy : tailConfig (n := n) x = tailConfig (n := n) y
  · rw [if_pos hxy.symm, if_pos hxy]
  · rw [if_neg (Ne.symm hxy), if_neg hxy, star_zero]

/-- Unital `⋆`-algebra homomorphism `embedCylinderHom hnm` from level `n` to level `m ≥ n`. -/
noncomputable def embedCylinderHom {n m : ℕ} (hnm : n ≤ m) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ →⋆ₐ[ℂ]
      Matrix (QubitConfig m) (QubitConfig m) ℂ where
  toFun := embedCylinderMat hnm
  map_one' := embedCylinderMat_one hnm
  map_mul' := embedCylinderMat_mul hnm
  map_zero' := by
    classical
    ext x y
    simp [embedCylinderMat, Matrix.of_apply]
  map_add' A B := by
    classical
    ext x y
    simp only [embedCylinderMat, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  commutes' c := by
    classical
    ext x y
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul]
    rw [← embedCylinderMat_one hnm]
    simp only [embedCylinderMat, Matrix.of_apply]
    split_ifs <;> simp
  map_star' A := (embedCylinderMat_conjTranspose hnm A).symm

theorem embedCylinderMat_refl (n : ℕ) (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    embedCylinderMat (le_refl n) A = A := by
  classical
  ext x y
  simp only [embedCylinderMat, Matrix.of_apply]
  have ht : tailConfig (n := n) (m := n) x = tailConfig y := by
    funext j
    exact absurd j.2 (Nat.not_le.mpr j.1.2)
  rw [if_pos ht]
  rfl

theorem embedCylinderMat_trans {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    embedCylinderMat hmk (embedCylinderMat hnm A) = embedCylinderMat (le_trans hnm hmk) A := by
  classical
  ext x y
  simp only [embedCylinderMat, Matrix.of_apply]
  by_cases hk : tailConfig (n := n) x = tailConfig (n := n) y
  · have hm : tailConfig (n := m) x = tailConfig (n := m) y := by
      funext j
      exact congrFun hk ⟨j.1, le_trans hnm j.2⟩
    have hr : tailConfig (n := n) (restrictConfig hmk x) =
        tailConfig (n := n) (restrictConfig hmk y) := by
      funext j
      exact congrFun hk ⟨⟨j.1.1, Nat.lt_of_lt_of_le j.1.2 hmk⟩, j.2⟩
    rw [if_pos hm, if_pos hr, if_pos hk]
    rfl
  · rw [if_neg hk]
    by_cases hm : tailConfig (n := m) x = tailConfig (n := m) y
    · rw [if_pos hm]
      have hnr : tailConfig (n := n) (restrictConfig hmk x) ≠
          tailConfig (n := n) (restrictConfig hmk y) := by
        intro hEq
        apply hk
        funext j
        by_cases hjm : j.1.1 < m
        · exact congrFun hEq ⟨⟨j.1.1, hjm⟩, j.2⟩
        · exact congrFun hm ⟨j.1, Nat.le_of_not_lt hjm⟩
      rw [if_neg hnr]
    · rw [if_neg hm]

/-- **Projective Consistency of `ω_λ` (`powersCylinderExpect_embed`):**
For every `n ≤ m` and `A : Matrix (QubitConfig n) (QubitConfig n) ℂ`,
`ω_λ^{(m)}(embedCylinderMat hnm A) = ω_λ^{(n)}(A)`. -/
theorem powersCylinderExpect_embed {lam : ℝ} (h0 : 0 < lam) {n m : ℕ} (hnm : n ≤ m)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    powersCylinderExpect lam m (embedCylinderMat hnm A) = powersCylinderExpect lam n A := by
  simp only [powersCylinderExpect_apply, powersCylinderMat_eq_diagonal]
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, embedCylinderMat, Matrix.of_apply]
  simp only [if_true]
  rw [← (splitConfigEquiv hnm).symm.sum_comp]
  have hSumEq : (∑ p : QubitConfig n × (TailIdx n m → Fin 2),
      (cylinderProdWeight lam (joinConfig p) : ℂ) *
        A (restrictConfig hnm (joinConfig p)) (restrictConfig hnm (joinConfig p))) =
      ∑ x : QubitConfig n, (cylinderProdWeight lam x : ℂ) * A x x := by
    rw [Fintype.sum_prod_type]
    have hTerm : ∀ x : QubitConfig n,
        (∑ t : TailIdx n m → Fin 2,
          (cylinderProdWeight lam (joinConfig (x, t)) : ℂ) *
            A (restrictConfig hnm (joinConfig (x, t)))
              (restrictConfig hnm (joinConfig (x, t)))) =
          (cylinderProdWeight lam x : ℂ) * A x x := by
      intro x
      have hSplit : ∀ t : TailIdx n m → Fin 2,
          (cylinderProdWeight lam (joinConfig (x, t)) : ℂ) *
              A (restrictConfig hnm (joinConfig (x, t)))
                (restrictConfig hnm (joinConfig (x, t))) =
            ((∏ j : TailIdx n m, (powersWeight lam (t j) : ℂ))) *
              ((cylinderProdWeight lam x : ℂ) * A x x) := by
        intro t
        rw [cylinderProdWeight_split hnm (joinConfig (x, t)), joinConfig_restrict x t hnm,
          joinConfig_tail x t hnm, Complex.ofReal_mul, Complex.ofReal_prod]
        ring
      simp_rw [hSplit, ← Finset.sum_mul]
      have hTailOne : (∑ t : TailIdx n m → Fin 2, ∏ j : TailIdx n m, (powersWeight lam (t j) : ℂ)) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : TailIdx n m) (s : Fin 2) => (powersWeight lam s : ℂ))]
        refine Finset.prod_eq_one fun _ _ => ?_
        rw [← Complex.ofReal_sum, powersWeight_sum h0, Complex.ofReal_one]
      rw [hTailOne, one_mul]
    exact Finset.sum_congr rfl fun x _ => hTerm x
  simpa [Matrix.mul_apply] using hSumEq

set_option genSizeOfSpec false in
/-- Element of the direct-limit cylinder `⋆`-algebra `⋃_n M_{2^n}(ℂ)`. -/
structure PowersCylinderElem where
  level : ℕ
  mat : Matrix (QubitConfig level) (QubitConfig level) ℂ

/-- Construct a `PowersCylinderElem` from a finite-cylinder tensor `Fin n → Matrix (Fin 2) (Fin 2) ℂ`. -/
def PowersCylinderElem.ofTensor (n : ℕ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    PowersCylinderElem where
  level := n
  mat := tensorProdMat A

/-- Lift a `PowersCylinderElem` to any higher cylinder level `m ≥ a.level`. -/
noncomputable def PowersCylinderElem.liftTo (a : PowersCylinderElem) (m : ℕ) (hm : a.level ≤ m) :
    Matrix (QubitConfig m) (QubitConfig m) ℂ :=
  embedCylinderMat hm a.mat

/-- Cylinder equivalence: two elements agree after stabilizing to a common finite cylinder level. -/
def CylinderEquiv (a b : PowersCylinderElem) : Prop :=
  ∃ (m : ℕ) (ha : a.level ≤ m) (hb : b.level ≤ m), a.liftTo m ha = b.liftTo m hb

/-- Direct-limit multiplication on `PowersCylinderElem` at `max a.level b.level`. -/
noncomputable def PowersCylinderElem.mul (a b : PowersCylinderElem) : PowersCylinderElem where
  level := max a.level b.level
  mat := a.liftTo (max a.level b.level) (le_max_left _ _) *
    b.liftTo (max a.level b.level) (le_max_right _ _)

/-- Direct-limit addition on `PowersCylinderElem` at `max a.level b.level`. -/
noncomputable def PowersCylinderElem.add (a b : PowersCylinderElem) : PowersCylinderElem where
  level := max a.level b.level
  mat := a.liftTo (max a.level b.level) (le_max_left _ _) +
    b.liftTo (max a.level b.level) (le_max_right _ _)

/-- Scalar multiplication on `PowersCylinderElem`. -/
def PowersCylinderElem.smul (c : ℂ) (a : PowersCylinderElem) : PowersCylinderElem where
  level := a.level
  mat := c • a.mat

/-- Involution (`star`) on `PowersCylinderElem`. -/
noncomputable def PowersCylinderElem.star (a : PowersCylinderElem) : PowersCylinderElem where
  level := a.level
  mat := a.matᴴ

/-- Direct-limit Powers state `ω_λ` evaluated on any `PowersCylinderElem`. -/
noncomputable def powersLimitExpect (lam : ℝ) (a : PowersCylinderElem) : ℂ :=
  powersCylinderExpect lam a.level a.mat

theorem powersLimitExpect_liftTo {lam : ℝ} (h0 : 0 < lam) (a : PowersCylinderElem)
    {m : ℕ} (hm : a.level ≤ m) :
    powersCylinderExpect lam m (a.liftTo m hm) = powersLimitExpect lam a :=
  powersCylinderExpect_embed h0 hm a.mat

theorem powersLimitExpect_well_defined {lam : ℝ} (h0 : 0 < lam)
    {a b : PowersCylinderElem} (hEq : CylinderEquiv a b) :
    powersLimitExpect lam a = powersLimitExpect lam b := by
  obtain ⟨m, ha, hb, hmat⟩ := hEq
  rw [← powersLimitExpect_liftTo h0 a ha, ← powersLimitExpect_liftTo h0 b hb, hmat]

end CylinderAlgebra

/-! ## Section 2: Modular Flow `σ_t^λ`, Connes Period, & Exact `β = 1` KMS Balance -/

section ModularFlowAndKMS

/-- Hamming count of `1`s in `x : QubitConfig n`. -/
def qubitHammingWeight {n : ℕ} (x : QubitConfig n) : ℕ :=
  ∑ i : Fin n, if x i = 1 then 1 else 0

theorem cylinderProdWeight_eq_pow {lam : ℝ} (h0 : 0 < lam) {n : ℕ} (x : QubitConfig n) :
    cylinderProdWeight lam x =
      (1 / (1 + lam)) ^ n * lam ^ qubitHammingWeight x := by
  have hden : (1 + lam) ≠ 0 := by linarith
  have hSite : ∀ i : Fin n,
      powersWeight lam (x i) = (1 / (1 + lam)) * lam ^ (if x i = 1 then 1 else 0) := by
    intro i
    rcases fin2_eq_zero_or_one (x i) with hxi | hxi
    · simp [hxi, powersWeight_zero]
    · simp [hxi, powersWeight_one, div_eq_mul_inv, mul_comm]
  unfold cylinderProdWeight qubitHammingWeight
  simp_rw [hSite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

/-- Modular Hamiltonian `K_n = -log (ρ_λ^{(n)})` on `Matrix (QubitConfig n) (QubitConfig n) ℂ`. -/
noncomputable def powersModularGen (lam : ℝ) (n : ℕ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  Matrix.diagonal fun x : QubitConfig n => ((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ)

/-- Complex-time modular flow `σ_z^λ(A) = exp(i z K_n) A exp(-i z K_n)` on level `n`. -/
noncomputable def sigmaFlow (lam : ℝ) (n : ℕ) (z : ℂ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ →ₗ[ℂ]
      Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  matrixFlow (powersModularGen lam n) z

theorem powersModularGen_exp_diag (lam : ℝ) (n : ℕ) (z : ℂ) :
    NormedSpace.exp (z • powersModularGen lam n) =
      Matrix.diagonal (fun x : QubitConfig n =>
        Complex.exp (z * ((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ))) := by
  unfold powersModularGen
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext x
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]

/-- Explicit entrywise formula for `σ_z^λ(A)` on level `n`. -/
theorem sigmaFlow_entry (lam : ℝ) (n : ℕ) (z : ℂ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) (x y : QubitConfig n) :
    sigmaFlow lam n z A x y =
      Complex.exp (Complex.I * z *
        (((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ) -
          ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ))) * A x y := by
  change (NormedSpace.exp ((Complex.I * z) • powersModularGen lam n) * A *
      NormedSpace.exp (-(Complex.I * z) • powersModularGen lam n)) x y = _
  rw [powersModularGen_exp_diag, powersModularGen_exp_diag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hexp : Complex.exp (Complex.I * z * ((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * z) * ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * z *
        (((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ) -
          ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (Complex.I * z * ((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ)) * A x y *
        Complex.exp (-(Complex.I * z) * ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ))
        = (Complex.exp (Complex.I * z * ((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * z) * ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ))) *
            A x y := by ring
    _ = _ := by rw [hexp]

/-- Explicit difference of modular eigenvalues in terms of Hamming weights. -/
theorem modularGen_diff_eq_hamming {lam : ℝ} (h0 : 0 < lam) {n : ℕ} (x y : QubitConfig n) :
    (-Real.log (cylinderProdWeight lam x)) - (-Real.log (cylinderProdWeight lam y)) =
      ((qubitHammingWeight x : ℝ) - (qubitHammingWeight y : ℝ)) * (-Real.log lam) := by
  have hden : 0 < 1 + lam := by linarith
  have hbase_pos : 0 < (1 / (1 + lam)) ^ n := pow_pos (div_pos one_pos hden) n
  have hlamx_pos : 0 < lam ^ qubitHammingWeight x := pow_pos h0 _
  have hlamy_pos : 0 < lam ^ qubitHammingWeight y := pow_pos h0 _
  rw [cylinderProdWeight_eq_pow h0 x, cylinderProdWeight_eq_pow h0 y,
    Real.log_mul hbase_pos.ne' hlamx_pos.ne', Real.log_mul hbase_pos.ne' hlamy_pos.ne']
  simp_rw [Real.log_pow]
  ring

theorem sigmaFlow_zero (lam : ℝ) (n : ℕ) (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    sigmaFlow lam n 0 A = A := by
  ext x y
  rw [sigmaFlow_entry]
  simp

theorem sigmaFlow_add (lam : ℝ) (n : ℕ) (z w : ℂ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    sigmaFlow lam n (z + w) A = sigmaFlow lam n z (sigmaFlow lam n w A) := by
  ext x y
  rw [sigmaFlow_entry, sigmaFlow_entry, sigmaFlow_entry, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- `σ_z^λ` commutes with all direct-limit cylinder embeddings (`embedCylinderMat hnm`),
making `σ_z^λ` well-defined on the entire inductive-limit cylinder core. -/
theorem sigmaFlow_embed {lam : ℝ} (h0 : 0 < lam) {n m : ℕ} (hnm : n ≤ m) (z : ℂ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    sigmaFlow lam m z (embedCylinderMat hnm A) = embedCylinderMat hnm (sigmaFlow lam n z A) := by
  classical
  ext x y
  rw [sigmaFlow_entry]
  simp only [embedCylinderMat, Matrix.of_apply]
  by_cases ht : tailConfig (n := n) x = tailConfig (n := n) y
  · rw [if_pos ht, if_pos ht, sigmaFlow_entry]
    congr 1
    have hw_tail : (∏ j : TailIdx n m, powersWeight lam (tailConfig x j)) =
        ∏ j : TailIdx n m, powersWeight lam (tailConfig y j) := by
      congr 1
      funext j
      rw [ht]
    have hpx : 0 < cylinderProdWeight lam (restrictConfig hnm x) :=
      cylinderProdWeight_pos h0 _
    have hpy : 0 < cylinderProdWeight lam (restrictConfig hnm y) :=
      cylinderProdWeight_pos h0 _
    have htx : 0 < ∏ j : TailIdx n m, powersWeight lam (tailConfig x j) :=
      Finset.prod_pos fun j _ => powersWeight_pos h0 _
    have hty : 0 < ∏ j : TailIdx n m, powersWeight lam (tailConfig y j) :=
      Finset.prod_pos fun j _ => powersWeight_pos h0 _
    have hdiff :
        (-Real.log (cylinderProdWeight lam x)) - (-Real.log (cylinderProdWeight lam y)) =
          (-Real.log (cylinderProdWeight lam (restrictConfig hnm x))) -
            (-Real.log (cylinderProdWeight lam (restrictConfig hnm y))) := by
      rw [cylinderProdWeight_split hnm x, cylinderProdWeight_split hnm y,
        Real.log_mul hpx.ne' htx.ne', Real.log_mul hpy.ne' hty.ne', hw_tail]
      ring
    have hdiffC :
        ((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ) -
            ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ) =
          ((-Real.log (cylinderProdWeight lam (restrictConfig hnm x)) : ℝ) : ℂ) -
            ((-Real.log (cylinderProdWeight lam (restrictConfig hnm y)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, hdiff]
    rw [hdiffC]
  · rw [if_neg ht, if_neg ht, mul_zero]

/-- Modular flow on `PowersCylinderElem`. -/
noncomputable def PowersCylinderElem.modularFlow (lam : ℝ) (z : ℂ) (a : PowersCylinderElem) :
    PowersCylinderElem where
  level := a.level
  mat := sigmaFlow lam a.level z a.mat

theorem powersCylinderElem_modularFlow_respects_equiv {lam : ℝ} (h0 : 0 < lam) (z : ℂ)
    {a b : PowersCylinderElem} (hEq : CylinderEquiv a b) :
    CylinderEquiv (a.modularFlow lam z) (b.modularFlow lam z) := by
  obtain ⟨m, ha, hb, hmat⟩ := hEq
  refine ⟨m, ha, hb, ?_⟩
  change embedCylinderMat ha (sigmaFlow lam a.level z a.mat) =
    embedCylinderMat hb (sigmaFlow lam b.level z b.mat)
  rw [← sigmaFlow_embed h0 ha z a.mat, ← sigmaFlow_embed h0 hb z b.mat]
  congr 1

theorem sigmaFlow_tensorProdMat {lam : ℝ} (h0 : 0 < lam) (n : ℕ) (z : ℂ)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    sigmaFlow lam n z (tensorProdMat A) =
      tensorProdMat (fun i => sigmaFlow lam 1 z (tensorProdMat (fun _ : Fin 1 => A i))
        |> fun M => Matrix.of fun a b => M (fun _ => a) (fun _ => b)) := by
  ext x y
  rw [sigmaFlow_entry, tensorProdMat, Matrix.of_apply, tensorProdMat, Matrix.of_apply]
  have hxpos : ∀ i : Fin n, 0 < powersWeight lam (x i) := fun i => powersWeight_pos h0 (x i)
  have hypos : ∀ i : Fin n, 0 < powersWeight lam (y i) := fun i => powersWeight_pos h0 (y i)
  have hlogx : Real.log (cylinderProdWeight lam x) = ∑ i : Fin n, Real.log (powersWeight lam (x i)) := by
    unfold cylinderProdWeight
    exact Real.log_prod fun i _ => (hxpos i).ne'
  have hlogy : Real.log (cylinderProdWeight lam y) = ∑ i : Fin n, Real.log (powersWeight lam (y i)) := by
    unfold cylinderProdWeight
    exact Real.log_prod fun i _ => (hypos i).ne'
  have hlog1 : ∀ (a : Fin 2),
      cylinderProdWeight lam (fun _ : Fin 1 => a) = powersWeight lam a := by
    intro a
    simp [cylinderProdWeight]
  have hSite : ∀ i : Fin n,
      (sigmaFlow lam 1 z (Matrix.of fun (u v : QubitConfig 1) => A i (u 0) (v 0)))
          (fun _ => x i) (fun _ => y i) =
        Complex.exp (Complex.I * z *
          (((-Real.log (powersWeight lam (x i)) : ℝ) : ℂ) -
            ((-Real.log (powersWeight lam (y i)) : ℝ) : ℂ))) * A i (x i) (y i) := by
    intro i
    rw [sigmaFlow_entry, hlog1 (x i), hlog1 (y i)]
    simp
  have hTerm : ∀ i : Fin n,
      (Matrix.of fun a b =>
        (sigmaFlow lam 1 z (tensorProdMat fun _ : Fin 1 => A i))
          (fun _ => a) (fun _ => b)) (x i) (y i) =
      Complex.exp (Complex.I * z *
        (((-Real.log (powersWeight lam (x i)) : ℝ) : ℂ) -
          ((-Real.log (powersWeight lam (y i)) : ℝ) : ℂ))) * A i (x i) (y i) := by
    intro i
    simp only [Matrix.of_apply]
    have hM : tensorProdMat (fun _ : Fin 1 => A i) =
        Matrix.of fun (u v : QubitConfig 1) => A i (u 0) (v 0) := by
      ext u v
      simp [tensorProdMat]
    rw [hM]
    exact hSite i
  simp_rw [hTerm, Finset.prod_mul_distrib]
  congr 1
  have hExpProd : ∀ (s : Finset (Fin n)) (g : Fin n → ℂ),
      (∏ i ∈ s, Complex.exp (g i)) = Complex.exp (∑ i ∈ s, g i) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Complex.exp_add]
  rw [hExpProd, hlogx, hlogy]
  congr 1
  push_cast
  simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Connes / Powers modular period `T_λ = 2π / (-log λ)` for `0 < λ < 1`. -/
noncomputable def powersConnesPeriod (lam : ℝ) : ℝ :=
  2 * Real.pi / (-Real.log lam)

theorem powersConnesPeriod_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 < powersConnesPeriod lam := by
  have hlog : Real.log lam < 0 := Real.log_neg h0 h1
  exact div_pos (by positivity [Real.pi_pos]) (neg_pos.mpr hlog)

theorem complex_exp_nat_mul_two_pi_I (k : ℕ) :
    Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  have h2pi : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
    have hsplit : (2 * Real.pi * Complex.I : ℂ) = Real.pi * Complex.I + Real.pi * Complex.I := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
    norm_num
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Complex.exp_add, ih, h2pi, mul_one]

/-- **Connes `S`-Invariant / Modular Periodicity (`sigmaFlow_period`):**
For `0 < λ < 1`, evaluating the modular flow at `T_λ = 2π / (-log λ)` acts as the identity
on every finite cylinder level `n` (`σ_{T_λ}^λ(A) = A`), witnessing `S(R_λ) = {0} ∪ {λ^k : k ∈ ℤ}`. -/
theorem sigmaFlow_period {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    sigmaFlow lam n (powersConnesPeriod lam : ℂ) A = A := by
  ext x y
  rw [sigmaFlow_entry]
  have hlog_ne : -Real.log lam ≠ 0 := (neg_pos.mpr (Real.log_neg h0 h1)).ne'
  have hdiff := modularGen_diff_eq_hamming h0 x y
  have hArg :
      Complex.I * (powersConnesPeriod lam : ℂ) *
          (((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ) -
            ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ)) =
        ((qubitHammingWeight x : ℂ) * (2 * Real.pi * Complex.I)) -
          ((qubitHammingWeight y : ℂ) * (2 * Real.pi * Complex.I)) := by
    have hR : powersConnesPeriod lam *
        ((-Real.log (cylinderProdWeight lam x)) - (-Real.log (cylinderProdWeight lam y))) =
        ((qubitHammingWeight x : ℝ) - (qubitHammingWeight y : ℝ)) * (2 * Real.pi) := by
      have hlog_ne0 : Real.log lam ≠ 0 := (Real.log_neg h0 h1).ne
      rw [hdiff, powersConnesPeriod]
      field_simp [hlog_ne, hlog_ne0]
    calc
      Complex.I * (powersConnesPeriod lam : ℂ) *
            (((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ) -
              ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ))
          = Complex.I * ((powersConnesPeriod lam *
              ((-Real.log (cylinderProdWeight lam x)) - (-Real.log (cylinderProdWeight lam y))) : ℝ) : ℂ) := by
        push_cast; ring
      _ = Complex.I * ((((qubitHammingWeight x : ℝ) - (qubitHammingWeight y : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) := by
        rw [hR]
      _ = ((qubitHammingWeight x : ℂ) * (2 * Real.pi * Complex.I)) -
            ((qubitHammingWeight y : ℂ) * (2 * Real.pi * Complex.I)) := by
        push_cast; ring
  rw [hArg, Complex.exp_sub, complex_exp_nat_mul_two_pi_I, complex_exp_nat_mul_two_pi_I,
    div_one, one_mul]

/-- `powersModularGen lam n` agrees with `QuantumFrontierFoundations.modularGenerator`. -/
theorem powersModularGen_eq_modularGenerator {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    powersModularGen lam n =
      modularGenerator (posSpectralWitnessOfPosDef (powersCylinderMat_isPosDef h0 n)) := by
  let wDiag : SpectralWitness (powersCylinderMat lam n) :=
    { U := 1
      unitary := isUnitary_one
      eigs := cylinderProdWeight lam
      decomp := by
        rw [powersCylinderMat_eq_diagonal, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] }
  have hEq : powersModularGen lam n = wDiag.funcApply (fun x => -Real.log x) := by
    simp [powersModularGen, SpectralWitness.funcApply, wDiag]
  rw [hEq]
  exact SpectralWitness.funcApply_eq_of_eq wDiag
    (posSpectralWitnessOfPosDef (powersCylinderMat_isPosDef h0 n)).toSpectralWitness
    (fun x => -Real.log x)

/-- **Finite-Cylinder Exact `β = 1` KMS Theorem (`powersCylinder_satisfies_kms`):**
At every cylinder level `n`, `(powersCylinderExpect lam n, sigmaFlow lam n)` satisfies
`IsKMSState` at inverse temperature `β = 1`. -/
theorem powersCylinder_satisfies_kms {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    IsKMSState (powersCylinderExpect lam n) (sigmaFlow lam n) 1 := by
  have hMod := modular_automorphism_satisfies_kms (powersCylinderState lam h0 n)
    (powersCylinderMat_isPosDef h0 n)
  have hGen : powersModularGen lam n =
      modularGenerator (posSpectralWitnessOfPosDef (powersCylinderMat_isPosDef h0 n)) :=
    powersModularGen_eq_modularGenerator h0 n
  intro t a b
  have hKMS := hMod t a b
  simpa [sigmaFlow, hGen, densityExpectation, powersCylinderExpect, powersCylinderState] using hKMS

/-- **Direct-Limit Core `β = 1` KMS Balance (`powersLimitExpect_kms`):**
For any two finite-cylinder observables `a, b : PowersCylinderElem` and any real `t : ℝ`,
`ω_λ(a * σ_{t + i}^λ(b)) = ω_λ(σ_t^λ(b) * a)`, and at `t = 0`, `ω_λ(a * σ_i^λ(b)) = ω_λ(b * a)`. -/
theorem powersLimitExpect_kms {lam : ℝ} (h0 : 0 < lam)
    (t : ℝ) (a b : PowersCylinderElem) :
    powersLimitExpect lam (a.mul (b.modularFlow lam ((t : ℂ) + Complex.I))) =
      powersLimitExpect lam ((b.modularFlow lam (t : ℂ)).mul a) := by
  let m : ℕ := max a.level b.level
  have ha : a.level ≤ m := le_max_left _ _
  have hb : b.level ≤ m := le_max_right _ _
  have hLeft : powersLimitExpect lam (a.mul (b.modularFlow lam ((t : ℂ) + Complex.I))) =
      powersCylinderExpect lam m
        (embedCylinderMat ha a.mat * embedCylinderMat hb (sigmaFlow lam b.level ((t : ℂ) + Complex.I) b.mat)) := rfl
  have hRight : powersLimitExpect lam ((b.modularFlow lam (t : ℂ)).mul a) =
      powersCylinderExpect lam (max b.level a.level)
        (embedCylinderMat (le_max_left b.level a.level) (sigmaFlow lam b.level (t : ℂ) b.mat) *
          embedCylinderMat (le_max_right b.level a.level) a.mat) := rfl
  have hRightM :
      powersCylinderExpect lam (max b.level a.level)
        (embedCylinderMat (le_max_left b.level a.level) (sigmaFlow lam b.level (t : ℂ) b.mat) *
          embedCylinderMat (le_max_right b.level a.level) a.mat) =
      powersCylinderExpect lam m
        (embedCylinderMat hb (sigmaFlow lam b.level (t : ℂ) b.mat) * embedCylinderMat ha a.mat) := by
    rw [← powersCylinderExpect_embed h0 (le_of_eq (max_comm b.level a.level)),
      embedCylinderMat_mul, embedCylinderMat_trans, embedCylinderMat_trans]
  rw [hLeft, hRight, hRightM, ← sigmaFlow_embed h0 hb ((t : ℂ) + Complex.I) b.mat,
    ← sigmaFlow_embed h0 hb (t : ℂ) b.mat]
  have hKMS := powersCylinder_satisfies_kms h0 m t (embedCylinderMat ha a.mat) (embedCylinderMat hb b.mat)
  simpa only [Complex.ofReal_one, mul_one] using hKMS

theorem powersLimitExpect_kms_at_zero {lam : ℝ} (h0 : 0 < lam)
    (a b : PowersCylinderElem) :
    powersLimitExpect lam (a.mul (b.modularFlow lam Complex.I)) =
      powersLimitExpect lam (b.mul a) := by
  have h := powersLimitExpect_kms h0 0 a b
  simp only [Complex.ofReal_zero, zero_add] at h
  have h0_eq : b.modularFlow lam 0 = b := by
    cases b with
    | mk lvl mat =>
      simp [PowersCylinderElem.modularFlow, sigmaFlow_zero]
  rwa [h0_eq] at h

end ModularFlowAndKMS

/-! ## Section 3: Purified GNS Representation on `L2Nat`, Unbounded `Δ_λ`, & `Δ_λ^{it}` -/

section GNSAndModularOperator

/-- Bijection `Fin 4 ≃ Fin 2 × Fin 2` grouping `|00⟩, |11⟩, |01⟩, |10⟩`. -/
def site4Equiv : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun
    | 0 => (0, 0)
    | 1 => (1, 1)
    | 2 => (0, 1)
    | 3 => (1, 0)
  invFun
    | (0, 0) => 0
    | (1, 1) => 1
    | (0, 1) => 2
    | (1, 0) => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Single-site 4×4 purification unitary `U_λ` mapping `(0 ↦ Ω_λ, 1 ↦ Ω_λ^⊥, 2 ↦ |01⟩, 3 ↦ |10⟩)`. -/
noncomputable def purifyU (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let p0 : ℂ := (Real.sqrt (powersWeight lam 0) : ℂ)
  let p1 : ℂ := (Real.sqrt (powersWeight lam 1) : ℂ)
  Matrix.of ![![p0, p1, 0, 0], ![p1, -p0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem purifyU_isUnitary {lam : ℝ} (h0 : 0 < lam) : IsUnitary (purifyU lam) := by
  have hsum : Real.sqrt (powersWeight lam 0) ^ 2 + Real.sqrt (powersWeight lam 1) ^ 2 = 1 := by
    rw [Real.sq_sqrt (powersWeight_pos h0 0).le, Real.sq_sqrt (powersWeight_pos h0 1).le]
    simpa [Fin.sum_univ_two] using powersWeight_sum h0
  have hsumC : ((Real.sqrt (powersWeight lam 0) : ℂ) * (Real.sqrt (powersWeight lam 0) : ℂ) +
      (Real.sqrt (powersWeight lam 1) : ℂ) * (Real.sqrt (powersWeight lam 1) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, hsum,
      Complex.ofReal_one]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [purifyU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Complex.conj_ofReal] <;>
      try linear_combination hsumC
    all_goals ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [purifyU, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Complex.conj_ofReal] <;>
      try linear_combination hsumC
    all_goals ring

/-- Tensor product of `n` 4×4 matrices on `Fin n → Fin 4`. -/
def tensorProd4Mat {n : ℕ} (A : Fin n → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, A i (x i) (y i)

theorem tensorProd4Mat_one (n : ℕ) :
    tensorProd4Mat (fun _ : Fin n => (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1 := by
  ext x y
  simp only [tensorProd4Mat, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      apply hxy
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    obtain ⟨i₀, hi₀⟩ := hex
    rw [if_neg hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

theorem tensorProd4Mat_mul {n : ℕ} (A B : Fin n → Matrix (Fin 4) (Fin 4) ℂ) :
    tensorProd4Mat A * tensorProd4Mat B = tensorProd4Mat (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, tensorProd4Mat, Matrix.of_apply]
  calc
    ∑ y : Fin n → Fin 4, (∏ i : Fin n, A i (x i) (y i)) * (∏ i : Fin n, B i (y i) (z i))
        = ∑ y : Fin n → Fin 4, ∏ i : Fin n, A i (x i) (y i) * B i (y i) (z i) :=
      Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin n, ∑ s : Fin 4, A i (x i) s * B i s (z i) :=
      (Fintype.prod_sum fun i s => A i (x i) s * B i s (z i)).symm

theorem tensorProd4Mat_conjTranspose {n : ℕ} (A : Fin n → Matrix (Fin 4) (Fin 4) ℂ) :
    (tensorProd4Mat A)ᴴ = tensorProd4Mat (fun i => (A i)ᴴ) := by
  ext x y
  simp only [tensorProd4Mat, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem purifyU_n_isUnitary {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    IsUnitary (tensorProd4Mat (fun _ : Fin n => purifyU lam)) := by
  have hu := purifyU_isUnitary h0
  constructor
  · rw [tensorProd4Mat_conjTranspose, tensorProd4Mat_mul]
    simp_rw [hu.1, tensorProd4Mat_one]
  · rw [tensorProd4Mat_conjTranspose, tensorProd4Mat_mul]
    simp_rw [hu.2, tensorProd4Mat_one]

/-- Left and right qubit projections of `d : Fin n → Fin 4`. -/
def leftBits {n : ℕ} (d : Fin n → Fin 4) : QubitConfig n :=
  fun i => (site4Equiv (d i)).1

def rightBits {n : ℕ} (d : Fin n → Fin 4) : QubitConfig n :=
  fun i => (site4Equiv (d i)).2

/-- Lift a cylinder matrix `A : Matrix (QubitConfig n) (QubitConfig n) ℂ` to `A ⊗ I_right` on
`Fin n → Fin 4`. -/
def liftLeft4 {n : ℕ} (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ :=
  Matrix.of fun d₁ d₂ => if rightBits d₁ = rightBits d₂ then A (leftBits d₁) (leftBits d₂) else 0

/-- Equivalence `(Fin n → Fin 4) ≃ QubitConfig n × QubitConfig n` via `site4Equiv`. -/
def config4SplitEquiv (n : ℕ) : (Fin n → Fin 4) ≃ QubitConfig n × QubitConfig n where
  toFun d := (leftBits d, rightBits d)
  invFun p i := site4Equiv.symm (p.1 i, p.2 i)
  left_inv d := by
    funext i
    exact site4Equiv.left_inv (d i)
  right_inv p := by
    rcases p with ⟨l, r⟩
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst (site4Equiv.right_inv (l i, r i))
    · exact congrArg Prod.snd (site4Equiv.right_inv (l i, r i))

/-- Unital `⋆`-homomorphism from `Matrix (QubitConfig n) (QubitConfig n) ℂ` into `Fin n → Fin 4`
matrices conjugated into the `Ω_λ`-adapted GNS basis (`U_λᴴ (A ⊗ 1) U_λ`). -/
noncomputable def gnsMatrixHom (lam : ℝ) (h0 : 0 < lam) (n : ℕ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ →⋆ₐ[ℂ]
      Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ where
  toFun A :=
    let U := tensorProd4Mat (fun _ : Fin n => purifyU lam)
    Uᴴ * liftLeft4 A * U
  map_one' := by
    have hLift : liftLeft4 (1 : Matrix (QubitConfig n) (QubitConfig n) ℂ) = 1 := by
      ext d₁ d₂
      simp only [liftLeft4, Matrix.of_apply, Matrix.one_apply]
      by_cases h : d₁ = d₂
      · subst h; simp
      · have hne : rightBits d₁ ≠ rightBits d₂ ∨ leftBits d₁ ≠ leftBits d₂ := by
          by_contra hboth
          push Not at hboth
          apply h
          exact (config4SplitEquiv n).injective (Prod.ext hboth.2 hboth.1)
        rcases hne with hr | hl
        · rw [if_neg hr, if_neg h]
        · rw [if_neg h, if_neg hl]
          simp
    rw [hLift]
    dsimp only
    rw [Matrix.mul_one, (purifyU_n_isUnitary h0 n).1]
  map_mul' A B := by
    have hLiftMul : liftLeft4 (A * B) = liftLeft4 A * liftLeft4 B := by
      ext d₁ d₃
      simp only [liftLeft4, Matrix.of_apply, Matrix.mul_apply]
      rw [← (config4SplitEquiv n).symm.sum_comp, Fintype.sum_prod_type]
      have hEval : ∀ (l r : QubitConfig n),
          leftBits ((config4SplitEquiv n).symm (l, r)) = l ∧
            rightBits ((config4SplitEquiv n).symm (l, r)) = r := fun l r =>
        Prod.ext_iff.mp ((config4SplitEquiv n).right_inv (l, r))
      by_cases hr13 : rightBits d₁ = rightBits d₃
      · rw [if_pos hr13]
        calc
          ∑ l : QubitConfig n, A (leftBits d₁) l * B l (leftBits d₃)
              = ∑ l : QubitConfig n, ∑ r : QubitConfig n,
                  (if rightBits d₁ = r then A (leftBits d₁) l else 0) *
                    (if r = rightBits d₃ then B l (leftBits d₃) else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_eq_single (rightBits d₃)]
            · simp [hr13]
            · intro r _ hne; simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          _ = _ := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
            rw [(hEval l r).1, (hEval l r).2]
      · rw [if_neg hr13]
        symm
        refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => ?_
        rw [(hEval l r).1, (hEval l r).2]
        by_cases h1 : rightBits d₁ = r
        · have h2 : r ≠ rightBits d₃ := fun h => hr13 (h1.trans h)
          simp [h1, h2]
        · simp [h1]
    rw [hLiftMul]
    let U := tensorProd4Mat (fun _ : Fin n => purifyU lam)
    have hU := (purifyU_n_isUnitary h0 n).2
    calc
      Uᴴ * (liftLeft4 A * liftLeft4 B) * U
          = Uᴴ * liftLeft4 A * 1 * liftLeft4 B * U := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = Uᴴ * liftLeft4 A * (U * Uᴴ) * liftLeft4 B * U := by rw [hU]
      _ = (Uᴴ * liftLeft4 A * U) * (Uᴴ * liftLeft4 B * U) := by simp only [Matrix.mul_assoc]
  map_zero' := by
    have hLift0 : liftLeft4 (0 : Matrix (QubitConfig n) (QubitConfig n) ℂ) = 0 := by
      ext d₁ d₂; simp [liftLeft4]
    rw [hLift0]
    dsimp only
    rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' A B := by
    have hLiftAdd : liftLeft4 (A + B) = liftLeft4 A + liftLeft4 B := by
      ext d₁ d₂; simp only [liftLeft4, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
    rw [hLiftAdd]
    dsimp only
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    have hLiftSmul : liftLeft4 (algebraMap ℂ (Matrix (QubitConfig n) (QubitConfig n) ℂ) c) =
        c • (1 : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ) := by
      ext d₁ d₂
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [liftLeft4, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : d₁ = d₂
      · subst h; simp
      · have hne : rightBits d₁ ≠ rightBits d₂ ∨ leftBits d₁ ≠ leftBits d₂ := by
          by_contra hboth
          push Not at hboth
          apply h
          exact (config4SplitEquiv n).injective (Prod.ext hboth.2 hboth.1)
        rcases hne with hr | hl
        · rw [if_neg hr, if_neg h, mul_zero]
        · rw [if_neg h, if_neg hl]
          simp
    rw [hLiftSmul, Algebra.algebraMap_eq_smul_one]
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (purifyU_n_isUnitary h0 n).1]
  map_star' A := by
    have hLiftStar : (liftLeft4 A)ᴴ = liftLeft4 Aᴴ := by
      ext d₁ d₂
      simp only [liftLeft4, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h : rightBits d₁ = rightBits d₂
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h, star_zero]
    dsimp only
    change (tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ * liftLeft4 Aᴴ *
        tensorProd4Mat (fun _ : Fin n => purifyU lam) =
      ((tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ * liftLeft4 A *
        tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hLiftStar, Matrix.mul_assoc]

/-- Vacuum expectation `(0, 0)`-entry of `gnsMatrixHom lam h0 n A` equals `ω_λ^{(n)}(A)`. -/
theorem gnsMatrixHom_vacuum {lam : ℝ} (h0 : 0 < lam) (n : ℕ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    gnsMatrixHom lam h0 n A (fun _ => 0) (fun _ => 0) = powersCylinderExpect lam n A := by
  dsimp only [gnsMatrixHom, StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  let U := tensorProd4Mat (fun _ : Fin n => purifyU lam)
  change (Uᴴ * liftLeft4 A * U) (fun _ => 0) (fun _ => 0) = (powersCylinderMat lam n * A).trace
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hUcol : ∀ d : Fin n → Fin 4,
      U d (fun _ => 0) =
        if leftBits d = rightBits d then
          ∏ i : Fin n, ((Real.sqrt (powersWeight lam (leftBits d i)) : ℝ) : ℂ)
        else 0 := by
    intro d
    dsimp only [U, tensorProd4Mat, Matrix.of_apply]
    by_cases hlr : leftBits d = rightBits d
    · rw [if_pos hlr]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : d i = 0 ∨ d i = 1 := by
        have hEq : (site4Equiv (d i)).1 = (site4Equiv (d i)).2 := congrFun hlr i
        rcases fin4_cases (d i) with hdi | hdi | hdi | hdi
        · exact Or.inl hdi
        · exact Or.inr hdi
        · exfalso; rw [hdi] at hEq; simp [site4Equiv] at hEq
        · exfalso; rw [hdi] at hEq; simp [site4Equiv] at hEq
      rcases hi with hzero | hone
      · simp [hzero, purifyU, leftBits, site4Equiv]
      · simp [hone, purifyU, leftBits, site4Equiv]
    · rw [if_neg hlr]
      have hex : ∃ i : Fin n, leftBits d i ≠ rightBits d i := by
        by_contra hall
        apply hlr
        funext i
        by_contra hne
        exact hall ⟨i, hne⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hdi0 : d i₀ = 2 ∨ d i₀ = 3 := by
        rcases fin4_cases (d i₀) with hdi | hdi | hdi | hdi
        · exfalso; apply hi₀; simp [leftBits, rightBits, hdi, site4Equiv]
        · exfalso; apply hi₀; simp [leftBits, rightBits, hdi, site4Equiv]
        · exact Or.inl hdi
        · exact Or.inr hdi
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rcases hdi0 with hdi | hdi <;> simp [hdi, purifyU]
  have hUstar : ∀ d : Fin n → Fin 4,
      Uᴴ (fun _ => 0) d = star (U d (fun _ => 0)) := fun d => rfl
  have hProd : (∑ d₁ : Fin n → Fin 4, Uᴴ (fun _ => 0) d₁ *
      ∑ d₂ : Fin n → Fin 4, liftLeft4 A d₁ d₂ * U d₂ (fun _ => 0)) =
      ∑ d₁ : Fin n → Fin 4,
        if leftBits d₁ = rightBits d₁ then
          (cylinderProdWeight lam (leftBits d₁) : ℂ) * A (leftBits d₁) (leftBits d₁)
        else 0 := by
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [hUstar, hUcol]
    by_cases h1 : leftBits d₁ = rightBits d₁
    · rw [if_pos h1, if_pos h1]
      have hInner : (∑ d₂ : Fin n → Fin 4, liftLeft4 A d₁ d₂ * U d₂ (fun _ => 0)) =
          (∏ i : Fin n, ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ)) *
            A (leftBits d₁) (leftBits d₁) := by
        have hTerm : ∀ d₂ : Fin n → Fin 4,
            liftLeft4 A d₁ d₂ * U d₂ (fun _ => 0) =
              if d₂ = d₁ then
                A (leftBits d₁) (leftBits d₁) *
                  ∏ i : Fin n, ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ)
              else 0 := by
          intro d₂
          rw [hUcol]
          by_cases h2 : d₂ = d₁
          · subst h2
            simp [liftLeft4, h1]
          · have hneq : rightBits d₁ ≠ rightBits d₂ ∨ leftBits d₂ ≠ rightBits d₂ := by
              by_contra hboth
              push Not at hboth
              apply h2
              exact (config4SplitEquiv n).injective
                (Prod.ext (hboth.2.trans (hboth.1.symm.trans h1.symm)) hboth.1.symm)
            rcases hneq with hr | hlr2
            · simp [liftLeft4, h2, hr]
            · simp [h2, hlr2]
        simp_rw [hTerm]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ d₁), mul_comm]
      rw [hInner]
      have hReal : ∀ i : Fin n,
          star ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ) *
            ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ) =
            (powersWeight lam (leftBits d₁ i) : ℂ) := by
        intro i
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (powersWeight_pos h0 _).le]
      calc
        star (∏ i : Fin n, ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ)) *
            ((∏ i : Fin n, ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ)) *
              A (leftBits d₁) (leftBits d₁))
            = (∏ i : Fin n,
                star ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ) *
                  ((Real.sqrt (powersWeight lam (leftBits d₁ i)) : ℝ) : ℂ)) *
                A (leftBits d₁) (leftBits d₁) := by
          rw [star_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
        _ = (cylinderProdWeight lam (leftBits d₁) : ℂ) * A (leftBits d₁) (leftBits d₁) := by
          simp_rw [hReal, cylinderProdWeight, Complex.ofReal_prod]
    · rw [if_neg h1, if_neg h1, star_zero, zero_mul]
  simp_rw [Matrix.mul_apply]
  rw [hProd, ← (config4SplitEquiv n).symm.sum_comp, Fintype.sum_prod_type]
  have hEval : ∀ l r : QubitConfig n,
      leftBits ((config4SplitEquiv n).symm (l, r)) = l ∧
        rightBits ((config4SplitEquiv n).symm (l, r)) = r := fun l r =>
    Prod.ext_iff.mp ((config4SplitEquiv n).right_inv (l, r))
  simp_rw [powersCylinderMat_eq_diagonal, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [(hEval l l).1, (hEval l l).2, if_pos rfl]
  · intro r _ hne
    rw [(hEval l r).1, (hEval l r).2, if_neg (Ne.symm hne)]
  · intro hmem
    exact absurd (Finset.mem_univ l) hmem

/-- Base-4 tuple packing `Fin n → Fin 4 ≃ Fin (4 ^ n)` placing the `Fin.last` digit at `4 ^ n`. -/
def pack4Val : ∀ (n : ℕ), (Fin n → Fin 4) → ℕ
  | 0, _ => 0
  | n + 1, d => (d (Fin.last n)).1 * 4 ^ n + pack4Val n (Fin.init d)

theorem pack4Val_lt : ∀ (n : ℕ) (d : Fin n → Fin 4), pack4Val n d < 4 ^ n
  | 0, _ => by simp [pack4Val]
  | n + 1, d => by
    have ih := pack4Val_lt n (Fin.init d)
    have hd : (d (Fin.last n)).1 < 4 := (d (Fin.last n)).2
    have hpow : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    dsimp only [pack4Val]
    nlinarith

def unpack4Val : ∀ (n : ℕ), Fin (4 ^ n) → (Fin n → Fin 4)
  | 0, _ => fun i => i.elim0
  | n + 1, k =>
    let dLast : Fin 4 := ⟨k.1 / 4 ^ n, by
      have hk : k.1 < 4 * 4 ^ n := by rw [← pow_succ']; exact k.2
      exact (Nat.div_lt_iff_lt_mul (pow_pos (by decide) n)).mpr hk⟩
    let rest : Fin (4 ^ n) := ⟨k.1 % 4 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩
    Fin.snoc (unpack4Val n rest) dLast

def fin4TupleEquiv (n : ℕ) : (Fin n → Fin 4) ≃ Fin (4 ^ n) where
  toFun d := ⟨pack4Val n d, pack4Val_lt n d⟩
  invFun := unpack4Val n
  left_inv d := by
    induction n with
    | zero => funext i; exact i.elim0
    | succ n ih =>
      have hpos : 0 < 4 ^ n := pow_pos (by decide) n
      have hlt := pack4Val_lt n (Fin.init d)
      have hdiv : pack4Val (n + 1) d / 4 ^ n = (d (Fin.last n)).1 := by
        dsimp only [pack4Val]
        rw [Nat.mul_comm (d (Fin.last n)).1 (4 ^ n), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
      have hmod : pack4Val (n + 1) d % 4 ^ n = pack4Val n (Fin.init d) := by
        dsimp only [pack4Val]
        rw [Nat.mul_comm (d (Fin.last n)).1 (4 ^ n), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp only [unpack4Val]
        rw [Fin.snoc_last]
        exact Fin.ext hdiv
      · dsimp only [unpack4Val]
        rw [Fin.snoc_castSucc]
        have hEq : (⟨pack4Val (n + 1) d % 4 ^ n, Nat.mod_lt _ hpos⟩ : Fin (4 ^ n)) =
            ⟨pack4Val n (Fin.init d), hlt⟩ := Fin.ext hmod
        rw [hEq, ih (Fin.init d)]
        rfl
  right_inv k := by
    induction n with
    | zero =>
      apply Fin.ext
      have hk := k.2
      simp only [pow_zero] at hk
      omega
    | succ n ih =>
      apply Fin.ext
      dsimp only [unpack4Val, pack4Val]
      have hk : k.1 < 4 * 4 ^ n := by rw [← pow_succ']; exact k.2
      have hlt_q : k.1 / 4 ^ n < 4 := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) n)).mpr hk
      have hinit : Fin.init (Fin.snoc (α := fun _ => Fin 4)
            (unpack4Val n ⟨k.1 % 4 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩)
            (⟨k.1 / 4 ^ n, hlt_q⟩ : Fin 4)) =
          unpack4Val n ⟨k.1 % 4 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩ := by
        funext j
        simp [Fin.init, Fin.snoc_castSucc]
      rw [Fin.snoc_last, hinit]
      have hrec : pack4Val n (unpack4Val n ⟨k.1 % 4 ^ n, Nat.mod_lt _ (pow_pos (by decide) n)⟩) =
          k.1 % 4 ^ n := congrArg Fin.val (ih _)
      rw [hrec, mul_comm, Nat.div_add_mod]

/-- Bijection `ℕ × (Fin n → Fin 4) ≃ ℕ` via `q * 4^n + pack4Val n d`. -/
def pack4Equiv (n : ℕ) : ℕ × (Fin n → Fin 4) ≃ ℕ where
  toFun p := p.1 * 4 ^ n + pack4Val n p.2
  invFun k :=
    let hpos : 0 < 4 ^ n := pow_pos (by decide) n
    (k / 4 ^ n, (fin4TupleEquiv n).symm ⟨k % 4 ^ n, Nat.mod_lt _ hpos⟩)
  left_inv p := by
    rcases p with ⟨q, d⟩
    have hpos : 0 < 4 ^ n := pow_pos (by decide) n
    have hlt := pack4Val_lt n d
    ext
    · dsimp only
      rw [Nat.mul_comm q (4 ^ n), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
    · dsimp only
      have hmod : (q * 4 ^ n + pack4Val n d) % 4 ^ n = pack4Val n d := by
        rw [Nat.mul_comm q (4 ^ n), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hEq : (⟨(q * 4 ^ n + pack4Val n d) % 4 ^ n, Nat.mod_lt _ hpos⟩ : Fin (4 ^ n)) =
          fin4TupleEquiv n d := Fin.ext hmod
      rw [hEq, (fin4TupleEquiv n).symm_apply_apply d]
  right_inv k := by
    have hpos : 0 < 4 ^ n := pow_pos (by decide) n
    dsimp only
    have hpack : pack4Val n ((fin4TupleEquiv n).symm ⟨k % 4 ^ n, Nat.mod_lt _ hpos⟩) = k % 4 ^ n :=
      congrArg Fin.val ((fin4TupleEquiv n).right_inv _)
    rw [hpack, mul_comm, Nat.div_add_mod]

theorem pack4Equiv_succ_apply (n q : ℕ) (d : Fin (n + 1) → Fin 4) :
    pack4Equiv (n + 1) (q, d) =
      pack4Equiv n (q * 4 + (d (Fin.last n)).1, Fin.init d) := by
  dsimp only [pack4Equiv]
  simp only [Equiv.coe_fn_mk, pack4Val]
  ring

/-- Helper splitting `∑ k ∈ range (N * d)` into `∑ q ∈ range N, ∑ r : Fin d`. -/
theorem sum_range_mul_eq_sum_sum (d : ℕ) (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N * d), g k =
      ∑ q ∈ Finset.range N, ∑ r : Fin d, g (q * d + r.1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun x => g (N * d + x)) d).symm

theorem sum_range_mul_eq_sum_sum_complex (d : ℕ) (g : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N * d), g k =
      ∑ q ∈ Finset.range N, ∑ r : Fin d, g (q * d + r.1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun x => g (N * d + x)) d).symm

theorem summable_split_mod {d : ℕ} (hd : 0 < d) {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hg : Summable g) :
    Summable (fun q : ℕ => ∑ r : Fin d, g (q * d + r.1)) ∧
      ∑' q : ℕ, (∑ r : Fin d, g (q * d + r.1)) = ∑' k : ℕ, g k := by
  have hBdd : ∀ u : Finset ℕ, (∑ q ∈ u, ∑ r : Fin d, g (q * d + r.1)) ≤ ∑' k : ℕ, g k := by
    intro u
    let N := u.sup id + 1
    have hsub : u ⊆ Finset.range N := fun q hq =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hq))
    have h1 : (∑ q ∈ u, ∑ r : Fin d, g (q * d + r.1)) ≤
        ∑ q ∈ Finset.range N, ∑ r : Fin d, g (q * d + r.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => hg_nn _
    rw [← sum_range_mul_eq_sum_sum] at h1
    exact h1.trans (hg.sum_le_tsum (Finset.range (N * d)) fun k _ => hg_nn k)
  have hSumQ : Summable (fun q : ℕ => ∑ r : Fin d, g (q * d + r.1)) :=
    summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => hg_nn _) hBdd
  refine ⟨hSumQ, ?_⟩
  have hLimQ : Tendsto (fun N : ℕ => ∑ q ∈ Finset.range N, ∑ r : Fin d, g (q * d + r.1))
      atTop (nhds (∑' q : ℕ, ∑ r : Fin d, g (q * d + r.1))) :=
    hSumQ.hasSum.tendsto_sum_nat
  have hMulTop : Tendsto (fun N : ℕ => N * d) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      calc B ≤ N := hN
        _ = N * 1 := (mul_one N).symm
        _ ≤ N * d := Nat.mul_le_mul_left N hd⟩
  have hLimK : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N * d), g k)
      atTop (nhds (∑' k : ℕ, g k)) :=
    hg.hasSum.tendsto_sum_nat.comp hMulTop
  have hEqFun : (fun N : ℕ => ∑ k ∈ Finset.range (N * d), g k) =
      fun N : ℕ => ∑ q ∈ Finset.range N, ∑ r : Fin d, g (q * d + r.1) :=
    funext (sum_range_mul_eq_sum_sum d g)
  rw [hEqFun] at hLimK
  exact tendsto_nhds_unique hLimQ hLimK

theorem summable_of_split_mod {d : ℕ} (hd : 0 < d) {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hq : Summable (fun q : ℕ => ∑ r : Fin d, g (q * d + r.1))) :
    Summable g := by
  refine summable_of_sum_le hg_nn (c := ∑' q : ℕ, ∑ r : Fin d, g (q * d + r.1)) fun u => ?_
  let N := u.sup id + 1
  have hsub : u ⊆ Finset.range (N * d) := fun k hk => by
    have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    exact Finset.mem_range.mpr (lt_of_lt_of_le hkN (by
      calc N = N * 1 := (mul_one N).symm
        _ ≤ N * d := Nat.mul_le_mul_left N hd))
  calc
    ∑ k ∈ u, g k ≤ ∑ k ∈ Finset.range (N * d), g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _
    _ = ∑ q ∈ Finset.range N, ∑ r : Fin d, g (q * d + r.1) :=
      sum_range_mul_eq_sum_sum d g N
    _ ≤ ∑' q : ℕ, ∑ r : Fin d, g (q * d + r.1) :=
      hq.sum_le_tsum (Finset.range N) fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn _

theorem tsum_split_mod_complex {d : ℕ} (hd : 0 < d) {h : ℕ → ℂ}
    (hh : Summable (fun k => ‖h k‖)) :
    ∑' k : ℕ, h k = ∑' q : ℕ, ∑ r : Fin d, h (q * d + r.1) := by
  have hhC : Summable h := Summable.of_norm hh
  have hNormQ : Summable (fun q : ℕ => ∑ r : Fin d, ‖h (q * d + r.1)‖) :=
    (summable_split_mod hd (fun _ => norm_nonneg _) hh).1
  have hSumQ : Summable (fun q : ℕ => ∑ r : Fin d, h (q * d + r.1)) := by
    refine Summable.of_norm ?_
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun q => norm_sum_le _ _) hNormQ
  have hLimQ : Tendsto (fun N : ℕ => ∑ q ∈ Finset.range N, ∑ r : Fin d, h (q * d + r.1))
      atTop (nhds (∑' q : ℕ, ∑ r : Fin d, h (q * d + r.1))) :=
    hSumQ.hasSum.tendsto_sum_nat
  have hMulTop : Tendsto (fun N : ℕ => N * d) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      calc B ≤ N := hN
        _ = N * 1 := (mul_one N).symm
        _ ≤ N * d := Nat.mul_le_mul_left N hd⟩
  have hLimK : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N * d), h k)
      atTop (nhds (∑' k : ℕ, h k)) :=
    hhC.hasSum.tendsto_sum_nat.comp hMulTop
  have hEqFun : (fun N : ℕ => ∑ k ∈ Finset.range (N * d), h k) =
      fun N : ℕ => ∑ q ∈ Finset.range N, ∑ r : Fin d, h (q * d + r.1) :=
    funext (sum_range_mul_eq_sum_sum_complex d h)
  rw [hEqFun] at hLimK
  exact tendsto_nhds_unique hLimK hLimQ

/-- Reindex a `Fin n → Fin 4` matrix into a `Fin (4 ^ n)` matrix via `fin4TupleEquiv n`. -/
def mat4ToFin {n : ℕ} (M : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ) :
    Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ :=
  Matrix.of fun r s => M ((fin4TupleEquiv n).symm r) ((fin4TupleEquiv n).symm s)

/-- Action of a `Fin (4 ^ n)` matrix on `L2Nat` across all `q * 4^n + r` blocks. -/
noncomputable def finBlockFun {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (f : L2Nat) (k : ℕ) : ℂ :=
  if hd : 0 < d then
    ∑ s : Fin d, M ⟨k % d, Nat.mod_lt k hd⟩ s * f ((k / d) * d + s.1)
  else 0

theorem finBlockFun_apply {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ)
    (f : L2Nat) (q : ℕ) (r : Fin d) :
    finBlockFun M f (q * d + r.1) = ∑ s : Fin d, M r s * f (q * d + s.1) := by
  have hdiv : (q * d + r.1) / d = q := by
    rw [Nat.mul_comm q d, Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]
  have hmod : (q * d + r.1) % d = r.1 := by
    rw [Nat.mul_comm q d, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.2]
  simp only [finBlockFun, dif_pos hd]
  have hFin : (⟨(q * d + r.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
  rw [hFin, hdiv]

theorem finBlockFun_memℓp {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) (f : L2Nat) :
    Memℓp (finBlockFun M f) (2 : ℝ≥0∞) := by
  rw [memℓp_two_iff]
  have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
  have hfSplit := summable_split_mod hd (fun _ => sq_nonneg _) hf
  let C : ℝ := ∑ r : Fin d, ∑ s : Fin d, ‖M r s‖ ^ 2
  have hq : Summable (fun q : ℕ => ∑ r : Fin d, ‖finBlockFun M f (q * d + r.1)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun q => ?_) (hfSplit.1.mul_left C)
    have hRow : ∀ r : Fin d, ‖finBlockFun M f (q * d + r.1)‖ ^ 2 ≤
        (∑ s : Fin d, ‖M r s‖ ^ 2) * (∑ s : Fin d, ‖f (q * d + s.1)‖ ^ 2) := by
      intro r
      rw [finBlockFun_apply hd]
      have h1 : ‖∑ s : Fin d, M r s * f (q * d + s.1)‖ ≤
          ∑ s : Fin d, ‖M r s‖ * ‖f (q * d + s.1)‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => norm_mul _ _))
      have h2 : ‖∑ s : Fin d, M r s * f (q * d + s.1)‖ ^ 2 ≤
          (∑ s : Fin d, ‖M r s‖ * ‖f (q * d + s.1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun s => ‖M r s‖) (fun s => ‖f (q * d + s.1)‖))
    calc
      ∑ r : Fin d, ‖finBlockFun M f (q * d + r.1)‖ ^ 2
          ≤ ∑ r : Fin d, (∑ s : Fin d, ‖M r s‖ ^ 2) * (∑ s : Fin d, ‖f (q * d + s.1)‖ ^ 2) :=
        Finset.sum_le_sum fun r _ => hRow r
      _ = C * ∑ s : Fin d, ‖f (q * d + s.1)‖ ^ 2 := (Finset.sum_mul _ _ _).symm
  exact summable_of_split_mod hd (fun _ => sq_nonneg _) hq

/-- Bounded operator on `L2Nat` induced by a `d × d` finite block matrix (`0 < d`). -/
noncomputable def finBlockOp {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) : BoundedOpL2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨finBlockFun M f, finBlockFun_memℓp hd M f⟩
      map_add' := fun f g => by
        apply lp.ext; funext k
        rw [lp.coeFn_add, Pi.add_apply]
        change finBlockFun M (f + g) k = finBlockFun M f k + finBlockFun M g k
        simp only [finBlockFun, dif_pos hd, lp.coeFn_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c f => by
        apply lp.ext; funext k
        simp only [finBlockFun, dif_pos hd, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun s _ => by ring }
    (Real.sqrt (∑ r : Fin d, ∑ s : Fin d, ‖M r s‖ ^ 2))
    (fun f => by
      let C : ℝ := ∑ r : Fin d, ∑ s : Fin d, ‖M r s‖ ^ 2
      have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
      have hfSplit := summable_split_mod hd (fun _ => sq_nonneg _) hf
      have hOut : Summable (fun k : ℕ => ‖finBlockFun M f k‖ ^ 2) :=
        (memℓp_two_iff _).mp (finBlockFun_memℓp hd M f)
      have hOutSplit := summable_split_mod hd (fun _ => sq_nonneg _) hOut
      have hsq : ‖(⟨finBlockFun M f, finBlockFun_memℓp hd M f⟩ : L2Nat)‖ ^ 2 ≤
          (Real.sqrt C * ‖f‖) ^ 2 := by
        rw [lp_two_norm_sq_eq_tsum, mul_pow, Real.sq_sqrt hC0, lp_two_norm_sq_eq_tsum,
          ← hOutSplit.2, ← hfSplit.2, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun q => ?_) hOutSplit.1 (hfSplit.1.mul_left C)
        have hRow : ∀ r : Fin d, ‖finBlockFun M f (q * d + r.1)‖ ^ 2 ≤
            (∑ s : Fin d, ‖M r s‖ ^ 2) * (∑ s : Fin d, ‖f (q * d + s.1)‖ ^ 2) := by
          intro r
          rw [finBlockFun_apply hd]
          have h1 : ‖∑ s : Fin d, M r s * f (q * d + s.1)‖ ≤
              ∑ s : Fin d, ‖M r s‖ * ‖f (q * d + s.1)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => norm_mul _ _))
          have h2 : ‖∑ s : Fin d, M r s * f (q * d + s.1)‖ ^ 2 ≤
              (∑ s : Fin d, ‖M r s‖ * ‖f (q * d + s.1)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun s => ‖M r s‖) (fun s => ‖f (q * d + s.1)‖))
        calc
          ∑ r : Fin d, ‖finBlockFun M f (q * d + r.1)‖ ^ 2
              ≤ ∑ r : Fin d, (∑ s : Fin d, ‖M r s‖ ^ 2) * (∑ s : Fin d, ‖f (q * d + s.1)‖ ^ 2) :=
            Finset.sum_le_sum fun r _ => hRow r
          _ = C * ∑ s : Fin d, ‖f (q * d + s.1)‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      exact (sq_le_sq₀ (norm_nonneg (⟨finBlockFun M f, finBlockFun_memℓp hd M f⟩ : L2Nat))
        (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg f))).mp hsq)

theorem finBlockOp_apply {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ)
    (f : L2Nat) (q : ℕ) (r : Fin d) :
    finBlockOp hd M f (q * d + r.1) = ∑ s : Fin d, M r s * f (q * d + s.1) :=
  finBlockFun_apply hd M f q r

/-- Unital `⋆`-algebra homomorphism `Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOpL2`. -/
noncomputable def finBlockHom {d : ℕ} (hd : 0 < d) :
    Matrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] BoundedOpL2 where
  toFun := finBlockOp hd
  map_one' := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext k
    have hk : (k / d) * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
    conv_rhs => rw [ContinuousLinearMap.one_apply]
    have hEq := finBlockOp_apply hd 1 f (k / d) ⟨k % d, Nat.mod_lt k hd⟩
    dsimp only at hEq
    rw [hk] at hEq
    rw [hEq]
    simp [Matrix.one_apply, hk]
  map_mul' A B := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext k
    have hk : (k / d) * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
    have hL := finBlockOp_apply hd (A * B) f (k / d) ⟨k % d, Nat.mod_lt k hd⟩
    have hR1 := finBlockOp_apply hd A (finBlockOp hd B f) (k / d) ⟨k % d, Nat.mod_lt k hd⟩
    dsimp only at hL hR1
    rw [hk] at hL hR1
    rw [ContinuousLinearMap.mul_apply, hL, hR1]
    simp_rw [finBlockOp_apply hd B f (k / d), Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => mul_assoc _ _ _
  map_zero' := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext k
    rw [ContinuousLinearMap.zero_apply]
    simp [finBlockOp, finBlockFun]
    rfl
  map_add' A B := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext k
    have hk : (k / d) * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
    have hL := finBlockOp_apply hd (A + B) f (k / d) ⟨k % d, Nat.mod_lt k hd⟩
    have hA := finBlockOp_apply hd A f (k / d) ⟨k % d, Nat.mod_lt k hd⟩
    have hB := finBlockOp_apply hd B f (k / d) ⟨k % d, Nat.mod_lt k hd⟩
    dsimp only at hL hA hB
    rw [hk] at hL hA hB
    rw [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply, hL, hA, hB]
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  commutes' c := by
    apply ContinuousLinearMap.ext; intro f
    apply lp.ext; funext k
    have hk : (k / d) * d + k % d = k := by rw [mul_comm, Nat.div_add_mod]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hEq := finBlockOp_apply hd (c • (1 : Matrix (Fin d) (Fin d) ℂ)) f (k / d)
      ⟨k % d, Nat.mod_lt k hd⟩
    dsimp only at hEq
    rw [hk] at hEq
    rw [hEq]
    simp [Matrix.one_apply, hk]
  map_star' A := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext; intro f
    refine ext_inner_left ℂ fun g => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hNormL : Summable (fun k : ℕ => ‖inner ℂ (finBlockOp hd A g k) (f k)‖) := by
      have hg2 : Summable (fun k : ℕ => ‖finBlockOp hd A g k‖ ^ 2) :=
        (memℓp_two_iff _).mp (finBlockOp hd A g).2
      have hf2 : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((hg2.add hf2).mul_left (1 / 2))
      have hcs : ‖inner ℂ (finBlockOp hd A g k) (f k)‖ ≤
          ‖finBlockOp hd A g k‖ * ‖f k‖ := norm_inner_le_norm (𝕜 := ℂ) (E := ℂ) _ _
      have ham : ‖finBlockOp hd A g k‖ * ‖f k‖ ≤
          (1 / 2 : ℝ) * (‖finBlockOp hd A g k‖ ^ 2 + ‖f k‖ ^ 2) := by
        nlinarith [sq_nonneg (‖finBlockOp hd A g k‖ - ‖f k‖)]
      exact hcs.trans ham
    have hNormR : Summable (fun k : ℕ => ‖inner ℂ (g k) (finBlockOp hd Aᴴ f k)‖) := by
      have hg2 : Summable (fun k : ℕ => ‖g k‖ ^ 2) := (memℓp_two_iff (g : ℕ → ℂ)).mp g.2
      have hf2 : Summable (fun k : ℕ => ‖finBlockOp hd Aᴴ f k‖ ^ 2) :=
        (memℓp_two_iff _).mp (finBlockOp hd Aᴴ f).2
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((hg2.add hf2).mul_left (1 / 2))
      have hcs : ‖inner ℂ (g k) (finBlockOp hd Aᴴ f k)‖ ≤
          ‖g k‖ * ‖finBlockOp hd Aᴴ f k‖ := norm_inner_le_norm (𝕜 := ℂ) (E := ℂ) _ _
      have ham : ‖g k‖ * ‖finBlockOp hd Aᴴ f k‖ ≤
          (1 / 2 : ℝ) * (‖g k‖ ^ 2 + ‖finBlockOp hd Aᴴ f k‖ ^ 2) := by
        nlinarith [sq_nonneg (‖g k‖ - ‖finBlockOp hd Aᴴ f k‖)]
      exact hcs.trans ham
    rw [tsum_split_mod_complex hd hNormL]
    have hRHS : (∑' k : ℕ, inner ℂ (g k) (finBlockOp hd (star A) f k)) =
        ∑' q : ℕ, ∑ r : Fin d, inner ℂ (g (q * d + r.1)) (finBlockOp hd Aᴴ f (q * d + r.1)) := by
      simpa [Matrix.star_eq_conjTranspose] using tsum_split_mod_complex hd hNormR
    rw [hRHS]
    refine tsum_congr fun q => ?_
    simp_rw [finBlockOp_apply hd]
    symm
    calc
      ∑ r : Fin d, inner ℂ (∑ s : Fin d, A r s * g (q * d + s.1)) (f (q * d + r.1))
          = ∑ r : Fin d, ∑ s : Fin d, star (A r s) * star (g (q * d + s.1)) * f (q * d + r.1) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [RCLike.inner_apply', map_sum, map_mul, Finset.sum_mul, starRingEnd_apply]
      _ = ∑ s : Fin d, ∑ r : Fin d, star (g (q * d + s.1)) * (star (A r s) * f (q * d + r.1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ s : Fin d, inner ℂ (g (q * d + s.1)) (∑ r : Fin d, Aᴴ s r * f (q * d + r.1)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [RCLike.inner_apply', Matrix.conjTranspose_apply, Finset.mul_sum,
          starRingEnd_apply]

/-- Concrete GNS `StarAlgHom` from level-`n` cylinder matrices `Matrix (QubitConfig n) (QubitConfig n) ℂ`
to `BoundedOpL2` on `L2Nat`. -/
noncomputable def gnsOp (lam : ℝ) (h0 : 0 < lam) (n : ℕ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ →⋆ₐ[ℂ] BoundedOpL2 where
  toFun A := finBlockHom (pow_pos (by decide : 0 < 4) n) (mat4ToFin (gnsMatrixHom lam h0 n A))
  map_one' := by
    rw [map_one]
    have hId : mat4ToFin (1 : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ) = 1 := by
      ext r s
      simp [mat4ToFin, Matrix.one_apply]
    rw [hId, map_one]
  map_mul' A B := by
    rw [map_mul (gnsMatrixHom lam h0 n),
      ← map_mul (finBlockHom (pow_pos (by decide : 0 < 4) n))]
    refine congrArg (finBlockHom (pow_pos (by decide : 0 < 4) n)) ?_
    ext r s
    simp only [mat4ToFin, Matrix.of_apply, Matrix.mul_apply]
    exact ((fin4TupleEquiv n).symm.sum_comp _).symm
  map_zero' := by
    rw [map_zero]
    have h0' : mat4ToFin (0 : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ) = 0 := by
      ext r s; simp [mat4ToFin]
    rw [h0', map_zero]
  map_add' A B := by
    rw [map_add (gnsMatrixHom lam h0 n),
      ← map_add (finBlockHom (pow_pos (by decide : 0 < 4) n))]
    refine congrArg (finBlockHom (pow_pos (by decide : 0 < 4) n)) ?_
    ext r s; simp [mat4ToFin]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    have hSmul : mat4ToFin (c • (1 : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ)) =
        c • (1 : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ) := by
      ext r s
      simp [mat4ToFin, Matrix.one_apply]
    rw [hSmul, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    rw [map_star (gnsMatrixHom lam h0 n),
      ← map_star (finBlockHom (pow_pos (by decide : 0 < 4) n))]
    refine congrArg (finBlockHom (pow_pos (by decide : 0 < 4) n)) ?_
    ext r s; simp [mat4ToFin]

theorem gnsOp_apply_pack4 {lam : ℝ} (h0 : 0 < lam) (n : ℕ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) (f : L2Nat) (q : ℕ) (d : Fin n → Fin 4) :
    gnsOp lam h0 n A f (pack4Equiv n (q, d)) =
      ∑ d' : Fin n → Fin 4, gnsMatrixHom lam h0 n A d d' * f (pack4Equiv n (q, d')) := by
  have hgns : (gnsOp lam h0 n A : BoundedOpL2) =
      finBlockOp (pow_pos (by decide : 0 < 4) n) (mat4ToFin (gnsMatrixHom lam h0 n A)) := rfl
  rw [hgns]
  change finBlockOp (pow_pos (by decide : 0 < 4) n) (mat4ToFin (gnsMatrixHom lam h0 n A))
      f (q * 4 ^ n + pack4Val n d) =
    ∑ d' : Fin n → Fin 4, gnsMatrixHom lam h0 n A d d' * f (pack4Equiv n (q, d'))
  have hr : (⟨pack4Val n d, pack4Val_lt n d⟩ : Fin (4 ^ n)) = fin4TupleEquiv n d := rfl
  rw [show q * 4 ^ n + pack4Val n d = q * 4 ^ n + (fin4TupleEquiv n d).1 from rfl,
    finBlockOp_apply (pow_pos (by decide : 0 < 4) n)]
  rw [← (fin4TupleEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun d' _ => ?_
  dsimp only [mat4ToFin]
  rw [Matrix.of_apply, (fin4TupleEquiv n).symm_apply_apply, (fin4TupleEquiv n).symm_apply_apply]
  rfl

/-- **Exact GNS Vacuum Expectation Identity (`gnsOp_vacuum_expect`):**
On `L2Nat`, the vacuum vector `Ω_λ = l2BasisVec 0` reproduces `ω_λ^{(n)}` for every cylinder level `n`. -/
theorem gnsOp_vacuum_expect {lam : ℝ} (h0 : 0 < lam) (n : ℕ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    inner ℂ (l2BasisVec 0) (gnsOp lam h0 n A (l2BasisVec 0)) =
      powersCylinderExpect lam n A := by
  have hInner : inner ℂ (l2BasisVec 0) (gnsOp lam h0 n A (l2BasisVec 0)) =
      gnsOp lam h0 n A (l2BasisVec 0) 0 := by
    change inner ℂ (lp.single 2 (0 : ℕ) (1 : ℂ)) (gnsOp lam h0 n A (l2BasisVec 0)) = _
    rw [lp.inner_single_left]
    simp
  rw [hInner]
  have h0eq : (0 : ℕ) = pack4Equiv n (0, fun _ => 0) := by
    have hzero : ∀ m : ℕ, pack4Val m (fun _ : Fin m => (0 : Fin 4)) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp only [pack4Val]
        have hinit : Fin.init (fun _ : Fin (m + 1) => (0 : Fin 4)) = fun _ => 0 := rfl
        rw [hinit, ih]
        simp
    simp [pack4Equiv, hzero n]
  rw [show gnsOp lam h0 n A (l2BasisVec 0) 0 =
      gnsOp lam h0 n A (l2BasisVec 0) (pack4Equiv n (0, fun _ => 0)) from
    congrArg (gnsOp lam h0 n A (l2BasisVec 0)) h0eq]
  rw [gnsOp_apply_pack4]
  have hTerm : ∀ d' : Fin n → Fin 4,
      gnsMatrixHom lam h0 n A (fun _ => 0) d' * l2BasisVec 0 (pack4Equiv n (0, d')) =
        if d' = (fun _ => 0) then gnsMatrixHom lam h0 n A (fun _ => 0) (fun _ => 0) else 0 := by
    intro d'
    by_cases hd : d' = fun _ => 0
    · subst hd
      rw [if_pos rfl, ← h0eq, l2BasisVec_apply, if_pos rfl, mul_one]
    · rw [if_neg hd, l2BasisVec_apply]
      have hne : pack4Equiv n (0, d') ≠ 0 := by
        rw [h0eq]
        intro hEq
        apply hd
        exact congrArg Prod.snd ((pack4Equiv n).injective hEq)
      rw [if_neg hne, mul_zero]
  simp_rw [hTerm, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  exact gnsMatrixHom_vacuum h0 n A

/-- One-step direct-limit invariance of `gnsOp` under `embedCylinderMat (Nat.le_succ n)`. -/
theorem gnsOp_embed_succ {lam : ℝ} (h0 : 0 < lam) (n : ℕ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    gnsOp lam h0 (n + 1) (embedCylinderMat (Nat.le_succ n) A) = gnsOp lam h0 n A := by
  apply ContinuousLinearMap.ext; intro f
  apply lp.ext; funext k
  have hk_unpack := (pack4Equiv (n + 1)).right_inv k
  set q := ((pack4Equiv (n + 1)).symm k).1
  set d := ((pack4Equiv (n + 1)).symm k).2
  have hkEq : k = pack4Equiv (n + 1) (q, d) := hk_unpack.symm
  rw [hkEq, gnsOp_apply_pack4, pack4Equiv_succ_apply, gnsOp_apply_pack4]
  let d0 : Fin n → Fin 4 := Fin.init d
  let aLast : Fin 4 := d (Fin.last n)
  let U := tensorProd4Mat (fun _ : Fin (n + 1) => purifyU lam)
  let U0 := tensorProd4Mat (fun _ : Fin n => purifyU lam)
  have hFactor : ∀ d' : Fin (n + 1) → Fin 4,
      gnsMatrixHom lam h0 (n + 1) (embedCylinderMat (Nat.le_succ n) A) d d' =
        if d' (Fin.last n) = aLast then
          gnsMatrixHom lam h0 n A d0 (Fin.init d')
        else 0 := by
    intro d'
    change (Uᴴ * liftLeft4 (embedCylinderMat (Nat.le_succ n) A) * U) d d' = _
    let B : Matrix (Fin (n + 1) → Fin 4) (Fin (n + 1) → Fin 4) ℂ :=
      Matrix.of fun u v =>
        if u (Fin.last n) = v (Fin.last n) then liftLeft4 A (Fin.init u) (Fin.init v) else 0
    have hLift : liftLeft4 (embedCylinderMat (Nat.le_succ n) A) = B := by
      classical
      ext u v
      simp only [liftLeft4, embedCylinderMat, Matrix.of_apply, B]
      by_cases hlast4 : u (Fin.last n) = v (Fin.last n)
      · have hlastR : rightBits u (Fin.last n) = rightBits v (Fin.last n) := by
          simp [rightBits, hlast4]
        have hlastL : leftBits u (Fin.last n) = leftBits v (Fin.last n) := by
          simp [leftBits, hlast4]
        have hTailR : rightBits u = rightBits v ↔ rightBits (Fin.init u) = rightBits (Fin.init v) := by
          constructor
          · intro h; funext j; exact congrFun h j.castSucc
          · intro h; funext i; exact Fin.lastCases hlastR (fun j => congrFun h j) i
        have hTailL : tailConfig (n := n) (leftBits u) = tailConfig (n := n) (leftBits v) := by
          funext j
          have hj : j.1.1 = n := by have hlt := j.1.2; have hge := j.2; omega
          have hEqFin : j.1 = Fin.last n := Fin.ext hj
          dsimp only [tailConfig]
          rw [hEqFin]
          exact hlastL
        rw [if_pos hlast4]
        by_cases hr : rightBits (Fin.init u) = rightBits (Fin.init v)
        · rw [if_pos (hTailR.mpr hr), if_pos hr, if_pos hTailL]
          rfl
        · rw [if_neg (fun h => hr (hTailR.mp h)), if_neg hr]
      · rw [if_neg hlast4]
        have hnePair : rightBits u (Fin.last n) ≠ rightBits v (Fin.last n) ∨
            leftBits u (Fin.last n) ≠ leftBits v (Fin.last n) := by
          by_contra hboth
          push Not at hboth
          apply hlast4
          exact site4Equiv.injective (Prod.ext hboth.2 hboth.1)
        rcases hnePair with hrLast | hlLast
        · have hne : rightBits u ≠ rightBits v := fun h => hrLast (congrFun h (Fin.last n))
          rw [if_neg hne]
        · by_cases hr : rightBits u = rightBits v
          · rw [if_pos hr]
            have hnt : tailConfig (n := n) (leftBits u) ≠ tailConfig (n := n) (leftBits v) := by
              intro h
              apply hlLast
              exact congrFun h ⟨Fin.last n, Nat.le_refl n⟩
            rw [if_neg hnt]
          · rw [if_neg hr]
    rw [hLift]
    have hUsplit : ∀ x y : Fin (n + 1) → Fin 4,
        U x y = U0 (Fin.init x) (Fin.init y) * purifyU lam (x (Fin.last n)) (y (Fin.last n)) := by
      intro x y
      dsimp only [U, U0, tensorProd4Mat, Matrix.of_apply]
      rw [Fin.prod_univ_castSucc]
      rfl
    have hUconjSplit : ∀ x y : Fin (n + 1) → Fin 4,
        Uᴴ x y = U0ᴴ (Fin.init x) (Fin.init y) * (purifyU lam)ᴴ (x (Fin.last n)) (y (Fin.last n)) := by
      intro x y
      simp only [Matrix.conjTranspose_apply, hUsplit y x, star_mul, mul_comm]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hSumEquiv : ∀ g : (Fin (n + 1) → Fin 4) → ℂ,
        (∑ u : Fin (n + 1) → Fin 4, g u) =
          ∑ u0 : Fin n → Fin 4, ∑ u1 : Fin 4, g (Fin.snoc u0 u1) := by
      intro g
      let e : (Fin n → Fin 4) × Fin 4 ≃ (Fin (n + 1) → Fin 4) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun u => (Fin.init u, u (Fin.last n))
          left_inv := fun ⟨u0, u1⟩ => Prod.ext
            (funext fun i => by simp [Fin.init, Fin.snoc_castSucc])
            (Fin.snoc_last (α := fun _ => Fin 4) u1 u0)
          right_inv := fun u => by
            funext i
            exact Fin.lastCases (Fin.snoc_last (α := fun _ => Fin 4) (u (Fin.last n)) (Fin.init u))
              (fun j => by simp [Fin.snoc_castSucc, Fin.init]) i }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      rfl
    rw [hSumEquiv]
    have hInitSnoc : ∀ (u0 : Fin n → Fin 4) (u1 : Fin 4),
        Fin.init (Fin.snoc (α := fun _ => Fin 4) u0 u1) = u0 := by
      intro u0 u1; funext j; simp [Fin.init, Fin.snoc_castSucc]
    have hLastSnoc : ∀ (u0 : Fin n → Fin 4) (u1 : Fin 4),
        Fin.snoc (α := fun _ => Fin 4) u0 u1 (Fin.last n) = u1 :=
      fun u0 u1 => Fin.snoc_last (α := fun _ => Fin 4) u1 u0
    have hMid : ∀ (u0 : Fin n → Fin 4) (u1 : Fin 4),
        (∑ v : Fin (n + 1) → Fin 4, B (Fin.snoc u0 u1) v * U v d') =
          (∑ v0 : Fin n → Fin 4, liftLeft4 A u0 v0 * U0 v0 (Fin.init d')) *
            purifyU lam u1 (d' (Fin.last n)) := by
      intro u0 u1
      rw [hSumEquiv]
      have hTerm : ∀ (v0 : Fin n → Fin 4) (v1 : Fin 4),
          B (Fin.snoc u0 u1) (Fin.snoc v0 v1) * U (Fin.snoc v0 v1) d' =
            if v1 = u1 then
              (liftLeft4 A u0 v0 * U0 v0 (Fin.init d')) * purifyU lam u1 (d' (Fin.last n))
            else 0 := by
        intro v0 v1
        simp only [B, Matrix.of_apply, hLastSnoc, hInitSnoc, hUsplit (Fin.snoc v0 v1) d']
        by_cases hv : v1 = u1
        · subst hv; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg (Ne.symm hv), if_neg hv, zero_mul]
      simp_rw [hTerm, Finset.sum_ite_eq', if_pos (Finset.mem_univ u1), ← Finset.sum_mul]
    simp_rw [Matrix.mul_apply, hMid, hUconjSplit d (Fin.snoc _ _), hInitSnoc, hLastSnoc]
    calc
      ∑ u0 : Fin n → Fin 4, ∑ u1 : Fin 4,
          (U0ᴴ d0 u0 * (purifyU lam)ᴴ aLast u1) *
            ((∑ v0 : Fin n → Fin 4, liftLeft4 A u0 v0 * U0 v0 (Fin.init d')) *
              purifyU lam u1 (d' (Fin.last n)))
          = (∑ u0 : Fin n → Fin 4,
              U0ᴴ d0 u0 * ∑ v0 : Fin n → Fin 4, liftLeft4 A u0 v0 * U0 v0 (Fin.init d')) *
            (∑ u1 : Fin 4, (purifyU lam)ᴴ aLast u1 * purifyU lam u1 (d' (Fin.last n))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u1 _ => by ring
      _ = (U0ᴴ * liftLeft4 A * U0) d0 (Fin.init d') *
            ((purifyU lam)ᴴ * purifyU lam) aLast (d' (Fin.last n)) := by
        congr 1
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.mul_apply]
      _ = if d' (Fin.last n) = aLast then gnsMatrixHom lam h0 n A d0 (Fin.init d') else 0 := by
        rw [(purifyU_isUnitary h0).1, Matrix.one_apply]
        by_cases hlast : d' (Fin.last n) = aLast
        · rw [if_pos hlast, if_pos hlast.symm, mul_one]
          rfl
        · rw [if_neg hlast, if_neg (Ne.symm hlast), mul_zero]
  simp_rw [hFactor]
  have hSumSplit : ∀ g : (Fin (n + 1) → Fin 4) → ℂ,
      (∑ d' : Fin (n + 1) → Fin 4, g d') =
        ∑ d0' : Fin n → Fin 4, ∑ a' : Fin 4, g (Fin.snoc d0' a') := by
    intro g
    let e : (Fin n → Fin 4) × Fin 4 ≃ (Fin (n + 1) → Fin 4) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun u => (Fin.init u, u (Fin.last n))
        left_inv := fun ⟨u0, u1⟩ => Prod.ext
          (funext fun i => by simp [Fin.init, Fin.snoc_castSucc])
          (Fin.snoc_last (α := fun _ => Fin 4) u1 u0)
        right_inv := fun u => by
          funext i
          exact Fin.lastCases (Fin.snoc_last (α := fun _ => Fin 4) (u (Fin.last n)) (Fin.init u))
            (fun j => by simp [Fin.snoc_castSucc, Fin.init]) i }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hSumSplit]
  refine Finset.sum_congr rfl fun d0' _ => ?_
  have hSnocInit : ∀ a' : Fin 4,
      Fin.init (Fin.snoc (α := fun _ => Fin 4) d0' a') = d0' := by
    intro a'; funext j; simp [Fin.init, Fin.snoc_castSucc]
  have hSnocLast : ∀ a' : Fin 4,
      Fin.snoc (α := fun _ => Fin 4) d0' a' (Fin.last n) = a' :=
    fun a' => Fin.snoc_last (α := fun _ => Fin 4) a' d0'
  simp_rw [hSnocLast, hSnocInit, pack4Equiv_succ_apply]
  rw [Finset.sum_eq_single aLast]
  · simp [aLast, d0]
  · intro a' _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ aLast) hmem

/-- **Direct-Limit Consistency of `gnsOp` (`gnsOp_embed`):**
For every `n ≤ m`, `gnsOp lam h0 m (embedCylinderMat hnm A) = gnsOp lam h0 n A`. -/
theorem gnsOp_embed {lam : ℝ} (h0 : 0 < lam) {n m : ℕ} (hnm : n ≤ m)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    gnsOp lam h0 m (embedCylinderMat hnm A) = gnsOp lam h0 n A := by
  induction m, hnm using Nat.le_induction with
  | base => rw [embedCylinderMat_refl]
  | succ m hm ih =>
    rw [← embedCylinderMat_trans hm (Nat.le_succ m) A, gnsOp_embed_succ h0 m, ih]

/-- Concrete Powers `R_λ` von Neumann algebra on the purified GNS Hilbert space `L2Nat`. -/
noncomputable def powersGNSVN (lam : ℝ) (h0 : 0 < lam) : VonNeumannAlgebra L2Nat :=
  (vonNeumannCentralizer
    { T : BoundedOpL2 | ∃ (n : ℕ) (A : Matrix (QubitConfig n) (QubitConfig n) ℂ),
      T = gnsOp lam h0 n A }).commutant

theorem gnsOp_mem_powersGNSVN {lam : ℝ} (h0 : 0 < lam) (n : ℕ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    gnsOp lam h0 n A ∈ powersGNSVN lam h0 := by
  rw [powersGNSVN, VonNeumannAlgebra.mem_commutant_iff]
  intro z hz
  change z ∈ StarSubalgebra.centralizer ℂ _ at hz
  rw [StarSubalgebra.mem_centralizer_iff] at hz
  exact (hz (gnsOp lam h0 n A) ⟨n, A, rfl⟩).1.symm

/-! ### Unbounded Modular Operator `Δ_λ` & Unitary Group `Δ_λ^{it}` -/

/-- Single-site integer modular charge of a base-4 digit `Fin 4`:
`0, 1 ↦ 0` (`|00⟩, |11⟩`), `2 ↦ 1` (`|01⟩`), `3 ↦ -1` (`|10⟩`). -/
def digitCharge : Fin 4 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => -1

/-- Recursive integer modular charge of any natural-number basis index `k : ℕ`. -/
def modularCharge (k : ℕ) : ℤ :=
  if k = 0 then 0 else digitCharge ⟨k % 4, Nat.mod_lt k (by decide)⟩ + modularCharge (k / 4)
termination_by k
decreasing_by omega

theorem modularCharge_zero : modularCharge 0 = 0 := by
  simp [modularCharge]

theorem modularCharge_mul_four_add (m : ℕ) (r : Fin 4) :
    modularCharge (m * 4 + r.1) = digitCharge r + modularCharge m := by
  by_cases h0 : m * 4 + r.1 = 0
  · have hm : m = 0 := by omega
    have hr : r.1 = 0 := by omega
    have hr0 : r = 0 := Fin.ext hr
    subst hm hr0
    simp [modularCharge_zero, digitCharge]
  · rw [modularCharge, if_neg h0]
    have hmod : (m * 4 + r.1) % 4 = r.1 := by
      rw [Nat.mul_comm m 4, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.2]
    have hdiv : (m * 4 + r.1) / 4 = m := by
      rw [Nat.mul_comm m 4, Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt r.2, add_zero]
    have hrFin : (⟨(m * 4 + r.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r := Fin.ext hmod
    rw [hrFin, hdiv]

theorem modularCharge_pack4Val : ∀ (n : ℕ) (q : ℕ) (d : Fin n → Fin 4),
    modularCharge (q * 4 ^ n + pack4Val n d) =
      modularCharge q + ∑ i : Fin n, digitCharge (d i)
  | 0, q, _ => by simp [pack4Val]
  | n + 1, q, d => by
    have hEq : q * 4 ^ (n + 1) + pack4Val (n + 1) d =
        (q * 4 + (d (Fin.last n)).1) * 4 ^ n + pack4Val n (Fin.init d) := by
      dsimp only [pack4Val]
      ring
    rw [hEq, modularCharge_pack4Val n (q * 4 + (d (Fin.last n)).1) (Fin.init d),
      modularCharge_mul_four_add, Fin.sum_univ_castSucc]
    change (digitCharge (d (Fin.last n)) + modularCharge q) + ∑ i : Fin n, digitCharge (d i.castSucc) =
      modularCharge q + ((∑ i : Fin n, digitCharge (d i.castSucc)) + digitCharge (d (Fin.last n)))
    ring

/-- Unbounded modular operator `Δ_λ` eigenvalue `λ ^ (modularCharge k)` at basis index `k : ℕ`. -/
noncomputable def deltaPowEigenvalue (lam : ℝ) (k : ℕ) : ℝ :=
  lam ^ (modularCharge k)

/-- **Unboundedness of `Δ_λ` (`delta_unbounded_above`):**
For every `λ ∈ (0, 1)` and every finite bound `B : ℝ`, there exists a cylinder basis index `k : ℕ`
whose modular eigenvalue `deltaPowEigenvalue lam k` strictly exceeds `B`. -/
theorem delta_unbounded_above {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (B : ℝ) :
    ∃ k : ℕ, B < deltaPowEigenvalue lam k := by
  have hgt : 1 < lam⁻¹ := one_lt_inv₀ h0 |>.mpr h1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hgt
  let d : Fin m → Fin 4 := fun _ => 3
  refine ⟨pack4Equiv m (0, d), ?_⟩
  have hch : modularCharge (pack4Equiv m (0, d)) = -(m : ℤ) := by
    change modularCharge (0 * 4 ^ m + pack4Val m d) = -(m : ℤ)
    rw [modularCharge_pack4Val, modularCharge_zero, zero_add]
    simp [d, digitCharge]
  unfold deltaPowEigenvalue
  rw [hch, zpow_neg, zpow_natCast, ← inv_pow]
  exact hm

/-- **Linear Norm Growth of Cylinder Modular Hamiltonians (`powersModularGen_norm_unbounded`):**
At cylinder level `n`, `powersModularGen lam n` has diagonal entry `(n * (-log λ))` at `|1...1⟩`,
diverging past any bound `B : ℝ` for `0 < λ < 1`. -/
theorem powersModularGen_norm_unbounded {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (B : ℝ) :
    ∃ (n : ℕ) (x : QubitConfig n), B < (powersModularGen lam n x x).re := by
  have hpos : 0 < -Real.log lam := neg_pos.mpr (Real.log_neg h0 h1)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (-Real.log lam))
  let x : QubitConfig n := fun _ => 1
  refine ⟨n, x, ?_⟩
  have hxw : cylinderProdWeight lam x = (lam / (1 + lam)) ^ n := by
    unfold cylinderProdWeight x
    simp [powersWeight_one, div_pow]
  have hgt_all : B < (n : ℝ) * (-Real.log lam) := by
    calc B = (B / (-Real.log lam)) * (-Real.log lam) := by field_simp [(Real.log_neg h0 h1).ne]
      _ < (n : ℝ) * (-Real.log lam) := mul_lt_mul_of_pos_right hn hpos
  have hgen : (powersModularGen lam n x x).re =
      (n : ℝ) * (-Real.log (lam / (1 + lam))) := by
    simp only [powersModularGen, Matrix.diagonal_apply_eq, Complex.ofReal_re, hxw, Real.log_pow]
    ring
  have hle : -Real.log lam ≤ -Real.log (lam / (1 + lam)) := by
    have hdiv : lam / (1 + lam) ≤ lam := div_le_self h0.le (by linarith)
    exact neg_le_neg (Real.log_le_log (div_pos h0 (by linarith)) hdiv)
  have hmul_le : (n : ℝ) * (-Real.log lam) ≤ (n : ℝ) * (-Real.log (lam / (1 + lam))) :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
  rw [hgen]
  linarith

/-- Unitary eigenvalue phase `exp(i * t * log λ * modularCharge k)` of `Δ_λ^{it}` on `L2Nat`. -/
noncomputable def deltaPowPhase (lam t : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (((t * Real.log lam * (modularCharge k : ℝ) : ℝ) : ℂ) * Complex.I)

theorem deltaPowPhase_norm (lam t : ℝ) (k : ℕ) : ‖deltaPowPhase lam t k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem deltaPowPhase_pack4 (lam t : ℝ) (n q : ℕ) (d : Fin n → Fin 4) :
    deltaPowPhase lam t (pack4Equiv n (q, d)) =
      Complex.exp (((t * Real.log lam * ((∑ i : Fin n, digitCharge (d i) : ℤ) : ℝ) : ℝ) : ℂ) *
          Complex.I) *
        deltaPowPhase lam t q := by
  dsimp only [deltaPowPhase, pack4Equiv, Equiv.coe_fn_mk]
  rw [modularCharge_pack4Val, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Concrete unitary modular operator `Δ_λ^{it} : L2Nat →L[ℂ] L2Nat`. -/
noncomputable def deltaPowIt (lam t : ℝ) : BoundedOpL2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun k => deltaPowPhase lam t k * f k, (memℓp_two_iff _).mpr <| by
        have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
        refine hf.congr fun k => ?_
        rw [norm_mul, deltaPowPhase_norm, one_mul]⟩
      map_add' := fun f g => by
        apply lp.ext; funext k
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply lp.ext; funext k
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1
    (fun f => by
      rw [one_mul]
      let hOut : L2Nat := ⟨fun k => deltaPowPhase lam t k * f k, (memℓp_two_iff _).mpr <| by
        have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
        refine hf.congr fun k => ?_
        rw [norm_mul, deltaPowPhase_norm, one_mul]⟩
      have hsq : ‖hOut‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [lp_two_norm_sq_eq_tsum, lp_two_norm_sq_eq_tsum]
        refine tsum_congr fun k => ?_
        change ‖deltaPowPhase lam t k * f k‖ ^ 2 = ‖f k‖ ^ 2
        rw [norm_mul, deltaPowPhase_norm, one_mul]
      exact (sq_le_sq₀ (norm_nonneg hOut) (norm_nonneg f)).mp (le_of_eq hsq))

theorem deltaPowIt_apply (lam t : ℝ) (f : L2Nat) (k : ℕ) :
    deltaPowIt lam t f k = deltaPowPhase lam t k * f k :=
  rfl

theorem deltaPowIt_zero (lam : ℝ) : deltaPowIt lam 0 = 1 := by
  apply ContinuousLinearMap.ext; intro f
  apply lp.ext; funext k
  simp [deltaPowIt_apply, deltaPowPhase]

theorem deltaPowIt_add (lam t₁ t₂ : ℝ) :
    deltaPowIt lam (t₁ + t₂) = deltaPowIt lam t₁ * deltaPowIt lam t₂ := by
  apply ContinuousLinearMap.ext; intro f
  apply lp.ext; funext k
  rw [ContinuousLinearMap.mul_apply, deltaPowIt_apply, deltaPowIt_apply, deltaPowIt_apply,
    ← mul_assoc]
  congr 1
  dsimp only [deltaPowPhase]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem deltaPowIt_star (lam t : ℝ) : star (deltaPowIt lam t) = deltaPowIt lam (-t) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext; intro f
  refine ext_inner_left ℂ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [deltaPowIt_apply, deltaPowIt_apply, RCLike.inner_apply', RCLike.inner_apply', map_mul]
  have hConj : star (deltaPowPhase lam t k) = deltaPowPhase lam (-t) k := by
    dsimp only [deltaPowPhase]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [← Complex.star_def, hConj]
  ring

theorem deltaPowIt_isUnitary (lam t : ℝ) :
    star (deltaPowIt lam t) * deltaPowIt lam t = 1 ∧
      deltaPowIt lam t * star (deltaPowIt lam t) = 1 := by
  rw [deltaPowIt_star, ← deltaPowIt_add, ← deltaPowIt_add, neg_add_cancel, add_neg_cancel,
    deltaPowIt_zero]
  exact ⟨rfl, rfl⟩

theorem deltaPowIt_fixes_vacuum (lam t : ℝ) :
    deltaPowIt lam t (l2BasisVec 0) = l2BasisVec 0 := by
  apply lp.ext; funext k
  rw [deltaPowIt_apply, l2BasisVec_apply]
  by_cases hk : k = 0
  · subst hk
    simp [deltaPowPhase, modularCharge_zero]
  · simp [hk]

/-- **Tomita–Takesaki Cylinder Conjugation (`deltaPowIt_conj_gnsOp`):**
On the `L2Nat` GNS representation of `R_λ`, the unitary modular group `Δ_λ^{it}` implements the
modular flow `σ_t^λ` on every cylinder operator `gnsOp lam h0 n A`:
`Δ_λ^{it} * gnsOp(A) * (Δ_λ^{it})^* = gnsOp(σ_t^λ(A))`. -/
theorem deltaPowIt_conj_gnsOp {lam : ℝ} (h0 : 0 < lam) (n : ℕ) (t : ℝ)
    (A : Matrix (QubitConfig n) (QubitConfig n) ℂ) :
    deltaPowIt lam t * gnsOp lam h0 n A * star (deltaPowIt lam t) =
      gnsOp lam h0 n (sigmaFlow lam n (t : ℂ) A) := by
  apply ContinuousLinearMap.ext; intro f
  apply lp.ext; funext k
  have hkEq : k = pack4Equiv n (((pack4Equiv n).symm k).1, ((pack4Equiv n).symm k).2) :=
    ((pack4Equiv n).right_inv k).symm
  set q := ((pack4Equiv n).symm k).1
  set d := ((pack4Equiv n).symm k).2
  rw [hkEq, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    deltaPowIt_apply, gnsOp_apply_pack4, deltaPowIt_star, gnsOp_apply_pack4]
  simp_rw [deltaPowIt_apply, deltaPowPhase_pack4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  have hQcancel :
      deltaPowPhase lam t q * deltaPowPhase lam (-t) q = 1 := by
    dsimp only [deltaPowPhase]
    rw [← Complex.exp_add]
    have hZero : (((t * Real.log lam * (modularCharge q : ℝ) : ℝ) : ℂ) * Complex.I +
        ((-t * Real.log lam * (modularCharge q : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
      push_cast; ring
    rw [hZero, Complex.exp_zero]
  have hDiffMat :
      Complex.exp (((t * Real.log lam * ((∑ i : Fin n, digitCharge (d i) : ℤ) : ℝ) : ℝ) : ℂ) *
            Complex.I) *
          gnsMatrixHom lam h0 n A d d' *
          Complex.exp (((-t * Real.log lam * ((∑ i : Fin n, digitCharge (d' i) : ℤ) : ℝ) : ℝ) : ℂ) *
            Complex.I) =
        gnsMatrixHom lam h0 n (sigmaFlow lam n (t : ℂ) A) d d' := by
    let Dphase : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ :=
      Matrix.diagonal fun u =>
        Complex.exp (((t * Real.log lam * ((∑ i : Fin n, digitCharge (u i) : ℤ) : ℝ) : ℝ) : ℂ) *
          Complex.I)
    let Dneg : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ :=
      Matrix.diagonal fun u =>
        Complex.exp (((-t * Real.log lam * ((∑ i : Fin n, digitCharge (u i) : ℤ) : ℝ) : ℝ) : ℂ) *
          Complex.I)
    have hDphase_comm : ∀ (u v : Fin n → Fin 4),
        Dphase u u * (tensorProd4Mat (fun _ : Fin n => purifyU lam)) u v =
          (tensorProd4Mat (fun _ : Fin n => purifyU lam)) u v * Dphase v v := by
      intro u v
      by_cases huv : (tensorProd4Mat (fun _ : Fin n => purifyU lam)) u v = 0
      · simp [huv]
      · have hch_eq : (∑ i : Fin n, digitCharge (u i)) = ∑ i : Fin n, digitCharge (v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnz : purifyU lam (u i) (v i) ≠ 0 := by
            intro h0'
            apply huv
            exact Finset.prod_eq_zero (Finset.mem_univ i) h0'
          rcases fin4_cases (u i) with hui | hui | hui | hui <;>
            rcases fin4_cases (v i) with hvi | hvi | hvi | hvi <;>
            simp_all [purifyU, digitCharge]
        simp only [Dphase, Matrix.diagonal_apply_eq]
        rw [hch_eq, mul_comm]
    have hCommUAdj : (tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ * Dphase =
        Dphase * (tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ := by
      ext u v
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.conjTranspose_apply]
      by_cases huv : (tensorProd4Mat (fun _ : Fin n => purifyU lam)) v u = 0
      · simp [huv]
      · have hEq := hDphase_comm v u
        have hch : Dphase v v = Dphase u u := by
          have h2 : Dphase v v * (tensorProd4Mat (fun _ : Fin n => purifyU lam)) v u =
              Dphase u u * (tensorProd4Mat (fun _ : Fin n => purifyU lam)) v u := by
            rw [hEq, mul_comm]
          exact mul_right_cancel₀ huv h2
        simp only [Dphase, Matrix.diagonal_apply_eq] at hch
        rw [hch, mul_comm]
    have hCommU_neg : tensorProd4Mat (fun _ : Fin n => purifyU lam) * Dneg =
        Dneg * tensorProd4Mat (fun _ : Fin n => purifyU lam) := by
      have hDneg_comm : ∀ u v : Fin n → Fin 4,
          Dneg u u * (tensorProd4Mat (fun _ : Fin n => purifyU lam)) u v =
            (tensorProd4Mat (fun _ : Fin n => purifyU lam)) u v * Dneg v v := by
        intro u v
        by_cases huv : (tensorProd4Mat (fun _ : Fin n => purifyU lam)) u v = 0
        · simp [huv]
        · have hch_eq : (∑ i : Fin n, digitCharge (u i)) = ∑ i : Fin n, digitCharge (v i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hnz : purifyU lam (u i) (v i) ≠ 0 := fun h0' => huv (Finset.prod_eq_zero (Finset.mem_univ i) h0')
            rcases fin4_cases (u i) with hui | hui | hui | hui <;>
              rcases fin4_cases (v i) with hvi | hvi | hvi | hvi <;>
              simp_all [purifyU, digitCharge]
          simp only [Dneg, Matrix.diagonal_apply_eq]
          rw [hch_eq, mul_comm]
      ext u v
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hcomm := hDneg_comm u v
      simp only [Dneg, Matrix.diagonal_apply_eq] at hcomm
      exact hcomm.symm
    have hLiftConj : Dphase * liftLeft4 A * Dneg = liftLeft4 (sigmaFlow lam n (t : ℂ) A) := by
      ext u v
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [liftLeft4, Matrix.of_apply]
      by_cases hrv : rightBits u = rightBits v
      · rw [if_pos hrv, if_pos hrv, sigmaFlow_entry]
        have hSumLog : ∀ (w : Fin n → Fin 4),
            ((∑ i : Fin n, digitCharge (w i) : ℤ) : ℝ) * (t * Real.log lam) =
              t * (Real.log (cylinderProdWeight lam (rightBits w)) -
                Real.log (cylinderProdWeight lam (leftBits w))) := by
          intro w
          have hrl : ∀ i : Fin n, 0 < powersWeight lam (leftBits w i) := fun i => powersWeight_pos h0 _
          have hrr : ∀ i : Fin n, 0 < powersWeight lam (rightBits w i) := fun i => powersWeight_pos h0 _
          unfold cylinderProdWeight
          rw [Real.log_prod (fun i _ => (hrr i).ne'), Real.log_prod (fun i _ => (hrl i).ne')]
          have hTerm : ∀ i : Fin n,
              (digitCharge (w i) : ℝ) * (t * Real.log lam) =
                t * (Real.log (powersWeight lam (rightBits w i)) -
                  Real.log (powersWeight lam (leftBits w i))) := by
            intro i
            have hw0 := (powersWeight_pos h0 0).ne'
            have hw1 := (powersWeight_pos h0 1).ne'
            rcases fin4_cases (w i) with hwi | hwi | hwi | hwi
            · simp [hwi, digitCharge, rightBits, leftBits, site4Equiv]
            · simp [hwi, digitCharge, rightBits, leftBits, site4Equiv]
            · simp only [hwi, digitCharge, rightBits, leftBits, site4Equiv, Equiv.coe_fn_mk,
                Int.cast_one, one_mul]
              rw [← Real.log_div hw1 hw0, powersWeight_ratio h0]
            · simp only [hwi, digitCharge, rightBits, leftBits, site4Equiv, Equiv.coe_fn_mk,
                Int.cast_neg, Int.cast_one]
              rw [← Real.log_div hw0 hw1, ← inv_div, powersWeight_ratio h0, Real.log_inv]
              ring
          push_cast
          rw [Finset.sum_mul]
          simp_rw [hTerm, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hExpEq :
            Complex.exp (((t * Real.log lam * ((∑ i : Fin n, digitCharge (u i) : ℤ) : ℝ) : ℝ) : ℂ) *
                  Complex.I) *
                Complex.exp (((-t * Real.log lam * ((∑ i : Fin n, digitCharge (v i) : ℤ) : ℝ) : ℝ) : ℂ) *
                  Complex.I) =
              Complex.exp (Complex.I * (t : ℂ) *
                (((-Real.log (cylinderProdWeight lam (leftBits u)) : ℝ) : ℂ) -
                  ((-Real.log (cylinderProdWeight lam (leftBits v)) : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          have hu := hSumLog u
          have hv := hSumLog v
          have huR : t * Real.log lam * ((∑ i : Fin n, digitCharge (u i) : ℤ) : ℝ) =
              t * (Real.log (cylinderProdWeight lam (rightBits u)) -
                Real.log (cylinderProdWeight lam (leftBits u))) := by
            rw [mul_comm (t * Real.log lam)]
            exact hu
          have hvR : -t * Real.log lam * ((∑ i : Fin n, digitCharge (v i) : ℤ) : ℝ) =
              - (t * (Real.log (cylinderProdWeight lam (rightBits v)) -
                Real.log (cylinderProdWeight lam (leftBits v)))) := by
            rw [show -t * Real.log lam * ((∑ i : Fin n, digitCharge (v i) : ℤ) : ℝ) =
                -(((∑ i : Fin n, digitCharge (v i) : ℤ) : ℝ) * (t * Real.log lam)) by ring, hv]
          rw [← add_mul, ← Complex.ofReal_add, huR, hvR, hrv]
          push_cast
          ring
        rw [mul_right_comm _ (A (leftBits u) (leftBits v)) _, hExpEq]
      · rw [if_neg hrv, if_neg hrv, mul_zero, zero_mul]
    have hMat :
        Dphase * gnsMatrixHom lam h0 n A * Dneg =
          gnsMatrixHom lam h0 n (sigmaFlow lam n (t : ℂ) A) := by
      simp only [gnsMatrixHom, StarAlgHom.coe_mk]
      calc
        Dphase * ((tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ * liftLeft4 A *
              tensorProd4Mat (fun _ : Fin n => purifyU lam)) * Dneg
            = (Dphase * (tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ) * liftLeft4 A *
                (tensorProd4Mat (fun _ : Fin n => purifyU lam) * Dneg) := by
          simp only [Matrix.mul_assoc]
        _ = ((tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ * Dphase) * liftLeft4 A *
              (Dneg * tensorProd4Mat (fun _ : Fin n => purifyU lam)) := by
          rw [hCommUAdj, hCommU_neg]
        _ = (tensorProd4Mat (fun _ : Fin n => purifyU lam))ᴴ * (Dphase * liftLeft4 A * Dneg) *
              tensorProd4Mat (fun _ : Fin n => purifyU lam) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hLiftConj]
    have hEntry := congrArg (fun M : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℂ => M d d') hMat
    dsimp only at hEntry
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hEntry
    exact hEntry
  calc
    Complex.exp (((t * Real.log lam * ((∑ i : Fin n, digitCharge (d i) : ℤ) : ℝ) : ℝ) : ℂ) *
          Complex.I) * deltaPowPhase lam t q *
        (gnsMatrixHom lam h0 n A d d' *
          (Complex.exp (((-t * Real.log lam * ((∑ i : Fin n, digitCharge (d' i) : ℤ) : ℝ) : ℝ) : ℂ) *
              Complex.I) * deltaPowPhase lam (-t) q * f (pack4Equiv n (q, d'))))
        = (deltaPowPhase lam t q * deltaPowPhase lam (-t) q) *
            (Complex.exp (((t * Real.log lam * ((∑ i : Fin n, digitCharge (d i) : ℤ) : ℝ) : ℝ) : ℂ) *
                  Complex.I) *
                gnsMatrixHom lam h0 n A d d' *
                Complex.exp (((-t * Real.log lam * ((∑ i : Fin n, digitCharge (d' i) : ℤ) : ℝ) : ℝ) : ℂ) *
                  Complex.I)) *
            f (pack4Equiv n (q, d')) := by ring
    _ = gnsMatrixHom lam h0 n (sigmaFlow lam n (t : ℂ) A) d d' * f (pack4Equiv n (q, d')) := by
      rw [hQcancel, one_mul, hDiffMat]

end GNSAndModularOperator

/-! ## Section 4: `HasInfiniteIsometrySplit`, No Faithful Finite Trace, & Type I Contrast -/

section TraceObstructions

/-- Countable dyadic family of isometries `e_m ↦ e_{2^k (2m + 1)}` built from `evenShift` and
`oddShift` on `L2Nat`. -/
noncomputable def dyadicShift : ℕ → BoundedOpL2
  | 0 => oddShift
  | k + 1 => evenShift * dyadicShift k

theorem star_oddShift_mul_evenShift : star oddShift * evenShift = 0 := by
  have h : star (star evenShift * oddShift) = star (0 : BoundedOpL2) :=
    congrArg star star_evenShift_mul_oddShift
  simpa only [star_mul, star_star, star_zero] using h

theorem dyadicShift_iso (k : ℕ) : star (dyadicShift k) * dyadicShift k = 1 := by
  induction k with
  | zero => exact star_oddShift_mul_oddShift
  | succ k ih =>
    dsimp only [dyadicShift]
    calc
      star (evenShift * dyadicShift k) * (evenShift * dyadicShift k)
          = star (dyadicShift k) * (star evenShift * evenShift) * dyadicShift k := by
        rw [star_mul]; simp only [mul_assoc]
      _ = star (dyadicShift k) * 1 * dyadicShift k := by rw [star_evenShift_mul_evenShift]
      _ = star (dyadicShift k) * dyadicShift k := by rw [mul_one]
      _ = 1 := ih

theorem dyadicShift_orth_lt (k₁ d : ℕ) :
    star (dyadicShift k₁) * dyadicShift (k₁ + d + 1) = 0 := by
  induction k₁ with
  | zero =>
    rw [zero_add]
    dsimp only [dyadicShift]
    rw [← mul_assoc, star_oddShift_mul_evenShift, zero_mul]
  | succ k₁ ih =>
    rw [show k₁ + 1 + d + 1 = (k₁ + d + 1) + 1 by omega]
    dsimp only [dyadicShift]
    calc
      star (evenShift * dyadicShift k₁) * (evenShift * dyadicShift (k₁ + d + 1))
          = star (dyadicShift k₁) * (star evenShift * evenShift) * dyadicShift (k₁ + d + 1) := by
        rw [star_mul]; simp only [mul_assoc]
      _ = star (dyadicShift k₁) * dyadicShift (k₁ + d + 1) := by
        rw [star_evenShift_mul_evenShift, mul_one]
      _ = 0 := ih

theorem dyadicShift_pairwise_orth {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    star (dyadicShift k₁) * dyadicShift k₂ = 0 := by
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show k₁ + d + 1 = k₁ + d + 1 from rfl]
    exact dyadicShift_orth_lt k₁ d
  · exact absurd rfl hne
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have h0 := dyadicShift_orth_lt k₂ d
    have hst := congrArg star h0
    simpa only [star_mul, star_star, star_zero] using hst

/-- Constructive `HasInfiniteIsometrySplit` witness on `topVonNeumannAlgebra L2Nat`. -/
noncomputable def boundedOpL2_hasInfiniteIsometrySplit :
    HasInfiniteIsometrySplit (topVonNeumannAlgebra L2Nat) where
  seq := dyadicShift
  mem k := topVonNeumannAlgebra_mem (dyadicShift k)
  iso := dyadicShift_iso
  pairwise_orth := dyadicShift_pairwise_orth

/-- Constructive `HasInfiniteIsometrySplit` witness on `l2LeftVN` inside `B(L2Composite)`. -/
noncomputable def l2LeftVN_hasInfiniteIsometrySplit :
    HasInfiniteIsometrySplit l2LeftVN where
  seq k := actLeftHom (dyadicShift k)
  mem k := actLeftHom_mem_l2LeftVN (dyadicShift k)
  iso k := by rw [← map_star, ← map_mul, dyadicShift_iso k, map_one]
  pairwise_orth {_ _} hne := by
    rw [← map_star, ← map_mul, dyadicShift_pairwise_orth hne, map_zero]

/-- Any `VonNeumannAlgebra H` admitting `HasInfiniteIsometrySplit M` has NO `FaithfulFiniteTrace M`. -/
theorem no_faithful_finite_trace_of_infinite_split {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hInf : HasInfiniteIsometrySplit M) :
    IsEmpty (FaithfulFiniteTrace M) :=
  typeIII_infinite_split_no_faithful_finite_trace hInf

theorem boundedOpL2_no_faithful_finite_trace :
    IsEmpty (FaithfulFiniteTrace (topVonNeumannAlgebra L2Nat)) :=
  no_faithful_finite_trace_of_infinite_split boundedOpL2_hasInfiniteIsometrySplit

theorem l2LeftVN_no_faithful_finite_trace_inf :
    IsEmpty (FaithfulFiniteTrace l2LeftVN) :=
  no_faithful_finite_trace_of_infinite_split l2LeftVN_hasInfiniteIsometrySplit

/-- **Direct Non-Traciality of the Powers State `ω_λ` (`powersLimitExpect_not_tracial`):**
For every `0 < λ < 1`, the Powers KMS state `ω_λ` is genuinely non-tracial on the `n = 1`
cylinder (`ω_λ(E₀₁ E₁₀) ≠ ω_λ(E₁₀ E₀₁)`). -/
theorem powersLimitExpect_not_tracial {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    let e01 : Matrix (QubitConfig 1) (QubitConfig 1) ℂ :=
      Matrix.of fun x y => if x 0 = 0 ∧ y 0 = 1 then 1 else 0
    let e10 : Matrix (QubitConfig 1) (QubitConfig 1) ℂ :=
      Matrix.of fun x y => if x 0 = 1 ∧ y 0 = 0 then 1 else 0
    let a : PowersCylinderElem := ⟨1, e01⟩
    let b : PowersCylinderElem := ⟨1, e10⟩
    powersLimitExpect lam (a.mul b) ≠ powersLimitExpect lam (b.mul a) := by
  intro e01 e10 a b hEq
  have ha1 : a.level = 1 := rfl
  have hb1 : b.level = 1 := rfl
  have h11 : max a.level b.level = 1 := rfl
  have hm_ab : (a.mul b).mat = e01 * e10 := by
    change embedCylinderMat (le_refl 1) e01 * embedCylinderMat (le_refl 1) e10 = e01 * e10
    rw [embedCylinderMat_refl, embedCylinderMat_refl]
  have hm_ba : (b.mul a).mat = e10 * e01 := by
    change embedCylinderMat (le_refl 1) e10 * embedCylinderMat (le_refl 1) e01 = e10 * e01
    rw [embedCylinderMat_refl, embedCylinderMat_refl]
  have he01_10 : (e01 * e10) = Matrix.of fun x y : QubitConfig 1 =>
      if x 0 = 0 ∧ y 0 = 0 then (1 : ℂ) else 0 := by
    ext x y
    simp only [Matrix.mul_apply, e01, e10, Matrix.of_apply]
    let z1 : QubitConfig 1 := fun _ => 1
    rw [Finset.sum_eq_single z1]
    · by_cases hx : x 0 = 0 <;> by_cases hy : y 0 = 0 <;> simp [hx, hy, z1]
    · intro z _ hz
      have hz0 : z 0 ≠ 1 := fun h => hz (funext fun i => by fin_cases i; exact h)
      simp [hz0]
    · intro hmem; exact absurd (Finset.mem_univ z1) hmem
  have he10_01 : (e10 * e01) = Matrix.of fun x y : QubitConfig 1 =>
      if x 0 = 1 ∧ y 0 = 1 then (1 : ℂ) else 0 := by
    ext x y
    simp only [Matrix.mul_apply, e01, e10, Matrix.of_apply]
    let z0 : QubitConfig 1 := fun _ => 0
    rw [Finset.sum_eq_single z0]
    · by_cases hx : x 0 = 1 <;> by_cases hy : y 0 = 1 <;> simp [hx, hy, z0]
    · intro z _ hz
      have hz0 : z 0 ≠ 0 := fun h => hz (funext fun i => by fin_cases i; exact h)
      simp [hz0]
    · intro hmem; exact absurd (Finset.mem_univ z0) hmem
  have hLHS : powersLimitExpect lam (a.mul b) = (powersWeight lam 0 : ℂ) := by
    change powersCylinderExpect lam 1
        (embedCylinderMat (le_refl 1) e01 * embedCylinderMat (le_refl 1) e10) = _
    rw [embedCylinderMat_refl, embedCylinderMat_refl, powersCylinderExpect_apply,
      powersCylinderMat_eq_diagonal, Matrix.trace, he01_10]
    let x0 : QubitConfig 1 := fun _ => 0
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.of_apply]
    rw [Finset.sum_eq_single x0]
    · simp [x0, cylinderProdWeight]
    · intro x _ hx
      have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
      simp [hx0]
    · intro hmem; exact absurd (Finset.mem_univ x0) hmem
  have hRHS : powersLimitExpect lam (b.mul a) = (powersWeight lam 1 : ℂ) := by
    change powersCylinderExpect lam 1
        (embedCylinderMat (le_refl 1) e10 * embedCylinderMat (le_refl 1) e01) = _
    rw [embedCylinderMat_refl, embedCylinderMat_refl, powersCylinderExpect_apply,
      powersCylinderMat_eq_diagonal, Matrix.trace, he10_01]
    let x1 : QubitConfig 1 := fun _ => 1
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.of_apply]
    rw [Finset.sum_eq_single x1]
    · simp [x1, cylinderProdWeight]
    · intro x _ hx
      have hx1 : x 0 ≠ 1 := fun h => hx (funext fun i => by fin_cases i; exact h)
      simp [hx1]
    · intro hmem; exact absurd (Finset.mem_univ x1) hmem
  rw [hLHS, hRHS, powersWeight_zero, powersWeight_one] at hEq
  have hRe := Complex.ofReal_inj.mp hEq
  have hden : 0 < 1 + lam := by linarith
  have hlt : 1 / (1 + lam) > lam / (1 + lam) := div_lt_div_of_pos_right h1 hden
  linarith

/-- **No KMS-Compatible Finite Trace on `R_λ` (`powers_no_kms_compatible_finite_trace`):**
On ANY `VonNeumannAlgebra H` hosting a unital embedding `ι` of `Matrix (QubitConfig 1) (QubitConfig 1) ℂ`,
no `FaithfulFiniteTrace M` can simultaneously satisfy `β = 1` KMS balance for `sigmaFlow lam 1`
when `0 < λ < 1`. -/
theorem powers_no_kms_compatible_finite_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (ι : Matrix (QubitConfig 1) (QubitConfig 1) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hMem : ∀ A, ι A ∈ M) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (τ : FaithfulFiniteTrace M) :
    ¬ IsKMSState (τ.toFun.comp ι.toLinearMap) (sigmaFlow lam 1) 1 := by
  intro hKMS
  let e01 : Matrix (QubitConfig 1) (QubitConfig 1) ℂ :=
    Matrix.of fun x y => if x 0 = 0 ∧ y 0 = 1 then 1 else 0
  let e10 : Matrix (QubitConfig 1) (QubitConfig 1) ℂ :=
    Matrix.of fun x y => if x 0 = 1 ∧ y 0 = 0 then 1 else 0
  have hSpec := hKMS 0 e01 e10
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, mul_one,
    sigmaFlow_zero, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hSpec
  have hFlowI : sigmaFlow lam 1 Complex.I e10 = (lam : ℂ) • e10 := by
    ext x y
    rw [sigmaFlow_entry, Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x 0 = 1 ∧ y 0 = 0
    · simp only [e10, Matrix.of_apply, if_pos hxy, mul_one]
      have hlog :
          ((-Real.log (cylinderProdWeight lam x) : ℝ) : ℂ) -
            ((-Real.log (cylinderProdWeight lam y) : ℝ) : ℂ) =
            ((-Real.log lam : ℝ) : ℂ) := by
        have hx : cylinderProdWeight lam x = powersWeight lam 1 := by
          unfold cylinderProdWeight
          rw [Fin.prod_univ_one, hxy.1]
        have hy : cylinderProdWeight lam y = powersWeight lam 0 := by
          unfold cylinderProdWeight
          rw [Fin.prod_univ_one, hxy.2]
        rw [hx, hy, ← Complex.ofReal_sub]
        congr 1
        rw [show -Real.log (powersWeight lam 1) - -Real.log (powersWeight lam 0) =
            -(Real.log (powersWeight lam 1) - Real.log (powersWeight lam 0)) by ring,
          ← Real.log_div (powersWeight_pos h0 1).ne' (powersWeight_pos h0 0).ne',
          powersWeight_ratio h0]
      rw [hlog]
      have hArg : Complex.I * Complex.I * ((-Real.log lam : ℝ) : ℂ) = (Real.log lam : ℂ) := by
        rw [Complex.I_mul_I]
        push_cast; ring
      rw [hArg, ← Complex.ofReal_exp, Real.exp_log h0]
    · simp [e10, hxy]
  have he10_01 : e10 * e01 = Matrix.of fun x y : QubitConfig 1 =>
      if x 0 = 1 ∧ y 0 = 1 then (1 : ℂ) else 0 := by
    ext x y
    simp only [Matrix.mul_apply, e01, e10, Matrix.of_apply]
    let z0 : QubitConfig 1 := fun _ => 0
    rw [Finset.sum_eq_single z0]
    · by_cases hx : x 0 = 1 <;> by_cases hy : y 0 = 1 <;> simp [hx, hy, z0]
    · intro z _ hz
      have hz0 : z 0 ≠ 0 := fun h => hz (funext fun i => by fin_cases i; exact h)
      simp [hz0]
    · intro hmem; exact absurd (Finset.mem_univ z0) hmem
  have hsum : τ.toFun (ι (e01 * e10)) + τ.toFun (ι (e10 * e01)) = 1 := by
    have h10_one : e10 * e01 + e01 * e10 = 1 := by
      rw [he10_01]
      ext x y
      simp only [Matrix.add_apply, Matrix.mul_apply, e01, e10, Matrix.of_apply, Matrix.one_apply]
      have hSum1 : ∀ f : QubitConfig 1 → ℂ,
          (∑ z : QubitConfig 1, f z) = f (fun _ => 0) + f (fun _ => 1) := by
        intro f
        rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
        rfl
      rw [hSum1]
      rcases fin2_eq_zero_or_one (x 0) with hx | hx <;>
        rcases fin2_eq_zero_or_one (y 0) with hy | hy
      · have hxy : x = y := funext fun i => by fin_cases i; simp [hx, hy]
        simp [hy, hxy]
      · have hxy : x ≠ y := fun h => by have := congrFun h 0; simp_all
        simp [hx, hy, hxy]
      · have hxy : x ≠ y := fun h => by have := congrFun h 0; simp_all
        simp [hx, hy, hxy]
      · have hxy : x = y := funext fun i => by fin_cases i; simp [hx, hy]
        simp [hy, hxy]
    rw [← map_add, ← map_add, add_comm, h10_one, map_one, τ.normalized]
  have hTr : τ.toFun (ι (e10 * e01)) = τ.toFun (ι (e01 * e10)) := by
    rw [map_mul ι, map_mul ι]
    exact τ.tracial (hMem e10) (hMem e01)
  have hVal : τ.toFun (ι (e01 * e10)) = (1 / 2 : ℂ) := by
    rw [hTr] at hsum
    linear_combination hsum / 2
  rw [hFlowI, Matrix.mul_smul, map_smul, map_smul, smul_eq_mul] at hSpec
  change (lam : ℂ) * τ.toFun (ι (e01 * e10)) = τ.toFun (ι (e10 * e01)) at hSpec
  rw [hTr, hVal] at hSpec
  have hneC : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hLamOne : (lam : ℂ) = 1 := mul_right_cancel₀ hneC (by simpa using hSpec)
  have hLamR : lam = 1 := Complex.ofReal_inj.mp hLamOne
  linarith

/-- **Type I Finite-Slice Trace Contrast (`powers_finite_slice_faithful_trace`):**
Every finite cylinder level `n : ℕ` IS Type I (`B(EuclideanSpace ℂ (QubitConfig n))`) and
admits an explicit `FaithfulFiniteTrace` `(1 / 2^n) Tr(·)`, in sharp contrast to `R_λ`. -/
noncomputable def powers_finite_slice_faithful_trace (n : ℕ) :
    FaithfulFiniteTrace (topVonNeumannAlgebra (EuclideanSpace ℂ (QubitConfig n))) :=
  let d : ℕ := Fintype.card (QubitConfig n)
  let hd : 0 < d := Fintype.card_pos
  { toFun := ((1 / (d : ℂ)) • LinearMap.trace ℂ (EuclideanSpace ℂ (QubitConfig n))).comp
      (ContinuousLinearMap.coeLM ℂ)
    tracial := fun {_ _} _ _ => by
      change (1 / (d : ℂ)) * LinearMap.trace ℂ _ (_ * _) =
        (1 / (d : ℂ)) * LinearMap.trace ℂ _ (_ * _)
      rw [LinearMap.trace_mul_comm]
    normalized := by
      change (1 / (d : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (QubitConfig n)) LinearMap.id = 1
      rw [LinearMap.trace_id, finrank_euclideanSpace]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hdC]
      rfl
    nonneg := fun {a} _ => by
      let b := EuclideanSpace.basisFun (QubitConfig n) ℂ
      have hTr : LinearMap.trace ℂ (EuclideanSpace ℂ (QubitConfig n)) (star a * a).toLinearMap =
          ((∑ i : QubitConfig n, ‖a (b i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        change inner ℂ (b i) ((star a * a) (b i)) = _
        rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        norm_cast
      change 0 ≤ ((1 / (d : ℂ)) * LinearMap.trace ℂ _ (star a * a).toLinearMap).re
      rw [hTr]
      have hEqRe : (((1 : ℂ) / (d : ℂ)) *
          ((∑ i : QubitConfig n, ‖a (b i)‖ ^ 2 : ℝ) : ℂ)).re =
          (∑ i : QubitConfig n, ‖a (b i)‖ ^ 2) / (d : ℝ) := by
        have hdC : ((1 : ℂ) / (d : ℂ)) = (((1 / (d : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
        rw [hdC, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [hEqRe]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg d)
    faithful := fun {a} _ hzero => by
      let b := EuclideanSpace.basisFun (QubitConfig n) ℂ
      have hTr : LinearMap.trace ℂ (EuclideanSpace ℂ (QubitConfig n)) (star a * a).toLinearMap =
          ((∑ i : QubitConfig n, ‖a (b i)‖ ^ 2 : ℝ) : ℂ) := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        change inner ℂ (b i) ((star a * a) (b i)) = _
        rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        norm_cast
      change (1 / (d : ℂ)) * LinearMap.trace ℂ _ (star a * a).toLinearMap = 0 at hzero
      rw [hTr] at hzero
      have hdC : (1 / (d : ℂ)) ≠ 0 := by simp [Nat.cast_ne_zero.mpr hd.ne']
      have hSumC : ((∑ i : QubitConfig n, ‖a (b i)‖ ^ 2 : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hdC
      have hSumR : ∑ i : QubitConfig n, ‖a (b i)‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hSumC
      have hAll : ∀ i : QubitConfig n, a (b i) = 0 := fun i => by
        have hsq : ‖a (b i)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hSumR i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      apply ContinuousLinearMap.ext
      intro x
      have hLin : a.toLinearMap = 0 := b.toBasis.ext fun i => by simpa using hAll i
      exact congrArg (fun f => f x) hLin }

end TraceObstructions

/-! ## Section 5: Araki Relative Entropy DPI Contraction & Non-Divergence vs. Linear Divergence -/

section ArakiRelativeEntropy

/-- Tail partial-trace `KrausChannel` from level `m` to level `n` (`hnm : n ≤ m`),
dual to `embedCylinderMat hnm`. -/
noncomputable def partialTraceCylinderChannel {n m : ℕ} (hnm : n ≤ m) :
    KrausChannel (TailIdx n m → Fin 2) (QubitConfig m) (QubitConfig n) where
  kraus t := Matrix.of fun x y => if y = joinConfig (x, t) then 1 else 0
  tp := by
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hTerm : ∀ t : TailIdx n m → Fin 2,
        (∑ x : QubitConfig n,
          star (if y₁ = joinConfig (x, t) then (1 : ℂ) else 0) *
            (if y₂ = joinConfig (x, t) then 1 else 0)) =
          if t = tailConfig y₁ ∧ y₁ = y₂ then 1 else 0 := by
      intro t
      by_cases hy : y₁ = y₂
      · subst hy
        by_cases ht : t = tailConfig y₁
        · subst ht
          rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single (restrictConfig hnm y₁)]
          · have hEq : y₁ = joinConfig (restrictConfig hnm y₁, tailConfig y₁) :=
              ((splitConfigEquiv hnm).left_inv y₁).symm
            simp [← hEq]
          · intro x _ hx
            have hne : y₁ ≠ joinConfig (x, tailConfig y₁) := by
              intro hEq
              apply hx
              have h1 := congrArg (restrictConfig hnm) hEq
              rw [joinConfig_restrict _ _ hnm] at h1
              exact h1.symm
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg (fun h => ht h.1)]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : y₁ ≠ joinConfig (x, t) := by
            intro hEq
            apply ht
            have h1 := congrArg (tailConfig (n := n)) hEq
            rw [joinConfig_tail _ _ hnm] at h1
            exact h1.symm
          simp [hne]
      · rw [if_neg (fun h => hy h.2)]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : y₁ = joinConfig (x, t)
        · have h2 : y₂ ≠ joinConfig (x, t) := fun h => hy (h1.trans h.symm)
          simp [h1, h2]
        · simp [h1]
    simp_rw [hTerm]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [if_pos rfl, Finset.sum_eq_single (tailConfig y₁)]
      · simp
      · intro t _ ht; simp [ht]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [hy]

theorem partialTraceCylinderChannel_apply {n m : ℕ} (hnm : n ≤ m)
    (M : Matrix (QubitConfig m) (QubitConfig m) ℂ) (x₁ x₂ : QubitConfig n) :
    (partialTraceCylinderChannel hnm).apply M x₁ x₂ =
      ∑ t : TailIdx n m → Fin 2, M (joinConfig (x₁, t)) (joinConfig (x₂, t)) := by
  simp only [KrausChannel.apply, partialTraceCylinderChannel, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (joinConfig (x₂, t))]
  · rw [if_pos rfl, star_one, mul_one, Finset.sum_eq_single (joinConfig (x₁, t))]
    · simp
    · intro y₁ _ hy₁; simp [hy₁]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro y₂ _ hy₂; simp [hy₂]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem partialTraceCylinderChannel_powers {lam : ℝ} (h0 : 0 < lam) {n m : ℕ} (hnm : n ≤ m) :
    (partialTraceCylinderChannel hnm).applyDensity (powersCylinderState lam h0 m) =
      powersCylinderState lam h0 n := by
  apply DensityState.ext
  ext x₁ x₂
  change (partialTraceCylinderChannel hnm).apply (powersCylinderMat lam m) x₁ x₂ =
    powersCylinderMat lam n x₁ x₂
  rw [partialTraceCylinderChannel_apply hnm, powersCylinderMat_eq_diagonal,
    powersCylinderMat_eq_diagonal]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [Matrix.diagonal_apply_eq]
    have hTerm : ∀ t : TailIdx n m → Fin 2,
        (cylinderProdWeight lam (joinConfig (x₁, t)) : ℂ) =
          (∏ j : TailIdx n m, (powersWeight lam (t j) : ℂ)) *
            (cylinderProdWeight lam x₁ : ℂ) := by
      intro t
      rw [cylinderProdWeight_split hnm (joinConfig (x₁, t)), joinConfig_restrict _ _ hnm,
        joinConfig_tail _ _ hnm, Complex.ofReal_mul, Complex.ofReal_prod]
      ring
    simp_rw [hTerm, ← Finset.sum_mul]
    have hTailOne : (∑ t : TailIdx n m → Fin 2, ∏ j : TailIdx n m, (powersWeight lam (t j) : ℂ)) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : TailIdx n m) (s : Fin 2) => (powersWeight lam s : ℂ))]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [← Complex.ofReal_sum, powersWeight_sum h0, Complex.ofReal_one]
    rw [hTailOne, one_mul]
  · rw [Matrix.diagonal_apply_ne _ hx]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : joinConfig (x₁, t) ≠ joinConfig (x₂, t) := by
      intro hEq
      apply hx
      have h1 := congrArg (restrictConfig hnm) hEq
      rwa [joinConfig_restrict _ _ hnm, joinConfig_restrict _ _ hnm] at h1
    simp [Matrix.diagonal_apply_ne _ hne]

set_option genSizeOfSpec false in
/-- Consistent direct-limit cylinder state sequence on `⋃_n M_{2^n}(ℂ)`. -/
structure CylinderStateSeq where
  state : (n : ℕ) → DensityState (QubitConfig n)
  consistent : ∀ {n m : ℕ} (hnm : n ≤ m),
    (partialTraceCylinderChannel hnm).applyDensity (state m) = state n

/-- The canonical Powers cylinder state sequence `ω_λ` (`0 < λ`). -/
noncomputable def powersCylinderSeq (lam : ℝ) (h0 : 0 < lam) : CylinderStateSeq where
  state := powersCylinderState lam h0
  consistent hnm := partialTraceCylinderChannel_powers h0 hnm

/-- **Monotonicity of Finite-Cylinder Umegaki Relative Entropy (`cylinderRelEnt_monotone`):**
By `UmegakiDPI.umegakiRelEnt_dpi_kraus` applied to `partialTraceCylinderChannel`,
`n ↦ D(φ_n ‖ ψ_n)` is monotone nondecreasing in cylinder length `n`. -/
theorem cylinderRelEnt_monotone (φ ψ : CylinderStateSeq)
    (hsupp : ∀ n, SupportLe (φ.state n).mat (ψ.state n).mat)
    {n m : ℕ} (hnm : n ≤ m) :
    umegakiRelEnt (φ.state n) (ψ.state n) ≤ umegakiRelEnt (φ.state m) (ψ.state m) := by
  have hDPI := umegakiRelEnt_dpi_kraus (partialTraceCylinderChannel hnm) (φ.state m) (ψ.state m)
    (hsupp m)
  rwa [φ.consistent hnm, ψ.consistent hnm] at hDPI

/-- **Araki Relative Entropy (`ℝ≥0∞`-valued supremum over finite cylinders):**
`S_Araki(φ ‖ ψ) = sup_{n : ℕ} D(φ_n ‖ ψ_n)`. -/
noncomputable def arakiRelEntENN (φ ψ : CylinderStateSeq) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (umegakiRelEnt (φ.state n) (ψ.state n))

/-- Real-valued Araki relative entropy (finite when the cylinder relative entropies are bounded). -/
noncomputable def arakiRelEnt (φ ψ : CylinderStateSeq) : ℝ :=
  ⨆ n : ℕ, umegakiRelEnt (φ.state n) (ψ.state n)

theorem umegakiRelEnt_le_arakiRelEntENN (φ ψ : CylinderStateSeq) (n : ℕ) :
    ENNReal.ofReal (umegakiRelEnt (φ.state n) (ψ.state n)) ≤ arakiRelEntENN φ ψ :=
  le_iSup (fun m => ENNReal.ofReal (umegakiRelEnt (φ.state m) (ψ.state m))) n

theorem arakiRelEnt_self (φ : CylinderStateSeq) :
    arakiRelEntENN φ φ = 0 ∧ arakiRelEnt φ φ = 0 := by
  have hz : ∀ n : ℕ, umegakiRelEnt (φ.state n) (φ.state n) = 0 :=
    fun n => umegakiRelEnt_self (φ.state n)
  constructor
  · unfold arakiRelEntENN
    simp_rw [hz, ENNReal.ofReal_zero]
    simp
  · unfold arakiRelEnt
    simp_rw [hz]
    simp

set_option genSizeOfSpec false in
/-- Cylinder-preserving CPTP channel family mapping `CylinderStateSeq` to `CylinderStateSeq`
via level-wise `KrausChannel`s `chan n : KrausChannel (ι n) (QubitConfig (src n)) (QubitConfig n)`. -/
structure CylinderChannel where
  ι : ℕ → Type
  fintypeI : ∀ n, Fintype (ι n)
  src : ℕ → ℕ
  chan : ∀ n, @KrausChannel (ι n) (QubitConfig (src n)) (QubitConfig n) (fintypeI n) _ _ _ _
  applySeq : CylinderStateSeq → CylinderStateSeq
  apply_level : ∀ φ n,
    (applySeq φ).state n =
      @KrausChannel.applyDensity (ι n) (QubitConfig (src n)) (QubitConfig n) (fintypeI n) _ _ _ _
        (chan n) (φ.state (src n))

/-- **Araki Relative Entropy Data-Processing Inequality (`arakiRelEntENN_dpi`):**
Every cylinder-preserving CPTP `CylinderChannel` contracts `arakiRelEntENN`:
`S_Araki(Φ(φ) ‖ Φ(ψ)) ≤ S_Araki(φ ‖ ψ)`. -/
theorem arakiRelEntENN_dpi (Φ : CylinderChannel) (φ ψ : CylinderStateSeq)
    (hsupp : ∀ m, SupportLe (φ.state m).mat (ψ.state m).mat) :
    arakiRelEntENN (Φ.applySeq φ) (Φ.applySeq ψ) ≤ arakiRelEntENN φ ψ := by
  refine iSup_le fun n => ?_
  letI := Φ.fintypeI n
  have hDPI :
      umegakiRelEnt ((Φ.applySeq φ).state n) ((Φ.applySeq ψ).state n) ≤
        umegakiRelEnt (φ.state (Φ.src n)) (ψ.state (Φ.src n)) := by
    rw [Φ.apply_level φ n, Φ.apply_level ψ n]
    exact umegakiRelEnt_dpi_kraus (Φ.chan n) (φ.state (Φ.src n)) (ψ.state (Φ.src n))
      (hsupp (Φ.src n))
  exact (ENNReal.ofReal_le_ofReal hDPI).trans (umegakiRelEnt_le_arakiRelEntENN φ ψ (Φ.src n))

/-- Real-valued Araki relative entropy DPI under `BddAbove`. -/
theorem arakiRelEnt_dpi (Φ : CylinderChannel) (φ ψ : CylinderStateSeq)
    (hsupp : ∀ m, SupportLe (φ.state m).mat (ψ.state m).mat)
    (hbdd : BddAbove (Set.range fun m => umegakiRelEnt (φ.state m) (ψ.state m))) :
    arakiRelEnt (Φ.applySeq φ) (Φ.applySeq ψ) ≤ arakiRelEnt φ ψ := by
  refine ciSup_le fun n => ?_
  letI := Φ.fintypeI n
  have hDPI :
      umegakiRelEnt ((Φ.applySeq φ).state n) ((Φ.applySeq ψ).state n) ≤
        umegakiRelEnt (φ.state (Φ.src n)) (ψ.state (Φ.src n)) := by
    rw [Φ.apply_level φ n, Φ.apply_level ψ n]
    exact umegakiRelEnt_dpi_kraus (Φ.chan n) (φ.state (Φ.src n)) (ψ.state (Φ.src n))
      (hsupp (Φ.src n))
  exact hDPI.trans (le_ciSup hbdd (Φ.src n))

/-! ### Non-Divergence of Araki Relative Entropy vs. Linear Divergence of Slice Entropy -/

/-- Tail product weight `∏ j : TailIdx k n, powersWeight lam (t j)`. -/
noncomputable def tailPowersWeight (lam : ℝ) {k n : ℕ} (t : TailIdx k n → Fin 2) : ℝ :=
  ∏ j : TailIdx k n, powersWeight lam (t j)

theorem tailPowersWeight_nonneg {lam : ℝ} (h0 : 0 < lam) {k n : ℕ}
    (t : TailIdx k n → Fin 2) : 0 ≤ tailPowersWeight lam t :=
  Finset.prod_nonneg fun j _ => (powersWeight_pos h0 (t j)).le

theorem tailPowersWeight_sum {lam : ℝ} (h0 : 0 < lam) (k n : ℕ) :
    (∑ t : TailIdx k n → Fin 2, tailPowersWeight lam t) = 1 := by
  unfold tailPowersWeight
  rw [← Fintype.prod_sum (fun (_ : TailIdx k n) (s : Fin 2) => powersWeight lam s)]
  exact Finset.prod_eq_one fun _ _ => powersWeight_sum h0

/-- CPTP `KrausChannel` appending independent Powers sites `ρ_λ^{⊗ (n - k)}` (`hkn : k ≤ n`). -/
noncomputable def appendPowersChannel {k n : ℕ} (hkn : k ≤ n) (lam : ℝ) (h0 : 0 < lam) :
    KrausChannel (TailIdx k n → Fin 2) (QubitConfig k) (QubitConfig n) where
  kraus t := Matrix.of fun y x =>
    if y = joinConfig (x, t) then ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ) else 0
  tp := by
    ext x₁ x₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    have hTerm : ∀ t : TailIdx k n → Fin 2,
        (∑ y : QubitConfig n,
          star (if y = joinConfig (x₁, t) then ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ) else 0) *
            (if y = joinConfig (x₂, t) then ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ) else 0)) =
          if x₁ = x₂ then (tailPowersWeight lam t : ℂ) else 0 := by
      intro t
      by_cases hx : x₁ = x₂
      · subst hx
        rw [if_pos rfl, Finset.sum_eq_single (joinConfig (x₁, t))]
        · rw [if_pos rfl, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (tailPowersWeight_nonneg h0 t)]
        · intro y _ hy; simp [hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy1 : y = joinConfig (x₁, t)
        · have hy2 : joinConfig (x₁, t) ≠ joinConfig (x₂, t) := by
            intro h2
            apply hx
            have h1 := congrArg (restrictConfig hkn) h2
            rwa [joinConfig_restrict _ _ hkn, joinConfig_restrict _ _ hkn] at h1
          rw [if_pos hy1, if_neg (hy1 ▸ hy2), mul_zero]
        · simp [hy1]
    simp_rw [hTerm]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [if_true]
      rw [← Complex.ofReal_sum, tailPowersWeight_sum h0 k n, Complex.ofReal_one]
    · simp [hx]

theorem appendPowersChannel_apply {k n : ℕ} (hkn : k ≤ n) (lam : ℝ) (h0 : 0 < lam)
    (M : Matrix (QubitConfig k) (QubitConfig k) ℂ) (y₁ y₂ : QubitConfig n) :
    (appendPowersChannel hkn lam h0).apply M y₁ y₂ =
      if tailConfig (n := k) y₁ = tailConfig (n := k) y₂ then
        (tailPowersWeight lam (tailConfig (n := k) y₁) : ℂ) *
          M (restrictConfig hkn y₁) (restrictConfig hkn y₂)
      else 0 := by
  simp only [KrausChannel.apply, appendPowersChannel, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  have hTerm : ∀ t : TailIdx k n → Fin 2,
      (∑ x₂ : QubitConfig k,
        (∑ x₁ : QubitConfig k,
          (if y₁ = joinConfig (x₁, t) then ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ) else 0) *
            M x₁ x₂) *
          star (if y₂ = joinConfig (x₂, t) then ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ) else 0)) =
        if tailConfig y₁ = t ∧ t = tailConfig y₂ then
          (tailPowersWeight lam t : ℂ) * M (restrictConfig hkn y₁) (restrictConfig hkn y₂)
        else 0 := by
    intro t
    by_cases ht1 : tailConfig y₁ = t
    · by_cases ht2 : t = tailConfig y₂
      · rw [if_pos ⟨ht1, ht2⟩, Finset.sum_eq_single (restrictConfig hkn y₂)]
        · rw [Finset.sum_eq_single (restrictConfig hkn y₁)]
          · have hy1 : y₁ = joinConfig (restrictConfig hkn y₁, t) := by
              rw [← ht1]; exact ((splitConfigEquiv hkn).left_inv y₁).symm
            have hy2 : y₂ = joinConfig (restrictConfig hkn y₂, t) := by
              rw [ht2]; exact ((splitConfigEquiv hkn).left_inv y₂).symm
            rw [if_pos hy1, if_pos hy2, Complex.star_def, Complex.conj_ofReal]
            calc ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ) * M (restrictConfig hkn y₁)
                  (restrictConfig hkn y₂) * ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ)
                = (((Real.sqrt (tailPowersWeight lam t) * Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ)) *
                    M (restrictConfig hkn y₁) (restrictConfig hkn y₂) := by
                  push_cast; ring
              _ = _ := by rw [Real.mul_self_sqrt (tailPowersWeight_nonneg h0 t)]
          · intro x₁ _ hx₁
            have hne : y₁ ≠ joinConfig (x₁, t) := fun hEq => hx₁ (by
              have h := congrArg (restrictConfig hkn) hEq
              rw [joinConfig_restrict _ _ hkn] at h
              exact h.symm)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro x₂ _ hx₂
          have hne : y₂ ≠ joinConfig (x₂, t) := fun hEq => hx₂ (by
            have h := congrArg (restrictConfig hkn) hEq
            rw [joinConfig_restrict _ _ hkn] at h
            exact h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg (fun h => ht2 h.2)]
        refine Finset.sum_eq_zero fun x₂ _ => ?_
        have hne : y₂ ≠ joinConfig (x₂, t) := fun hEq => ht2 (by
          have h := congrArg (tailConfig (n := k)) hEq
          rw [joinConfig_tail _ _ hkn] at h
          exact h.symm)
        simp [hne]
    · rw [if_neg (fun h => ht1 h.1)]
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      have h0' : (∑ x₁ : QubitConfig k,
          (if y₁ = joinConfig (x₁, t) then ((Real.sqrt (tailPowersWeight lam t) : ℝ) : ℂ) else 0) *
            M x₁ x₂) = 0 := by
        refine Finset.sum_eq_zero fun x₁ _ => ?_
        have hne : y₁ ≠ joinConfig (x₁, t) := fun hEq => ht1 (by
          have h := congrArg (tailConfig (n := k)) hEq
          rw [joinConfig_tail _ _ hkn] at h
          exact h)
        simp [hne]
      rw [h0', zero_mul]
  simp_rw [hTerm]
  by_cases h12 : tailConfig (n := k) y₁ = tailConfig (n := k) y₂
  · rw [if_pos h12, Finset.sum_eq_single (tailConfig (n := k) y₁)]
    · rw [if_pos ⟨rfl, h12⟩]
    · intro t _ ht; simp [ht.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg h12]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : ¬ (tailConfig y₁ = t ∧ t = tailConfig y₂) := fun ⟨h1, h2⟩ => h12 (h1.trans h2)
    rw [if_neg hne]

theorem appendPowersChannel_powers {k n : ℕ} (hkn : k ≤ n) (lam : ℝ) (h0 : 0 < lam) :
    (appendPowersChannel hkn lam h0).applyDensity (powersCylinderState lam h0 k) =
      powersCylinderState lam h0 n := by
  apply DensityState.ext
  ext y₁ y₂
  change (appendPowersChannel hkn lam h0).apply (powersCylinderMat lam k) y₁ y₂ =
    powersCylinderMat lam n y₁ y₂
  rw [appendPowersChannel_apply, powersCylinderMat_eq_diagonal, powersCylinderMat_eq_diagonal]
  by_cases h12 : y₁ = y₂
  · subst h12
    rw [if_pos rfl, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    simp only [tailPowersWeight]
    rw [cylinderProdWeight_split hkn y₁, mul_comm, Complex.ofReal_mul]
  · rw [Matrix.diagonal_apply_ne _ h12]
    by_cases ht : tailConfig (n := k) y₁ = tailConfig (n := k) y₂
    · rw [if_pos ht]
      have hne : restrictConfig hkn y₁ ≠ restrictConfig hkn y₂ := fun h => h12
        ((splitConfigEquiv hkn).injective (Prod.ext h ht))
      rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
    · rw [if_neg ht]

theorem partialTrace_appendPowers {k n : ℕ} (hkn : k ≤ n) (lam : ℝ) (h0 : 0 < lam)
    (M : Matrix (QubitConfig k) (QubitConfig k) ℂ) :
    (partialTraceCylinderChannel hkn).apply ((appendPowersChannel hkn lam h0).apply M) = M := by
  ext x₁ x₂
  rw [partialTraceCylinderChannel_apply hkn]
  simp_rw [appendPowersChannel_apply, joinConfig_tail _ _ hkn, joinConfig_restrict _ _ hkn]
  simp only [if_true, ← Finset.sum_mul, ← Complex.ofReal_sum, tailPowersWeight_sum h0 k n,
    Complex.ofReal_one, one_mul]

/-- Equivalence splitting `TailIdx n k` into `TailIdx n m` and `TailIdx m k` (`n ≤ m ≤ k`). -/
def splitTailEquiv {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    (TailIdx n m → Fin 2) × (TailIdx m k → Fin 2) ≃ (TailIdx n k → Fin 2) where
  toFun p j := if hj : j.1.1 < m then p.1 ⟨⟨j.1.1, hj⟩, j.2⟩ else p.2 ⟨j.1, Nat.le_of_not_lt hj⟩
  invFun t :=
    (fun j => t ⟨⟨j.1.1, Nat.lt_of_lt_of_le j.1.2 hmk⟩, j.2⟩,
     fun j => t ⟨j.1, le_trans hnm j.2⟩)
  left_inv p := by
    rcases p with ⟨t₁, t₂⟩
    ext j
    · dsimp only
      rw [dif_pos j.1.2]
    · dsimp only
      rw [dif_neg (Nat.not_lt.mpr j.2)]
  right_inv t := by
    funext j
    dsimp only
    split_ifs with hj <;> rfl

theorem joinConfig_comp {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (x : QubitConfig n) (t₁ : TailIdx n m → Fin 2) (t₂ : TailIdx m k → Fin 2) :
    joinConfig (joinConfig (x, t₁), t₂) = joinConfig (x, splitTailEquiv hnm hmk (t₁, t₂)) := by
  funext j
  dsimp only [joinConfig, splitTailEquiv, Equiv.coe_fn_mk]
  by_cases hj1 : j.1 < m
  · rw [dif_pos hj1]
    by_cases hj2 : j.1 < n
    · rw [dif_pos hj2, dif_pos hj2]
    · rw [dif_neg hj2, dif_neg hj2, dif_pos hj1]
  · rw [dif_neg hj1]
    have hj2 : ¬ j.1 < n := fun h => hj1 (lt_of_lt_of_le h hnm)
    rw [dif_neg hj2, dif_neg hj1]

theorem partialTraceCylinderChannel_comp {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (M : Matrix (QubitConfig k) (QubitConfig k) ℂ) :
    (partialTraceCylinderChannel hnm).apply ((partialTraceCylinderChannel hmk).apply M) =
      (partialTraceCylinderChannel (le_trans hnm hmk)).apply M := by
  ext x₁ x₂
  rw [partialTraceCylinderChannel_apply hnm]
  simp_rw [partialTraceCylinderChannel_apply hmk, joinConfig_comp hnm hmk]
  rw [partialTraceCylinderChannel_apply (le_trans hnm hmk),
    ← (splitTailEquiv hnm hmk).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

theorem partialTrace_appendPowers_mid {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m)
    (lam : ℝ) (h0 : 0 < lam) (M : Matrix (QubitConfig k) (QubitConfig k) ℂ) :
    (partialTraceCylinderChannel hnm).apply ((appendPowersChannel (le_trans hkn hnm) lam h0).apply M) =
      (appendPowersChannel hkn lam h0).apply M := by
  ext y₁ y₂
  rw [partialTraceCylinderChannel_apply hnm]
  simp_rw [appendPowersChannel_apply]
  have hTail : ∀ t : TailIdx n m → Fin 2,
      tailConfig (n := k) (joinConfig (y₁, t)) =
        splitTailEquiv hkn hnm (tailConfig y₁, t) := by
    intro t
    have hEq := joinConfig_comp hkn hnm (restrictConfig hkn y₁) (tailConfig y₁) t
    have hLeft : joinConfig (restrictConfig hkn y₁, tailConfig y₁) = y₁ :=
      (splitConfigEquiv hkn).left_inv y₁
    rw [hLeft] at hEq
    rw [hEq, joinConfig_tail _ _ (le_trans hkn hnm)]
  have hTail2 : ∀ t : TailIdx n m → Fin 2,
      tailConfig (n := k) (joinConfig (y₂, t)) =
        splitTailEquiv hkn hnm (tailConfig y₂, t) := by
    intro t
    have hEq := joinConfig_comp hkn hnm (restrictConfig hkn y₂) (tailConfig y₂) t
    have hLeft : joinConfig (restrictConfig hkn y₂, tailConfig y₂) = y₂ :=
      (splitConfigEquiv hkn).left_inv y₂
    rw [hLeft] at hEq
    rw [hEq, joinConfig_tail _ _ (le_trans hkn hnm)]
  have hRest1 : ∀ t : TailIdx n m → Fin 2,
      restrictConfig (le_trans hkn hnm) (joinConfig (y₁, t)) = restrictConfig hkn y₁ := by
    intro t
    funext i
    simp [restrictConfig, joinConfig, Nat.lt_of_lt_of_le i.2 hkn]
  have hRest2 : ∀ t : TailIdx n m → Fin 2,
      restrictConfig (le_trans hkn hnm) (joinConfig (y₂, t)) = restrictConfig hkn y₂ := by
    intro t
    funext i
    simp [restrictConfig, joinConfig, Nat.lt_of_lt_of_le i.2 hkn]
  have hWeightSplit : ∀ (t₁ : TailIdx k n → Fin 2) (t₂ : TailIdx n m → Fin 2),
      tailPowersWeight lam (splitTailEquiv hkn hnm (t₁, t₂)) =
        tailPowersWeight lam t₁ * tailPowersWeight lam t₂ := by
    intro t₁ t₂
    unfold tailPowersWeight
    let e : TailIdx k n ⊕ TailIdx n m ≃ TailIdx k m :=
      { toFun := fun s => match s with
          | Sum.inl j => ⟨⟨j.1.1, Nat.lt_of_lt_of_le j.1.2 hnm⟩, j.2⟩
          | Sum.inr j => ⟨j.1, le_trans hkn j.2⟩
        invFun := fun j =>
          if hj : j.1.1 < n then Sum.inl ⟨⟨j.1.1, hj⟩, j.2⟩
          else Sum.inr ⟨j.1, Nat.le_of_not_lt hj⟩
        left_inv := fun s => by cases s with
          | inl j => simp [j.1.2]
          | inr j => simp [Nat.not_lt.mpr j.2]
        right_inv := fun j => by
          dsimp only
          split_ifs with hj <;> exact Subtype.ext (Fin.ext rfl) }
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [e, splitTailEquiv, j.1.2]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [e, splitTailEquiv, Nat.not_lt.mpr j.2]
  simp_rw [hTail, hTail2, hRest1, hRest2]
  by_cases hy : tailConfig (n := k) y₁ = tailConfig (n := k) y₂
  · rw [if_pos hy]
    have hTerm : ∀ t : TailIdx n m → Fin 2,
        (if splitTailEquiv hkn hnm (tailConfig y₁, t) = splitTailEquiv hkn hnm (tailConfig y₂, t) then
            (tailPowersWeight lam (splitTailEquiv hkn hnm (tailConfig y₁, t)) : ℂ) *
              M (restrictConfig hkn y₁) (restrictConfig hkn y₂)
          else 0) =
          (tailPowersWeight lam t : ℂ) *
            ((tailPowersWeight lam (tailConfig (n := k) y₁) : ℂ) *
              M (restrictConfig hkn y₁) (restrictConfig hkn y₂)) := by
      intro t
      rw [hy, if_pos rfl, hWeightSplit, Complex.ofReal_mul]
      ring
    simp_rw [hTerm, ← Finset.sum_mul, ← Complex.ofReal_sum, tailPowersWeight_sum h0 n m,
      Complex.ofReal_one, one_mul]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne : splitTailEquiv hkn hnm (tailConfig y₁, t) ≠
        splitTailEquiv hkn hnm (tailConfig y₂, t) := by
      intro hEq
      apply hy
      exact congrArg Prod.fst ((splitTailEquiv hkn hnm).injective hEq)
    rw [if_neg hne]

/-- Locally perturbed cylinder state sequence: `φ_k` on sites `0 .. k-1` and `ρ_λ` on all
sites `≥ k`. -/
noncomputable def localPerturbSeq (lam : ℝ) (h0 : 0 < lam) (k : ℕ)
    (φk : DensityState (QubitConfig k)) : CylinderStateSeq where
  state n :=
    if h : k ≤ n then (appendPowersChannel h lam h0).applyDensity φk
    else (partialTraceCylinderChannel (Nat.le_of_not_le h)).applyDensity φk
  consistent {n m} hnm := by
    by_cases hkm : k ≤ m <;> by_cases hkn : k ≤ n
    · rw [dif_pos hkm, dif_pos hkn]
      apply DensityState.ext
      exact partialTrace_appendPowers_mid hkn hnm lam h0 φk.mat
    · rw [dif_pos hkm, dif_neg hkn]
      have hnk : n ≤ k := Nat.le_of_not_le hkn
      have hMid := partialTraceCylinderChannel_comp hnk hkm
        ((appendPowersChannel hkm lam h0).apply φk.mat)
      rw [partialTrace_appendPowers hkm lam h0] at hMid
      have hEq : (partialTraceCylinderChannel hnm).apply
            ((appendPowersChannel hkm lam h0).apply φk.mat) =
          (partialTraceCylinderChannel hnk).apply φk.mat := by
        calc (partialTraceCylinderChannel hnm).apply
              ((appendPowersChannel hkm lam h0).apply φk.mat)
            = (partialTraceCylinderChannel hnk).apply
                ((partialTraceCylinderChannel hkm).apply
                  ((appendPowersChannel hkm lam h0).apply φk.mat)) :=
              (partialTraceCylinderChannel_comp hnk hkm _).symm
          _ = (partialTraceCylinderChannel hnk).apply φk.mat := by
              rw [partialTrace_appendPowers hkm lam h0]
      exact DensityState.ext hEq
    · exfalso; exact hkm (le_trans hkn hnm)
    · rw [dif_neg hkm, dif_neg hkn]
      have hmk : m ≤ k := Nat.le_of_not_le hkm
      exact DensityState.ext (partialTraceCylinderChannel_comp hnm hmk φk.mat)

/-- **Non-Divergence of Local-Perturbation Relative Entropy (`localPerturb_relEnt_eq_const`):**
For every `n ≥ k`, `D((localPerturbSeq lam h0 k φk)_n ‖ ω_λ^{(n)}) = D(φ_k ‖ ω_λ^{(k)})`. -/
theorem localPerturb_relEnt_eq_const {lam : ℝ} (h0 : 0 < lam) (k : ℕ)
    (φk : DensityState (QubitConfig k)) {n : ℕ} (hkn : k ≤ n) :
    umegakiRelEnt ((localPerturbSeq lam h0 k φk).state n) (powersCylinderState lam h0 n) =
      umegakiRelEnt φk (powersCylinderState lam h0 k) := by
  have hState : (localPerturbSeq lam h0 k φk).state n =
      (appendPowersChannel hkn lam h0).applyDensity φk := by
    simp [localPerturbSeq, dif_pos hkn]
  rw [hState]
  have hSuppK : SupportLe φk.mat (powersCylinderState lam h0 k).mat :=
    supportLe_of_posDef φk.mat (powersCylinderMat_isPosDef h0 k)
  have hSuppN : SupportLe ((appendPowersChannel hkn lam h0).applyDensity φk).mat
      (powersCylinderState lam h0 n).mat :=
    supportLe_of_posDef _ (powersCylinderMat_isPosDef h0 n)
  have hUp : umegakiRelEnt ((appendPowersChannel hkn lam h0).applyDensity φk)
      (powersCylinderState lam h0 n) ≤ umegakiRelEnt φk (powersCylinderState lam h0 k) := by
    have hDPI := umegakiRelEnt_dpi_kraus (appendPowersChannel hkn lam h0) φk
      (powersCylinderState lam h0 k) hSuppK
    rwa [appendPowersChannel_powers hkn lam h0] at hDPI
  have hDown : umegakiRelEnt φk (powersCylinderState lam h0 k) ≤
      umegakiRelEnt ((appendPowersChannel hkn lam h0).applyDensity φk)
        (powersCylinderState lam h0 n) := by
    have hDPI := umegakiRelEnt_dpi_kraus (partialTraceCylinderChannel hkn)
      ((appendPowersChannel hkn lam h0).applyDensity φk) (powersCylinderState lam h0 n) hSuppN
    have hLeft : (partialTraceCylinderChannel hkn).applyDensity
        ((appendPowersChannel hkn lam h0).applyDensity φk) = φk :=
      DensityState.ext (partialTrace_appendPowers hkn lam h0 φk.mat)
    rwa [hLeft, partialTraceCylinderChannel_powers h0 hkn] at hDPI
  exact le_antisymm hUp hDown

/-- **Finite Araki Relative Entropy of Local Perturbations (`arakiRelEnt_localPerturb_eq`):**
For every local perturbation `φ_k`, `arakiRelEnt (localPerturbSeq lam h0 k φk) (powersCylinderSeq lam h0)`
is finite and equals `umegakiRelEnt φ_k (powersCylinderState lam h0 k)` (no `n → ∞` divergence). -/
theorem arakiRelEnt_localPerturb_eq {lam : ℝ} (h0 : 0 < lam) (k : ℕ)
    (φk : DensityState (QubitConfig k)) :
    arakiRelEnt (localPerturbSeq lam h0 k φk) (powersCylinderSeq lam h0) =
      umegakiRelEnt φk (powersCylinderState lam h0 k) := by
  have hLe : ∀ n : ℕ,
      umegakiRelEnt ((localPerturbSeq lam h0 k φk).state n) (powersCylinderState lam h0 n) ≤
        umegakiRelEnt φk (powersCylinderState lam h0 k) := by
    intro n
    by_cases hkn : k ≤ n
    · exact le_of_eq (localPerturb_relEnt_eq_const h0 k φk hkn)
    · have hnk : n ≤ k := Nat.le_of_not_le hkn
      have hMono := cylinderRelEnt_monotone (localPerturbSeq lam h0 k φk) (powersCylinderSeq lam h0)
        (fun m => supportLe_of_posDef _ (powersCylinderMat_isPosDef h0 m)) hnk
      change umegakiRelEnt ((localPerturbSeq lam h0 k φk).state n)
          (powersCylinderState lam h0 n) ≤
        umegakiRelEnt ((localPerturbSeq lam h0 k φk).state k)
          (powersCylinderState lam h0 k) at hMono
      rwa [localPerturb_relEnt_eq_const h0 k φk (le_refl k)] at hMono
  apply le_antisymm
  · exact ciSup_le hLe
  · have hBdd : BddAbove (Set.range fun n =>
        umegakiRelEnt ((localPerturbSeq lam h0 k φk).state n) (powersCylinderState lam h0 n)) :=
      ⟨umegakiRelEnt φk (powersCylinderState lam h0 k), by rintro _ ⟨n, rfl⟩; exact hLe n⟩
    calc umegakiRelEnt φk (powersCylinderState lam h0 k)
        = umegakiRelEnt ((localPerturbSeq lam h0 k φk).state k) (powersCylinderState lam h0 k) :=
          (localPerturb_relEnt_eq_const h0 k φk (le_refl k)).symm
      _ ≤ arakiRelEnt (localPerturbSeq lam h0 k φk) (powersCylinderSeq lam h0) :=
          le_ciSup hBdd k

/-- Von Neumann entropy `S(ρ) = -Re Tr(ρ log ρ)` for any finite `DensityState n`. -/
noncomputable def vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : ℝ :=
  -(ρ.mat * matLog ρ.isHermitian).trace.re

theorem vonNeumannEntropy_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (p : n → ℝ)
    (hdiag : ρ.mat = Matrix.diagonal fun i => (p i : ℂ)) :
    vonNeumannEntropy ρ = ∑ i : n, -(p i * Real.log (p i)) := by
  let w : SpectralWitness ρ.mat :=
    { U := 1
      unitary := isUnitary_one
      eigs := p
      decomp := by rw [hdiag, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] }
  have hLog : matLog ρ.isHermitian = Matrix.diagonal fun i => (Real.log (p i) : ℂ) := by
    rw [matLog, matFunc_eq_spectralWitness ρ.isHermitian w Real.log]
    simp [SpectralWitness.funcApply, w]
  unfold vonNeumannEntropy
  rw [hLog, hdiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem powersSingleSiteEntropy_pos {lam : ℝ} (h0 : 0 < lam) :
    0 < vonNeumannEntropy (powersSingleSiteState lam h0) := by
  rw [vonNeumannEntropy_diagonal (powersSingleSiteState lam h0) (powersWeight lam) rfl]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have hp0 := powersWeight_pos h0 i
  have hp1 := powersWeight_lt_one h0 i
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hp0 (Real.log_neg hp0 hp1))

/-- **Linear Divergence of Finite-Slice Von Neumann Entropy (`powersCylinder_vonNeumannEntropy_eq`):**
`S(ρ_λ^{(n)}) = n * S(ρ_λ^{(1)})` for all `n : ℕ`. -/
theorem powersCylinder_vonNeumannEntropy_eq {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    vonNeumannEntropy (powersCylinderState lam h0 n) =
      (n : ℝ) * vonNeumannEntropy (powersSingleSiteState lam h0) := by
  rw [vonNeumannEntropy_diagonal (powersCylinderState lam h0 n) (cylinderProdWeight lam)
      (powersCylinderMat_eq_diagonal lam n),
    vonNeumannEntropy_diagonal (powersSingleSiteState lam h0) (powersWeight lam) rfl]
  induction n with
  | zero =>
    have h0' : (∑ x : QubitConfig 0, -(cylinderProdWeight lam x * Real.log (cylinderProdWeight lam x))) =
        0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx : cylinderProdWeight lam x = 1 := by simp [cylinderProdWeight]
      simp [hx]
    rw [h0', Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e : Fin 2 × QubitConfig n ≃ QubitConfig (n + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun x => by funext i; exact Fin.cases rfl (fun _ => rfl) i }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    dsimp only [e, Equiv.coe_fn_mk]
    have hTerm : ∀ (s : Fin 2) (x : QubitConfig n),
        -(cylinderProdWeight lam (Fin.cons s x) * Real.log (cylinderProdWeight lam (Fin.cons s x))) =
          powersWeight lam s * (-(cylinderProdWeight lam x * Real.log (cylinderProdWeight lam x))) +
            cylinderProdWeight lam x * (-(powersWeight lam s * Real.log (powersWeight lam s))) := by
      intro s x
      have hSplit : cylinderProdWeight lam (Fin.cons s x) =
          powersWeight lam s * cylinderProdWeight lam x := by
        unfold cylinderProdWeight
        rw [Fin.prod_univ_succ]
        rfl
      rw [hSplit, Real.log_mul (powersWeight_pos h0 s).ne' (cylinderProdWeight_pos h0 x).ne']
      ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSum1 : (∑ s : Fin 2, powersWeight lam s *
        ∑ x : QubitConfig n, -(cylinderProdWeight lam x * Real.log (cylinderProdWeight lam x))) =
        (n : ℝ) * ∑ i : Fin 2, -(powersWeight lam i * Real.log (powersWeight lam i)) := by
      rw [← Finset.sum_mul, powersWeight_sum h0, one_mul, ih]
    have hSum2 : (∑ s : Fin 2, ∑ x : QubitConfig n,
        cylinderProdWeight lam x * (-(powersWeight lam s * Real.log (powersWeight lam s)))) =
        ∑ i : Fin 2, -(powersWeight lam i * Real.log (powersWeight lam i)) := by
      simp_rw [← Finset.sum_mul, cylinderProdWeight_sum h0 n, one_mul]
    rw [hSum1, hSum2]
    push_cast
    ring

theorem powersCylinder_vonNeumannEntropy_diverges {lam : ℝ} (h0 : 0 < lam) (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B < vonNeumannEntropy (powersCylinderState lam h0 n) := by
  have hs := powersSingleSiteEntropy_pos h0
  obtain ⟨N, hN⟩ := exists_nat_gt (B / vonNeumannEntropy (powersSingleSiteState lam h0))
  refine ⟨N, fun n hn => ?_⟩
  rw [powersCylinder_vonNeumannEntropy_eq h0 n]
  have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h1 : B < (N : ℝ) * vonNeumannEntropy (powersSingleSiteState lam h0) := by
    calc B = (B / vonNeumannEntropy (powersSingleSiteState lam h0)) *
            vonNeumannEntropy (powersSingleSiteState lam h0) := by field_simp [hs.ne']
      _ < (N : ℝ) * vonNeumannEntropy (powersSingleSiteState lam h0) :=
          mul_lt_mul_of_pos_right hN hs
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hle hs.le)

end ArakiRelativeEntropy

/-! ## Section 6: `PowersTypeIIILaw`, Model–World (`验 ⊭`), & Is–Ought (`独 ⊭`) Boundaries -/

section SynthesisAndBoundaries

set_option genSizeOfSpec false in
/-- Inhabited configuration bundling `λ ∈ (0, 1)` and a local cylinder perturbation `(k, φ_k)`. -/
structure PowersTypeIIIModel where
  lam : ℝ
  h0 : 0 < lam
  h1 : lam < 1
  k : ℕ
  φk : DensityState (QubitConfig k)

/-- Unified structural law satisfied by every `PowersTypeIIIModel` (used in place of wide tuple
conjunctions). -/
structure PowersTypeIIILaw (m : PowersTypeIIIModel) : Prop where
  kms_balance : ∀ (t : ℝ) (a b : PowersCylinderElem),
    powersLimitExpect m.lam (a.mul (b.modularFlow m.lam ((t : ℂ) + Complex.I))) =
      powersLimitExpect m.lam ((b.modularFlow m.lam (t : ℂ)).mul a)
  connes_period : ∀ n (A : Matrix (QubitConfig n) (QubitConfig n) ℂ),
    sigmaFlow m.lam n (powersConnesPeriod m.lam : ℂ) A = A
  gns_conjugation : ∀ n (t : ℝ) (A : Matrix (QubitConfig n) (QubitConfig n) ℂ),
    deltaPowIt m.lam t * gnsOp m.lam m.h0 n A * star (deltaPowIt m.lam t) =
      gnsOp m.lam m.h0 n (sigmaFlow m.lam n (t : ℂ) A)
  delta_unbounded : ∀ B : ℝ, ∃ idx : ℕ, B < deltaPowEigenvalue m.lam idx
  no_trace_infinite_split : IsEmpty (FaithfulFiniteTrace (topVonNeumannAlgebra L2Nat))
  araki_dpi : ∀ (Φ : CylinderChannel) (φ ψ : CylinderStateSeq),
    (∀ level, SupportLe (φ.state level).mat (ψ.state level).mat) →
    arakiRelEntENN (Φ.applySeq φ) (Φ.applySeq ψ) ≤ arakiRelEntENN φ ψ
  local_perturb_nondivergent :
    arakiRelEnt (localPerturbSeq m.lam m.h0 m.k m.φk) (powersCylinderSeq m.lam m.h0) =
      umegakiRelEnt m.φk (powersCylinderState m.lam m.h0 m.k)
  slice_entropy_diverges : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    B < vonNeumannEntropy (powersCylinderState m.lam m.h0 n)

/-- **Master Powers `R_λ` Type `III_λ` Synthesis (`powers_typeIII_synthesis`):**
Every `PowersTypeIIIModel` satisfies all eight structural properties of `PowersTypeIIILaw`. -/
theorem powers_typeIII_synthesis (m : PowersTypeIIIModel) : PowersTypeIIILaw m where
  kms_balance t a b := powersLimitExpect_kms m.h0 t a b
  connes_period n A := sigmaFlow_period m.h0 m.h1 n A
  gns_conjugation n t A := deltaPowIt_conj_gnsOp m.h0 n t A
  delta_unbounded B := delta_unbounded_above m.h0 m.h1 B
  no_trace_infinite_split := boundedOpL2_no_faithful_finite_trace
  araki_dpi Φ φ ψ hsupp := arakiRelEntENN_dpi Φ φ ψ hsupp
  local_perturb_nondivergent := arakiRelEnt_localPerturb_eq m.h0 m.k m.φk
  slice_entropy_diverges B := powersCylinder_vonNeumannEntropy_diverges m.h0 B

/-- **Model–World Boundary (`验 ⊭` — Finite Logs Never Certify Infinite-Volume `Type III_λ`):**
Given any finite cylinder horizon `N : ℕ`, two `CylinderStateSeq` states can agree identically on all
cylinders `n ≤ N` (`FinitePrefixAgree N`) while one equals the `R_λ` product state (`ω_λ`) and the
other diverges from `ω_λ` at `n = N + 1` (flipping site `N` from `ρ_λ` to `|1⟩⟨1|`). By
`Becoming.Kernel.Modal.Closed`, no prefix-closed certificate `cert` over `CylinderStateSeq` can be
both sound and complete for `ExactPowersState`. -/
def FinitePrefixAgree (N : ℕ) (φ ψ : CylinderStateSeq) : Prop :=
  ∀ n : ℕ, n ≤ N → (φ.state n).mat = (ψ.state n).mat

/-- A cylinder sequence matches `powersCylinderSeq lam h0` at all cylinder levels `n : ℕ`. -/
def MatchesPowersLimit (lam : ℝ) (h0 : 0 < lam) (φ : CylinderStateSeq) : Prop :=
  ∀ n : ℕ, (φ.state n).mat = (powersCylinderState lam h0 n).mat

theorem powers_finite_prefix_not_entails_infinite_alignment (N : ℕ) {lam : ℝ} (h0 : 0 < lam) :
    let ω := powersCylinderSeq lam h0
    let tailPerturb : DensityState (QubitConfig (N + 1)) :=
      { mat := Matrix.diagonal fun x : QubitConfig (N + 1) =>
          ((if x (Fin.last N) = 1 then cylinderProdWeight lam (Fin.init x) else 0 : ℝ) : ℂ)
        psd := IsPosSemidef.diagonal fun x => by
          split_ifs
          · exact (cylinderProdWeight_pos h0 _).le
          · exact le_rfl
        trace_one := by
          rw [Matrix.trace_diagonal]
          let e : Fin 2 × QubitConfig N ≃ QubitConfig (N + 1) :=
            { toFun := fun p => Fin.snoc p.2 p.1
              invFun := fun x => (x (Fin.last N), Fin.init x)
              left_inv := fun ⟨s, x⟩ => by
                ext i
                · simp [Fin.snoc_last]
                · simp [Fin.init, Fin.snoc_castSucc]
              right_inv := fun x => by
                funext i
                exact Fin.lastCases (Fin.snoc_last (α := fun _ => Fin 2) (x (Fin.last N)) (Fin.init x))
                  (fun j => by simp [Fin.snoc_castSucc, Fin.init]) i }
          rw [← e.sum_comp, Fintype.sum_prod_type]
          dsimp only [e, Equiv.coe_fn_mk]
          have hInit : ∀ (s : Fin 2) (x : QubitConfig N),
              Fin.init (Fin.snoc (α := fun _ => Fin 2) x s) = x := by
            intro s x; funext j; simp [Fin.init, Fin.snoc_castSucc]
          have hLast : ∀ (s : Fin 2) (x : QubitConfig N),
              Fin.snoc (α := fun _ => Fin 2) x s (Fin.last N) = s :=
            fun s x => Fin.snoc_last (α := fun _ => Fin 2) s x
          simp_rw [hLast, hInit]
          rw [Fin.sum_univ_two]
          simp only [zero_ne_one, if_false, if_true, Complex.ofReal_zero, Finset.sum_const_zero,
            zero_add]
          rw [← Complex.ofReal_sum, cylinderProdWeight_sum h0 N, Complex.ofReal_one] }
    let φ := localPerturbSeq lam h0 (N + 1) tailPerturb
    FinitePrefixAgree N ω φ ∧
      MatchesPowersLimit lam h0 ω ∧
      ¬ MatchesPowersLimit lam h0 φ ∧
      ∀ cert : CylinderStateSeq → Prop,
        Closed (FinitePrefixAgree N) cert →
        ¬ ((∀ s, MatchesPowersLimit lam h0 s → cert s) ∧
           (∀ s, cert s → MatchesPowersLimit lam h0 s)) := by
  intro ω tailPerturb φ
  have hAgree : FinitePrefixAgree N ω φ := by
    intro n hn
    have hlt : ¬ (N + 1 ≤ n) := by omega
    have hφ : (φ.state n).mat =
        (partialTraceCylinderChannel (Nat.le_of_not_le hlt)).apply tailPerturb.mat := by
      dsimp only [φ, localPerturbSeq]
      rw [dif_neg hlt]
      rfl
    have hN : (partialTraceCylinderChannel (Nat.le_succ N)).apply tailPerturb.mat =
        (powersCylinderState lam h0 N).mat := by
      ext x₁ x₂
      rw [partialTraceCylinderChannel_apply (Nat.le_succ N)]
      change (∑ t : TailIdx N (N + 1) → Fin 2, tailPerturb.mat (joinConfig (x₁, t))
          (joinConfig (x₂, t))) = powersCylinderMat lam N x₁ x₂
      have hTailIdx : ∀ (x : QubitConfig N) (t : TailIdx N (N + 1) → Fin 2),
          Fin.init (joinConfig (x, t)) = x := by
        intro x t; funext i
        simp [Fin.init, joinConfig, i.2]
      have hTailLast : ∀ (x : QubitConfig N) (t : TailIdx N (N + 1) → Fin 2),
          joinConfig (x, t) (Fin.last N) = t ⟨Fin.last N, Nat.le_refl N⟩ := by
        intro x t
        simp [joinConfig]
      have hSingle : (∑ t : TailIdx N (N + 1) → Fin 2,
          tailPerturb.mat (joinConfig (x₁, t)) (joinConfig (x₂, t))) =
          tailPerturb.mat (joinConfig (x₁, fun _ => 1)) (joinConfig (x₂, fun _ => 1)) := by
        rw [Finset.sum_eq_single (fun _ => 1)]
        · intro t _ hne
          have ht0 : t ⟨Fin.last N, Nat.le_refl N⟩ = 0 := by
            by_contra h1'
            apply hne
            funext j
            have hj : j = ⟨Fin.last N, Nat.le_refl N⟩ := by
              apply Subtype.ext; apply Fin.ext
              simp only [Fin.val_last]
              have hlt' := j.1.2; have hge' := j.2; omega
            rw [hj]
            rcases fin2_eq_zero_or_one (t ⟨Fin.last N, Nat.le_refl N⟩) with htj | htj
            · exact absurd htj h1'
            · exact htj
          have hJoin : (joinConfig (x₁, t)) (Fin.last N) = 0 := by
            rw [hTailLast]; exact ht0
          by_cases heq : joinConfig (x₁, t) = joinConfig (x₂, t)
          · rw [← heq]
            simp [tailPerturb, hJoin]
          · simp [tailPerturb, Matrix.diagonal_apply_ne _ heq]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hSingle, powersCylinderMat_eq_diagonal]
      by_cases hx : x₁ = x₂
      · subst hx
        simp [tailPerturb, hTailLast, hTailIdx]
      · have hne : joinConfig (x₁, (fun _ : TailIdx N (N + 1) => (1 : Fin 2))) ≠
            joinConfig (x₂, (fun _ : TailIdx N (N + 1) => (1 : Fin 2))) := by
          intro hEq
          apply hx
          have h := congrArg (restrictConfig (Nat.le_succ N)) hEq
          rwa [joinConfig_restrict _ _ (Nat.le_succ N),
            joinConfig_restrict _ _ (Nat.le_succ N)] at h
        simp [tailPerturb, Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hx]
    have hComp : (partialTraceCylinderChannel (Nat.le_of_not_le hlt)).apply tailPerturb.mat =
        (partialTraceCylinderChannel hn).apply
          ((partialTraceCylinderChannel (Nat.le_succ N)).apply tailPerturb.mat) :=
      (partialTraceCylinderChannel_comp hn (Nat.le_succ N) tailPerturb.mat).symm
    rw [hφ, hComp, hN]
    change (powersCylinderState lam h0 n).mat =
      ((partialTraceCylinderChannel hn).applyDensity (powersCylinderState lam h0 N)).mat
    rw [partialTraceCylinderChannel_powers h0 hn]
  have hYes : MatchesPowersLimit lam h0 ω := fun _ => rfl
  have hNo : ¬ MatchesPowersLimit lam h0 φ := by
    intro hMatch
    have hEqMat := hMatch (N + 1)
    have hφN1 : (φ.state (N + 1)).mat = tailPerturb.mat := by
      have hSub : (φ.state (N + 1)).mat =
          (appendPowersChannel (le_refl (N + 1)) lam h0).apply tailPerturb.mat := by
        simp [φ, localPerturbSeq, KrausChannel.applyDensity]
      rw [hSub]
      ext y₁ y₂
      rw [appendPowersChannel_apply (le_refl (N + 1)) lam h0]
      have hTailTriv : tailConfig (n := N + 1) (m := N + 1) y₁ =
          tailConfig (n := N + 1) (m := N + 1) y₂ := by
        funext j; exact absurd j.2 (Nat.not_le.mpr j.1.2)
      have hW1 : tailPowersWeight lam (tailConfig (n := N + 1) (m := N + 1) y₁) = 1 := by
        unfold tailPowersWeight
        exact Finset.prod_eq_one fun j _ => absurd j.2 (Nat.not_le.mpr j.1.2)
      rw [if_pos hTailTriv, hW1, Complex.ofReal_one, one_mul]
      rfl
    rw [hφN1] at hEqMat
    let x0 : QubitConfig (N + 1) := fun _ => 0
    have hEntry := congrArg (fun M : Matrix (QubitConfig (N + 1)) (QubitConfig (N + 1)) ℂ => M x0 x0)
      hEqMat
    have hL0 : tailPerturb.mat x0 x0 = 0 := by
      simp [tailPerturb, x0]
    have hR0 : (powersCylinderState lam h0 (N + 1)).mat x0 x0 =
        (cylinderProdWeight lam x0 : ℂ) := by
      change powersCylinderMat lam (N + 1) x0 x0 = _
      rw [powersCylinderMat_eq_diagonal, Matrix.diagonal_apply_eq]
    dsimp only at hEntry
    rw [hL0, hR0] at hEntry
    have hPos := cylinderProdWeight_pos h0 x0
    have hZeroR : cylinderProdWeight lam x0 = 0 := Complex.ofReal_eq_zero.mp hEntry.symm
    linarith [hPos]
  refine ⟨hAgree, hYes, hNo, fun cert hClosed => ?_⟩
  exact (agree_refutes_closed_cert hAgree hYes hNo cert hClosed).2.2

/-- **Is–Ought Boundary (`独 ⊭` — Descriptive Powers Laws Never Entail Normative Orientation):**
Via `Becoming.Kernel.Modal.ParamIndep`, any descriptive predicate `D` invariant under a choice of
normative orientation `v : V` satisfies `ParamIndep (fun m v => PowersTypeIIILaw m ∧ D m)` and
hence never entails a nontrivial orientation `T : V → Prop`. -/
theorem powers_dynamics_not_entails_normative {V : Type*} (m : PowersTypeIIIModel)
    (D : PowersTypeIIIModel → Prop) (hm : PowersTypeIIILaw m) (hD : D m)
    (T : V → Prop) (v₁ v₂ : V) (hv₁ : T v₁) (hv₂ : ¬ T v₂) :
    let law : PowersTypeIIIModel → V → Prop := fun cfg _ => PowersTypeIIILaw cfg ∧ D cfg
    ParamIndep law ∧ (∃ v, T v) ∧ ¬ (∀ v, law m v → T v) := by
  intro law
  have hIndep : ParamIndep law := fun _ _ _ h => h
  have hNot : ¬ (∀ v, law m v → T v) := fun hAll =>
    hv₂ (hAll v₂ (hIndep m v₁ v₂ ⟨hm, hD⟩))
  exact ⟨hIndep, ⟨v₁, hv₁⟩, hNot⟩

end SynthesisAndBoundaries

end CFP9AnalyticFrontiers
