import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Normed.Lp.lpSpace
import OperationalSpace.Base
import OperationalSpace.Classicality
import ObservationalChannels.ClassicalL2
import QuantumOperatorLayer.QuantumL3
import OpenFrontier.InfiniteDimAndRecovery
import RealDynamics.OperationalDichotomy
import UmegakiDPI.Core
import UmegakiDPI.Corollaries

/-!
# Frontier B (`FB2` / B4) — Cross-Substrate Universality Beyond Finite-Dimensional Type I Algebras

Machine-checked cross-substrate universality ladder extending `OperationalSpace`
(`BaseNormSpace`, `PositiveUnitMap`, `BipartiteComposite`, `Effect`, `BinaryEffectCompatible`,
`CHSHBounded`, `Broadcasts`) beyond finite-dimensional Type I quantum algebras across four
cleanly separated rungs:

1. **Rung 1 — Genuine Infinite-Dimensional Non-Commutative Hybrid Type I `BaseNormSpace`
   (`ℓ¹(ℕ, HermMat (Fin 2))`):**
   - `cqSeqSubmodule`, `CQSeq`, `cqInfBaseNormSpace`, `cqInf_baseNorm_eq_tsum`, `cqInf_isSeparated`:
     real vector space of trace-norm-summable sequences of `2 × 2` Hermitian matrices, with exact
     spectral positive/negative splitting (`hermPosPart`, `hermNegPart`, `cqPosPart`, `cqNegPart`).
   - `cqBasisVec_linearIndependent`, `cqInf_infinite_dim`, `cqGeometricState`,
     `cqGeometricState_infinite_support`: genuine infinite dimensionality (no injective `ℝ`-linear
     map into any `Fin N → ℝ`) and an explicit infinite-support state.
   - `cqBlockEffect`, `cqBlockEmbedChannel`, `cqInf_noncommutative_pauli_incompatible`:
     lifted block-`0` Pauli `Z` and `X` effects fail `BinaryEffectCompatible` directly via
     `jointEffectCompatible_pullback` + `l3_pauli_not_joint_effect_compatible` (genuinely
     non-commutative, strictly beyond `OF5`'s classical `ℓ¹(ℕ)`).
   - `cqBlockwiseChannel`, `cqMarkovMixChannel`, `cqHybridChannel`, `cqInf_cptp_channel_dpi`:
     infinite-dimensional non-commutative trace-distance DPI for arbitrary blockwise CPTP
     `KrausChannel` families and full-support `NatMarkovKernel` block-mixing channels, derived
     directly from `PositiveUnitMap.baseDist_dpi`.
   - `cqInf_residual_stack_passthrough`, `cqInf_residual_stack_witness`:
     same-operator `PassThrough.composeResidualStack` two-sided pass-through bounds
     `(1 - 2 * Λ) * baseDist ≤ baseDist (stack ρ) (stack σ) ≤ baseDist ρ σ` with a genuinely
     contracting non-orthogonal block-`0` witness (`|0⟩⟨0|` vs `|+⟩⟨+|`, contracting strictly by
     `49 / 64` while staying above the `(1 / 2) * d₀` PassThrough floor).
   - `drain1To2Kernel`, `cqInf_commutant_drain_blindness`:
     block-`0` local observables sit in the Heisenberg fixed-point algebra of the block-`1 → 2`
     support drain (completely blind to draining block `1`), while widening to block `1`
     immediately detects the drain.

2. **Rung 2 — Post-Quantum General Probabilistic Theory (`gbit` Square-Base `BaseNormSpace`) +
   Universal Quantum Tsirelson Bound `2√2` + PR-Box `CHSH = 4 > 2√2`:**
   - `GbitVec`, `gbitBaseNormSpace`, `gbit_baseNorm_eq_sup`, `gbit_isSeparated`:
     square-base GPT (`|x| ≤ t ∧ |y| ≤ t`) whose intrinsic base-norm equals `max |t| (max |x| |y|)`.
   - `gbit_baseNorm_dpi`, `gbit_helstrom_bound`, `gbit_metaethical_firewall`,
     `gbitEffX`, `gbitEffY`, `gbit_xy_incompatible`:
     universal DPI, Helstrom bound, Firewall 2, and intrinsic effect incompatibility.
   - `GbitBip`, `gbitProdForm`, `gbitBipBaseNormSpace`, `gbitBip_isSeparated`,
     `gbitBipartiteComposite`: maximal non-signaling bipartite composite with explicit constructive
     cone generation.
   - `quantum_tsirelson_bound`, `prBoxState`, `prBox_chsh_eq_four`, `prBox_strictly_post_quantum`:
     elementary sum-of-squares proof of the universal finite-dimensional quantum Tsirelson ceiling
     `|CHSH_Q| ≤ 2√2` across all `m, n` and all POVM effects `Effect`, paired with `QuantumL3`
     Bell-state attainment `2√2` and the explicit Popescu–Rohrlich box attaining `CHSH = 4 > 2√2 > 2`,
     proving `OperationalSpace` DPI, Helstrom, and Firewall-2 laws strictly transcend quantum theory.

3. **Rung 3 — Substrate-Universal BBLW (2007) Generalized No-Broadcasting Simplex Obstruction:**
   - `IsExtremeState`, `no_broadcast_of_non_simplicial_family`,
     `no_universal_broadcast_of_non_simplicial`:
     substrate-universal four-state midpoint non-simpliciality criterion (sufficient BBLW
     obstruction): ANY `BaseNormSpace` + `BipartiteComposite` with four `UniqueProductMarginal`
     states satisfying `e₁ + e₂ = e₃ + e₄` while `e₁⊗e₁ + e₂⊗e₂ ≠ e₃⊗e₃ + e₄⊗e₄` admits NO
     universal operational broadcasting channel.
   - `gbitVertex`, `gbit_extreme_unique_product_marginal`, `gbit_no_universal_broadcast`,
     `three_regime_broadcast_separation`:
     instantiates the obstruction on `gbit`'s four square vertices and unifies the three regimes
     (classical `L2` simplex broadcastable; quantum `L3` and post-quantum `gbit` non-broadcastable).

4. **Rung 4 — Honest Axiomatic Modular / KMS Relative-Entropy Interface (Type II–III Mathlib Wall):**
   - `ContractiveDivergenceSystem`, `contractiveDivergence_drop_bounds`,
     `contractiveDivergence_baseDist_le_sqrt`, `jrsww_of_classical_kl_recovery`,
     `contractiveDivergence_epsilon_passthrough_stability`,
     `contractiveDivergence_exact_recovery_isometry`, `contractiveDivergence_firewall`:
     abstract substrate-universal interface capturing nonnegative contractive divergences with a
     Pinsker lower bound `2 * baseDist² ≤ D`, deriving conditional `ε`-pass-through stability and
     exact zero-loss recovery isometry from the mathematically valid JRSWW / Fuchs–van de Graaf
     recovery contract `2 * baseDist(ρ, R(Φ ρ))² ≤ D(ρ ‖ π) - D(Φ ρ ‖ Φ π)` (explicitly contrasting
     with the classical KL chain inequality `D_KL(ρ ‖ R(Φ ρ)) ≤ ΔD`, which fails for general
     non-commutative quantum Umegaki/Araki relative entropy).
   - `umegakiContractiveDivergenceSystem`, `completeDepolarizingQubitFin4`,
     `umegakiContractiveDivergence_qubit_witness`:
     concrete finite-dimensional instantiation via `UmegakiDPI`, witnessing strict contraction `<`
     under both complete depolarization (`log 2 → 0`) and amplitude damping (`log 2 → log(4/3)`),
     plus exact recovery isometry under the JRSWW contract.
   - **Open Mathlib Infrastructure Frontier (Documented Honestly):**
     Constructing Tomita–Takesaki modular automorphism flow (`Δ^{it}`), spatial derivatives, and
     Araki–Kosaki relative entropy on general Type II–III von Neumann algebras remains an open
     Mathlib infrastructure frontier; no axioms are assumed or smuggled here.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, `partial`, or `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms (`Classical.choice`, `Quot.sound`, `propext`).
-/

namespace FrontierB.PostQuantumUniversality

open scoped Matrix BigOperators Kronecker ENNReal NNReal
open OperationalSpace
open OperationalSpace.InfiniteDim
open OperationalSpace.Models.ClassicalL2
open OperationalSpace.Models.QuantumL3
open OpenFrontier.InfiniteDimAndRecovery
open QuantumOperatorLayer

universe u v w

/-!
## Rung 1: Genuine Infinite-Dimensional Non-Commutative Hybrid Type I `BaseNormSpace` (`ℓ¹(ℕ, HermMat (Fin 2))`)
-/

section InfiniteDimNonCommutative

/-- Real submodule of sequences `f : ℕ → HermMat (Fin 2)` whose blockwise trace-split base-norms
are summable (`ℓ¹(ℕ, HermMat (Fin 2))`). -/
noncomputable def cqSeqSubmodule : Submodule ℝ (ℕ → HermMat (Fin 2)) where
  carrier := { f | Summable (fun n : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm (f n)) }
  zero_mem' := by
    change Summable (fun _ : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm 0)
    simp [(quantumBaseNormSpace (Fin 2)).baseSeminorm_zero, summable_zero]
  add_mem' := fun {f g} hf hg =>
    Summable.of_nonneg_of_le
      (fun n => (quantumBaseNormSpace (Fin 2)).baseSeminorm_nonneg (f n + g n))
      (fun n => (quantumBaseNormSpace (Fin 2)).baseSeminorm_add_le (f n) (g n))
      (hf.add hg)
  smul_mem' := fun c {f} hf => by
    change Summable (fun n : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm (c • f n))
    simpa only [(quantumBaseNormSpace (Fin 2)).baseSeminorm_smul] using hf.mul_left |c|

/-- Carrier type of the infinite-dimensional classical-quantum sequence space
`ℓ¹(ℕ, HermMat (Fin 2))`, inheriting `AddCommGroup` and `Module ℝ` directly from `cqSeqSubmodule`. -/
abbrev CQSeq : Type := ↥cqSeqSubmodule

theorem cqSeq_ext {f g : CQSeq} (h : ∀ n : ℕ, f.1 n = g.1 n) : f = g :=
  Subtype.ext (funext h)

theorem cqSeq_summable_baseNorm (f : CQSeq) :
    Summable (fun n : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 n)) :=
  f.2

theorem cqSeq_summable_unit_abs (f : CQSeq) :
    Summable (fun n : ℕ => |quantumUnit (Fin 2) (f.1 n)|) :=
  Summable.of_nonneg_of_le
    (fun _ => abs_nonneg _)
    (fun n => (quantumBaseNormSpace (Fin 2)).abs_trace_le_baseSeminorm (f.1 n))
    f.2

theorem cqSeq_summable_unit (f : CQSeq) :
    Summable (fun n : ℕ => quantumUnit (Fin 2) (f.1 n)) :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using cqSeq_summable_unit_abs f)

/-- Canonical spectral witness of a `2 × 2` Hermitian matrix. -/
noncomputable def hermSpectral (X : HermMat (Fin 2)) : SpectralWitness X.1 :=
  spectralWitnessOfHermitian (herm_isHermitian X)

/-- Spectral positive part `X_+` of a `2 × 2` Hermitian matrix. -/
noncomputable def hermPosPart (X : HermMat (Fin 2)) : HermMat (Fin 2) :=
  ⟨(hermSpectral X).funcApply (fun x => max x 0),
   ((hermSpectral X).funcApply_psd fun _ => le_max_right _ _).1⟩

/-- Spectral negative part `X_-` of a `2 × 2` Hermitian matrix. -/
noncomputable def hermNegPart (X : HermMat (Fin 2)) : HermMat (Fin 2) :=
  ⟨(hermSpectral X).funcApply (fun x => max (-x) 0),
   ((hermSpectral X).funcApply_psd fun _ => le_max_right _ _).1⟩

theorem hermPosPart_psd (X : HermMat (Fin 2)) : IsPosSemidef (hermPosPart X).1 := by
  dsimp only [hermPosPart]
  exact (hermSpectral X).funcApply_psd fun _ => le_max_right _ _

theorem hermNegPart_psd (X : HermMat (Fin 2)) : IsPosSemidef (hermNegPart X).1 := by
  dsimp only [hermNegPart]
  exact (hermSpectral X).funcApply_psd fun _ => le_max_right _ _

theorem herm_eq_pos_sub_neg (X : HermMat (Fin 2)) :
    X = hermPosPart X - hermNegPart X :=
  Subtype.ext (UmegakiDPI.helstrom_posSplit_eq (hermSpectral X))

theorem hermPosPart_unit_add_negPart_unit (X : HermMat (Fin 2)) :
    quantumUnit (Fin 2) (hermPosPart X) + quantumUnit (Fin 2) (hermNegPart X) =
      (quantumBaseNormSpace (Fin 2)).baseSeminorm X := by
  let w := hermSpectral X
  have hP : quantumUnit (Fin 2) (hermPosPart X) = ∑ i : Fin 2, max (w.eigs i) 0 := by
    change (w.funcApply (fun x => max x 0)).trace.re = _
    rw [w.trace_funcApply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hQ : quantumUnit (Fin 2) (hermNegPart X) = ∑ i : Fin 2, max (-(w.eigs i)) 0 := by
    change (w.funcApply (fun x => max (-x) 0)).trace.re = _
    rw [w.trace_funcApply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [hP, hQ, ← Finset.sum_add_distrib, quantum_baseNorm_eq_traceNormSplit, spectral_traceNormSplit w]
  refine Finset.sum_congr rfl fun i _ => (abs_eq_pos_add_neg (w.eigs i)).symm

theorem hermPosPart_baseNorm_le (X : HermMat (Fin 2)) :
    (quantumBaseNormSpace (Fin 2)).baseSeminorm (hermPosPart X) ≤
      (quantumBaseNormSpace (Fin 2)).baseSeminorm X := by
  rw [(quantumBaseNormSpace (Fin 2)).baseSeminorm_of_cone (hermPosPart_psd X)]
  have hsum := hermPosPart_unit_add_negPart_unit X
  have hQ0 : 0 ≤ quantumUnit (Fin 2) (hermNegPart X) := (hermNegPart_psd X).trace_nonneg
  change quantumUnit (Fin 2) (hermPosPart X) ≤ _
  linarith

theorem hermNegPart_baseNorm_le (X : HermMat (Fin 2)) :
    (quantumBaseNormSpace (Fin 2)).baseSeminorm (hermNegPart X) ≤
      (quantumBaseNormSpace (Fin 2)).baseSeminorm X := by
  rw [(quantumBaseNormSpace (Fin 2)).baseSeminorm_of_cone (hermNegPart_psd X)]
  have hsum := hermPosPart_unit_add_negPart_unit X
  have hP0 : 0 ≤ quantumUnit (Fin 2) (hermPosPart X) := (hermPosPart_psd X).trace_nonneg
  change quantumUnit (Fin 2) (hermNegPart X) ≤ _
  linarith

/-- Blockwise spectral positive part inside `CQSeq`. -/
noncomputable def cqPosPart (f : CQSeq) : CQSeq :=
  ⟨fun n => hermPosPart (f.1 n),
   Summable.of_nonneg_of_le
     (fun _ => (quantumBaseNormSpace (Fin 2)).baseSeminorm_nonneg _)
     (fun n => hermPosPart_baseNorm_le (f.1 n))
     f.2⟩

/-- Blockwise spectral negative part inside `CQSeq`. -/
noncomputable def cqNegPart (f : CQSeq) : CQSeq :=
  ⟨fun n => hermNegPart (f.1 n),
   Summable.of_nonneg_of_le
     (fun _ => (quantumBaseNormSpace (Fin 2)).baseSeminorm_nonneg _)
     (fun n => hermNegPart_baseNorm_le (f.1 n))
     f.2⟩

/-- Trace-sum unit functional `f ↦ ∑' n : ℕ, Re Tr(f n)` on `CQSeq`. -/
noncomputable def cqInfUnit : CQSeq →ₗ[ℝ] ℝ where
  toFun f := ∑' n : ℕ, quantumUnit (Fin 2) (f.1 n)
  map_add' f g := by
    have hEq : (fun n : ℕ => quantumUnit (Fin 2) ((f + g).1 n)) =
        fun n => quantumUnit (Fin 2) (f.1 n) + quantumUnit (Fin 2) (g.1 n) := by
      ext n
      change quantumUnit (Fin 2) (f.1 n + g.1 n) = _
      rw [map_add]
    rw [hEq]
    exact Summable.tsum_add (cqSeq_summable_unit f) (cqSeq_summable_unit g)
  map_smul' c f := by
    have hEq : (fun n : ℕ => quantumUnit (Fin 2) ((c • f).1 n)) =
        fun n => c * quantumUnit (Fin 2) (f.1 n) := by
      ext n
      change quantumUnit (Fin 2) (c • f.1 n) = _
      rw [map_smul, smul_eq_mul]
    rw [hEq, RingHom.id_apply]
    exact tsum_mul_left

theorem cqInfUnit_apply (f : CQSeq) :
    cqInfUnit f = ∑' n : ℕ, quantumUnit (Fin 2) (f.1 n) :=
  rfl

/-- **Rung 1 Carrier (`cqInfBaseNormSpace`):**
Genuine infinite-dimensional non-commutative hybrid Type I `BaseNormSpace` on
`ℓ¹(ℕ, HermMat (Fin 2))` with pointwise PSD cone and trace-sum unit functional. -/
noncomputable def cqInfBaseNormSpace : BaseNormSpace CQSeq where
  cone f := ∀ n : ℕ, IsPosSemidef (f.1 n).1
  cone_zero _ := isPosSemidef_zero
  cone_add hf hg n := (hf n).add (hg n)
  cone_smul := fun {c f} hc hf n => by
    change IsPosSemidef (c • f.1 n).1
    rw [herm_smul_val]
    exact (hf n).smul_nonneg hc
  generating f :=
    ⟨cqPosPart f, cqNegPart f,
     fun n => hermPosPart_psd (f.1 n),
     fun n => hermNegPart_psd (f.1 n),
     cqSeq_ext fun n => herm_eq_pos_sub_neg (f.1 n)⟩
  trace := cqInfUnit
  trace_nonneg hf := tsum_nonneg fun n => (hf n).trace_nonneg

/-- Exact `ℓ¹`-trace-norm characterization of `cqInfBaseNormSpace.baseSeminorm`. -/
theorem cqInf_baseNorm_eq_tsum (f : CQSeq) :
    cqInfBaseNormSpace.baseSeminorm f =
      ∑' n : ℕ, (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 n) := by
  apply le_antisymm
  · have hp : cqInfBaseNormSpace.cone (cqPosPart f) := fun n => hermPosPart_psd (f.1 n)
    have hq : cqInfBaseNormSpace.cone (cqNegPart f) := fun n => hermNegPart_psd (f.1 n)
    have hEq : f = cqPosPart f - cqNegPart f :=
      cqSeq_ext fun n => herm_eq_pos_sub_neg (f.1 n)
    have hle := cqInfBaseNormSpace.baseSeminorm_le_of_split hp hq hEq
    have hsum : cqInfBaseNormSpace.trace (cqPosPart f) + cqInfBaseNormSpace.trace (cqNegPart f) =
        ∑' n : ℕ, (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 n) := by
      change cqInfUnit (cqPosPart f) + cqInfUnit (cqNegPart f) = _
      rw [cqInfUnit_apply, cqInfUnit_apply,
        ← Summable.tsum_add (cqSeq_summable_unit (cqPosPart f))
          (cqSeq_summable_unit (cqNegPart f))]
      exact tsum_congr fun n => hermPosPart_unit_add_negPart_unit (f.1 n)
    rwa [hsum] at hle
  · refine cqInfBaseNormSpace.le_baseSeminorm fun p q hp hq hEq => ?_
    change ∑' n : ℕ, (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 n) ≤
      (∑' n : ℕ, quantumUnit (Fin 2) (p.1 n)) + (∑' n : ℕ, quantumUnit (Fin 2) (q.1 n))
    rw [← Summable.tsum_add (cqSeq_summable_unit p) (cqSeq_summable_unit q)]
    refine Summable.tsum_le_tsum (fun n => ?_) (cqSeq_summable_baseNorm f)
      ((cqSeq_summable_unit p).add (cqSeq_summable_unit q))
    have hn : f.1 n = p.1 n - q.1 n := congrArg (fun x : CQSeq => x.1 n) hEq
    exact (quantumBaseNormSpace (Fin 2)).baseSeminorm_le_of_split (hp n) (hq n) hn

/-- `cqInfBaseNormSpace` is separated (`baseNorm f = 0 → f = 0`). -/
theorem cqInf_isSeparated : cqInfBaseNormSpace.IsSeparated := by
  intro f hf
  rw [cqInf_baseNorm_eq_tsum] at hf
  apply cqSeq_ext
  intro n
  have hle : (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 n) ≤
      ∑' k : ℕ, (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 k) :=
    (cqSeq_summable_baseNorm f).le_tsum n
      (fun k _ => (quantumBaseNormSpace (Fin 2)).baseSeminorm_nonneg (f.1 k))
  have h0 : (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 n) = 0 :=
    le_antisymm (hf ▸ hle) ((quantumBaseNormSpace (Fin 2)).baseSeminorm_nonneg (f.1 n))
  exact quantum_isSeparated (Fin 2) (f.1 n) h0

/-- Single-block embedding `k ↦ X` inside `CQSeq`. -/
noncomputable def cqSingle (k : ℕ) (X : HermMat (Fin 2)) : CQSeq :=
  ⟨fun n => if n = k then X else 0, by
    refine summable_of_ne_finset_zero (s := ({k} : Finset ℕ)) fun n hn => ?_
    have hnk : n ≠ k := Finset.notMem_singleton.mp hn
    simp [hnk, (quantumBaseNormSpace (Fin 2)).baseSeminorm_zero]⟩

theorem cqSingle_apply (k n : ℕ) (X : HermMat (Fin 2)) :
    (cqSingle k X).1 n = if n = k then X else 0 :=
  rfl

/-- Countably infinite linearly independent basis sequence in `CQSeq`. -/
noncomputable def cqBasisVec (k : ℕ) : CQSeq :=
  cqSingle k ⟨1, isHermitian_one⟩

/-- The sequence `(cqBasisVec k)_{k : ℕ}` is `ℝ`-linearly independent in `CQSeq`. -/
theorem cqBasisVec_linearIndependent : LinearIndependent ℝ cqBasisVec := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have hblock : (∑ j ∈ s, g j • cqBasisVec j).1 i = 0 := by
    rw [hg]
    rfl
  have hsum_val : (∑ j ∈ s, g j • cqBasisVec j).1 i = ∑ j ∈ s, g j • (cqBasisVec j).1 i := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => rfl
  rw [hsum_val] at hblock
  have hsingle : ∀ j ∈ s, j ≠ i → g j • (cqBasisVec j).1 i = 0 := fun j _ hj => by
    simp [cqBasisVec, cqSingle_apply, Ne.symm hj]
  rw [Finset.sum_eq_single i hsingle (fun hni => absurd hi hni)] at hblock
  have h00 := congrArg (fun X : HermMat (Fin 2) => (X.1 0 0).re) hblock
  simp [cqBasisVec, cqSingle_apply] at h00
  exact h00

/-- **Genuine Infinite Dimensionality (`cqInf_infinite_dim`):**
`CQSeq` admits no injective `ℝ`-linear map into any finite-dimensional space `Fin N → ℝ`. -/
theorem cqInf_infinite_dim :
    ¬ ∃ (N : ℕ) (T : CQSeq →ₗ[ℝ] (Fin N → ℝ)), Function.Injective T := by
  rintro ⟨N, T, hInj⟩
  have hSub : LinearIndependent ℝ (fun k : Fin (N + 1) => cqBasisVec k.1) :=
    cqBasisVec_linearIndependent.comp Fin.val Fin.val_injective
  have hImg : LinearIndependent ℝ (fun k : Fin (N + 1) => T (cqBasisVec k.1)) :=
    hSub.map' T (LinearMap.ker_eq_bot.mpr hInj)
  have hCard := hImg.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hCard
  omega

/-- Explicit non-finitely-supported infinite-dimensional quantum state `n ↦ (1/2)^(n+1) • |+⟩⟨+|`. -/
noncomputable def cqGeometricState : State cqInfBaseNormSpace where
  val :=
    ⟨fun n => ((1 / 2 : ℝ) ^ (n + 1)) • (densityToState plusState).val, by
      have hGeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (hGeom.mul_left (1 / 2 : ℝ)).congr fun n => ?_
      rw [(quantumBaseNormSpace (Fin 2)).baseSeminorm_smul_nonneg (pow_nonneg (by norm_num) _),
        (quantumBaseNormSpace (Fin 2)).baseSeminorm_of_cone (densityToState plusState).pos,
        (densityToState plusState).unit_one, mul_one, pow_succ']⟩
  pos n := by
    change IsPosSemidef (((1 / 2 : ℝ) ^ (n + 1)) • (densityToState plusState).val).1
    rw [herm_smul_val]
    exact plusState.psd.smul_nonneg (pow_nonneg (by norm_num) _)
  unit_one := by
    change ∑' n : ℕ, quantumUnit (Fin 2) (((1 / 2 : ℝ) ^ (n + 1)) • (densityToState plusState).val) = 1
    have hUnit : quantumUnit (Fin 2) (densityToState plusState).val = 1 :=
      (densityToState plusState).unit_one
    have hEq : (fun n : ℕ => quantumUnit (Fin 2)
        (((1 / 2 : ℝ) ^ (n + 1)) • (densityToState plusState).val)) =
        fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n
      rw [map_smul, smul_eq_mul, hUnit, mul_one, pow_succ']
    rw [hEq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

theorem cqGeometricState_infinite_support :
    Set.Infinite { n : ℕ | cqGeometricState.val.1 n ≠ 0 } := by
  have hUnit : quantumUnit (Fin 2) (densityToState plusState).val = 1 :=
    (densityToState plusState).unit_one
  have hAll : { n : ℕ | cqGeometricState.val.1 n ≠ 0 } = Set.univ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro h0
    have htr := congrArg (quantumUnit (Fin 2)) h0
    simp only [cqGeometricState, map_smul, map_zero, smul_eq_mul] at htr
    rw [hUnit, mul_one] at htr
    exact pow_ne_zero (n + 1) (by norm_num) htr
  rw [hAll]
  exact Set.infinite_univ

/-- Lift any local qubit `Effect (quantumBaseNormSpace (Fin 2))` to block `k` of `cqInfBaseNormSpace`. -/
noncomputable def cqBlockEffect (k : ℕ) (e : Effect (quantumBaseNormSpace (Fin 2))) :
    Effect cqInfBaseNormSpace where
  form :=
    { toFun := fun f => e.form (f.1 k)
      map_add' := fun f g => map_add e.form (f.1 k) (g.1 k)
      map_smul' := fun c f => map_smul e.form c (f.1 k) }
  nonneg_on_pos := fun {f} hf => e.nonneg_on_pos (hf k)
  le_unit_on_pos := fun {f} hf => by
    have hloc : e.form (f.1 k) ≤ quantumUnit (Fin 2) (f.1 k) := e.le_unit_on_pos (hf k)
    have hsum : quantumUnit (Fin 2) (f.1 k) ≤ ∑' n : ℕ, quantumUnit (Fin 2) (f.1 n) :=
      (cqSeq_summable_unit f).le_tsum k (fun n _ => (hf n).trace_nonneg)
    exact hloc.trans hsum

/-- Isometric channel embedding a single qubit block `quantumBaseNormSpace (Fin 2)` into block `k`
of `cqInfBaseNormSpace`. -/
noncomputable def cqBlockEmbedChannel (k : ℕ) :
    PositiveUnitMap (quantumBaseNormSpace (Fin 2)) cqInfBaseNormSpace where
  map :=
    { toFun := cqSingle k
      map_add' := fun X Y => cqSeq_ext fun n => by
        change (if n = k then X + Y else 0) = (if n = k then X else 0) + (if n = k then Y else 0)
        split_ifs <;> simp
      map_smul' := fun c X => cqSeq_ext fun n => by
        change (if n = k then c • X else 0) = c • (if n = k then X else 0)
        split_ifs <;> simp }
  maps_cone := fun {X} hX n => by
    change IsPosSemidef (if n = k then X else 0).1
    split_ifs
    · exact hX
    · exact isPosSemidef_zero
  preserves_trace X := by
    change ∑' n : ℕ, quantumUnit (Fin 2) (if n = k then X else 0) = quantumUnit (Fin 2) X
    have hEq : (fun n : ℕ => quantumUnit (Fin 2) (if n = k then X else 0)) =
        fun n => if n = k then quantumUnit (Fin 2) X else 0 := by
      ext n
      split_ifs <;> simp
    rw [hEq, tsum_ite_eq]

theorem cqBlockEffect_pullback_embed (k : ℕ) (e : Effect (quantumBaseNormSpace (Fin 2))) :
    (cqBlockEffect k e).pullback (cqBlockEmbedChannel k) = e := by
  apply Effect.ext
  ext X
  change e.form (if k = k then X else 0) = e.form X
  simp

/-- **Genuine Non-Commutativity in Infinite Dimension (`cqInf_noncommutative_pauli_incompatible`):**
Lifted block-`0` Pauli `Z` and `X` effects fail `BinaryEffectCompatible` in `cqInfBaseNormSpace`,
derived directly via `jointEffectCompatible_pullback` and `l3_pauli_not_joint_effect_compatible`. -/
theorem cqInf_noncommutative_pauli_incompatible :
    ¬ BinaryEffectCompatible cqInfBaseNormSpace
      (cqBlockEffect 0 projZ0Effect) (cqBlockEffect 0 projXPlusEffect) := by
  intro hComp
  have hPull := binaryEffectCompatible_pullback (cqBlockEmbedChannel 0) hComp
  rw [cqBlockEffect_pullback_embed 0 projZ0Effect,
    cqBlockEffect_pullback_embed 0 projXPlusEffect] at hPull
  exact l3_pauli_not_joint_effect_compatible hPull

/-- Lift any blockwise family of CPTP `KrausChannel`s `Φ : ℕ → KrausChannel ι (Fin 2) (Fin 2)` to
an `PositiveUnitMap cqInfBaseNormSpace cqInfBaseNormSpace`. -/
noncomputable def cqBlockwiseChannel {ι : Type*} [Fintype ι]
    (Φ : ℕ → KrausChannel ι (Fin 2) (Fin 2)) :
    PositiveUnitMap cqInfBaseNormSpace cqInfBaseNormSpace where
  map :=
    { toFun := fun f =>
        ⟨fun n => (krausPositiveUnitMap (Φ n)).map (f.1 n),
         Summable.of_nonneg_of_le
           (fun n => (quantumBaseNormSpace (Fin 2)).baseSeminorm_nonneg _)
           (fun n => (krausPositiveUnitMap (Φ n)).baseSeminorm_dpi (f.1 n))
           f.2⟩
      map_add' := fun f g => cqSeq_ext fun n => map_add (krausPositiveUnitMap (Φ n)).map _ _
      map_smul' := fun c f => cqSeq_ext fun n => map_smul (krausPositiveUnitMap (Φ n)).map _ _ }
  maps_cone := fun {f} hf n => (krausPositiveUnitMap (Φ n)).maps_cone (hf n)
  preserves_trace f := by
    change ∑' n : ℕ, quantumUnit (Fin 2) ((krausPositiveUnitMap (Φ n)).map (f.1 n)) =
      ∑' n : ℕ, quantumUnit (Fin 2) (f.1 n)
    exact tsum_congr fun n => (krausPositiveUnitMap (Φ n)).preserves_trace (f.1 n)

/-- Pauli-`Y` Hermitian involution matrix used to bound imaginary off-diagonal entries by trace norm. -/
def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

theorem pauliYMat_isHermitian : IsHermitian pauliYMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliYMat]

theorem pauliYMat_sq : pauliYMat * pauliYMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliYMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

/-- Every matrix entry of a `2 × 2` Hermitian matrix is bounded in norm by its base-norm. -/
theorem herm_entry_norm_le_baseNorm (X : HermMat (Fin 2)) (i j : Fin 2) :
    ‖X.1 i j‖ ≤ (quantumBaseNormSpace (Fin 2)).baseSeminorm X := by
  rw [quantum_baseNorm_eq_traceNormSplit]
  have hHerm : IsHermitian X.1 := herm_isHermitian X
  have h00_bound : |(X.1 0 0).re| ≤ traceNormSplit X.1 := by
    have hA : IsHermitian projZ0 := isHermitian_of_starProjection (pauliZProj_isOrthoProjFamily.1 true)
    have hIdem : projZ0 * projZ0 = projZ0 := (pauliZProj_isOrthoProjFamily.1 true).isIdempotentElem
    have hB : IsPosSemidef (1 - projZ0 * projZ0) := by
      rw [hIdem, one_sub_projZ0]
      exact isPosSemidef_of_starProjection (pauliZProj_isOrthoProjFamily.1 false)
    have htr : (projZ0 * X.1).trace.re = (X.1 0 0).re := by
      simp [projZ0, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simpa [htr] using traceNormSplit_le_abs_trace_of_pos_bound hA hB hHerm
  have h11_bound : |(X.1 1 1).re| ≤ traceNormSplit X.1 := by
    have hA : IsHermitian projZ1 := isHermitian_of_starProjection (pauliZProj_isOrthoProjFamily.1 false)
    have hIdem : projZ1 * projZ1 = projZ1 := (pauliZProj_isOrthoProjFamily.1 false).isIdempotentElem
    have h1sub : (1 : Matrix (Fin 2) (Fin 2) ℂ) - projZ1 = projZ0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [projZ0, projZ1]
    have hB : IsPosSemidef (1 - projZ1 * projZ1) := by
      rw [hIdem, h1sub]
      exact isPosSemidef_of_starProjection (pauliZProj_isOrthoProjFamily.1 true)
    have htr : (projZ1 * X.1).trace.re = (X.1 1 1).re := by
      simp [projZ1, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simpa [htr] using traceNormSplit_le_abs_trace_of_pos_bound hA hB hHerm
  have h01_re : |2 * (X.1 0 1).re| ≤ traceNormSplit X.1 := by
    have hA : IsHermitian pauliX := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX]
    have hSq : pauliX * pauliX = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    have hB : IsPosSemidef (1 - pauliX * pauliX) := by rw [hSq, sub_self]; exact isPosSemidef_zero
    have hconj := hHerm.apply_conj 0 1
    have hre10 : (X.1 1 0).re = (X.1 0 1).re := by rw [hconj]; simp
    have htr : (pauliX * X.1).trace.re = 2 * (X.1 0 1).re := by
      simp [pauliX, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hre10]
      ring
    simpa [htr] using traceNormSplit_le_abs_trace_of_pos_bound hA hB hHerm
  have h01_im : |2 * (X.1 0 1).im| ≤ traceNormSplit X.1 := by
    have hB : IsPosSemidef (1 - pauliYMat * pauliYMat) := by
      rw [pauliYMat_sq, sub_self]; exact isPosSemidef_zero
    have hconj := hHerm.apply_conj 0 1
    have him10 : (X.1 1 0).im = -(X.1 0 1).im := by rw [hconj]; simp
    have htr : (pauliYMat * X.1).trace.re = -(2 * (X.1 0 1).im) := by
      simp [pauliYMat, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, him10]
      ring
    have hle := traceNormSplit_le_abs_trace_of_pos_bound pauliYMat_isHermitian hB hHerm
    rw [htr, abs_neg] at hle
    exact hle
  have h01_norm : ‖X.1 0 1‖ ≤ traceNormSplit X.1 := by
    have h1 := complex_norm_le_abs_re_add_abs_im (X.1 0 1)
    have h2 : |2 * (X.1 0 1).re| = 2 * |(X.1 0 1).re| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have h3 : |2 * (X.1 0 1).im| = 2 * |(X.1 0 1).im| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  fin_cases i <;> fin_cases j
  · change ‖X.1 0 0‖ ≤ traceNormSplit X.1
    have h1 := complex_norm_le_abs_re_add_abs_im (X.1 0 0)
    rw [hHerm.diag_im_zero 0, abs_zero, add_zero] at h1
    exact h1.trans h00_bound
  · exact h01_norm
  · change ‖X.1 1 0‖ ≤ traceNormSplit X.1
    have hconj : X.1 1 0 = star (X.1 0 1) := hHerm.apply_conj 0 1
    rw [hconj, norm_star]
    exact h01_norm
  · change ‖X.1 1 1‖ ≤ traceNormSplit X.1
    have h1 := complex_norm_le_abs_re_add_abs_im (X.1 1 1)
    rw [hHerm.diag_im_zero 1, abs_zero, add_zero] at h1
    exact h1.trans h11_bound

theorem cqMarkov_entry_summable (K : NatMarkovKernel) (f : CQSeq) (n : ℕ) (i j : Fin 2) :
    Summable (fun m : ℕ => (K.k m n : ℂ) * (f.1 m).1 i j) := by
  refine Summable.of_norm_bounded (g := fun m => (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 m))
    (cqSeq_summable_baseNorm f) fun m => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K.nonneg m n)]
  calc
    K.k m n * ‖(f.1 m).1 i j‖ ≤ 1 * (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 m) :=
      mul_le_mul (K.le_one m n) (herm_entry_norm_le_baseNorm (f.1 m) i j) (norm_nonneg _) zero_le_one
    _ = (quantumBaseNormSpace (Fin 2)).baseSeminorm (f.1 m) := one_mul _

/-- Matrix entrywise pushforward of `f : CQSeq` along a trace-preserving `NatMarkovKernel` at block `n`. -/
noncomputable def cqMarkovMat (K : NatMarkovKernel) (f : CQSeq) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 i j

theorem cqMarkovMat_isHermitian (K : NatMarkovKernel) (f : CQSeq) (n : ℕ) :
    IsHermitian (cqMarkovMat K f n) := by
  ext i j
  change star (∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 j i) =
    ∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 i j
  have hconj := Complex.conjCLE.toContinuousLinearMap.map_tsum
    (cqMarkov_entry_summable K f n j i)
  change star (∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 j i) =
    ∑' m : ℕ, (starRingEnd ℂ) ((K.k m n : ℂ) * (f.1 m).1 j i) at hconj
  rw [hconj]
  refine tsum_congr fun m => ?_
  rw [map_mul, Complex.conj_ofReal]
  have hc := (herm_isHermitian (f.1 m)).apply_conj i j
  rw [hc]
  change (K.k m n : ℂ) * star (star ((f.1 m).1 i j)) = (K.k m n : ℂ) * (f.1 m).1 i j
  rw [star_star]

noncomputable def cqMarkovHerm (K : NatMarkovKernel) (f : CQSeq) (n : ℕ) : HermMat (Fin 2) :=
  ⟨cqMarkovMat K f n, cqMarkovMat_isHermitian K f n⟩

theorem cqMarkovHerm_add (K : NatMarkovKernel) (f g : CQSeq) (n : ℕ) :
    cqMarkovHerm K (f + g) n = cqMarkovHerm K f n + cqMarkovHerm K g n := by
  apply Subtype.ext
  ext i j
  change (∑' m : ℕ, (K.k m n : ℂ) * ((f.1 m).1 i j + (g.1 m).1 i j)) =
    (∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 i j) + (∑' m : ℕ, (K.k m n : ℂ) * (g.1 m).1 i j)
  have hEq : (fun m : ℕ => (K.k m n : ℂ) * ((f.1 m).1 i j + (g.1 m).1 i j)) =
      fun m => (K.k m n : ℂ) * (f.1 m).1 i j + (K.k m n : ℂ) * (g.1 m).1 i j := by
    ext m; ring
  rw [hEq]
  exact Summable.tsum_add (cqMarkov_entry_summable K f n i j) (cqMarkov_entry_summable K g n i j)

theorem cqMarkovHerm_smul (K : NatMarkovKernel) (c : ℝ) (f : CQSeq) (n : ℕ) :
    cqMarkovHerm K (c • f) n = c • cqMarkovHerm K f n := by
  apply Subtype.ext
  rw [herm_smul_val]
  ext i j
  change (∑' m : ℕ, (K.k m n : ℂ) * ((c • f.1 m).1 i j)) =
    (c : ℂ) * (∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 i j)
  have hEq : (fun m : ℕ => (K.k m n : ℂ) * ((c • f.1 m).1 i j)) =
      fun m => (c : ℂ) * ((K.k m n : ℂ) * (f.1 m).1 i j) := by
    ext m
    rw [herm_smul_val, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hEq, tsum_mul_left]

theorem cqMarkovHerm_sub (K : NatMarkovKernel) (f g : CQSeq) (n : ℕ) :
    cqMarkovHerm K (f - g) n = cqMarkovHerm K f n - cqMarkovHerm K g n := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ g, cqMarkovHerm_add, cqMarkovHerm_smul,
    neg_one_smul]

theorem cqMarkovMat_psd (K : NatMarkovKernel) {f : CQSeq} (hf : cqInfBaseNormSpace.cone f) (n : ℕ) :
    IsPosSemidef (cqMarkovMat K f n) := by
  refine ⟨cqMarkovMat_isHermitian K f n, fun v => ?_⟩
  have hSummTerm : ∀ i j : Fin 2,
      Summable (fun m : ℕ => star (v i) * ((K.k m n : ℂ) * (f.1 m).1 i j) * v j) := fun i j =>
    ((cqMarkov_entry_summable K f n i j).mul_left (star (v i))).mul_right (v j)
  have hQuad : star v ⬝ᵥ (cqMarkovMat K f n *ᵥ v) =
      ∑' m : ℕ, (K.k m n : ℂ) * (star v ⬝ᵥ ((f.1 m).1 *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, cqMarkovMat, Matrix.of_apply]
    have hInner : ∀ i : Fin 2,
        star (v i) * (∑ j : Fin 2, (∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 i j) * v j) =
          ∑' m : ℕ, ∑ j : Fin 2, star (v i) * ((K.k m n : ℂ) * (f.1 m).1 i j) * v j := by
      intro i
      rw [Finset.mul_sum]
      have hEach : ∀ j : Fin 2,
          star (v i) * ((∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 i j) * v j) =
            ∑' m : ℕ, star (v i) * ((K.k m n : ℂ) * (f.1 m).1 i j) * v j := fun j => by
        rw [← tsum_mul_right, ← tsum_mul_left]
        refine tsum_congr fun m => by ring
      simp_rw [hEach]
      exact (Summable.tsum_finsetSum fun j _ => hSummTerm i j).symm
    simp_rw [hInner]
    have hOuterSumm : ∀ i : Fin 2,
        Summable (fun m : ℕ => ∑ j : Fin 2, star (v i) * ((K.k m n : ℂ) * (f.1 m).1 i j) * v j) :=
      fun i => summable_sum fun j _ => hSummTerm i j
    rw [← Summable.tsum_finsetSum fun i _ => hOuterSumm i]
    refine tsum_congr fun m => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hQuadSumm : Summable (fun m : ℕ => (K.k m n : ℂ) * (star v ⬝ᵥ ((f.1 m).1 *ᵥ v))) := by
    have hEq : (fun m : ℕ => (K.k m n : ℂ) * (star v ⬝ᵥ ((f.1 m).1 *ᵥ v))) =
        fun m => ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ((K.k m n : ℂ) * (f.1 m).1 i j) * v j := by
      ext m
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    exact summable_sum fun i _ => summable_sum fun j _ => hSummTerm i j
  rw [hQuad]
  have hRe := Complex.reCLM.map_tsum hQuadSumm
  change (∑' m : ℕ, (K.k m n : ℂ) * (star v ⬝ᵥ ((f.1 m).1 *ᵥ v))).re =
    ∑' m : ℕ, ((K.k m n : ℂ) * (star v ⬝ᵥ ((f.1 m).1 *ᵥ v))).re at hRe
  rw [hRe]
  refine tsum_nonneg fun m => ?_
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (K.nonneg m n) ((hf m).2 v)

theorem cqMarkovHerm_unit (K : NatMarkovKernel) (f : CQSeq) (n : ℕ) :
    quantumUnit (Fin 2) (cqMarkovHerm K f n) =
      ∑' m : ℕ, quantumUnit (Fin 2) (f.1 m) * K.k m n := by
  change (∑ i : Fin 2, ∑' m : ℕ, (K.k m n : ℂ) * (f.1 m).1 i i).re = _
  rw [← Summable.tsum_finsetSum fun i _ => cqMarkov_entry_summable K f n i i]
  have hSumm : Summable (fun m : ℕ => ∑ i : Fin 2, (K.k m n : ℂ) * (f.1 m).1 i i) :=
    summable_sum fun i _ => cqMarkov_entry_summable K f n i i
  have hRe := Complex.reCLM.map_tsum hSumm
  change (∑' m : ℕ, ∑ i : Fin 2, (K.k m n : ℂ) * (f.1 m).1 i i).re =
    ∑' m : ℕ, (∑ i : Fin 2, (K.k m n : ℂ) * (f.1 m).1 i i).re at hRe
  rw [hRe]
  refine tsum_congr fun m => ?_
  rw [← Finset.mul_sum, Complex.re_ofReal_mul, mul_comm]
  rfl

/-- Scalar `L1Seq` of block traces `m ↦ Re Tr(f m)` associated with `f : CQSeq`. -/
noncomputable def cqTraceSeq (f : CQSeq) : L1Seq :=
  ⟨fun m => quantumUnit (Fin 2) (f.1 m),
   (l1Seq_mem_iff_summable_abs _).mpr (cqSeq_summable_unit_abs f)⟩

theorem cqMarkovHerm_mem_cqSeq (K : NatMarkovKernel) (f : CQSeq) :
    cqMarkovHerm K f ∈ cqSeqSubmodule := by
  have hPosMem : ∀ p : CQSeq, cqInfBaseNormSpace.cone p → cqMarkovHerm K p ∈ cqSeqSubmodule := by
    intro p hp
    change Summable (fun n : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm (cqMarkovHerm K p n))
    have hEq : (fun n : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm (cqMarkovHerm K p n)) =
        fun n => |(K.push (cqTraceSeq p)) n| := by
      ext n
      rw [(quantumBaseNormSpace (Fin 2)).baseSeminorm_of_cone (x := cqMarkovHerm K p n)
        (cqMarkovMat_psd K hp n)]
      change quantumUnit (Fin 2) (cqMarkovHerm K p n) =
        |∑' m : ℕ, quantumUnit (Fin 2) (p.1 m) * K.k m n|
      rw [cqMarkovHerm_unit K p n, abs_of_nonneg]
      exact tsum_nonneg fun m => mul_nonneg (hp m).trace_nonneg (K.nonneg m n)
    rw [hEq]
    exact l1Seq_summable_abs (K.push (cqTraceSeq p))
  have hP := hPosMem (cqPosPart f) (fun n => hermPosPart_psd (f.1 n))
  have hQ := hPosMem (cqNegPart f) (fun n => hermNegPart_psd (f.1 n))
  have hEq : cqMarkovHerm K f = cqMarkovHerm K (cqPosPart f) - cqMarkovHerm K (cqNegPart f) := by
    funext n
    have hsplit : f = cqPosPart f - cqNegPart f := cqSeq_ext fun m => herm_eq_pos_sub_neg (f.1 m)
    conv_lhs => rw [hsplit]
    exact cqMarkovHerm_sub K (cqPosPart f) (cqNegPart f) n
  rw [hEq]
  exact cqSeqSubmodule.sub_mem hP hQ

/-- Lift any trace-preserving `NatMarkovKernel` on `ℕ` to a block-mixing `PositiveUnitMap` on
the infinite-dimensional non-commutative space `cqInfBaseNormSpace`. -/
noncomputable def cqMarkovMixChannel (K : NatMarkovKernel) :
    PositiveUnitMap cqInfBaseNormSpace cqInfBaseNormSpace where
  map :=
    { toFun := fun f => ⟨cqMarkovHerm K f, cqMarkovHerm_mem_cqSeq K f⟩
      map_add' := fun f g => cqSeq_ext fun n => cqMarkovHerm_add K f g n
      map_smul' := fun c f => cqSeq_ext fun n => cqMarkovHerm_smul K c f n }
  maps_cone := fun {f} hf n => cqMarkovMat_psd K hf n
  preserves_trace f := by
    change ∑' n : ℕ, quantumUnit (Fin 2) (cqMarkovHerm K f n) =
      ∑' m : ℕ, quantumUnit (Fin 2) (f.1 m)
    have hEq : (fun n : ℕ => quantumUnit (Fin 2) (cqMarkovHerm K f n)) =
        fun n => (K.push (cqTraceSeq f)) n := by
      ext n
      exact cqMarkovHerm_unit K f n
    rw [hEq]
    exact K.toChannel.preserves_trace (cqTraceSeq f)

/-- Composite infinite-dimensional classical-quantum hybrid channel: blockwise CPTP `KrausChannel`
evolution followed by full-support `NatMarkovKernel` block mixing. -/
noncomputable def cqHybridChannel {ι : Type*} [Fintype ι]
    (K : NatMarkovKernel) (Φ : ℕ → KrausChannel ι (Fin 2) (Fin 2)) :
    PositiveUnitMap cqInfBaseNormSpace cqInfBaseNormSpace :=
  (cqMarkovMixChannel K).comp (cqBlockwiseChannel Φ)

/-- **Infinite-Dimensional Non-Commutative CPTP & Block-Mixing DPI (`cqInf_cptp_channel_dpi`):**
Both blockwise CPTP `KrausChannel` families and full-support `NatMarkovKernel` block-mixing
channels (and their composite `cqHybridChannel`) obey exact infinite-dimensional base-distance DPI,
derived directly from `PositiveUnitMap.baseDist_dpi`. -/
theorem cqInf_cptp_channel_dpi {ι : Type*} [Fintype ι]
    (K : NatMarkovKernel) (Φ : ℕ → KrausChannel ι (Fin 2) (Fin 2))
    (ρ σ : State cqInfBaseNormSpace) :
    cqInfBaseNormSpace.baseDist ((cqBlockwiseChannel Φ).applyState ρ).val
        ((cqBlockwiseChannel Φ).applyState σ).val ≤ cqInfBaseNormSpace.baseDist ρ.val σ.val ∧
      cqInfBaseNormSpace.baseDist ((cqMarkovMixChannel K).applyState ρ).val
        ((cqMarkovMixChannel K).applyState σ).val ≤ cqInfBaseNormSpace.baseDist ρ.val σ.val ∧
      cqInfBaseNormSpace.baseDist ((cqHybridChannel K Φ).applyState ρ).val
        ((cqHybridChannel K Φ).applyState σ).val ≤ cqInfBaseNormSpace.baseDist ρ.val σ.val :=
  ⟨(cqBlockwiseChannel Φ).baseDist_dpi ρ σ,
   (cqMarkovMixChannel K).baseDist_dpi ρ σ,
   (cqHybridChannel K Φ).baseDist_dpi ρ σ⟩

/-- **Infinite-Dimensional Non-Commutative Residual Stack Pass-Through
(`cqInf_residual_stack_passthrough`):**
The exact same `PassThrough.composeResidualStack` operator obeys BOTH the depth-uniform lower
sensitivity floor `(1 - 2 * Λ) * baseDist ρ σ` AND the upper DPI ceiling `baseDist ρ σ` on
`cqInfBaseNormSpace`. -/
theorem cqInf_residual_stack_passthrough
    (layers : List (PassThrough.ResidualLayer cqInfBaseNormSpace)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ)
    (ρ σ : State cqInfBaseNormSpace) :
    (1 - 2 * Λ) * cqInfBaseNormSpace.baseDist ρ.val σ.val ≤
        cqInfBaseNormSpace.baseDist
          ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState ρ).val
          ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState σ).val ∧
      cqInfBaseNormSpace.baseDist
          ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState ρ).val
          ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState σ).val ≤
        cqInfBaseNormSpace.baseDist ρ.val σ.val :=
  ⟨PassThrough.residualStack_baseDist_uniform_floor cqInfBaseNormSpace layers hSum ρ.val σ.val,
   (PassThrough.composeResidualStack cqInfBaseNormSpace layers).baseDist_dpi ρ σ⟩

/-- Concrete non-vacuous residual stack witness on `cqInfBaseNormSpace`: two layers of blockwise
depolarization at mixing weight `1 / 8` (`Λ = 1 / 4 < 1 / 2`) acting on two non-orthogonal,
non-commuting block-`0` states (`|0⟩⟨0|` and `|+⟩⟨+|`, with `1 / 2 ≤ d₀ ≤ 3 / 4`) exhibit
genuinely nontrivial strict contraction `baseDist (stack ρ) (stack σ) = (49 / 64) * d₀ < d₀`
while remaining strictly above the PassThrough floor `(1 / 2) * d₀ ≥ 1 / 4 > 0`. -/
theorem cqInf_residual_stack_witness :
    let depolLayer : PassThrough.ResidualLayer cqInfBaseNormSpace :=
      { channel := cqBlockwiseChannel (fun _ => UmegakiDPI.completeDepolarizingQubit)
        lam := 1 / 8
        lam_nonneg := by norm_num
        lam_le_half := by norm_num }
    let layers := [depolLayer, depolLayer]
    let ρ := (cqBlockEmbedChannel 0).applyState (densityToState OperationalSpace.Quantum.zeroQubit)
    let σ := (cqBlockEmbedChannel 0).applyState (densityToState plusState)
    let d0 := cqInfBaseNormSpace.baseDist ρ.val σ.val
    let dOut := cqInfBaseNormSpace.baseDist
      ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState ρ).val
      ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).applyState σ).val
    (1 / 2 : ℝ) ≤ d0 ∧ d0 ≤ 3 / 4 ∧
      dOut = (49 / 64 : ℝ) * d0 ∧
      (1 / 2 : ℝ) * d0 ≤ dOut ∧
      dOut < d0 := by
  intro depolLayer layers ρ σ d0 dOut
  have hd0_eq_q : d0 = traceDist OperationalSpace.Quantum.zeroQubit plusState := by
    rw [← quantum_baseDist_eq_traceDist]
    change (1 / 2 : ℝ) * cqInfBaseNormSpace.baseSeminorm (ρ.val - σ.val) =
      (1 / 2 : ℝ) * (quantumBaseNormSpace (Fin 2)).baseSeminorm
        ((densityToState OperationalSpace.Quantum.zeroQubit).val - (densityToState plusState).val)
    rw [cqInf_baseNorm_eq_tsum]
    congr 1
    have hEq : (fun n : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm ((ρ.val - σ.val).1 n)) =
        fun n => if n = 0 then (quantumBaseNormSpace (Fin 2)).baseSeminorm
          ((densityToState OperationalSpace.Quantum.zeroQubit).val - (densityToState plusState).val)
          else 0 := by
      ext n
      change (quantumBaseNormSpace (Fin 2)).baseSeminorm
        ((if n = 0 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0) -
         (if n = 0 then (densityToState plusState).val else 0)) = _
      by_cases h0 : n = 0
      · subst h0; simp
      · simp [h0, (quantumBaseNormSpace (Fin 2)).baseSeminorm_zero]
    rw [hEq, tsum_ite_eq]
  have hd0_lo : (1 / 2 : ℝ) ≤ d0 := by
    have hHel := abs_effect_diff_le_baseDist (cqBlockEffect 0 projZ0Effect) ρ σ
    have he1 : (cqBlockEffect 0 projZ0Effect).eval ρ = 1 := by
      change (projZ0 * OperationalSpace.Quantum.zeroQubit.mat).trace.re = 1
      simp [projZ0, OperationalSpace.Quantum.zeroQubit, ket0State, DensityState.pure, ket0,
        Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have he2 : (cqBlockEffect 0 projZ0Effect).eval σ = 1 / 2 := by
      change (projZ0 * plusState.mat).trace.re = 1 / 2
      rw [plusState_mat_eq]
      simp [projZ0, projXPlus, Matrix.trace, Fin.sum_univ_two]
    rw [he1, he2] at hHel
    have habs : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [habs] at hHel
    exact hHel
  have hd0_hi : d0 ≤ 3 / 4 := by
    rw [hd0_eq_q]
    exact OperationalSpace.Quantum.traceDist_zeroQubit_plusState_le
  have hDepolZero : depolLayer.channel.map (ρ.val - σ.val) = 0 := by
    apply cqSeq_ext
    intro n
    apply Subtype.ext
    change UmegakiDPI.completeDepolarizingQubit.apply ((ρ.val - σ.val).1 n).1 = 0
    by_cases h0 : n = 0
    · subst h0
      change UmegakiDPI.completeDepolarizingQubit.apply
        (OperationalSpace.Quantum.zeroQubit.mat - plusState.mat) = 0
      rw [UmegakiDPI.completeDepolarizingQubit.apply_sub]
      have hZ : UmegakiDPI.completeDepolarizingQubit.apply OperationalSpace.Quantum.zeroQubit.mat =
          (DensityState.maxMixed (Fin 2)).mat :=
        congrArg DensityState.mat
          (UmegakiDPI.completeDepolarizingQubit_applyDensity OperationalSpace.Quantum.zeroQubit)
      have hP : UmegakiDPI.completeDepolarizingQubit.apply plusState.mat =
          (DensityState.maxMixed (Fin 2)).mat :=
        congrArg DensityState.mat
          (UmegakiDPI.completeDepolarizingQubit_applyDensity plusState)
      rw [hZ, hP, sub_self]
    · have hn0 : ((ρ.val - σ.val).1 n).1 = 0 := by
        change ((if n = 0 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0) -
          (if n = 0 then (densityToState plusState).val else 0)).1 = 0
        simp [h0]
      rw [hn0, UmegakiDPI.completeDepolarizingQubit.apply_zero]
  have hStep : depolLayer.toChannel.map (ρ.val - σ.val) = (7 / 8 : ℝ) • (ρ.val - σ.val) := by
    change (1 - (1 / 8 : ℝ)) • (ρ.val - σ.val) + (1 / 8 : ℝ) • depolLayer.channel.map (ρ.val - σ.val) = _
    rw [hDepolZero, smul_zero, add_zero]
    norm_num
  have hStackDiff :
      (PassThrough.composeResidualStack cqInfBaseNormSpace layers).map (ρ.val - σ.val) =
        (49 / 64 : ℝ) • (ρ.val - σ.val) := by
    change depolLayer.toChannel.map (depolLayer.toChannel.map (ρ.val - σ.val)) = _
    rw [hStep, map_smul, hStep, smul_smul]
    norm_num
  have hdOut_eq : dOut = (49 / 64 : ℝ) * d0 := by
    change (1 / 2 : ℝ) * cqInfBaseNormSpace.baseSeminorm
      ((PassThrough.composeResidualStack cqInfBaseNormSpace layers).map ρ.val -
        (PassThrough.composeResidualStack cqInfBaseNormSpace layers).map σ.val) =
      (49 / 64 : ℝ) * ((1 / 2 : ℝ) * cqInfBaseNormSpace.baseSeminorm (ρ.val - σ.val))
    rw [← map_sub, hStackDiff, cqInfBaseNormSpace.baseSeminorm_smul_nonneg (by norm_num)]
    ring
  have hSum : (layers.map (fun l => l.lam)).sum ≤ (1 / 4 : ℝ) := by
    simp [layers, depolLayer]
    norm_num
  have hPT := cqInf_residual_stack_passthrough layers hSum ρ σ
  refine ⟨hd0_lo, hd0_hi, hdOut_eq, ?_, ?_⟩
  · linarith [hPT.1]
  · rw [hdOut_eq]
    linarith [hd0_lo]

/-- Block-`1 → 2` support-drain Markov kernel on `ℕ`: fixes block `0` and blocks `≥ 2`, while
draining all mass from block `1` into block `2`. -/
def drain1To2Kernel : NatMarkovKernel where
  k m n := if (if m = 1 then 2 else m) = n then 1 else 0
  nonneg m n := by split_ifs <;> norm_num
  summable_row m := by
    refine summable_of_ne_finset_zero (s := ({if m = 1 then 2 else m} : Finset ℕ)) fun n hn => ?_
    have hne : (if m = 1 then 2 else m) ≠ n := fun h => hn (Finset.mem_singleton.mpr h.symm)
    simp [hne]
  tsum_row_one m := by
    have hEq : (fun n : ℕ => if (if m = 1 then 2 else m) = n then (1 : ℝ) else 0) =
        fun n => if n = (if m = 1 then 2 else m) then (1 : ℝ) else 0 := by
      ext n; by_cases h : n = (if m = 1 then 2 else m) <;> simp [h, eq_comm]
    rw [hEq, tsum_ite_eq]

/-- **Heisenberg Fixed-Point Drain Blindness & Widening Recovery (`cqInf_commutant_drain_blindness`):**
Every local block-`0` observable sits in the Heisenberg fixed-point algebra of the block-`1 → 2`
drain channel `cqMarkovMixChannel drain1To2Kernel`, rendering block-`0` completely blind to
draining block-`1` support from `1 / 2` to `0`, while widening to block `1` immediately separates
the healthy and drained infinite-dimensional states (`baseDist = 1 / 2`). -/
theorem cqInf_commutant_drain_blindness :
    let s0 := (cqBlockEmbedChannel 0).applyState (densityToState OperationalSpace.Quantum.zeroQubit)
    let s1 := (cqBlockEmbedChannel 1).applyState (densityToState OperationalSpace.Quantum.zeroQubit)
    let s2 := (cqBlockEmbedChannel 2).applyState (densityToState OperationalSpace.Quantum.zeroQubit)
    let ρHealthy := mixState (1 / 2) (by norm_num) (by norm_num) s0 s1
    let ρDrained := mixState (1 / 2) (by norm_num) (by norm_num) s0 s2
    (∀ (e : Effect (quantumBaseNormSpace (Fin 2))) (s : State cqInfBaseNormSpace),
      (cqBlockEffect 0 e).eval ((cqMarkovMixChannel drain1To2Kernel).applyState s) =
        (cqBlockEffect 0 e).eval s) ∧
    (cqMarkovMixChannel drain1To2Kernel).applyState ρHealthy = ρDrained ∧
    (∀ e : Effect (quantumBaseNormSpace (Fin 2)),
      (cqBlockEffect 0 e).eval ρHealthy = (cqBlockEffect 0 e).eval ρDrained) ∧
    ((cqBlockEffect 1 (Effect.unitEff (quantumBaseNormSpace (Fin 2)))).eval ρHealthy = 1 / 2 ∧
      (cqBlockEffect 1 (Effect.unitEff (quantumBaseNormSpace (Fin 2)))).eval ρDrained = 0) ∧
    cqInfBaseNormSpace.baseDist ρHealthy.val ρDrained.val = 1 / 2 := by
  intro s0 s1 s2 ρHealthy ρDrained
  have hDrainBlock0 : ∀ s : CQSeq, ((cqMarkovMixChannel drain1To2Kernel).map s).1 0 = s.1 0 := by
    intro s
    apply Subtype.ext
    ext i j
    change (∑' m : ℕ, (drain1To2Kernel.k m 0 : ℂ) * (s.1 m).1 i j) = (s.1 0).1 i j
    have hEq : (fun m : ℕ => (drain1To2Kernel.k m 0 : ℂ) * (s.1 m).1 i j) =
        fun m => if m = 0 then (s.1 0).1 i j else 0 := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [drain1To2Kernel]
      · by_cases hm1 : m = 1
        · subst hm1; simp [drain1To2Kernel]
        · simp [drain1To2Kernel, hm, hm1]
    rw [hEq, tsum_ite_eq]
  have hComm : ∀ (e : Effect (quantumBaseNormSpace (Fin 2))) (s : State cqInfBaseNormSpace),
      (cqBlockEffect 0 e).eval ((cqMarkovMixChannel drain1To2Kernel).applyState s) =
        (cqBlockEffect 0 e).eval s := by
    intro e s
    change e.form (((cqMarkovMixChannel drain1To2Kernel).map s.val).1 0) = e.form (s.val.1 0)
    rw [hDrainBlock0 s.val]
  have hApply : (cqMarkovMixChannel drain1To2Kernel).applyState ρHealthy = ρDrained := by
    apply State.ext
    apply cqSeq_ext
    intro n
    apply Subtype.ext
    ext i j
    change (∑' m : ℕ, (drain1To2Kernel.k m n : ℂ) * (ρHealthy.val.1 m).1 i j) =
      (ρDrained.val.1 n).1 i j
    have hSupp : ∀ m : ℕ, m ≠ 0 → m ≠ 1 → (ρHealthy.val.1 m).1 i j = 0 := by
      intro m h0 h1
      change ((1 - (1 / 2 : ℝ)) • (if m = 0 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0) +
          (1 / 2 : ℝ) • (if m = 1 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0)).1 i j = 0
      simp [h0, h1]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have h0 : (ρHealthy.val.1 0).1 i j =
          ((1 / 2 : ℝ) : ℂ) * (densityToState OperationalSpace.Quantum.zeroQubit).val.1 i j := by
        change ((1 - (1 / 2 : ℝ)) • (densityToState OperationalSpace.Quantum.zeroQubit).val +
            (1 / 2 : ℝ) • (0 : HermMat (Fin 2))).1 i j = _
        simp
        norm_num
      have h1 : (ρHealthy.val.1 1).1 i j =
          ((1 / 2 : ℝ) : ℂ) * (densityToState OperationalSpace.Quantum.zeroQubit).val.1 i j := by
        change ((1 - (1 / 2 : ℝ)) • (0 : HermMat (Fin 2)) +
            (1 / 2 : ℝ) • (densityToState OperationalSpace.Quantum.zeroQubit).val).1 i j = _
        simp
      have hDrainedAt : (ρDrained.val.1 n).1 i j =
          if n = 0 then ((1 / 2 : ℝ) : ℂ) * (densityToState OperationalSpace.Quantum.zeroQubit).val.1 i j
          else if n = 2 then ((1 / 2 : ℝ) : ℂ) * (densityToState OperationalSpace.Quantum.zeroQubit).val.1 i j
          else 0 := by
        change ((1 - (1 / 2 : ℝ)) • (if n = 0 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0) +
            (1 / 2 : ℝ) • (if n = 2 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0)).1 i j = _
        by_cases hn0 : n = 0
        · subst hn0; simp; norm_num
        · by_cases hn2 : n = 2
          · subst hn2; simp
          · simp [hn0, hn2]
      rw [h0, h1, hDrainedAt]
      by_cases hn0 : n = 0
      · subst hn0; simp [drain1To2Kernel]
      · by_cases hn2 : n = 2
        · subst hn2; simp [drain1To2Kernel]
        · simp [drain1To2Kernel, hn0, hn2, Ne.symm hn0, Ne.symm hn2]
    · intro m hm
      have h0 : m ≠ 0 := fun h => hm (by simp [h])
      have h1 : m ≠ 1 := fun h => hm (by simp [h])
      rw [hSupp m h0 h1, mul_zero]
  have hBlind : ∀ e : Effect (quantumBaseNormSpace (Fin 2)),
      (cqBlockEffect 0 e).eval ρHealthy = (cqBlockEffect 0 e).eval ρDrained := by
    intro e
    rw [← hApply, hComm e ρHealthy]
  have hWidenH : (cqBlockEffect 1 (Effect.unitEff (quantumBaseNormSpace (Fin 2)))).eval ρHealthy =
      1 / 2 := by
    have hUnit0 : quantumUnit (Fin 2) (densityToState OperationalSpace.Quantum.zeroQubit).val = 1 :=
      (densityToState OperationalSpace.Quantum.zeroQubit).unit_one
    change quantumUnit (Fin 2) ((1 - (1 / 2 : ℝ)) • (0 : HermMat (Fin 2)) +
      (1 / 2 : ℝ) • (densityToState OperationalSpace.Quantum.zeroQubit).val) = 1 / 2
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      hUnit0, mul_one]
  have hWidenD : (cqBlockEffect 1 (Effect.unitEff (quantumBaseNormSpace (Fin 2)))).eval ρDrained =
      0 := by
    change quantumUnit (Fin 2) ((1 - (1 / 2 : ℝ)) • (0 : HermMat (Fin 2)) +
      (1 / 2 : ℝ) • (0 : HermMat (Fin 2))) = 0
    simp
  have hDist : cqInfBaseNormSpace.baseDist ρHealthy.val ρDrained.val = 1 / 2 := by
    have hDiff : ρHealthy.val - ρDrained.val = (1 / 2 : ℝ) • (s1.val - s2.val) := by
      apply cqSeq_ext
      intro n
      change ((1 - (1 / 2 : ℝ)) • s0.val.1 n + (1 / 2 : ℝ) • s1.val.1 n) -
          ((1 - (1 / 2 : ℝ)) • s0.val.1 n + (1 / 2 : ℝ) • s2.val.1 n) =
        (1 / 2 : ℝ) • (s1.val.1 n - s2.val.1 n)
      rw [add_sub_add_left_eq_sub, smul_sub]
    unfold BaseNormSpace.baseDist
    rw [hDiff, cqInfBaseNormSpace.baseSeminorm_smul_nonneg (by norm_num), cqInf_baseNorm_eq_tsum]
    have hEq : (fun n : ℕ => (quantumBaseNormSpace (Fin 2)).baseSeminorm ((s1.val - s2.val).1 n)) =
        fun n => if n = 1 then (1 : ℝ) else if n = 2 then 1 else 0 := by
      ext n
      change (quantumBaseNormSpace (Fin 2)).baseSeminorm
        ((if n = 1 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0) -
         (if n = 2 then (densityToState OperationalSpace.Quantum.zeroQubit).val else 0)) = _
      by_cases h1 : n = 1
      · subst h1
        simp [(quantumBaseNormSpace (Fin 2)).baseSeminorm_of_cone
          (densityToState OperationalSpace.Quantum.zeroQubit).pos,
          (densityToState OperationalSpace.Quantum.zeroQubit).unit_one]
      · by_cases h2 : n = 2
        · subst h2
          simp [(quantumBaseNormSpace (Fin 2)).baseSeminorm_neg,
            (quantumBaseNormSpace (Fin 2)).baseSeminorm_of_cone
              (densityToState OperationalSpace.Quantum.zeroQubit).pos,
            (densityToState OperationalSpace.Quantum.zeroQubit).unit_one]
        · simp [h1, h2, (quantumBaseNormSpace (Fin 2)).baseSeminorm_zero]
    rw [hEq]
    have htsum : (∑' n : ℕ, if n = 1 then (1 : ℝ) else if n = 2 then 1 else 0) = 2 := by
      rw [tsum_eq_sum (s := ({1, 2} : Finset ℕ))]
      · simp
        norm_num
      · intro n hn
        have h1 : n ≠ 1 := fun h => hn (by simp [h])
        have h2 : n ≠ 2 := fun h => hn (by simp [h])
        simp [h1, h2]
    rw [htsum]
    norm_num
  exact ⟨hComm, hApply, hBlind, ⟨hWidenH, hWidenD⟩, hDist⟩

end InfiniteDimNonCommutative

/-!
## Rung 2: Post-Quantum General Probabilistic Theory (`gbit` Square-Base) + PR-Box `CHSH = 4 > 2√2`
-/

section PostQuantumGbit

/-- State-space vector carrier of the post-quantum square-base GPT (`gbit`): `(t, x, y)`. -/
abbrev GbitVec : Type := Fin 3 → ℝ

/-- Unit functional `v ↦ v 0` on `GbitVec`. -/
def gbitUnit : GbitVec →ₗ[ℝ] ℝ :=
  LinearMap.proj (0 : Fin 3)

/-- **Post-Quantum Square-Base GPT (`gbitBaseNormSpace`):**
Cone `Pos v := |v 1| ≤ v 0 ∧ |v 2| ≤ v 0` with unit `v ↦ v 0` (the square state space of
generalized bits, outside both classical simplices and quantum Hilbert spaces). -/
def gbitBaseNormSpace : BaseNormSpace GbitVec where
  cone v := |v 1| ≤ v 0 ∧ |v 2| ≤ v 0
  cone_zero := by simp
  cone_add := fun {x y} hx hy =>
    ⟨(abs_add_le (x 1) (y 1)).trans (add_le_add hx.1 hy.1),
     (abs_add_le (x 2) (y 2)).trans (add_le_add hx.2 hy.2)⟩
  cone_smul := fun {c x} hc hx => by
    refine ⟨?_, ?_⟩
    · change |c * x 1| ≤ c * x 0
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hx.1 hc
    · change |c * x 2| ≤ c * x 0
      rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hx.2 hc
  generating v := by
    let c : ℝ := |v 0| + |v 1| + |v 2|
    let q : GbitVec := ![c, 0, 0]
    let p : GbitVec := v + q
    have hc : 0 ≤ c := by dsimp [c]; linarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
    refine ⟨p, q, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change |v 1 + 0| ≤ v 0 + c
        rw [add_zero]
        dsimp [c]
        linarith [neg_abs_le (v 0), abs_nonneg (v 2)]
      · change |v 2 + 0| ≤ v 0 + c
        rw [add_zero]
        dsimp [c]
        linarith [neg_abs_le (v 0), abs_nonneg (v 1)]
    · exact ⟨by simpa [q] using hc, by simpa [q] using hc⟩
    · ext i
      simp [p]
  trace := gbitUnit
  trace_nonneg := fun {v} hv => (abs_nonneg (v 1)).trans hv.1

/-- Exact `ℓ^∞` characterization of the `gbit` base-norm: `baseNorm v = max |v 0| (max |v 1| |v 2|)`. -/
theorem gbit_baseNorm_eq_sup (v : GbitVec) :
    gbitBaseNormSpace.baseSeminorm v = max |v 0| (max |v 1| |v 2|) := by
  let M : ℝ := max |v 0| (max |v 1| |v 2|)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (v 0)) (le_max_left _ _)
  have h0M : |v 0| ≤ M := le_max_left _ _
  have h1M : |v 1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2M : |v 2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  apply le_antisymm
  · rcases eq_or_lt_of_le hM0 with hMeq | hMpos
    · have hv0 : v = 0 := by
        ext i
        fin_cases i
        · exact abs_eq_zero.mp (le_antisymm (hMeq ▸ h0M) (abs_nonneg _))
        · exact abs_eq_zero.mp (le_antisymm (hMeq ▸ h1M) (abs_nonneg _))
        · exact abs_eq_zero.mp (le_antisymm (hMeq ▸ h2M) (abs_nonneg _))
      rw [hv0, gbitBaseNormSpace.baseSeminorm_zero]
      simp
    · let tP : ℝ := (M + v 0) / 2
      let tQ : ℝ := (M - v 0) / 2
      have htP : 0 ≤ tP := by dsimp [tP]; linarith [neg_abs_le (v 0)]
      have htQ : 0 ≤ tQ := by dsimp [tQ]; linarith [le_abs_self (v 0)]
      let p : GbitVec := ![tP, (tP / M) * v 1, (tP / M) * v 2]
      let q : GbitVec := ![tQ, -(tQ / M) * v 1, -(tQ / M) * v 2]
      have hp : gbitBaseNormSpace.cone p := by
        refine ⟨?_, ?_⟩
        · change |(tP / M) * v 1| ≤ tP
          rw [abs_mul, abs_of_nonneg (div_nonneg htP hMpos.le)]
          calc
            tP / M * |v 1| ≤ tP / M * M := mul_le_mul_of_nonneg_left h1M (div_nonneg htP hMpos.le)
            _ = tP := div_mul_cancel₀ tP hMpos.ne'
        · change |(tP / M) * v 2| ≤ tP
          rw [abs_mul, abs_of_nonneg (div_nonneg htP hMpos.le)]
          calc
            tP / M * |v 2| ≤ tP / M * M := mul_le_mul_of_nonneg_left h2M (div_nonneg htP hMpos.le)
            _ = tP := div_mul_cancel₀ tP hMpos.ne'
      have hq : gbitBaseNormSpace.cone q := by
        refine ⟨?_, ?_⟩
        · change |-(tQ / M) * v 1| ≤ tQ
          rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (div_nonneg htQ hMpos.le)]
          calc
            tQ / M * |v 1| ≤ tQ / M * M := mul_le_mul_of_nonneg_left h1M (div_nonneg htQ hMpos.le)
            _ = tQ := div_mul_cancel₀ tQ hMpos.ne'
        · change |-(tQ / M) * v 2| ≤ tQ
          rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (div_nonneg htQ hMpos.le)]
          calc
            tQ / M * |v 2| ≤ tQ / M * M := mul_le_mul_of_nonneg_left h2M (div_nonneg htQ hMpos.le)
            _ = tQ := div_mul_cancel₀ tQ hMpos.ne'
      have hEq : v = p - q := by
        ext i
        fin_cases i
        · change v 0 = tP - tQ; dsimp [tP, tQ]; ring
        · change v 1 = (tP / M) * v 1 - (-(tQ / M) * v 1)
          have htSum : tP + tQ = M := by dsimp [tP, tQ]; ring
          have h1 : (tP / M) * v 1 - (-(tQ / M) * v 1) = ((tP + tQ) / M) * v 1 := by ring
          rw [h1, htSum, div_self hMpos.ne', one_mul]
        · change v 2 = (tP / M) * v 2 - (-(tQ / M) * v 2)
          have htSum : tP + tQ = M := by dsimp [tP, tQ]; ring
          have h1 : (tP / M) * v 2 - (-(tQ / M) * v 2) = ((tP + tQ) / M) * v 2 := by ring
          rw [h1, htSum, div_self hMpos.ne', one_mul]
      have hle := gbitBaseNormSpace.baseSeminorm_le_of_split hp hq hEq
      have hsum : gbitBaseNormSpace.trace p + gbitBaseNormSpace.trace q = M := by
        change tP + tQ = M; dsimp [tP, tQ]; ring
      rwa [hsum] at hle
  · refine gbitBaseNormSpace.le_baseSeminorm fun p q hp hq hEq => ?_
    have h0 : |v 0| ≤ p 0 + q 0 := by
      have hv0 : v 0 = p 0 - q 0 := congrFun hEq 0
      rw [hv0]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ((abs_nonneg _).trans hp.1),
        abs_of_nonneg ((abs_nonneg _).trans hq.1)])
    have h1 : |v 1| ≤ p 0 + q 0 := by
      have hv1 : v 1 = p 1 - q 1 := congrFun hEq 1
      rw [hv1]
      exact (abs_sub _ _).trans (add_le_add hp.1 hq.1)
    have h2 : |v 2| ≤ p 0 + q 0 := by
      have hv2 : v 2 = p 2 - q 2 := congrFun hEq 2
      rw [hv2]
      exact (abs_sub _ _).trans (add_le_add hp.2 hq.2)
    exact max_le h0 (max_le h1 h2)

/-- `gbitBaseNormSpace` is separated (`baseNorm v = 0 → v = 0`). -/
theorem gbit_isSeparated : gbitBaseNormSpace.IsSeparated := by
  intro v hv
  rw [gbit_baseNorm_eq_sup] at hv
  ext i
  fin_cases i
  · exact abs_eq_zero.mp (le_antisymm (hv ▸ le_max_left _ _) (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm (hv ▸ le_trans (le_max_left _ _) (le_max_right _ _)) (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm (hv ▸ le_trans (le_max_right _ _) (le_max_right _ _)) (abs_nonneg _))

/-- Universal base-norm DPI on `gbitBaseNormSpace`. -/
theorem gbit_baseNorm_dpi {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (Φ : PositiveUnitMap gbitBaseNormSpace B) (x : GbitVec) :
    B.baseSeminorm (Φ.map x) ≤ gbitBaseNormSpace.baseSeminorm x :=
  Φ.baseSeminorm_dpi x

/-- Universal Helstrom bound on `gbitBaseNormSpace`. -/
theorem gbit_helstrom_bound (e : Effect gbitBaseNormSpace) (ρ σ : State gbitBaseNormSpace) :
    |e.eval ρ - e.eval σ| ≤ gbitBaseNormSpace.baseDist ρ.val σ.val :=
  abs_effect_diff_le_baseDist e ρ σ

/-- Universal Firewall 2 on `gbitBaseNormSpace`: post-quantum base-norm DPI and Helstrom bounds
never entail `Becoming.Unrestricted`. -/
theorem gbit_metaethical_firewall {Pos F : Type} (p : Pos) (f : F)
    (adverse : Pos → Nat → F → Prop) (hadverse : ¬ Becoming.Unrestricted adverse) :
    ¬ (∀ (_ : Unit) (sig : Pos → Nat → F → Prop),
        ((∀ (Φ : PositiveUnitMap gbitBaseNormSpace gbitBaseNormSpace) (x : GbitVec),
            gbitBaseNormSpace.baseSeminorm (Φ.map x) ≤ gbitBaseNormSpace.baseSeminorm x) ∧
          (∀ (e : Effect gbitBaseNormSpace) (ρ σ : State gbitBaseNormSpace),
            |e.eval ρ - e.eval σ| ≤ gbitBaseNormSpace.baseDist ρ.val σ.val)) →
        Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted adverse := by
  let w : MetaethicalFirewallWitness Pos F Unit :=
    { Law := fun _ =>
        (∀ (Φ : PositiveUnitMap gbitBaseNormSpace gbitBaseNormSpace) (x : GbitVec),
          gbitBaseNormSpace.baseSeminorm (Φ.map x) ≤ gbitBaseNormSpace.baseSeminorm x) ∧
        (∀ (e : Effect gbitBaseNormSpace) (ρ σ : State gbitBaseNormSpace),
          |e.eval ρ - e.eval σ| ≤ gbitBaseNormSpace.baseDist ρ.val σ.val)
      d := ()
      holds := ⟨fun Φ x => Φ.baseSeminorm_dpi x, fun e ρ σ => abs_effect_diff_le_baseDist e ρ σ⟩
      p := p
      f := f
      adverseEval := adverse
      notUnrestricted := hadverse }
  exact metaethical_firewall_universal w

/-- Canonical `x`-axis binary effect `(t + x) / 2` on `gbitBaseNormSpace`. -/
noncomputable def gbitEffX : Effect gbitBaseNormSpace where
  form :=
    { toFun := fun v => (v 0 + v 1) / 2
      map_add' := fun v w => by simp only [Pi.add_apply]; ring
      map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  nonneg_on_pos := fun {v} hv => by
    change 0 ≤ (v 0 + v 1) / 2
    linarith [neg_abs_le (v 1), hv.1]
  le_unit_on_pos := fun {v} hv => by
    change (v 0 + v 1) / 2 ≤ v 0
    linarith [le_abs_self (v 1), hv.1]

/-- Canonical `y`-axis binary effect `(t + y) / 2` on `gbitBaseNormSpace`. -/
noncomputable def gbitEffY : Effect gbitBaseNormSpace where
  form :=
    { toFun := fun v => (v 0 + v 2) / 2
      map_add' := fun v w => by simp only [Pi.add_apply]; ring
      map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  nonneg_on_pos := fun {v} hv => by
    change 0 ≤ (v 0 + v 2) / 2
    linarith [neg_abs_le (v 2), hv.2]
  le_unit_on_pos := fun {v} hv => by
    change (v 0 + v 2) / 2 ≤ v 0
    linarith [le_abs_self (v 2), hv.2]

theorem gbitEffX_signedForm (v : GbitVec) : gbitEffX.signedForm v = v 1 := by
  rw [gbitEffX.signedForm_apply]
  change 2 * ((v 0 + v 1) / 2) - v 0 = v 1
  ring

theorem gbitEffY_signedForm (v : GbitVec) : gbitEffY.signedForm v = v 2 := by
  rw [gbitEffY.signedForm_apply]
  change 2 * ((v 0 + v 2) / 2) - v 0 = v 2
  ring

/-- Sign map `true ↦ 1`, `false ↦ -1`. -/
def signOf (b : Bool) : ℝ :=
  if b then 1 else -1

theorem signOf_abs (b : Bool) : |signOf b| = 1 := by
  cases b <;> simp [signOf]

theorem signOf_sq (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> simp [signOf]

/-- The four extremal square-vertex states `(1, ±1, ±1)` of `gbitBaseNormSpace`. -/
def gbitVertex (a b : Bool) : State gbitBaseNormSpace where
  val := ![1, signOf a, signOf b]
  pos := ⟨by simp [signOf_abs], by simp [signOf_abs]⟩
  unit_one := rfl

/-- **Intrinsic Post-Quantum Effect Incompatibility (`gbit_xy_incompatible`):**
The `x` and `y` effects on `gbitBaseNormSpace` are NOT `BinaryEffectCompatible`, proved directly
from the square-midpoint degeneracy `v_{++} + v_{--} = v_{+-} + v_{-+}`. -/
theorem gbit_xy_incompatible :
    ¬ BinaryEffectCompatible gbitBaseNormSpace gbitEffX gbitEffY := by
  rintro ⟨g, hpos, he1, _, hf1, hf0⟩
  let vpp := (gbitVertex true true).val
  let vpm := (gbitVertex true false).val
  let vmp := (gbitVertex false true).val
  let vmm := (gbitVertex false false).val
  have hAff : vpp + vmm = vpm + vmp := by
    ext i
    fin_cases i <;> simp [vpp, vpm, vmp, vmm, gbitVertex, signOf]
  have hpm0 : g (true, true) vpm = 0 := by
    have h1 := hf1 vpm
    have hY0 : gbitEffY.form vpm = 0 := by
      change (1 + -1) / 2 = (0 : ℝ); ring
    linarith [hpos (true, true) vpm (gbitVertex true false).pos,
      hpos (false, true) vpm (gbitVertex true false).pos, h1, hY0]
  have hmp0 : g (true, true) vmp = 0 := by
    have h1 := he1 vmp
    have hX0 : gbitEffX.form vmp = 0 := by
      change (1 + -1) / 2 = (0 : ℝ); ring
    linarith [hpos (true, true) vmp (gbitVertex false true).pos,
      hpos (true, false) vmp (gbitVertex false true).pos, h1, hX0]
  have hmm0 : g (true, true) vmm = 0 := by
    have h1 := he1 vmm
    have hX0 : gbitEffX.form vmm = 0 := by
      change (1 + -1) / 2 = (0 : ℝ); ring
    linarith [hpos (true, true) vmm (gbitVertex false false).pos,
      hpos (true, false) vmm (gbitVertex false false).pos, h1, hX0]
  have hpp0 : g (true, true) vpp = 0 := by
    have hlin := congrArg (g (true, true)) hAff
    rw [map_add, map_add, hmm0, hpm0, hmp0] at hlin
    linarith
  have htf1 : g (true, false) vpp = 1 := by
    have h1 := he1 vpp
    have hX1 : gbitEffX.form vpp = 1 := by
      change (1 + 1) / 2 = (1 : ℝ); ring
    linarith
  have htf0 : g (true, false) vpp ≤ 0 := by
    have h1 := hf0 vpp
    have hY1 : gbitEffY.form vpp = 1 := by
      change (1 + 1) / 2 = (1 : ℝ); ring
    have hU1 : gbitBaseNormSpace.trace vpp = 1 := rfl
    linarith [hpos (false, false) vpp (gbitVertex true true).pos, h1, hY1, hU1]
  linarith

/-- Dual square-octahedron bound for any `gbit` effect: `|e₁| + |e₂| ≤ e₀`. -/
theorem gbit_effect_l1_le_t (e : Effect gbitBaseNormSpace) :
    |e.form (Pi.single 1 1)| + |e.form (Pi.single 2 1)| ≤ e.form (Pi.single 0 1) := by
  have hEval : ∀ a b : Bool,
      e.form (gbitVertex a b).val =
        e.form (Pi.single 0 1) + signOf a * e.form (Pi.single 1 1) +
          signOf b * e.form (Pi.single 2 1) := by
    intro a b
    have hDecomp : (gbitVertex a b).val =
        (1 : ℝ) • Pi.single (0 : Fin 3) 1 +
        signOf a • Pi.single (1 : Fin 3) 1 +
        signOf b • Pi.single (2 : Fin 3) 1 := by
      ext i
      fin_cases i <;> simp [gbitVertex]
    rw [hDecomp, map_add, map_add, map_smul, map_smul, map_smul, one_smul, smul_eq_mul, smul_eq_mul]
  have hpp := e.nonneg_on_pos (gbitVertex true true).pos
  have hpm := e.nonneg_on_pos (gbitVertex true false).pos
  have hmp := e.nonneg_on_pos (gbitVertex false true).pos
  have hmm := e.nonneg_on_pos (gbitVertex false false).pos
  rw [hEval true true] at hpp
  rw [hEval true false] at hpm
  rw [hEval false true] at hmp
  rw [hEval false false] at hmm
  simp only [signOf, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hpp hpm hmp hmm
  rcases le_total 0 (e.form (Pi.single 1 1)) with h1 | h1 <;>
    rcases le_total 0 (e.form (Pi.single 2 1)) with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]; linarith
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]; linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith

theorem gbit_effect_coord_abs_le_t (e : Effect gbitBaseNormSpace) (i : Fin 3) :
    |e.form (Pi.single i 1)| ≤ e.form (Pi.single 0 1) := by
  have hL1 := gbit_effect_l1_le_t e
  have h0 : 0 ≤ e.form (Pi.single 0 1) := by
    have hpos : gbitBaseNormSpace.cone (Pi.single 0 1) := by
      refine ⟨?_, ?_⟩ <;> simp
    exact e.nonneg_on_pos hpos
  fin_cases i
  · change |e.form (Pi.single 0 1)| ≤ e.form (Pi.single 0 1)
    rw [abs_of_nonneg h0]
  · change |e.form (Pi.single 1 1)| ≤ e.form (Pi.single 0 1)
    linarith [abs_nonneg (e.form (Pi.single 2 1))]
  · change |e.form (Pi.single 2 1)| ≤ e.form (Pi.single 0 1)
    linarith [abs_nonneg (e.form (Pi.single 1 1))]

/-- Bipartite `gbit` correlation-table carrier `Fin 3 → Fin 3 → ℝ`. -/
abbrev GbitBip : Type := Fin 3 → Fin 3 → ℝ

/-- Bilinear product functional pairing `(φ, ψ)` against correlation tables `M : GbitBip`. -/
def gbitProdForm (φ ψ : GbitVec →ₗ[ℝ] ℝ) : GbitBip →ₗ[ℝ] ℝ where
  toFun M := ∑ i : Fin 3, ∑ j : Fin 3, φ (Pi.single i 1) * ψ (Pi.single j 1) * M i j
  map_add' M N := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gbitProdForm_apply (φ ψ : GbitVec →ₗ[ℝ] ℝ) (M : GbitBip) :
    gbitProdForm φ ψ M = ∑ i : Fin 3, ∑ j : Fin 3, φ (Pi.single i 1) * ψ (Pi.single j 1) * M i j :=
  rfl

theorem gbit_linear_expand (φ : GbitVec →ₗ[ℝ] ℝ) (v : GbitVec) :
    φ v = ∑ i : Fin 3, v i * φ (Pi.single i 1) := by
  have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Bipartite unit functional `M ↦ M 0 0`. -/
def gbitBipUnit : GbitBip →ₗ[ℝ] ℝ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gbitProdForm_unit (M : GbitBip) :
    gbitProdForm gbitBaseNormSpace.trace gbitBaseNormSpace.trace M = gbitBipUnit M := by
  rw [gbitProdForm_apply]
  simp [gbitBaseNormSpace, gbitUnit, gbitBipUnit, Pi.single_apply]

/-- Maximal non-signaling tensor cone on `GbitBip`: nonnegative on all product effects `(e, f)`. -/
def gbitBipPos (M : GbitBip) : Prop :=
  ∀ e f : Effect gbitBaseNormSpace, 0 ≤ gbitProdForm e.form f.form M

/-- **Maximal Non-Signaling Bipartite `gbit` Space (`gbitBipBaseNormSpace`):**
Constructive `BaseNormSpace GbitBip` for the maximal non-signaling tensor product of two `gbit`s. -/
def gbitBipBaseNormSpace : BaseNormSpace GbitBip where
  cone := gbitBipPos
  cone_zero := fun e f => by simp [gbitProdForm]
  cone_add := fun {M N} hM hN e f => by
    rw [map_add]
    exact add_nonneg (hM e f) (hN e f)
  cone_smul := fun {c M} hc hM e f => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg hc (hM e f)
  generating M := by
    let C : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |M i j|
    let Q : GbitBip := fun i j => if i = 0 ∧ j = 0 then C else 0
    let P : GbitBip := M + Q
    have hC0 : 0 ≤ C :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hQeval : ∀ e f : Effect gbitBaseNormSpace,
        gbitProdForm e.form f.form Q = e.form (Pi.single 0 1) * f.form (Pi.single 0 1) * C := by
      intro e f
      rw [gbitProdForm_apply]
      simp [Q, Fin.sum_univ_three]
    have hQpos : gbitBipPos Q := by
      intro e f
      rw [hQeval e f]
      have he0 : 0 ≤ e.form (Pi.single 0 1) :=
        (abs_nonneg _).trans (gbit_effect_coord_abs_le_t e 0)
      have hf0 : 0 ≤ f.form (Pi.single 0 1) :=
        (abs_nonneg _).trans (gbit_effect_coord_abs_le_t f 0)
      exact mul_nonneg (mul_nonneg he0 hf0) hC0
    have hPpos : gbitBipPos P := by
      intro e f
      rw [show P = M + Q from rfl, map_add, hQeval e f]
      have hAbs : |gbitProdForm e.form f.form M| ≤
          e.form (Pi.single 0 1) * f.form (Pi.single 0 1) * C := by
        rw [gbitProdForm_apply]
        calc
          |∑ i : Fin 3, ∑ j : Fin 3, e.form (Pi.single i 1) * f.form (Pi.single j 1) * M i j|
              ≤ ∑ i : Fin 3, |∑ j : Fin 3, e.form (Pi.single i 1) * f.form (Pi.single j 1) * M i j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |e.form (Pi.single i 1) * f.form (Pi.single j 1) * M i j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, e.form (Pi.single 0 1) * f.form (Pi.single 0 1) * |M i j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (gbit_effect_coord_abs_le_t e i) (gbit_effect_coord_abs_le_t f j)
                (abs_nonneg _) ((abs_nonneg _).trans (gbit_effect_coord_abs_le_t e 0)))
              (abs_nonneg _)
          _ = e.form (Pi.single 0 1) * f.form (Pi.single 0 1) * C := by
            simp_rw [← Finset.mul_sum, C]
      linarith [neg_abs_le (gbitProdForm e.form f.form M), hAbs]
    refine ⟨P, Q, hPpos, hQpos, ?_⟩
    ext i j
    simp [P]
  trace := gbitBipUnit
  trace_nonneg := fun {M} hM => by
    rw [← gbitProdForm_unit M]
    exact hM (Effect.unitEff gbitBaseNormSpace) (Effect.unitEff gbitBaseNormSpace)

/-- Left marginal channel `M ↦ col 0` on `gbitBipBaseNormSpace`. -/
def gbitMargLeft : PositiveUnitMap gbitBipBaseNormSpace gbitBaseNormSpace where
  map :=
    { toFun := fun M i => M i 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  maps_cone := fun {M} hM => by
    have hX1 := hM gbitEffX (Effect.unitEff gbitBaseNormSpace)
    have hX0 := hM gbitEffX.complement (Effect.unitEff gbitBaseNormSpace)
    have hY1 := hM gbitEffY (Effect.unitEff gbitBaseNormSpace)
    have hY0 := hM gbitEffY.complement (Effect.unitEff gbitBaseNormSpace)
    simp [gbitProdForm_apply, gbitEffX, gbitEffY, Effect.complement, Effect.unitEff,
      gbitBaseNormSpace, gbitUnit, Fin.sum_univ_three] at hX1 hX0 hY1 hY0
    change |M 1 0| ≤ M 0 0 ∧ |M 2 0| ≤ M 0 0
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  preserves_trace _ := rfl

/-- Right marginal channel `M ↦ row 0` on `gbitBipBaseNormSpace`. -/
def gbitMargRight : PositiveUnitMap gbitBipBaseNormSpace gbitBaseNormSpace where
  map :=
    { toFun := fun M j => M 0 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  maps_cone := fun {M} hM => by
    have hX1 := hM (Effect.unitEff gbitBaseNormSpace) gbitEffX
    have hX0 := hM (Effect.unitEff gbitBaseNormSpace) gbitEffX.complement
    have hY1 := hM (Effect.unitEff gbitBaseNormSpace) gbitEffY
    have hY0 := hM (Effect.unitEff gbitBaseNormSpace) gbitEffY.complement
    simp [gbitProdForm_apply, gbitEffX, gbitEffY, Effect.complement, Effect.unitEff,
      gbitBaseNormSpace, gbitUnit, Fin.sum_univ_three] at hX1 hX0 hY1 hY0
    change |M 0 1| ≤ M 0 0 ∧ |M 0 2| ≤ M 0 0
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  preserves_trace _ := rfl

theorem gbitProdForm_outer (φ ψ : GbitVec →ₗ[ℝ] ℝ) (u v : GbitVec) :
    gbitProdForm φ ψ (fun i j => u i * v j) = φ u * ψ v := by
  rw [gbitProdForm_apply, gbit_linear_expand φ u, gbit_linear_expand ψ v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Maximal Non-Signaling `gbit` Bipartite Composite (`gbitBipartiteComposite`):**
Instantiates `OperationalSpace.BipartiteComposite` for two post-quantum `gbit` systems. -/
def gbitBipartiteComposite :
    BipartiteComposite gbitBaseNormSpace gbitBaseNormSpace gbitBipBaseNormSpace where
  margLeft := gbitMargLeft
  margRight := gbitMargRight
  prodState s₁ s₂ :=
    { val := fun i j => s₁.val i * s₂.val j
      pos := fun e f => by
        rw [gbitProdForm_outer e.form f.form s₁.val s₂.val]
        exact mul_nonneg (e.nonneg_on_pos s₁.pos) (f.nonneg_on_pos s₂.pos)
      unit_one := by
        change s₁.val 0 * s₂.val 0 = 1
        rw [show s₁.val 0 = 1 from s₁.unit_one, show s₂.val 0 = 1 from s₂.unit_one, mul_one] }
  margLeft_prod s₁ s₂ := by
    apply State.ext
    ext i
    change s₁.val i * s₂.val 0 = s₁.val i
    rw [show s₂.val 0 = 1 from s₂.unit_one, mul_one]
  margRight_prod s₁ s₂ := by
    apply State.ext
    ext j
    change s₁.val 0 * s₂.val j = s₂.val j
    rw [show s₁.val 0 = 1 from s₁.unit_one, one_mul]
  prodForm := gbitProdForm
  prodForm_prodState φ ψ s₁ s₂ := gbitProdForm_outer φ ψ s₁.val s₂.val
  prodForm_add_left f₁ f₂ g M := by
    simp only [gbitProdForm_apply, LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  prodForm_smul_left c f g M := by
    simp only [gbitProdForm_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  prodForm_add_right f g₁ g₂ M := by
    simp only [gbitProdForm_apply, LinearMap.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  prodForm_smul_right c f g M := by
    simp only [gbitProdForm_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  prodForm_unit := gbitProdForm_unit
  prodForm_pos e₁ e₂ {_} hM := hM e₁ e₂

/-- `gbitBipBaseNormSpace` is separated (`baseNorm M = 0 → M = 0`). -/
theorem gbitBip_isSeparated : gbitBipBaseNormSpace.IsSeparated := by
  intro M hM
  have hSigned : ∀ (e f : Effect gbitBaseNormSpace),
      gbitProdForm e.signedForm f.signedForm M = 0 := by
    intro e f
    have hle : |gbitProdForm e.signedForm f.signedForm M| ≤ gbitBipBaseNormSpace.baseSeminorm M := by
      refine gbitBipBaseNormSpace.le_baseSeminorm fun P Q hP hQ hEq => ?_
      rw [hEq, map_sub]
      exact (abs_sub _ _).trans (add_le_add
        (gbitBipartiteComposite.prodForm_signed_abs_le_unit e f hP)
        (gbitBipartiteComposite.prodForm_signed_abs_le_unit e f hQ))
    rw [hM] at hle
    exact abs_nonpos_iff.mp hle
  have h00 : M 0 0 = 0 := by
    have h := gbitBipBaseNormSpace.abs_trace_le_baseSeminorm M
    rw [hM] at h
    exact abs_nonpos_iff.mp h
  have hMargL0 : gbitMargLeft.map M = 0 :=
    gbit_isSeparated _ (le_antisymm (hM ▸ gbitMargLeft.baseSeminorm_dpi M)
      (gbitBaseNormSpace.baseSeminorm_nonneg _))
  have hMargR0 : gbitMargRight.map M = 0 :=
    gbit_isSeparated _ (le_antisymm (hM ▸ gbitMargRight.baseSeminorm_dpi M)
      (gbitBaseNormSpace.baseSeminorm_nonneg _))
  have h11 : M 1 1 = 0 := by
    simpa [gbitProdForm_apply, gbitEffX_signedForm, Fin.sum_univ_three, Pi.single_apply] using
      hSigned gbitEffX gbitEffX
  have h12 : M 1 2 = 0 := by
    simpa [gbitProdForm_apply, gbitEffX_signedForm, gbitEffY_signedForm, Fin.sum_univ_three,
      Pi.single_apply] using hSigned gbitEffX gbitEffY
  have h21 : M 2 1 = 0 := by
    simpa [gbitProdForm_apply, gbitEffX_signedForm, gbitEffY_signedForm, Fin.sum_univ_three,
      Pi.single_apply] using hSigned gbitEffY gbitEffX
  have h22 : M 2 2 = 0 := by
    simpa [gbitProdForm_apply, gbitEffY_signedForm, Fin.sum_univ_three, Pi.single_apply] using
      hSigned gbitEffY gbitEffY
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact congrFun hMargR0 1
  · exact congrFun hMargR0 2
  · exact congrFun hMargL0 1
  · exact h11
  · exact h12
  · exact congrFun hMargL0 2
  · exact h21
  · exact h22

/-- Explicit Popescu–Rohrlich (PR-box) correlation table: `t = 1`, uniform marginals, and
`E(X,X) = E(X,Y) = E(Y,X) = +1`, `E(Y,Y) = -1`. -/
def prBoxMat : GbitBip :=
  ![![1, 0, 0],
    ![0, 1, 1],
    ![0, 1, -1]]

/-- **Popescu–Rohrlich Box State (`prBoxState`):**
Admissible normalized bipartite state in `gbitBipBaseNormSpace`. -/
def prBoxState : State gbitBipBaseNormSpace where
  val := prBoxMat
  pos e f := by
    rw [gbitProdForm_apply]
    set e0 := e.form (Pi.single 0 1)
    set e1 := e.form (Pi.single 1 1)
    set e2 := e.form (Pi.single 2 1)
    set f0 := f.form (Pi.single 0 1)
    set f1 := f.form (Pi.single 1 1)
    set f2 := f.form (Pi.single 2 1)
    have hEval : (∑ i : Fin 3, ∑ j : Fin 3, e.form (Pi.single i 1) * f.form (Pi.single j 1) * prBoxMat i j) =
        e0 * f0 + (e1 * (f1 + f2) + e2 * (f1 - f2)) := by
      simp [prBoxMat, Fin.sum_univ_three, e0, e1, e2, f0, f1, f2]
      ring
    rw [hEval]
    have heL1 : |e1| + |e2| ≤ e0 := gbit_effect_l1_le_t e
    have hfL1 : |f1| + |f2| ≤ f0 := gbit_effect_l1_le_t f
    have hBound : |e1 * (f1 + f2) + e2 * (f1 - f2)| ≤ e0 * f0 := by
      calc
        |e1 * (f1 + f2) + e2 * (f1 - f2)|
            ≤ |e1 * (f1 + f2)| + |e2 * (f1 - f2)| := abs_add_le _ _
        _ = |e1| * |f1 + f2| + |e2| * |f1 - f2| := by rw [abs_mul, abs_mul]
        _ ≤ |e1| * (|f1| + |f2|) + |e2| * (|f1| + |f2|) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (abs_add_le f1 f2) (abs_nonneg e1))
            (mul_le_mul_of_nonneg_left (abs_sub f1 f2) (abs_nonneg e2))
        _ = (|e1| + |e2|) * (|f1| + |f2|) := by ring
        _ ≤ e0 * f0 :=
          mul_le_mul heL1 hfL1
            (add_nonneg (abs_nonneg f1) (abs_nonneg f2))
            ((add_nonneg (abs_nonneg e1) (abs_nonneg e2)).trans heL1)
    linarith [neg_abs_le (e1 * (f1 + f2) + e2 * (f1 - f2)), hBound]
  unit_one := rfl

/-- **Exact PR-Box CHSH Saturation (`prBox_chsh_eq_four`):**
`prBoxState` attains the algebraic ceiling `CHSH = 4` on `(gbitEffX, gbitEffY)`. -/
theorem prBox_chsh_eq_four :
    gbitBipartiteComposite.chshValue gbitEffX gbitEffY gbitEffX gbitEffY prBoxState = 4 := by
  simp only [BipartiteComposite.chshValue, BipartiteComposite.chshForm,
    LinearMap.sub_apply, LinearMap.add_apply]
  change gbitProdForm gbitEffX.signedForm gbitEffX.signedForm prBoxMat +
      gbitProdForm gbitEffX.signedForm gbitEffY.signedForm prBoxMat +
      gbitProdForm gbitEffY.signedForm gbitEffX.signedForm prBoxMat -
      gbitProdForm gbitEffY.signedForm gbitEffY.signedForm prBoxMat = 4
  simp [gbitProdForm_apply, gbitEffX_signedForm, gbitEffY_signedForm, prBoxMat,
    Pi.single_apply]
  norm_num

/-- Every quantum binary effect `e` has a Hermitian signed observable `A = rieszHerm e.signedForm`
satisfying operator contraction `1 - A^2 ≥ 0`. -/
theorem effect_signedForm_one_sub_sq_psd {n : Type*} [Fintype n] [DecidableEq n]
    (e : Effect (quantumBaseNormSpace n)) :
    IsHermitian (rieszHerm e.signedForm) ∧
      IsPosSemidef (1 - rieszHerm e.signedForm * rieszHerm e.signedForm) := by
  let E : Matrix n n ℂ := rieszHerm e.form
  have hE : IsPosSemidef E := rieszHerm_psd_of_nonneg fun y hy => e.nonneg_on_pos hy
  have h1E : IsPosSemidef (1 - E) := by
    have hEq : (1 : Matrix n n ℂ) - E = rieszHerm e.complement.form := (rieszHerm_unit_sub e.form).symm
    rw [hEq]
    exact rieszHerm_psd_of_nonneg fun y hy => e.complement.nonneg_on_pos hy
  have hA_herm : IsHermitian (((2 : ℝ) : ℂ) • E - 1) := (hE.1.smul_real 2).sub isHermitian_one
  have hA_eq : rieszHerm e.signedForm = ((2 : ℝ) : ℂ) • E - 1 := by
    refine rieszHerm_eq_of_trace_re e.signedForm hA_herm fun X => ?_
    rw [e.signedForm_apply, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, ← rieszHerm_eval e.form X]
    rfl
  let w := spectralWitnessOfHermitian hE.1
  let w1E : SpectralWitness (1 - E) :=
    { U := w.U
      unitary := w.unitary
      eigs := fun i => 1 - w.eigs i
      decomp := by
        calc
          1 - E = w.U * (1 : Matrix n n ℂ) * w.Uᴴ -
              w.U * Matrix.diagonal (fun i => (w.eigs i : ℂ)) * w.Uᴴ := by
            rw [Matrix.mul_one, w.unitary.2, ← w.decomp]
          _ = w.U * (1 - Matrix.diagonal (fun i => (w.eigs i : ℂ))) * w.Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = w.U * Matrix.diagonal (fun i => ((1 - w.eigs i : ℝ) : ℂ)) * w.Uᴴ := by
            congr 2
            ext i j
            by_cases h : i = j
            · subst h; simp
            · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h] }
  have hA_func : rieszHerm e.signedForm = w.funcApply (fun x => 2 * x - 1) := by
    rw [hA_eq]
    calc
      ((2 : ℝ) : ℂ) • E - 1
          = w.U * (((2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (w.eigs i : ℂ))) * w.Uᴴ -
              w.U * (1 : Matrix n n ℂ) * w.Uᴴ := by
        rw [Matrix.mul_one, w.unitary.2, Matrix.mul_smul, Matrix.smul_mul, ← w.decomp]
      _ = w.U * (((2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (w.eigs i : ℂ)) - 1) * w.Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = w.funcApply (fun x => 2 * x - 1) := by
        dsimp [SpectralWitness.funcApply]
        congr 2
        ext i j
        by_cases h : i = j
        · subst h; simp [Complex.ofReal_sub, Complex.ofReal_mul]
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hOneSubSq : 1 - rieszHerm e.signedForm * rieszHerm e.signedForm =
      w.funcApply (fun x => 1 - (2 * x - 1) * (2 * x - 1)) := by
    rw [hA_func, w.funcApply_mul]
    calc
      1 - w.funcApply (fun x => (2 * x - 1) * (2 * x - 1))
          = w.U * (1 : Matrix n n ℂ) * w.Uᴴ -
              w.U * Matrix.diagonal (fun i => (((2 * w.eigs i - 1) * (2 * w.eigs i - 1) : ℝ) : ℂ)) * w.Uᴴ := by
        rw [Matrix.mul_one, w.unitary.2]; rfl
      _ = w.U * (1 - Matrix.diagonal (fun i => (((2 * w.eigs i - 1) * (2 * w.eigs i - 1) : ℝ) : ℂ))) * w.Uᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = w.funcApply (fun x => 1 - (2 * x - 1) * (2 * x - 1)) := by
        dsimp [SpectralWitness.funcApply]
        congr 2
        ext i j
        by_cases h : i = j
        · subst h; simp [Complex.ofReal_sub]
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  refine ⟨hA_eq ▸ hA_herm, ?_⟩
  rw [hOneSubSq]
  refine w.funcApply_psd fun i => ?_
  have h0 : 0 ≤ w.eigs i := w.eigs_nonneg hE i
  have h1 : 0 ≤ 1 - w.eigs i := w1E.eigs_nonneg h1E i
  nlinarith

/-- Elementary sum-of-squares upper Tsirelson bound for any Hermitian contractions `A₀, A₁, B₀, B₁`:
`Re Tr(chshOp A₀ A₁ B₀ B₁ * ρ) ≤ 2√2`. -/
theorem chshOp_tsirelson_upper {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ}
    (hA₀ : IsHermitian A₀) (hA₁ : IsHermitian A₁)
    (hB₀ : IsHermitian B₀) (hB₁ : IsHermitian B₁)
    (hA₀b : IsPosSemidef (1 - A₀ * A₀)) (hA₁b : IsPosSemidef (1 - A₁ * A₁))
    (hB₀b : IsPosSemidef (1 - B₀ * B₀)) (hB₁b : IsPosSemidef (1 - B₁ * B₁))
    (ρ : DensityState (m × n)) :
    (chshOp A₀ A₁ B₀ B₁ * ρ.mat).trace.re ≤ 2 * Real.sqrt 2 := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc_conj : star c = c := by simp [c]
  have hc_sq : c * c = ((1 / 2 : ℝ) : ℂ) := by
    simpa [c] using UmegakiDPI.inv_sqrt_two_sq_C
  have hc_two : (2 : ℂ) * c = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hR : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hspos.ne']
      linarith
    have hC := congrArg (fun r : ℝ => (r : ℂ)) hR
    simpa [c, Complex.ofReal_mul] using hC
  let M₁ : Matrix (m × n) (m × n) ℂ :=
    A₀ ⊗ₖ (1 : Matrix n n ℂ) - c • ((1 : Matrix m m ℂ) ⊗ₖ (B₀ + B₁))
  let M₂ : Matrix (m × n) (m × n) ℂ :=
    A₁ ⊗ₖ (1 : Matrix n n ℂ) - c • ((1 : Matrix m m ℂ) ⊗ₖ (B₀ - B₁))
  have hM₁_herm : M₁ᴴ = M₁ := by
    dsimp only [M₁]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      Matrix.conjTranspose_add, hA₀.eq, hB₀.eq, hB₁.eq, hc_conj]
  have hM₂_herm : M₂ᴴ = M₂ := by
    dsimp only [M₂]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sub, hA₁.eq, hB₀.eq, hB₁.eq, hc_conj]
  have hM₁_sq : M₁ᴴ * M₁ =
      (A₀ * A₀) ⊗ₖ (1 : Matrix n n ℂ) -
        ((Real.sqrt 2 : ℝ) : ℂ) • (A₀ ⊗ₖ (B₀ + B₁)) +
        ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ ((B₀ + B₁) * (B₀ + B₁))) := by
    rw [hM₁_herm]
    dsimp only [M₁]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hc_two]
    ring
  have hM₂_sq : M₂ᴴ * M₂ =
      (A₁ * A₁) ⊗ₖ (1 : Matrix n n ℂ) -
        ((Real.sqrt 2 : ℝ) : ℂ) • (A₁ ⊗ₖ (B₀ - B₁)) +
        ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ ((B₀ - B₁) * (B₀ - B₁))) := by
    rw [hM₂_herm]
    dsimp only [M₂]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hc_two]
    ring
  have hB_cancel : (B₀ + B₁) * (B₀ + B₁) + (B₀ - B₁) * (B₀ - B₁) =
      (2 : ℂ) • (B₀ * B₀ + B₁ * B₁) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hSOS :
      M₁ᴴ * M₁ + M₂ᴴ * M₂ +
        (1 - A₀ * A₀) ⊗ₖ (1 : Matrix n n ℂ) + (1 - A₁ * A₁) ⊗ₖ (1 : Matrix n n ℂ) +
        (1 : Matrix m m ℂ) ⊗ₖ (1 - B₀ * B₀) + (1 : Matrix m m ℂ) ⊗ₖ (1 - B₁ * B₁) =
      (4 : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) -
        ((Real.sqrt 2 : ℝ) : ℂ) • chshOp A₀ A₁ B₀ B₁ := by
    rw [hM₁_sq, hM₂_sq]
    have hHalfB :
        ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ ((B₀ + B₁) * (B₀ + B₁))) +
          ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix m m ℂ) ⊗ₖ ((B₀ - B₁) * (B₀ - B₁))) =
        (1 : Matrix m m ℂ) ⊗ₖ (B₀ * B₀) + (1 : Matrix m m ℂ) ⊗ₖ (B₁ * B₁) := by
      rw [← smul_add, ← kronecker_add_right_mat, hB_cancel, kronecker_smul_right_mat, smul_smul,
        kronecker_add_right_mat]
      have h1 : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by norm_num
      rw [h1, one_smul]
    ext p q
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    have hHB := congrFun (congrFun hHalfB (i, j)) (i', j')
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kronecker_apply, chshOp, ← Matrix.one_kronecker_one] at hHB ⊢
    linear_combination hHB
  have hSOS_psd : IsPosSemidef
      ((4 : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) -
        ((Real.sqrt 2 : ℝ) : ℂ) • chshOp A₀ A₁ B₀ B₁) := by
    rw [← hSOS]
    exact (((((IsPosSemidef.gram M₁).add (IsPosSemidef.gram M₂)).add
      (hA₀b.kronecker isPosSemidef_one)).add
      (hA₁b.kronecker isPosSemidef_one)).add
      (isPosSemidef_one.kronecker hB₀b)).add
      (isPosSemidef_one.kronecker hB₁b)
  have hTr := hSOS_psd.trace_mul_nonneg ρ.psd
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul] at hTr
  have h4 : ((4 : ℂ) * ρ.mat.trace).re = 4 := by
    rw [ρ.trace_one, mul_one]
    norm_num
  rw [h4] at hTr
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-- **Universal Finite-Dimensional Quantum Tsirelson Bound (`quantum_tsirelson_bound`):**
For EVERY finite-dimensional bipartite quantum composite `quantumBipartiteComposite m n`, EVERY
bipartite quantum state `s`, and ALL local binary POVM effects `a₀, a₁, b₀, b₁`, the operational
CHSH expectation value obeys `|CHSH| ≤ 2√2`. -/
theorem quantum_tsirelson_bound {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (s : State (quantumBaseNormSpace (m × n)))
    (a₀ a₁ : Effect (quantumBaseNormSpace m))
    (b₀ b₁ : Effect (quantumBaseNormSpace n)) :
    |(quantumBipartiteComposite m n).chshValue a₀ a₁ b₀ b₁ s| ≤ 2 * Real.sqrt 2 := by
  let A₀ := rieszHerm a₀.signedForm
  let A₁ := rieszHerm a₁.signedForm
  let B₀ := rieszHerm b₀.signedForm
  let B₁ := rieszHerm b₁.signedForm
  have hA₀ := effect_signedForm_one_sub_sq_psd a₀
  have hA₁ := effect_signedForm_one_sub_sq_psd a₁
  have hB₀ := effect_signedForm_one_sub_sq_psd b₀
  have hB₁ := effect_signedForm_one_sub_sq_psd b₁
  have hVal : (quantumBipartiteComposite m n).chshValue a₀ a₁ b₀ b₁ s =
      (chshOp A₀ A₁ B₀ B₁ * (stateToDensity s).mat).trace.re := by
    change ((A₀ ⊗ₖ B₀) * s.val.1).trace.re + ((A₀ ⊗ₖ B₁) * s.val.1).trace.re +
        ((A₁ ⊗ₖ B₀) * s.val.1).trace.re - ((A₁ ⊗ₖ B₁) * s.val.1).trace.re =
      (chshOp A₀ A₁ B₀ B₁ * s.val.1).trace.re
    dsimp only [chshOp]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, Complex.sub_re, Complex.add_re, Complex.add_re]
  rw [hVal]
  have hUpper : (chshOp A₀ A₁ B₀ B₁ * (stateToDensity s).mat).trace.re ≤ 2 * Real.sqrt 2 :=
    chshOp_tsirelson_upper hA₀.1 hA₁.1 hB₀.1 hB₁.1 hA₀.2 hA₁.2 hB₀.2 hB₁.2 (stateToDensity s)
  have hNegB₀ : IsPosSemidef (1 - (-B₀) * (-B₀)) := by simpa using hB₀.2
  have hNegB₁ : IsPosSemidef (1 - (-B₁) * (-B₁)) := by simpa using hB₁.2
  have hLowerRaw := chshOp_tsirelson_upper hA₀.1 hA₁.1 hB₀.1.neg hB₁.1.neg
    hA₀.2 hA₁.2 hNegB₀ hNegB₁ (stateToDensity s)
  have hNegChsh : chshOp A₀ A₁ (-B₀) (-B₁) = -chshOp A₀ A₁ B₀ B₁ := by
    ext p q
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    simp only [chshOp, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
    ring
  rw [hNegChsh, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at hLowerRaw
  exact abs_le.mpr ⟨by linarith, hUpper⟩

/-- **Strict Three-Tier Post-Quantum CHSH Separation (`prBox_strictly_post_quantum`):**
Jointly establishes in Lean:
1. Exact PR-box saturation `CHSH = 4` on `gbitBipartiteComposite`.
2. Strict violation of the classical Bell ceiling `2` (`¬ CHSHBounded gbitBipartiteComposite (fun _ => True)`).
3. Exact `QuantumL3` Bell-state attainment `CHSH = 2√2` on `quantumBipartiteComposite (Fin 2) (Fin 2)`.
4. Universal finite-dimensional quantum Tsirelson ceiling `|CHSH_Q| ≤ 2√2` across all `m, n` and
   all POVM effects (`quantum_tsirelson_bound`).
5. Strict hierarchy `2 < 2√2 < 4`, proving `OperationalSpace` DPI, Helstrom, and Firewall-2 laws
   strictly transcend finite-dimensional quantum theory. -/
theorem prBox_strictly_post_quantum :
    gbitBipartiteComposite.chshValue gbitEffX gbitEffY gbitEffX gbitEffY prBoxState = 4 ∧
    ¬ CHSHBounded gbitBipartiteComposite (fun _ => True) ∧
    (quantumBipartiteComposite (Fin 2) (Fin 2)).chshValue
      (involutionEffect chshA₀ chshA₀_involution)
      (involutionEffect chshA₁ chshA₁_involution)
      (involutionEffect chshB₀ chshB₀_involution)
      (involutionEffect chshB₁ chshB₁_involution)
      (densityToState bellPhiPlus) = 2 * Real.sqrt 2 ∧
    (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (s : State (quantumBaseNormSpace (m × n)))
      (a₀ a₁ : Effect (quantumBaseNormSpace m))
      (b₀ b₁ : Effect (quantumBaseNormSpace n)),
      |(quantumBipartiteComposite m n).chshValue a₀ a₁ b₀ b₁ s| ≤ 2 * Real.sqrt 2) ∧
    (2 < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 4) := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hNotBound : ¬ CHSHBounded gbitBipartiteComposite (fun _ => True) := by
    intro hBound
    have hPR := hBound prBoxState trivial gbitEffX gbitEffY gbitEffX gbitEffY
    rw [prBox_chsh_eq_four] at hPR
    norm_num at hPR
  have hBell : (quantumBipartiteComposite (Fin 2) (Fin 2)).chshValue
      (involutionEffect chshA₀ chshA₀_involution)
      (involutionEffect chshA₁ chshA₁_involution)
      (involutionEffect chshB₀ chshB₀_involution)
      (involutionEffect chshB₁ chshB₁_involution)
      (densityToState bellPhiPlus) = 2 * Real.sqrt 2 := by
    rw [chshValue_involutionEffect]
    exact bell_chsh_eq_two_sqrt_two.1
  exact ⟨prBox_chsh_eq_four, hNotBound, hBell,
    fun _ _ _ _ _ _ s a₀ a₁ b₀ b₁ => quantum_tsirelson_bound s a₀ a₁ b₀ b₁,
    ⟨by linarith, by linarith⟩⟩

end PostQuantumGbit

/-!
## Rung 3: Substrate-Universal BBLW (2007) Generalized No-Broadcasting Simplex Obstruction
-/

section GeneralizedNoBroadcasting

/-- Intrinsic convex-geometric extreme-state predicate on any `BaseNormSpace`. -/
def IsExtremeState {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (e : State B) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ s₁ s₂ : State B,
    e.val = (1 - lam) • s₁.val + lam • s₂.val → s₁ = e ∧ s₂ = e

/-- **Four-State Midpoint Non-Simpliciality Criterion (Family Form):**
Sufficient substrate-universal BBLW (2007) no-broadcasting obstruction: if four
`UniqueProductMarginal` states in `Fam` satisfy an equal-midpoint affine degeneracy
`e₁ + e₂ = e₃ + e₄` while their self-products separate `e₁⊗e₁ + e₂⊗e₂ ≠ e₃⊗e₃ + e₄⊗e₄`, then
NO `PositiveUnitMap B B₂` can broadcast `Fam`. -/
theorem no_broadcast_of_non_simplicial_family {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂) (Fam : State B → Prop)
    (e₁ e₂ e₃ e₄ : State B)
    (hf₁ : Fam e₁) (hf₂ : Fam e₂) (hf₃ : Fam e₃) (hf₄ : Fam e₄)
    (huniq₁ : UniqueProductMarginal C e₁)
    (huniq₂ : UniqueProductMarginal C e₂)
    (huniq₃ : UniqueProductMarginal C e₃)
    (huniq₄ : UniqueProductMarginal C e₄)
    (haff : e₁.val + e₂.val = e₃.val + e₄.val)
    (hprod_ne : (C.prodState e₁ e₁).val + (C.prodState e₂ e₂).val ≠
      (C.prodState e₃ e₃).val + (C.prodState e₄ e₄).val)
    (Φ : PositiveUnitMap B B₂) :
    ¬ Broadcasts C Fam Φ := by
  intro hB
  have h1 : Φ.applyState e₁ = C.prodState e₁ e₁ := huniq₁ _ (hB e₁ hf₁).1 (hB e₁ hf₁).2
  have h2 : Φ.applyState e₂ = C.prodState e₂ e₂ := huniq₂ _ (hB e₂ hf₂).1 (hB e₂ hf₂).2
  have h3 : Φ.applyState e₃ = C.prodState e₃ e₃ := huniq₃ _ (hB e₃ hf₃).1 (hB e₃ hf₃).2
  have h4 : Φ.applyState e₄ = C.prodState e₄ e₄ := huniq₄ _ (hB e₄ hf₄).1 (hB e₄ hf₄).2
  apply hprod_ne
  calc
    (C.prodState e₁ e₁).val + (C.prodState e₂ e₂).val
        = Φ.map e₁.val + Φ.map e₂.val := by rw [← h1, ← h2]; rfl
    _ = Φ.map (e₁.val + e₂.val) := (map_add Φ.map _ _).symm
    _ = Φ.map (e₃.val + e₄.val) := by rw [haff]
    _ = Φ.map e₃.val + Φ.map e₄.val := map_add Φ.map _ _
    _ = (C.prodState e₃ e₃).val + (C.prodState e₄ e₄).val := by rw [← h3, ← h4]; rfl

/-- **Four-State Midpoint Non-Simpliciality Criterion (`no_universal_broadcast_of_non_simplicial`):**
Sufficient BBLW (2007) no-broadcasting obstruction specializing
`no_broadcast_of_non_simplicial_family` to universal broadcasting (`Fam := fun _ => True`),
instantiated below for the square-base `gbit`. -/
theorem no_universal_broadcast_of_non_simplicial {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂)
    (e₁ e₂ e₃ e₄ : State B)
    (huniq₁ : UniqueProductMarginal C e₁)
    (huniq₂ : UniqueProductMarginal C e₂)
    (huniq₃ : UniqueProductMarginal C e₃)
    (huniq₄ : UniqueProductMarginal C e₄)
    (haff : e₁.val + e₂.val = e₃.val + e₄.val)
    (hprod_ne : (C.prodState e₁ e₁).val + (C.prodState e₂ e₂).val ≠
      (C.prodState e₃ e₃).val + (C.prodState e₄ e₄).val)
    (Φ : PositiveUnitMap B B₂) :
    ¬ Broadcasts C (fun _ => True) Φ :=
  no_broadcast_of_non_simplicial_family C (fun _ => True) e₁ e₂ e₃ e₄
    trivial trivial trivial trivial huniq₁ huniq₂ huniq₃ huniq₄ haff hprod_ne Φ

/-- Signed coordinate effect `(t + signOf s * v_k) / 2` for axis `k ∈ {1, 2}` on `gbitBaseNormSpace`. -/
noncomputable def gbitAxisEffect (useY : Bool) (s : Bool) : Effect gbitBaseNormSpace :=
  if useY then (if s then gbitEffY else gbitEffY.complement)
  else (if s then gbitEffX else gbitEffX.complement)

theorem signOf_not (b : Bool) : signOf (!b) = -signOf b := by
  cases b <;> simp [signOf]

theorem gbitAxisEffect_coord (useY s : Bool) (i : Fin 3) :
    (gbitAxisEffect useY s).form (Pi.single i 1) =
      if i = 0 then (1 / 2 : ℝ)
      else if i = (if useY then (2 : Fin 3) else 1) then signOf s / 2 else 0 := by
  cases useY <;> cases s <;> fin_cases i <;>
    simp [gbitAxisEffect, gbitEffX, gbitEffY, Effect.complement, gbitBaseNormSpace, gbitUnit,
      signOf] <;>
    norm_num

theorem gbitProdForm_axisEffect (useY₁ useY₂ s₁ s₂ : Bool) (M : GbitBip) :
    gbitProdForm (gbitAxisEffect useY₁ s₁).form (gbitAxisEffect useY₂ s₂).form M =
      (1 / 4 : ℝ) * (M 0 0 + signOf s₁ * M (if useY₁ then 2 else 1) 0 +
        signOf s₂ * M 0 (if useY₂ then 2 else 1) +
        signOf s₁ * signOf s₂ * M (if useY₁ then 2 else 1) (if useY₂ then 2 else 1)) := by
  rw [gbitProdForm_apply]
  simp only [Fin.sum_univ_three, gbitAxisEffect_coord]
  cases useY₁ <;> cases useY₂ <;> simp <;> ring

theorem gbit_bip_entry_eq_prod_of_extreme_marginals (M : GbitBip) (hM : gbitBipPos M)
    (h00 : M 0 0 = 1) (useY₁ useY₂ : Bool) (s₁ s₂ : Bool)
    (hL : M (if useY₁ then 2 else 1) 0 = signOf s₁)
    (hR : M 0 (if useY₂ then 2 else 1) = signOf s₂) :
    M (if useY₁ then 2 else 1) (if useY₂ then 2 else 1) = signOf s₁ * signOf s₂ := by
  have hPlus := hM (gbitAxisEffect useY₁ (!s₁)) (gbitAxisEffect useY₂ true)
  have hMinus := hM (gbitAxisEffect useY₁ (!s₁)) (gbitAxisEffect useY₂ false)
  rw [gbitProdForm_axisEffect, h00, hL, hR, signOf_not] at hPlus hMinus
  have hsq : signOf s₁ * signOf s₁ = 1 := signOf_sq s₁
  have hst : signOf true = 1 := rfl
  have hsf : signOf false = -1 := rfl
  rw [hst] at hPlus
  rw [hsf] at hMinus
  have hMulEq : signOf s₁ * M (if useY₁ then 2 else 1) (if useY₂ then 2 else 1) = signOf s₂ := by
    nlinarith
  calc
    M (if useY₁ then 2 else 1) (if useY₂ then 2 else 1)
        = (signOf s₁ * signOf s₁) * M (if useY₁ then 2 else 1) (if useY₂ then 2 else 1) := by
      rw [hsq, one_mul]
    _ = signOf s₁ * (signOf s₁ * M (if useY₁ then 2 else 1) (if useY₂ then 2 else 1)) := by ring
    _ = signOf s₁ * signOf s₂ := by rw [hMulEq]

/-- **Square Vertices are Extreme with Unique Product Marginals (`gbit_extreme_unique_product_marginal`):**
Every square vertex `gbitVertex a b = (1, ±1, ±1)` is an extreme state of `gbitBaseNormSpace` AND
satisfies `UniqueProductMarginal gbitBipartiteComposite`. -/
theorem gbit_extreme_unique_product_marginal (a b : Bool) :
    IsExtremeState gbitBaseNormSpace (gbitVertex a b) ∧
      UniqueProductMarginal gbitBipartiteComposite (gbitVertex a b) := by
  constructor
  · intro lam h0 h1 s₁ s₂ hEq
    have hs10 : s₁.val 0 = 1 := s₁.unit_one
    have hs20 : s₂.val 0 = 1 := s₂.unit_one
    have hs11 : |s₁.val 1| ≤ 1 := hs10 ▸ s₁.pos.1
    have hs12 : |s₁.val 2| ≤ 1 := hs10 ▸ s₁.pos.2
    have hs21 : |s₂.val 1| ≤ 1 := hs20 ▸ s₂.pos.1
    have hs22 : |s₂.val 2| ≤ 1 := hs20 ▸ s₂.pos.2
    have hEq1 : signOf a = (1 - lam) * s₁.val 1 + lam * s₂.val 1 := congrFun hEq 1
    have hEq2 : signOf b = (1 - lam) * s₁.val 2 + lam * s₂.val 2 := congrFun hEq 2
    have hx : s₁.val 1 = signOf a ∧ s₂.val 1 = signOf a := by
      cases a <;> simp only [signOf, ↓reduceIte, Bool.false_eq_true] at hEq1 ⊢
      · constructor <;> nlinarith [neg_abs_le (s₁.val 1), neg_abs_le (s₂.val 1)]
      · constructor <;> nlinarith [le_abs_self (s₁.val 1), le_abs_self (s₂.val 1)]
    have hy : s₁.val 2 = signOf b ∧ s₂.val 2 = signOf b := by
      cases b <;> simp only [signOf, ↓reduceIte, Bool.false_eq_true] at hEq2 ⊢
      · constructor <;> nlinarith [neg_abs_le (s₁.val 2), neg_abs_le (s₂.val 2)]
      · constructor <;> nlinarith [le_abs_self (s₁.val 2), le_abs_self (s₂.val 2)]
    constructor
    · apply State.ext; ext i; fin_cases i
      · exact hs10
      · exact hx.1
      · exact hy.1
    · apply State.ext; ext i; fin_cases i
      · exact hs20
      · exact hx.2
      · exact hy.2
  · intro ρ hL hR
    have h00 : ρ.val 0 0 = 1 := ρ.unit_one
    have h10 : ρ.val 1 0 = signOf a := congrFun (congrArg State.val hL) 1
    have h20 : ρ.val 2 0 = signOf b := congrFun (congrArg State.val hL) 2
    have h01 : ρ.val 0 1 = signOf a := congrFun (congrArg State.val hR) 1
    have h02 : ρ.val 0 2 = signOf b := congrFun (congrArg State.val hR) 2
    have h11 : ρ.val 1 1 = signOf a * signOf a :=
      gbit_bip_entry_eq_prod_of_extreme_marginals ρ.val ρ.pos h00 false false a a h10 h01
    have h12 : ρ.val 1 2 = signOf a * signOf b :=
      gbit_bip_entry_eq_prod_of_extreme_marginals ρ.val ρ.pos h00 false true a b h10 h02
    have h21 : ρ.val 2 1 = signOf b * signOf a :=
      gbit_bip_entry_eq_prod_of_extreme_marginals ρ.val ρ.pos h00 true false b a h20 h01
    have h22 : ρ.val 2 2 = signOf b * signOf b :=
      gbit_bip_entry_eq_prod_of_extreme_marginals ρ.val ρ.pos h00 true true b b h20 h02
    apply State.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gbitBipartiteComposite, gbitVertex, h00, h10, h20, h01, h02, h11, h12, h21, h22]

/-- **Post-Quantum No-Broadcasting (`gbit_no_universal_broadcast`):**
No operational channel `Φ : PositiveUnitMap gbitBaseNormSpace gbitBipBaseNormSpace` can
broadcast all `gbit` states. -/
theorem gbit_no_universal_broadcast
    (Φ : PositiveUnitMap gbitBaseNormSpace gbitBipBaseNormSpace) :
    ¬ Broadcasts gbitBipartiteComposite (fun _ => True) Φ := by
  refine no_universal_broadcast_of_non_simplicial gbitBipartiteComposite
    (gbitVertex true true) (gbitVertex false false)
    (gbitVertex true false) (gbitVertex false true)
    (gbit_extreme_unique_product_marginal true true).2
    (gbit_extreme_unique_product_marginal false false).2
    (gbit_extreme_unique_product_marginal true false).2
    (gbit_extreme_unique_product_marginal false true).2
    ?_ ?_ Φ
  · ext i
    fin_cases i <;> simp [gbitVertex, signOf]
  · intro hEq
    have h12 := congrFun (congrFun hEq 1) 2
    simp [gbitBipartiteComposite, gbitVertex, signOf] at h12
    norm_num at h12

/-- **Three-Regime Broadcasting Separation (`three_regime_broadcast_separation`):**
Unifies all three operational regimes inside `OperationalSpace`:
1. Classical `L2` simplex IS universally broadcastable (`l2_universal_broadcastable`).
2. Quantum `L3` qubit admits NO universal operational broadcasting channel.
3. Post-quantum `gbit` square admits NO universal operational broadcasting channel. -/
theorem three_regime_broadcast_separation :
    (∃ Φ : PositiveUnitMap (classicalBaseNormSpace (Fin 2))
        (classicalBaseNormSpace (Fin 2 × Fin 2)),
      Broadcasts (classicalBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) Φ) ∧
    (∀ Φ : PositiveUnitMap (quantumBaseNormSpace (Fin 2))
        (quantumBaseNormSpace (Fin 2 × Fin 2)),
      ¬ Broadcasts (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) Φ) ∧
    (∀ Φ : PositiveUnitMap gbitBaseNormSpace gbitBipBaseNormSpace,
      ¬ Broadcasts gbitBipartiteComposite (fun _ => True) Φ) :=
  ⟨⟨classicalBroadcastChannel (Fin 2), l2_universal_broadcastable (Fin 2)⟩,
   fun Φ => no_broadcasting_of_dist_expansion (quantumBipartiteComposite (Fin 2) (Fin 2))
     (fun _ => True) Φ trivial trivial
     (pure_uniqueProductMarginal ket0 ket0_norm)
     (pure_uniqueProductMarginal plusVec plusVec_norm)
     quantum_baseDist_zeroQubit_plusState_expands,
   gbit_no_universal_broadcast⟩

end GeneralizedNoBroadcasting

/-!
## Rung 4: Honest Axiomatic Modular / KMS Relative-Entropy Interface (Type II–III Mathlib Wall)

What is **not** constructed here (documented explicitly as an open Mathlib infrastructure frontier):
Tomita–Takesaki modular automorphism theory (`Δ^{it}`), spatial derivatives, and Araki–Kosaki
relative entropy on infinite-dimensional Type II–III von Neumann algebras. Instead of smuggling any
axioms, `ContractiveDivergenceSystem` specifies the exact operational contract (base-norm space,
support-domination domain, nonnegative divergence obeying DPI under a channel class and a Pinsker
lower bound `2 * baseDist² ≤ D`), derives conditional `ε`-pass-through stability, zero-loss
isometry, and Firewall 2 universally, and instantiates the interface non-vacuously with
`UmegakiDPI` in finite dimension.
-/

section ModularDivergenceInterface

/-- Substrate-universal operational interface for a contractive relative-entropy / divergence
system over a `BaseNormSpace V`, equipped with an admissible-pair domain `Dom`, an admissible
channel family `Chan`, DPI, nonnegativity, and a Pinsker lower bound `2 * baseDist² ≤ D`. -/
structure ContractiveDivergenceSystem (V : Type u) [AddCommGroup V] [Module ℝ V] where
  B : BaseNormSpace V
  Dom : State B → State B → Prop
  D : State B → State B → ℝ
  D_nonneg : ∀ ρ σ : State B, Dom ρ σ → 0 ≤ D ρ σ
  pinsker : ∀ ρ σ : State B, Dom ρ σ → 2 * (B.baseDist ρ.val σ.val) ^ 2 ≤ D ρ σ
  Chan : Type v
  toChannel : Chan → PositiveUnitMap B B
  dom_pres : ∀ (Φ : Chan) (ρ σ : State B),
    Dom ρ σ → Dom ((toChannel Φ).applyState ρ) ((toChannel Φ).applyState σ)
  dpi : ∀ (Φ : Chan) (ρ σ : State B),
    Dom ρ σ → D ((toChannel Φ).applyState ρ) ((toChannel Φ).applyState σ) ≤ D ρ σ

/-- Divergence drop bounds from `S.dom_pres`, `S.D_nonneg`, and `S.dpi`: for any admissible pair
`S.Dom ρ π`, the post-channel divergence stays nonnegative and the divergence drop
`ΔD := D(ρ ‖ π) - D(Φ(ρ) ‖ Φ(π))` lies in `[0, D(ρ ‖ π)]`. -/
theorem contractiveDivergence_drop_bounds {V : Type u} [AddCommGroup V] [Module ℝ V]
    (S : ContractiveDivergenceSystem.{u, v} V) (Φ : S.Chan) {ρ π : State S.B}
    (hDom : S.Dom ρ π) :
    0 ≤ S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π) ∧
      0 ≤ S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π) ∧
      S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π) ≤ S.D ρ π := by
  have hImgDom := S.dom_pres Φ ρ π hDom
  have hImgNN := S.D_nonneg _ _ hImgDom
  have hDpi := S.dpi Φ ρ π hDom
  exact ⟨hImgNN, sub_nonneg.mpr hDpi, by linarith⟩

/-- Pinsker square-root base-distance bound on any `ContractiveDivergenceSystem`. -/
theorem contractiveDivergence_baseDist_le_sqrt {V : Type u} [AddCommGroup V] [Module ℝ V]
    (S : ContractiveDivergenceSystem.{u, v} V) {ρ σ : State S.B} {ε : ℝ}
    (hDom : S.Dom ρ σ) (hLe : S.D ρ σ ≤ ε) :
    S.B.baseDist ρ.val σ.val ≤ Real.sqrt (ε / 2) := by
  have hP := S.pinsker ρ σ hDom
  have hSq : (S.B.baseDist ρ.val σ.val) ^ 2 ≤ ε / 2 := by linarith
  exact Real.le_sqrt_of_sq_le hSq

/-- **Classical KL Special-Case Bridge (`jrsww_of_classical_kl_recovery`):**
Classical relative entropy obeys the stronger chain inequality `D_KL(p ‖ R(T p)) ≤ ΔD`
(`OpenFrontier.InfiniteDimAndRecovery.petz_kl_chain_ineq`), which via `S.pinsker` implies the
universal JRSWW / Fuchs–van de Graaf recovery contract `2 * baseDist(ρ, R(Φ ρ))² ≤ ΔD`.
In general non-commutative quantum / von Neumann settings (Umegaki / Araki relative entropy),
`D(ρ ‖ R(Φ ρ)) ≤ ΔD` is FALSE in general; the valid universal recovery contract is the JRSWW /
Fuchs–van de Graaf inequality `2 * baseDist(ρ, R(Φ ρ))² ≤ -2 log F(ρ, R(Φ ρ)) ≤ ΔD`. -/
theorem jrsww_of_classical_kl_recovery {V : Type u} [AddCommGroup V] [Module ℝ V]
    (S : ContractiveDivergenceSystem.{u, v} V)
    (Φ : S.Chan) (R : PositiveUnitMap S.B S.B) (ρ π : State S.B)
    (hDomRec : S.Dom ρ (R.applyState ((S.toChannel Φ).applyState ρ)))
    (hClassicalKL : S.D ρ (R.applyState ((S.toChannel Φ).applyState ρ)) ≤
      S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π)) :
    2 * (S.B.baseDist ρ.val (R.applyState ((S.toChannel Φ).applyState ρ)).val) ^ 2 ≤
      S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π) :=
  (S.pinsker ρ (R.applyState ((S.toChannel Φ).applyState ρ)) hDomRec).trans hClassicalKL

/-- **Conditional `ε`-Pass-Through Stability on Any `ContractiveDivergenceSystem`:**
Under the mathematically valid JRSWW / Fuchs–van de Graaf recovery contract
`2 * baseDist(ρ, R(Φ ρ))² ≤ D(ρ ‖ π) - D(Φ ρ ‖ Φ π)` (valid for both classical KL via
`jrsww_of_classical_kl_recovery` and non-commutative quantum Umegaki / Araki relative entropy,
unlike the false non-commutative inequality `D(ρ ‖ R(Φ ρ)) ≤ ΔD`), `S.dom_pres`, `S.D_nonneg`, and
`S.dpi` certify `0 ≤ ΔD_ρ ≤ D(ρ ‖ π)` and `0 ≤ ΔD_σ ≤ D(σ ‖ π)`, yielding both recovery error
bounds `baseDist(ρ, R(Φ ρ)) ≤ √(ε₁ / 2)`, `baseDist(σ, R(Φ σ)) ≤ √(ε₂ / 2)` and the operational
`ε`-pass-through distinguishability floor
`baseDist ρ σ - (√(ε₁ / 2) + √(ε₂ / 2)) ≤ baseDist (Φ ρ) (Φ σ)`. -/
theorem contractiveDivergence_epsilon_passthrough_stability {V : Type u}
    [AddCommGroup V] [Module ℝ V]
    (S : ContractiveDivergenceSystem.{u, v} V)
    (Φ : S.Chan) (R : PositiveUnitMap S.B S.B)
    (ρ σ π : State S.B) {ε₁ ε₂ : ℝ}
    (hDomρ : S.Dom ρ π)
    (hDomσ : S.Dom σ π)
    (hRecρ : 2 * (S.B.baseDist ρ.val (R.applyState ((S.toChannel Φ).applyState ρ)).val) ^ 2 ≤
      S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π))
    (hRecσ : 2 * (S.B.baseDist σ.val (R.applyState ((S.toChannel Φ).applyState σ)).val) ^ 2 ≤
      S.D σ π - S.D ((S.toChannel Φ).applyState σ) ((S.toChannel Φ).applyState π))
    (hDropρ : S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π) ≤ ε₁)
    (hDropσ : S.D σ π - S.D ((S.toChannel Φ).applyState σ) ((S.toChannel Φ).applyState π) ≤ ε₂) :
    (0 ≤ S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π) ∧
      0 ≤ S.D σ π - S.D ((S.toChannel Φ).applyState σ) ((S.toChannel Φ).applyState π)) ∧
    (S.B.baseDist ρ.val (R.applyState ((S.toChannel Φ).applyState ρ)).val ≤ Real.sqrt (ε₁ / 2) ∧
      S.B.baseDist σ.val (R.applyState ((S.toChannel Φ).applyState σ)).val ≤ Real.sqrt (ε₂ / 2)) ∧
    S.B.baseDist ρ.val σ.val - (Real.sqrt (ε₁ / 2) + Real.sqrt (ε₂ / 2)) ≤
      S.B.baseDist ((S.toChannel Φ).applyState ρ).val ((S.toChannel Φ).applyState σ).val := by
  have hDropBoundsρ := contractiveDivergence_drop_bounds S Φ hDomρ
  have hDropBoundsσ := contractiveDivergence_drop_bounds S Φ hDomσ
  have hSqρ : (S.B.baseDist ρ.val (R.applyState ((S.toChannel Φ).applyState ρ)).val) ^ 2 ≤ ε₁ / 2 := by
    linarith
  have hSqσ : (S.B.baseDist σ.val (R.applyState ((S.toChannel Φ).applyState σ)).val) ^ 2 ≤ ε₂ / 2 := by
    linarith
  have hBρ : S.B.baseDist ρ.val (R.applyState ((S.toChannel Φ).applyState ρ)).val ≤
      Real.sqrt (ε₁ / 2) :=
    Real.le_sqrt_of_sq_le hSqρ
  have hBσ : S.B.baseDist σ.val (R.applyState ((S.toChannel Φ).applyState σ)).val ≤
      Real.sqrt (ε₂ / 2) :=
    Real.le_sqrt_of_sq_le hSqσ
  have hDPI := R.baseDist_dpi ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState σ)
  have hTri1 := S.B.baseDist_triangle ρ.val
    (R.applyState ((S.toChannel Φ).applyState ρ)).val σ.val
  have hTri2 := S.B.baseDist_triangle
    (R.applyState ((S.toChannel Φ).applyState ρ)).val
    (R.applyState ((S.toChannel Φ).applyState σ)).val σ.val
  rw [S.B.baseDist_symm (R.applyState ((S.toChannel Φ).applyState σ)).val σ.val] at hTri2
  exact ⟨⟨hDropBoundsρ.2.1, hDropBoundsσ.2.1⟩, ⟨hBρ, hBσ⟩, by linarith⟩

/-- Zero divergence drop under the JRSWW / Fuchs–van de Graaf recovery contract on a separated
`ContractiveDivergenceSystem` forces exact state recovery (`R(Φ ρ) = ρ`, `R(Φ σ) = σ`) AND exact
`baseDist` pass-through isometry. -/
theorem contractiveDivergence_exact_recovery_isometry {V : Type u}
    [AddCommGroup V] [Module ℝ V]
    (S : ContractiveDivergenceSystem.{u, v} V)
    (hSep : S.B.IsSeparated)
    (Φ : S.Chan) (R : PositiveUnitMap S.B S.B)
    (ρ σ π : State S.B)
    (hDomρ : S.Dom ρ π)
    (hDomσ : S.Dom σ π)
    (hRecρ : 2 * (S.B.baseDist ρ.val (R.applyState ((S.toChannel Φ).applyState ρ)).val) ^ 2 ≤
      S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π))
    (hRecσ : 2 * (S.B.baseDist σ.val (R.applyState ((S.toChannel Φ).applyState σ)).val) ^ 2 ≤
      S.D σ π - S.D ((S.toChannel Φ).applyState σ) ((S.toChannel Φ).applyState π))
    (hZeroρ : S.D ρ π - S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState π) = 0)
    (hZeroσ : S.D σ π - S.D ((S.toChannel Φ).applyState σ) ((S.toChannel Φ).applyState π) = 0) :
    R.applyState ((S.toChannel Φ).applyState ρ) = ρ ∧
    R.applyState ((S.toChannel Φ).applyState σ) = σ ∧
    S.B.baseDist ((S.toChannel Φ).applyState ρ).val ((S.toChannel Φ).applyState σ).val =
      S.B.baseDist ρ.val σ.val := by
  have hStab := contractiveDivergence_epsilon_passthrough_stability S Φ R ρ σ π
    hDomρ hDomσ hRecρ hRecσ (le_of_eq hZeroρ) (le_of_eq hZeroσ)
  simp only [zero_div, Real.sqrt_zero, add_zero, sub_zero] at hStab
  have hDistρ0 : S.B.baseDist ρ.val (R.applyState ((S.toChannel Φ).applyState ρ)).val = 0 :=
    le_antisymm hStab.2.1.1 (S.B.baseDist_nonneg _ _)
  have hDistσ0 : S.B.baseDist σ.val (R.applyState ((S.toChannel Φ).applyState σ)).val = 0 :=
    le_antisymm hStab.2.1.2 (S.B.baseDist_nonneg _ _)
  have hNormρ0 : S.B.baseSeminorm (ρ.val - (R.applyState ((S.toChannel Φ).applyState ρ)).val) = 0 := by
    unfold BaseNormSpace.baseDist at hDistρ0
    linarith
  have hNormσ0 : S.B.baseSeminorm (σ.val - (R.applyState ((S.toChannel Φ).applyState σ)).val) = 0 := by
    unfold BaseNormSpace.baseDist at hDistσ0
    linarith
  have hEqρ : R.applyState ((S.toChannel Φ).applyState ρ) = ρ :=
    State.ext (sub_eq_zero.mp (hSep _ hNormρ0)).symm
  have hEqσ : R.applyState ((S.toChannel Φ).applyState σ) = σ :=
    State.ext (sub_eq_zero.mp (hSep _ hNormσ0)).symm
  exact ⟨hEqρ, hEqσ, le_antisymm ((S.toChannel Φ).baseDist_dpi ρ σ) hStab.2.2⟩

/-- **Universal Firewall 2 for Any `ContractiveDivergenceSystem` (`contractiveDivergence_firewall`):**
Even holding full divergence DPI and Pinsker bounds on any `ContractiveDivergenceSystem`, the
dynamical law never entails `Becoming.Unrestricted`. -/
theorem contractiveDivergence_firewall {V : Type u} [AddCommGroup V] [Module ℝ V]
    {Pos F : Type} (S : ContractiveDivergenceSystem.{u, v} V)
    (p : Pos) (f : F) (adverse : Pos → Nat → F → Prop)
    (hadverse : ¬ Becoming.Unrestricted adverse) :
    ¬ (∀ (_ : Unit) (sig : Pos → Nat → F → Prop),
        ((∀ (Φ : S.Chan) (ρ σ : State S.B), S.Dom ρ σ →
            S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState σ) ≤ S.D ρ σ) ∧
          (∀ (ρ σ : State S.B), S.Dom ρ σ →
            2 * (S.B.baseDist ρ.val σ.val) ^ 2 ≤ S.D ρ σ)) →
        Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted adverse := by
  let w : MetaethicalFirewallWitness Pos F Unit :=
    { Law := fun _ =>
        (∀ (Φ : S.Chan) (ρ σ : State S.B), S.Dom ρ σ →
          S.D ((S.toChannel Φ).applyState ρ) ((S.toChannel Φ).applyState σ) ≤ S.D ρ σ) ∧
        (∀ (ρ σ : State S.B), S.Dom ρ σ →
          2 * (S.B.baseDist ρ.val σ.val) ^ 2 ≤ S.D ρ σ)
      d := ()
      holds := ⟨S.dpi, S.pinsker⟩
      p := p
      f := f
      adverseEval := adverse
      notUnrestricted := hadverse }
  exact metaethical_firewall_universal w

/-- **Finite-Dimensional Quantum Instantiation (`umegakiContractiveDivergenceSystem`):**
Concrete non-vacuous model of `ContractiveDivergenceSystem` over `quantumBaseNormSpace n`,
powered by `UmegakiDPI.umegakiRelEnt`, `umegakiRelEnt_dpi_kraus`, and
`two_mul_baseDist_sq_le_umegakiRelEnt` across all finite-Kraus-rank CPTP channels. -/
noncomputable def umegakiContractiveDivergenceSystem (n : Type) [Fintype n] [DecidableEq n] :
    ContractiveDivergenceSystem.{0, 0} (HermMat n) where
  B := quantumBaseNormSpace n
  Dom ρ σ := UmegakiDPI.SupportLe (stateToDensity ρ).mat (stateToDensity σ).mat
  D ρ σ := UmegakiDPI.umegakiRelEnt (stateToDensity ρ) (stateToDensity σ)
  D_nonneg ρ σ hsupp := UmegakiDPI.umegakiRelEnt_nonneg (stateToDensity ρ) (stateToDensity σ) hsupp
  pinsker ρ σ hsupp := by
    have h := UmegakiDPI.two_mul_baseDist_sq_le_umegakiRelEnt
      (stateToDensity ρ) (stateToDensity σ) hsupp
    simpa [densityToState_stateToDensity] using h
  Chan := Σ k : ℕ, KrausChannel (Fin k) n n
  toChannel Φ := krausPositiveUnitMap Φ.2
  dom_pres Φ ρ σ hsupp := by
    have hEqρ : stateToDensity ((krausPositiveUnitMap Φ.2).applyState ρ) =
        Φ.2.applyDensity (stateToDensity ρ) := DensityState.ext rfl
    have hEqσ : stateToDensity ((krausPositiveUnitMap Φ.2).applyState σ) =
        Φ.2.applyDensity (stateToDensity σ) := DensityState.ext rfl
    rw [hEqρ, hEqσ]
    exact UmegakiDPI.supportLe_kraus_apply Φ.2 (stateToDensity ρ).psd (stateToDensity σ).psd hsupp
  dpi Φ ρ σ hsupp := by
    have hEqρ : stateToDensity ((krausPositiveUnitMap Φ.2).applyState ρ) =
        Φ.2.applyDensity (stateToDensity ρ) := DensityState.ext rfl
    have hEqσ : stateToDensity ((krausPositiveUnitMap Φ.2).applyState σ) =
        Φ.2.applyDensity (stateToDensity σ) := DensityState.ext rfl
    rw [hEqρ, hEqσ]
    exact UmegakiDPI.umegakiRelEnt_dpi_kraus Φ.2 (stateToDensity ρ) (stateToDensity σ) hsupp

/-- Reindex `UmegakiDPI.completeDepolarizingQubit` (`Fin 2 × Fin 2`) onto `Fin 4` to sit directly
inside `umegakiContractiveDivergenceSystem (Fin 2)`. -/
noncomputable def completeDepolarizingQubitFin4 : KrausChannel (Fin 4) (Fin 2) (Fin 2) where
  kraus k := UmegakiDPI.completeDepolarizingQubit.kraus (finProdFinEquiv.symm k)
  tp := by
    have hsum := Equiv.sum_comp finProdFinEquiv.symm
      (fun p : Fin 2 × Fin 2 =>
        (UmegakiDPI.completeDepolarizingQubit.kraus p)ᴴ *
          UmegakiDPI.completeDepolarizingQubit.kraus p)
    exact hsum.trans UmegakiDPI.completeDepolarizingQubit.tp

theorem completeDepolarizingQubitFin4_applyDensity (d : DensityState (Fin 2)) :
    completeDepolarizingQubitFin4.applyDensity d =
      UmegakiDPI.completeDepolarizingQubit.applyDensity d := by
  apply DensityState.ext
  dsimp only [KrausChannel.applyDensity, KrausChannel.apply, completeDepolarizingQubitFin4]
  exact Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin 2 × Fin 2 => UmegakiDPI.completeDepolarizingQubit.kraus p * d.mat *
      (UmegakiDPI.completeDepolarizingQubit.kraus p)ᴴ)

/-- Non-vacuous concrete qubit witness on `umegakiContractiveDivergenceSystem (Fin 2)`:
exhibits positive Umegaki divergence `log 2`, Pinsker distance control, **strict** contraction `<`
under both complete depolarization (`log 2 → 0`, wired directly to
`UmegakiDPI.umegaki_strict_contraction_witness`) AND `amplitudeDampingHalf`
(`log 2 → log (4 / 3) < log 2`), plus exact recovery isometry under the JRSWW recovery contract. -/
theorem umegakiContractiveDivergence_qubit_witness :
    let S := umegakiContractiveDivergenceSystem (Fin 2)
    let ρ := densityToState UmegakiDPI.ket0Qubit
    let σ := densityToState (DensityState.maxMixed (Fin 2))
    let ΦId : S.Chan := ⟨1, { kraus := fun _ => 1, tp := by simp }⟩
    let ΦDep : S.Chan := ⟨4, completeDepolarizingQubitFin4⟩
    let ΦAD : S.Chan := ⟨2, UmegakiDPI.amplitudeDampingHalf⟩
    S.Dom ρ σ ∧
    S.D ρ σ = Real.log 2 ∧
    0 < S.D ρ σ ∧
    S.B.baseDist ρ.val σ.val ≤ Real.sqrt (Real.log 2 / 2) ∧
    (S.D ((S.toChannel ΦDep).applyState ρ) ((S.toChannel ΦDep).applyState σ) = 0 ∧
      S.D ((S.toChannel ΦDep).applyState ρ) ((S.toChannel ΦDep).applyState σ) < S.D ρ σ) ∧
    (S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) = Real.log (4 / 3) ∧
      S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) < S.D ρ σ) ∧
    S.B.baseDist ((S.toChannel ΦId).applyState ρ).val ((S.toChannel ΦId).applyState σ).val =
      S.B.baseDist ρ.val σ.val := by
  intro S ρ σ ΦId ΦDep ΦAD
  have hσPosDef : IsPosDef (DensityState.maxMixed (Fin 2)).mat := by
    have hEq : (DensityState.maxMixed (Fin 2)).mat =
        Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [DensityState.maxMixed]
    rw [hEq]
    exact IsPosDef.diagonal (fun _ => by norm_num)
  have hDom : S.Dom ρ σ := by
    change UmegakiDPI.SupportLe (stateToDensity ρ).mat (stateToDensity σ).mat
    rw [stateToDensity_densityToState, stateToDensity_densityToState]
    exact UmegakiDPI.supportLe_of_posDef _ hσPosDef
  have hVal : S.D ρ σ = Real.log 2 := by
    change UmegakiDPI.umegakiRelEnt (stateToDensity ρ) (stateToDensity σ) = Real.log 2
    rw [stateToDensity_densityToState, stateToDensity_densityToState]
    exact UmegakiDPI.umegaki_strict_contraction_witness.2.2
  have hPos : 0 < S.D ρ σ := by
    rw [hVal]
    exact Real.log_pos (by norm_num)
  have hPinsker : S.B.baseDist ρ.val σ.val ≤ Real.sqrt (Real.log 2 / 2) :=
    contractiveDivergence_baseDist_le_sqrt S hDom (le_of_eq hVal)
  have hDepStrict :
      S.D ((S.toChannel ΦDep).applyState ρ) ((S.toChannel ΦDep).applyState σ) = 0 ∧
      S.D ((S.toChannel ΦDep).applyState ρ) ((S.toChannel ΦDep).applyState σ) < S.D ρ σ := by
    have hEqρ : stateToDensity ((S.toChannel ΦDep).applyState ρ) =
        UmegakiDPI.completeDepolarizingQubit.applyDensity UmegakiDPI.ket0Qubit := by
      calc
        stateToDensity ((S.toChannel ΦDep).applyState ρ)
            = completeDepolarizingQubitFin4.applyDensity UmegakiDPI.ket0Qubit := DensityState.ext rfl
        _ = UmegakiDPI.completeDepolarizingQubit.applyDensity UmegakiDPI.ket0Qubit :=
          completeDepolarizingQubitFin4_applyDensity UmegakiDPI.ket0Qubit
    have hEqσ : stateToDensity ((S.toChannel ΦDep).applyState σ) =
        UmegakiDPI.completeDepolarizingQubit.applyDensity (DensityState.maxMixed (Fin 2)) := by
      calc
        stateToDensity ((S.toChannel ΦDep).applyState σ)
            = completeDepolarizingQubitFin4.applyDensity (DensityState.maxMixed (Fin 2)) :=
          DensityState.ext rfl
        _ = UmegakiDPI.completeDepolarizingQubit.applyDensity (DensityState.maxMixed (Fin 2)) :=
          completeDepolarizingQubitFin4_applyDensity (DensityState.maxMixed (Fin 2))
    have h0 : S.D ((S.toChannel ΦDep).applyState ρ) ((S.toChannel ΦDep).applyState σ) = 0 := by
      change UmegakiDPI.umegakiRelEnt (stateToDensity ((S.toChannel ΦDep).applyState ρ))
        (stateToDensity ((S.toChannel ΦDep).applyState σ)) = 0
      rw [hEqρ, hEqσ]
      exact UmegakiDPI.umegaki_strict_contraction_witness.2.1
    exact ⟨h0, by linarith [h0, hPos]⟩
  have hADStrict :
      S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) = Real.log (4 / 3) ∧
      S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) < S.D ρ σ := by
    have hADρ : stateToDensity ((S.toChannel ΦAD).applyState ρ) =
        diagState (UmegakiDPI.qubitDist 1 (by norm_num) (by norm_num)) := by
      have h1 : stateToDensity ((S.toChannel ΦAD).applyState ρ) = UmegakiDPI.ket0Qubit :=
        (DensityState.ext rfl).trans UmegakiDPI.amplitudeDampingHalf_ket0
      rw [h1]
      apply DensityState.ext
      rw [diagState_mat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [UmegakiDPI.ket0Qubit, DensityState.pure, UmegakiDPI.qubitDist]
    have hADσ : stateToDensity ((S.toChannel ΦAD).applyState σ) =
        diagState (UmegakiDPI.qubitDist (3 / 4) (by norm_num) (by norm_num)) := by
      have hMixMat : (DensityState.maxMixed (Fin 2)).mat =
          ((1 / 2 : ℝ) : ℂ) • UmegakiDPI.ket0Qubit.mat +
            ((1 / 2 : ℝ) : ℂ) • UmegakiDPI.ket1Qubit.mat := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [DensityState.maxMixed, UmegakiDPI.ket0Qubit, UmegakiDPI.ket1Qubit,
            DensityState.pure]
      have hApp : UmegakiDPI.amplitudeDampingHalf.apply (DensityState.maxMixed (Fin 2)).mat =
          (diagState (UmegakiDPI.qubitDist (3 / 4) (by norm_num) (by norm_num))).mat := by
        rw [hMixMat, UmegakiDPI.amplitudeDampingHalf.apply_add,
          UmegakiDPI.amplitudeDampingHalf.apply_smul, UmegakiDPI.amplitudeDampingHalf.apply_smul]
        have hK0 : UmegakiDPI.amplitudeDampingHalf.apply UmegakiDPI.ket0Qubit.mat =
            UmegakiDPI.ket0Qubit.mat :=
          congrArg DensityState.mat UmegakiDPI.amplitudeDampingHalf_ket0
        have hK1 : UmegakiDPI.amplitudeDampingHalf.apply UmegakiDPI.ket1Qubit.mat =
            (DensityState.maxMixed (Fin 2)).mat :=
          congrArg DensityState.mat UmegakiDPI.amplitudeDampingHalf_ket1
        rw [hK0, hK1, diagState_mat]
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [UmegakiDPI.ket0Qubit, DensityState.pure, DensityState.maxMixed,
            UmegakiDPI.qubitDist]; try norm_num)
      exact DensityState.ext hApp
    have hADVal : S.D ((S.toChannel ΦAD).applyState ρ) ((S.toChannel ΦAD).applyState σ) =
        Real.log (4 / 3) := by
      change UmegakiDPI.umegakiRelEnt (stateToDensity ((S.toChannel ΦAD).applyState ρ))
        (stateToDensity ((S.toChannel ΦAD).applyState σ)) = Real.log (4 / 3)
      rw [hADρ, hADσ, UmegakiDPI.umegakiRelEnt_diagState_eq_klDiv _ _ (fun i _ => by
        fin_cases i
        · simp [UmegakiDPI.qubitDist]
        · simp [UmegakiDPI.qubitDist]; norm_num)]
      unfold klDiv
      rw [Fin.sum_univ_two]
      simp [UmegakiDPI.qubitDist]
    have hLt : Real.log (4 / 3) < Real.log 2 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    exact ⟨hADVal, by rw [hADVal, hVal]; exact hLt⟩
  have hIdApply : ∀ s : State S.B, (S.toChannel ΦId).applyState s = s := by
    intro s
    apply State.ext
    apply Subtype.ext
    change (∑ _ : Fin 1, (1 : Matrix (Fin 2) (Fin 2) ℂ) * s.val.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      s.val.1
    simp
  have hIso : S.B.baseDist ((S.toChannel ΦId).applyState ρ).val
      ((S.toChannel ΦId).applyState σ).val = S.B.baseDist ρ.val σ.val := by
    refine (contractiveDivergence_exact_recovery_isometry S (quantum_isSeparated (Fin 2))
      ΦId (PositiveUnitMap.id S.B) ρ σ σ hDom (UmegakiDPI.supportLe_self _)
      ?_ ?_ ?_ ?_).2.2
    · rw [hIdApply ρ, hIdApply σ, sub_self]
      change 2 * (S.B.baseDist ρ.val ρ.val) ^ 2 ≤ 0
      rw [S.B.baseDist_self]
      norm_num
    · rw [hIdApply σ, sub_self]
      change 2 * (S.B.baseDist σ.val σ.val) ^ 2 ≤ 0
      rw [S.B.baseDist_self]
      norm_num
    · rw [hIdApply ρ, hIdApply σ, sub_self]
    · rw [hIdApply σ, sub_self]
  exact ⟨hDom, hVal, hPos, hPinsker, hDepStrict, hADStrict, hIso⟩

end ModularDivergenceInterface

end FrontierB.PostQuantumUniversality
