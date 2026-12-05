import OperationalSpace.Base
import QuantumOperatorLayer.PureMarginalFactorization
import GenerativeViability.DynamicSubalgebraBoundary
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.PetzRecovery
import FreeEnergyReals
import SlowingDown

/-!
# Daoli L2 Mathlib-Periphery Layer (`daoli-l2/DaoliL2Periphery.lean`)

Mathlib-backed continuous, operational-space, quantum-operator, free-energy, and warning
projection theorems in L2-Lean syntax (8 theorems across 7 prebuilt periphery `.olean` modules;
depends solely on Lean's 3 standard axioms `[propext, Classical.choice, Quot.sound]`).
-/

namespace DaoliL2.Periphery

universe u v

scoped notation:75 "距[" B "](" ρ ", " σ ")" => OperationalSpace.BaseNormSpace.baseDist B ρ σ
scoped notation:70 "对易[" A ", " B "]" => QuantumOperatorLayer.comm A B = 0
scoped notation:75 "挽[" q ", " K "](" p ")" => QuantumOperatorLayer.bayesRecover q K p
scoped notation:75 "潜[" s "](" q ", " p ")" => Becoming.FreeEnergy.freeEnergy s q p
scoped notation:75 "缓[" a ", " s "]" => Becoming.SlowingDown.stationaryVariance a s
scoped notation:75 "裕[" A ", " st ", " rm "](" d ")" =>
  GenerativeViability.subalgebraHeadroom A st rm d
scoped notation:25 "前[" H "] " "⊩ " C:25 => (H → C)

/-! ## 1. Universal Base-Norm Data Processing Inequality (`OperationalSpace.Base`) -/

theorem l2_baseDist_dpi {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : OperationalSpace.BaseNormSpace V₁} {B₂ : OperationalSpace.BaseNormSpace V₂}
    (Φ : OperationalSpace.OperationalChannel B₁ B₂)
    (ρ σ : OperationalSpace.State B₁) :
    距[B₂]((Φ.applyState ρ).val, (Φ.applyState σ).val) ≤ 距[B₁](ρ.val, σ.val) :=
  Φ.baseDist_dpi ρ σ

/-! ## 2. Quantum Pure-Marginal / Faithful Qubit Pair No-Broadcasting -/

theorem l2_no_faithful_qubit_pair_broadcasting {ι : Type*} [Fintype ι]
    (Φ : QuantumOperatorLayer.KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    let ρ := OperationalSpace.Quantum.thirdMixture
      OperationalSpace.Quantum.zeroQubit QuantumOperatorLayer.plusState
    let σ := OperationalSpace.Quantum.thirdMixture
      QuantumOperatorLayer.plusState OperationalSpace.Quantum.zeroQubit
    ¬ (OperationalSpace.Quantum.partialTraceRightDensity (Φ.applyDensity ρ) = ρ ∧
       OperationalSpace.Quantum.partialTraceLeftDensity (Φ.applyDensity ρ) = ρ ∧
       OperationalSpace.Quantum.partialTraceRightDensity (Φ.applyDensity σ) = σ ∧
       OperationalSpace.Quantum.partialTraceLeftDensity (Φ.applyDensity σ) = σ) :=
  OperationalSpace.Quantum.l3_no_faithful_qubit_pair_broadcasting Φ

/-! ## 3. L3 Quantum Operator Non-Commutativity & Petz Recovery -/

theorem l2_comm_eq_zero_iff {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    对易[A, B] ↔ A * B = B * A :=
  QuantumOperatorLayer.comm_eq_zero_iff A B

theorem l2_pauli_xz_noncommuting :
    ¬ 对易[QuantumOperatorLayer.pauliX, QuantumOperatorLayer.pauliZ] :=
  QuantumOperatorLayer.pauli_xz_noncommuting

theorem l2_kl_zero_exact_reversibility {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y)
    (hq : ∀ x, 0 < q.w x) (hKq : ∀ y, 0 < (ObservationalFidelity.pushKernel K q).w y)
    (hzero : QuantumOperatorLayer.klDiv p q -
      QuantumOperatorLayer.klDiv (ObservationalFidelity.pushKernel K p)
        (ObservationalFidelity.pushKernel K q) = 0) :
    p = 挽[q, K](ObservationalFidelity.pushKernel K p) :=
  QuantumOperatorLayer.kl_zero_exact_reversibility p q K hq hKq hzero

/-! ## 4. L2-Continuous Free Energy & Critical Slowing Down -/

theorem l2_freeEnergy_eq_divergence {ι : Type*} (s : Finset ι) (q p : ι → ℝ) :
    潜[s](q, p) = Becoming.FreeEnergy.divergence s q p :=
  Becoming.FreeEnergy.freeEnergy_eq_divergence s q p

theorem l2_stationaryVariance_tendsto (s : ℝ) :
    前[0 < s] ⊩
      Filter.Tendsto (fun a => 缓[a, s]) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
  fun hs => Becoming.SlowingDown.stationaryVariance_tendsto hs

/-! ## 5. Dynamic Subalgebra Headroom -/

theorem l2_subalgebraHeadroom_ge_of_all {n Rem : Type} [Fintype n] [DecidableEq n]
    {A : StarSubalgebra ℂ (Matrix n n ℂ)} {states : List (QuantumOperatorLayer.DensityState n)}
    {remedies : List Rem} {remDebit : QuantumOperatorLayer.DensityState n → Rem → ℕ}
    {r₀ : Rem} (hr₀ : r₀ ∈ remedies) {d : ℕ}
    (hAll : ∀ (κ : Type) [Fintype κ] [Nonempty κ]
        (P : GenerativeViability.MeasurablePOVM (A : Set (Matrix n n ℂ)) κ) (resp : κ → Rem),
        (∀ k, resp k ∈ remedies) →
        d ≤ GenerativeViability.povmWorstDebit states remDebit P.elem resp) :
    Becoming.EndogenousHeadroomDP.ExtLe (.fin d) (裕[A, states, remedies](remDebit)) :=
  GenerativeViability.le_subalgebraHeadroom_of_all hr₀ hAll

/-! ## Ready-to-Uncomment Templates for Dec 2 Unbuilt Periphery `.olean` Modules
When `PassThrough`, `OverlappingBoundaries`, and `GenerativeViability.NonPossessiveSupport` are built:
```lean
scoped notation:75 "贯[" B ", " Ψ ", " lam "]" => PassThrough.residualChannel B Ψ lam
scoped notation:75 "和[" cap ", " τ ", " k "](" x ")" => OverlappingBoundaries.zhigePush cap τ k x
scoped notation:70 "扶[" cp ", " m "]" => GenerativeViability.NonPossessive cp m
```
-/

#print axioms l2_baseDist_dpi
#print axioms l2_no_faithful_qubit_pair_broadcasting
#print axioms l2_comm_eq_zero_iff
#print axioms l2_pauli_xz_noncommuting
#print axioms l2_kl_zero_exact_reversibility
#print axioms l2_freeEnergy_eq_divergence
#print axioms l2_stationaryVariance_tendsto
#print axioms l2_subalgebraHeadroom_ge_of_all

end DaoliL2.Periphery
