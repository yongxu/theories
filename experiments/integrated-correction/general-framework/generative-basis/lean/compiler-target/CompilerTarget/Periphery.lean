import CompilerTarget
import OperationalSpace.Base
import OperationalSpace.DonskerVaradhan
import UmegakiDPI.Core
import SymbolicFlow.Tripartite
import DaoliNativePeriphery

/-!
# Daoli Compiler Target Periphery (`CompilerTarget.Periphery`)

Downstream Mathlib/Std3 wrapper exposing `OperationalChannel` / `KrausChannel` (`映[渠]` / `映[量渠]`),
`DonskerVaradhan.dv_gap_eq_kl`, `UmegakiDPI.umegakiRelEnt_dpi_kraus`,
`SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground`, and `DaoliNativePeriphery`.
-/

namespace Daoli.Target.Periphery

open OperationalSpace OperationalSpace.DonskerVaradhan
open QuantumOperatorLayer UmegakiDPI SymbolicFlow

noncomputable section

abbrev «渠映» := @OperationalChannel.applyState
abbrev «量渠映» := @KrausChannel.applyDensity

scoped notation:arg "映[渠] " Φ:max => Daoli.Target.Periphery.«渠映» Φ
scoped notation:arg "映[量渠] " Φ:max => Daoli.Target.Periphery.«量渠映» Φ

/-- Projecting the state-valued map recovers the native channel scalar action. -/
theorem «渠映取值» {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) (ρ : State B₁) :
    ((映[渠] Φ) ρ).val = Daoli.NativePeriphery.«渠» Φ ρ := rfl

theorem «险差即熵» {U : Type*} (S : Finset U) (π ℓ q : U → ℝ) {θ : ℝ}
    (hπ : IsFullSupportPrior S π) (hq : IsSimplexDist S q) (hθ : 0 < θ) :
    riskSensitiveValue S π ℓ θ - dvObjective S π ℓ θ q =
      (1 / θ) * Becoming.FreeEnergy.divergence S q (tiltedLaw S π ℓ θ) :=
  OperationalSpace.DonskerVaradhan.dv_gap_eq_kl S π ℓ q hπ hq hθ

theorem umegakiRelEnt_dpi_kraus {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt ((映[量渠] Φ) ρ) ((映[量渠] Φ) σ) ≤ umegakiRelEnt ρ σ :=
  UmegakiDPI.umegakiRelEnt_dpi_kraus Φ ρ σ hsupp

theorem residual_passthrough_contracts_and_tracks_moving_ground
    (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ)
    (hStepPos : 0 < η * (1 - lam)) (hStepLeOne : η * (1 - lam) ≤ 1)
    (hDrift : ∀ t : Nat, |target (t + 1) - target t| ≤ Δ)
    (hRadius : Δ ≤ R_track * (η * (1 - lam))) (hInit : |θ₀ - target 0| ≤ R_track) :
    let ρ := 1 - η * (1 - lam)
    (0 ≤ ρ ∧ ρ < 1) ∧
    (∀ t : Nat, |judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| =
      ρ ^ t * |θ₀ - θ_star|) ∧
    (∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track) :=
  SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground
    η lam θ₀ θ_star Δ R_track target hStepPos hStepLeOne hDrift hRadius hInit

end

end Daoli.Target.Periphery

namespace Daoli.EN.TargetPeriphery

noncomputable section

abbrev operationalChannelMap := @Daoli.Target.Periphery.«渠映»
abbrev krausChannelMap := @Daoli.Target.Periphery.«量渠映»
abbrev operationalChannelMap_val := @Daoli.Target.Periphery.«渠映取值»
abbrev dv_gap_eq_kl := @Daoli.Target.Periphery.«险差即熵»
abbrev umegakiRelEnt_dpi_kraus := @Daoli.Target.Periphery.umegakiRelEnt_dpi_kraus
abbrev residual_passthrough_contracts_and_tracks_moving_ground :=
  @Daoli.Target.Periphery.residual_passthrough_contracts_and_tracks_moving_ground

end

end Daoli.EN.TargetPeriphery
