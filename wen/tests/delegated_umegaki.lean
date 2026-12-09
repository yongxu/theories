-- Host-only Umegaki binding; external standard-axiom profile, never a wasm proof.
import UmegakiDPI.Core
open QuantumOperatorLayer UmegakiDPI
theorem delegated_goal {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) :
    SupportLe ρ.mat σ.mat → umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ := by
  intro hsupp
  exact umegakiRelEnt_dpi_kraus Φ ρ σ hsupp
#print axioms delegated_goal
