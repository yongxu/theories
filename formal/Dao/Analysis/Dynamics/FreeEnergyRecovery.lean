import Dao.Analysis.Dynamics.EntropyBalance
import Dao.Analysis.Probability.Recovery

/-!
# How much can a sequence of exchanges undo?

**Main theorem.** `floorBound`: along `n` stationary-preserving steps whose Bayesian-recovery TV error is at least `δ` at each step, the total nonequilibrium free-energy drop is at least `n * θ * (2 * δ ^ 2)`.

The old balance examples in Becoming/Entropy and physics/EntropyProduction
distinguish the length of a history, the stock restored, and a positive loss floor.
Here a fixed Gibbs reference makes that question quantitative. We account for the
nonequilibrium free energy of the state, with no assertion about the cost of
building a device that implements the kernel or the reverse kernel.
-/

namespace Dao.Analysis.Dynamics.FreeEnergyRecovery

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Recovery
open Dao.Analysis.Dynamics.EntropyBalance

variable {E : Type*} [Fintype E] [Nonempty E]
variable (energy : E → ℝ) {θ : ℝ} (hθ : 0 < θ)

local notation "π₀" => gibbsBath energy θ⁻¹
local notation "F" => freeEnergy energy θ

include hθ

theorem drop (μ : FinDist E) (K : FinKernel E E) (hK : pushKernel K π₀ = π₀) :
    F μ - F (pushKernel K μ) =
      θ * (klDiv μ π₀ - klDiv (pushKernel K μ) (pushKernel K π₀)) := by
  rw [hK, mul_sub, ← freeEnergyGap energy hθ, ← freeEnergyGap energy hθ]
  ring

/-- The equilibrium reverse recovers the input law exactly at zero loss. -/
theorem unchangedIff (μ : FinDist E) (K : FinKernel E E) (hK : pushKernel K π₀ = π₀) :
    F μ = F (pushKernel K μ) ↔ pushKernel (bayesRecover π₀ K) (pushKernel K μ) = μ := by
  rw [← sub_eq_zero, drop energy hθ μ K hK, mul_eq_zero, or_iff_right hθ.ne',
    klLossZeroIffRecovery _ _ _ ((gibbsBathFullSupport energy θ⁻¹).absCont μ)]

/-- If both kernels preserve the same equilibrium, restoring the input law
rules out a forward free-energy drop. This is a sufficient condition. -/
theorem roundTrip (μ : FinDist E) (K B : FinKernel E E)
    (hK : pushKernel K π₀ = π₀) (hB : pushKernel B π₀ = π₀)
    (restore : pushKernel B (pushKernel K μ) = μ) : F μ = F (pushKernel K μ) := by
  have h := freeEnergyDpi energy hθ B hB (pushKernel K μ)
  rw [restore] at h
  exact le_antisymm h (freeEnergyDpi energy hθ K hK μ)

/-- Every failure of the specified reconstruction costs part of the initial
excess free energy. Kernels can change between steps. -/
theorem budget (p : ℕ → FinDist E) (K : ℕ → FinKernel E E)
    (hK : ∀ t, pushKernel (K t) π₀ = π₀)
    (step : ∀ t, pushKernel (K t) (p t) = p (t + 1)) (n : ℕ) :
    (∑ t ∈ Finset.range n,
      θ * (2 * tvDist (p t) (pushKernel (bayesRecover π₀ (K t)) (p (t + 1))) ^ 2))
      ≤ F (p 0) - F π₀ := by
  calc
    _ ≤ ∑ t ∈ Finset.range n, (F (p t) - F (p (t + 1))) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have h := (gibbsBathFullSupport energy θ⁻¹).absCont (p t)
      rw [← step t, drop energy hθ _ _ (hK t)]
      exact mul_le_mul_of_nonneg_left ((pinsker _ _ (absContRecovery _ _ _ h)).trans
        (klRecoveryLeLoss _ _ _ h)) hθ.le
    _ = F (p 0) - F (p n) := Finset.sum_range_sub' (fun i => F (p i)) n
    _ ≤ _ := by
      apply sub_le_sub_left
      rw [← sub_nonneg, freeEnergyGap energy hθ]
      exact mul_nonneg hθ.le (klDivNonneg _ _ ((gibbsBathFullSupport energy θ⁻¹).absCont _))

/-- A uniform error floor is extra information. It bounds the number of steps
when positive. Equilibrium itself rules out imposing it on all trajectories. -/
theorem floorBound (p : ℕ → FinDist E) (K : ℕ → FinKernel E E)
    (hK : ∀ t, pushKernel (K t) π₀ = π₀)
    (step : ∀ t, pushKernel (K t) (p t) = p (t + 1)) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (floor : ∀ t < n, δ ≤ tvDist (p t) (pushKernel (bayesRecover π₀ (K t)) (p (t + 1)))) :
    (n : ℝ) * (θ * (2 * δ ^ 2)) ≤ F (p 0) - F π₀ := by
  suffices (∑ _t ∈ Finset.range n, θ * (2 * δ ^ 2)) ≤ F (p 0) - F π₀ by simpa
  refine le_trans (Finset.sum_le_sum fun t ht => ?_) (budget energy hθ p K hK step n)
  have h := floor t (Finset.mem_range.mp ht)
  gcongr

end Dao.Analysis.Dynamics.FreeEnergyRecovery
