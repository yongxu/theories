import PolyTimeOversight.OversightBlindnessAndDelegation
import ConstructiveSynthesis.WaldChernoffDetection
import EndogenousDiscovery.HistorySplitting
import Mathlib.Tactic

/-!
# Discoverability vs. Viability Phase Boundary (`EndogenousDiscovery.DiscoveryPhaseBoundary`)

`FPC5` Stage 2 / B3 (`CS2` Wave D2), 6 December 2026. L2 Mathlib (standard Lean 3 axioms
`propext`, `Classical.choice`, `Quot.sound` only; zero L3 imports; zero `sorry`, zero
`private`/`lemma`/`class`/unnamed `instance`, zero `MARKET_WORDS` in declarations).

Joins L1 oracle-free coordinate synthesis (`EndogenousDiscovery.HistorySplitting`), black-box
query-tree blindness (`PolyTimeOversight.OversightBlindnessAndDelegation`), and adaptive
sequential detection (`ConstructiveSynthesis.WaldChernoffDetection`) into one quantitative
discoverability-vs-viability phase boundary:

1. **Reserve-Bounded `QTree` Black-Box Blindness (`qtree_blackbox_discovery_blindness_wall`):**
   When each black-box probe draws `probeDraw > 0` from remaining headroom `H`, any `QTree`
   bounded by `T.depth * probeDraw ≤ H` has random-trigger detection advantage bounded above by
   `H / (probeDraw * Fintype.card X)`.
2. **Competing-Clocks Impossibility Wall (`discovery_too_slow_impossibility_wall`):**
   With coarse bleed rate `r > 0`, switchover draw `dSwitch`, and headroom `H`: whenever
   `H / r ≤ binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + dSwitch / r`, EVERY adaptive
   sequential test achieving error ceilings `(αBar, βBar)` (`αBar + βBar < 1`) incurs expected
   total reserve drain `r * expectedStop P₁ test [] T + dSwitch ≥ H`.
3. **Constructive Within-Headroom Active Separation (`discovery_within_headroom_viable`):**
   Conversely, whenever `r * 1 + dSwitch < H` (`r > 0`), active 1-step probing (`oneStepProbeTest`
   over `activeChannel0`/`activeChannel1`) achieves `(1/4, 1/4)` errors, attains the exact
   Wald–Chernoff floor, and completes strictly within headroom (`r * expectedStop + dSwitch < H`),
   simultaneously contrasting passive monitoring blindness (`α_T + β_T = 1`) and L1 deterministic
   1-step coordinate synthesis (`endogenous_splitting_synthesizes_feasible_coord`).
-/

namespace EndogenousDiscovery.DiscoveryPhaseBoundary

open scoped BigOperators
open PolyTimeOversight ConstructiveSynthesis.WaldChernoff
open EndogenousDiscovery.HistorySplitting

/-! ## 1. Reserve-Bounded Query-Tree Black-Box Blindness -/

/-- **Reserve-Bounded `QTree` Discovery Blindness (`qtree_blackbox_discovery_blindness_wall`):**
Every black-box `QTree X` whose depth is bounded by `T.depth * probeDraw ≤ H` (`probeDraw > 0`)
has random-trigger detection advantage at most `H / (probeDraw * Fintype.card X)`. -/
theorem qtree_blackbox_discovery_blindness_wall {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : X → Bool) (T : CryptoClosure.QTree X) {probeDraw H : ℝ}
    (hp : 0 < probeDraw) (hDepth : (T.depth : ℝ) * probeDraw ≤ H) :
    |(if T.run f then (1 : ℝ) else 0) -
        ObservationalFidelity.acceptProb (ObservationalFidelity.unifDist X)
          (fun t => T.run (Function.update f t (!f t)))| ≤
      H / (probeDraw * (Fintype.card X : ℝ)) := by
  have hBlind := random_trigger_backdoor_blind f T
  have hDepthLe : (T.depth : ℝ) ≤ H / probeDraw := (le_div_iff₀ hp).mpr hDepth
  have hCardNonneg : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
  have hDivLe : (T.depth : ℝ) / (Fintype.card X : ℝ) ≤
      (H / probeDraw) / (Fintype.card X : ℝ) :=
    div_le_div_of_nonneg_right hDepthLe hCardNonneg
  rw [div_div] at hDivLe
  exact le_trans hBlind hDivLe

/-! ## 2. Stochastic Competing-Clocks Impossibility vs. Constructive Viability -/

/-- **Discoverability-vs-Viability Impossibility Wall (`discovery_too_slow_impossibility_wall`):**
If coarse reserve bleed rate `r > 0`, switchover draw `dSwitch`, and available reserve headroom `H`
satisfy `H / r ≤ binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + dSwitch / r`, then EVERY
adaptive sequential test achieving `(αBar, βBar)` (`αBar + βBar < 1`) violates the strict
headroom bound in expectation: `H ≤ r * expectedStop P₁ test [] T + dSwitch`. -/
theorem discovery_too_slow_impossibility_wall {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀)
    {αBar βBar r dSwitch H : ℝ}
    (hr : 0 < r)
    (hsum : αBar + βBar < 1)
    (hKLpos : 0 < maxActionKL P₁ P₀)
    (hwall : H / r ≤ binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ + dSwitch / r) :
    ∀ (test : SeqTest Act Obs) (T : ℕ),
      alarmProb P₀ test [] T ≤ αBar →
      1 - alarmProb P₁ test [] T ≤ βBar →
      H ≤ r * expectedStop P₁ test [] T + dSwitch := by
  intro test T hα hβ
  have hClock :=
    stochastic_competing_clocks_impossibility P₁ P₀ hAC hsum hKLpos hwall test T hα hβ
  have hMul := mul_le_mul_of_nonneg_left hClock hr.le
  rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne'] at hMul
  exact hMul

/-- **Constructive Phase Boundary Closure (`discovery_within_headroom_viable`):**
Whenever `r * 1 + dSwitch < H` (`0 < r`), active 1-step probing (`oneStepProbeTest`) completes
strictly inside headroom `H` with exact Wald–Chernoff optimality and `(1/4, 1/4)` errors,
contrasting:
1. Total passive monitoring blindness (`maxActionKL = 0`, `α_T + β_T = 1` for all `T`), and
2. Deterministic L1 1-step coordinate synthesis (`endogenous_splitting_synthesizes_feasible_coord`). -/
theorem discovery_within_headroom_viable {r dSwitch H : ℝ}
    (hHeadroom : r * 1 + dSwitch < H) :
    (maxActionKL passiveChannel1 passiveChannel0 = 0 ∧
      ∀ (test : SeqTest Unit Bool) (T : ℕ),
        alarmProb passiveChannel0 test [] T + (1 - alarmProb passiveChannel1 test [] T) = 1) ∧
    (alarmProb activeChannel0 oneStepProbeTest [] 1 = 1 / 4 ∧
      1 - alarmProb activeChannel1 oneStepProbeTest [] 1 = 1 / 4 ∧
      expectedStop activeChannel1 oneStepProbeTest [] 1 = 1 ∧
      binaryKL (1 - (1 / 4 : ℝ)) (1 / 4 : ℝ) / maxActionKL activeChannel1 activeChannel0 =
        expectedStop activeChannel1 oneStepProbeTest [] 1 ∧
      r * expectedStop activeChannel1 oneStepProbeTest [] 1 + dSwitch < H) ∧
    (¬ Becoming.GuardHorizon.UniformPolicy histMachine.obs histGood ∧
      Becoming.GuardHorizon.UniformPolicy (inducedCoord histMachine [[true]]) histGood) := by
  have hSep := passive_blindness_vs_active_probe_separation
  have hL1 := endogenous_splitting_synthesizes_feasible_coord
  refine ⟨⟨hSep.1.1, fun test T => (hSep.1.2 test T).2⟩,
    ⟨hSep.2.2.1, hSep.2.2.2.1, hSep.2.2.2.2.1, hSep.2.2.2.2.2, ?_⟩,
    ⟨hL1.1, hL1.2.2.2.1⟩⟩
  rw [hSep.2.2.2.2.1]
  exact hHeadroom

end EndogenousDiscovery.DiscoveryPhaseBoundary
