import BipolarOpenTowerContinuous.OperationalSeatTube
import BipolarOpenTowerContinuous.ContinuousFourWallCone
import BipolarOpenTowerContinuous.LosslessSymmetryLimit

/-!
# BipolarOpenTowerContinuous — Root Barrel (`L2/L3`, `Std 3` axioms)

AI-written (Row `BOT2`, 7 December 2026). Import-only root module (`0` authored declarations;
`Std 3` axioms via Mathlib: `propext`, `Classical.choice`, `Quot.sound`) unifying:
- `BipolarOpenTowerContinuous.OperationalSeatTube`: zero-excursion `VSimulation` induced by
  `PositiveUnitMap` via `baseDist_dpi`, absorbing radius equivalence `α * R + ε ≤ R ↔ ε ≤ (1 - α) * R`,
  eternal `Becoming.Viability.Kernel` transfer via `VSimulation.absorbing_radius_transfer` and
  `ContractiveTube`, and finite-step supercritical drift escape witnesses over `ℝ`.
- `BipolarOpenTowerContinuous.ContinuousFourWallCone`: real-valued `ContinuousFourWallEnvelope`,
  mother headroom equivalence, eternal `Becoming.Viability.Kernel` certification via
  `RelDissipative.sublevel_certifies_kernel`, continuous-time storage antitonicity and Grönwall
  bounds via `OperationalSpace.ContinuousDissipative`, quadratic small-gain dichotomy (`γ₁ = 1/2, 1`
  vs. `γ₁ = 2, 1`), and four surgical single-wall breach witnesses.
- `BipolarOpenTowerContinuous.LosslessSymmetryLimit`: `InvertibleChannel` `baseDist` isometry via
  two-sided `baseDist_dpi`, groupoid closure laws (`id`, `comp`, `symm`, `comp_assoc`,
  `symm_comp_cancel`), and strict-contraction obstruction for `mixState` / `mixChannel`.

Not proved and outside this package (`AGENTS.md` Rule 2 limitations): empirical calibration of
base distances, contraction rates, continuous draw rates, or Grönwall drift constants on physical
or learned substrates, finite-prefix certification of eternal viability, or normative selection
among viable envelopes.
-/
