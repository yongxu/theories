import GenerativeViability.Core
import GenerativeViability.ReserveCoupledReading
import GenerativeViability.NonPossessiveSupport
import GenerativeViability.ContinuousFEPBridge
import GenerativeViability.DynamicSubalgebraBoundary
import GenerativeViability.ReserveCoupledReadingBridges
import GenerativeViability.NonPossessiveSupportWitnesses

/-!
# Generative Viability (`GenerativeViability`)

Stage 2B + CF cognitive-flow extension, 27 November 2026.
Root re-export module for the three-layer `GenerativeViability` package:
1. `GenerativeViability.Core` (`L1`, `Init` + frozen `Becoming.*`, `0` axioms)
2. `GenerativeViability.ReserveCoupledReading` (`L1`, `Init` + frozen `Becoming.*` + `Core`, `0` axioms):
   inner ecology of thoughts, autonomous multi-timescale flow steering & inhibitory hold (`止`),
   meta-cognitive diagonal ceilings vs. tension-driven concept birth, and `not_entails` firewall
3. `GenerativeViability.ContinuousFEPBridge` (`L2`, Mathlib + `ObservationalFidelity` +
   `FreeEnergyReals` + `ExpectedFreeEnergyReals`)
4. `GenerativeViability.DynamicSubalgebraBoundary` (`L3`, Mathlib + `QuantumOperatorLayer`)
5. `GenerativeViability.ReserveCoupledReadingBridges` (`L2`/`L3`, continuous FEP coarse-vs-refined flow
   viability, non-commuting introspection disturbance vs. commuting subalgebra widening, and the
   cross-layer cross-layer conjunction)
-/
