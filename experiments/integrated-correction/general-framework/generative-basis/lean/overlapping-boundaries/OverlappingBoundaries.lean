import OverlappingBoundaries.Core
import OverlappingBoundaries.DynamicsAndRegimes
import OverlappingBoundaries.StoppingConflictCore
import OverlappingBoundaries.StoppingConflictDynamics

/-!
# Overlapping Boundary-Maintaining Systems & Stopping Conflict (`OverlappingBoundaries`)

2 December 2026 (Rows `OB1` + `OB2`). Umbrella root importing:
1. `OverlappingBoundaries.Core` (`L1`, `0` axioms, `Init` + `Becoming.*` + `GenerativeViability.*`)
2. `OverlappingBoundaries.DynamicsAndRegimes` (`L2`, Mathlib + `OperationalSpace.Willems` + `ConstructiveSynthesis.APS`)
3. `OverlappingBoundaries.StoppingConflictCore` (`L1`, `0` axioms, `Init` + `Becoming.*` + `GenerativeViability.*` + `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`: 止戈 three-way separation, legible defensiveness, inhibitory-hold de-escalation, and asymmetric-power coalition/complementarity + Firewall 2)
4. `OverlappingBoundaries.StoppingConflictDynamics` (`L2`, Mathlib + `OperationalSpace.Willems` + `ConstructiveSynthesis.APS`: saturated deadband pushback `zhigePush`, 1-step forgiving reopening APS equilibrium `zhigeHoldVec`, and unified 止戈 synthesis)
-/
