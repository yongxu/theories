import OverlappingBoundaries.Core
import OverlappingBoundaries.DynamicsAndRegimes
import OverlappingBoundaries.StoppingConflictCore
import OverlappingBoundaries.StoppingConflictDynamics
import OverlappingBoundaries.ObservableInquiryAndException

/-!
# Overlapping Boundary-Maintaining Systems & Stopping Conflict (`OverlappingBoundaries`)

2–3 December 2026 (Rows `OB1` + `OB2` + `SB1`). Umbrella root importing:
1. `OverlappingBoundaries.Core` (`L1`, `0` axioms, `Init` + `Becoming.*` + `GenerativeViability.*`)
2. `OverlappingBoundaries.DynamicsAndRegimes` (`L2`, Mathlib + `OperationalSpace.Willems` + `ConstructiveSynthesis.APS`)
3. `OverlappingBoundaries.StoppingConflictCore` (`L1`, `0` axioms, `Init` + `Becoming.*` + `GenerativeViability.*` + `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`: 止戈 three-way separation, legible defensiveness, inhibitory-hold de-escalation, and asymmetric-power coalition/complementarity + Firewall 2)
4. `OverlappingBoundaries.StoppingConflictDynamics` (`L2`, Mathlib + `OperationalSpace.Willems` + `ConstructiveSynthesis.APS`: saturated deadband pushback `zhigePush`, 1-step forgiving reopening APS equilibrium `zhigeHoldVec`, and unified 止戈 synthesis)
5. `OverlappingBoundaries.ObservableInquiryAndException` (`L1`, `0` axioms, `Init` + `Becoming.*` + `GenerativeViability.*` + `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`: anti-mind-reading observable quotient blindness, inquiry-hold vs. punitive verdict `OpenFuture`, anti-Schmitt friend–enemy collapse & exception-puncture wall, and Firewall 2)

## Scope & Limitations (Rule 2 Admission Card)
- **Scope:** Formalizes overlapping sustenance/perceived boundaries (`Core`), friction-damped Willems small-gain vs. escalation and APS causal pass-through (`DynamicsAndRegimes`), stopping-conflict `zhige` pushback & 1-step forgiving reopening (`StoppingConflictCore`, `StoppingConflictDynamics`), and consent-gated observable inquiry (`ObservableInquiryAndException`).
- **Limitations / What Is Not Proved:** Does not certify empirically that actual multi-agent or socio-technical boundaries satisfy `SustenanceOverlap`, linear gain bounds, or `ConsentGatedBoundary` premises (Rule 2); mechanical stability and APS feasibility do not entail normative preferences or peace (Firewall 2).
-/
