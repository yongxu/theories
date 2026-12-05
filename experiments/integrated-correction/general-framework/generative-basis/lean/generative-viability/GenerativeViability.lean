import GenerativeViability.Core
import GenerativeViability.ReserveCoupledReading
import GenerativeViability.HoldBeforeSteering
import GenerativeViability.RefinedReadingPartitions
import GenerativeViability.CoRegulationAndNetworks
import GenerativeViability.PlanTransferAndOptions
import GenerativeViability.NonPossessiveSupport
import GenerativeViability.ContinuousFEPBridge
import GenerativeViability.DynamicSubalgebraBoundary
import GenerativeViability.ReserveCoupledReadingBridges

/-!
# Generative Viability (`GenerativeViability`)

Stage 2B + CF cognitive-flow extension, 27 November 2026; the reading modules split on
30 November 2026 (row NPF).
Root re-export module for the three-layer `GenerativeViability` package:
1. `GenerativeViability.Core` (`L1`, `Init` + frozen `Becoming.*`, `0` axioms)
2. Five `L1` reading modules (`Init` + frozen `Becoming.*` + `Core`, `0` axioms):
   - `GenerativeViability.ReserveCoupledReading`: reading and attention draw on the reserve, both ways
     (thought streams, bidirectional coupling, interoceptive salience, `OrderedEcologySpec`);
   - `GenerativeViability.HoldBeforeSteering`: the flow, the inhibitory hold (`止`) before steering,
     the hold under false alarms, `OrderedFlowSpec`, skill compilation, and the hold witness;
   - `GenerativeViability.RefinedReadingPartitions`: refining the reading partition, feature
     synthesis, and `k`-step trajectory synthesis;
   - `GenerativeViability.CoRegulationAndNetworks`: dyadic and peer co-regulation and network
     propagation;
   - `GenerativeViability.PlanTransferAndOptions`: plan transfer from an imperfect model and options
3. `GenerativeViability.NonPossessiveSupport` (`L1`, `Init` + frozen `Becoming.*` + `Core`, `0` axioms)
4. `GenerativeViability.ContinuousFEPBridge` (`L2`, Mathlib + `ObservationalFidelity` +
   `FreeEnergyReals` + `ExpectedFreeEnergyReals`)
5. `GenerativeViability.DynamicSubalgebraBoundary` (`L3`, Mathlib + `QuantumOperatorLayer`)
6. `GenerativeViability.ReserveCoupledReadingBridges` (`L2`/`L3`, continuous FEP coarse-vs-refined flow
   viability, non-commuting introspection disturbance vs. commuting subalgebra widening, and the
   cross-layer witnesses)

## Scope & Limitations (Rule 2 Admission Card)
- **Scope:** Formalizes reserve-coupled reading, inhibitory hold before steering, refined reading partitions, co-regulation networks, non-possessive support (`L1` `0`-axiom), continuous FEP headroom (`L2`), and dynamic subalgebra disturbance (`L3`).
- **Limitations / What Is Not Proved:** Does not certify empirically that bounded agents satisfy the assumed debit, lag, or Markov/quantum channel conditions (Rule 2), and explicitly blocks deriving normative obligations from viability mechanics (Firewall 2).
-/
