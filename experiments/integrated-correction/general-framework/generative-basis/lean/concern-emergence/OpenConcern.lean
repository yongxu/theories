import OpenConcern.Core
import OpenConcern.HarmAwareCondensation
import OpenConcern.ReplicatorThresholds
import OpenConcern.MeasuredHandoffs
import OpenConcern.NetworkHandoffs
import OpenConcern.OperatorConcern
import OpenConcern.CrossLayerCondensation

/-!
# Tier B `#26 OpenConcern` — Root Re-Export Barrel

Deep-Water Track B `#26 OpenConcern`, 28 November 2026. Pure import-only root
barrel (`0` declarations, `0` commands) re-exporting the seven submodules:
- `OpenConcern.Core` (`L1`, `0` authored axioms, `0` Mathlib / `0` project-`L3` imports),
- `OpenConcern.HarmAwareCondensation` (`L1`, `0` authored axioms, `0` Mathlib / `0` project-`L3` imports),
- `OpenConcern.ReplicatorThresholds` (`L2`, Mathlib, `0` project-`L3` direct/transitive imports),
- `OpenConcern.MeasuredHandoffs` (`L2`, Mathlib; measured reserve handoffs and their error tube over `OpenConcern.Core`),
- `OpenConcern.NetworkHandoffs` (`L2`, port-compatible coupled handoffs and small gain),
- `OpenConcern.OperatorConcern` (`L3`, native `QuantumConcernStage` + operator-tower bridges),
- `OpenConcern.CrossLayerCondensation` (`L1 ↔ L2` W3 condensation bridge, `NonConstantCondensesAcrossThreeLayers`,
  and W3 open futures at an affordable resolution).

## Scope & Limitations (Rule 2 Admission Card)
- **Scope:** Formalizes minority-harm-aware endogenous condensation (`Core`, `HarmAwareCondensation`), replicator assortment and bistable hysteresis thresholds (`ReplicatorThresholds`), measured and network reserve handoffs (`MeasuredHandoffs`, `NetworkHandoffs`), and operator-algebraic concern (`OperatorConcern`, `CrossLayerCondensation`).
- **Limitations / What Is Not Proved:** Does not verify empirically that real biological or institutional populations follow two-type replicator dynamics or finite-partition harm schedules (Rule 2), nor derive moral duties from survival thresholds or condensation structure (Firewall 2).
-/
