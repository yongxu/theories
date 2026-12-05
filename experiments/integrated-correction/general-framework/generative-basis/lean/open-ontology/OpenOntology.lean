import OpenOntology.Core
import OpenOntology.ScaleCondensation
import OpenOntology.ContinuousCondensation
import OpenOntology.OperatorTower
import OpenOntology.CrossLayerCondensation

/-!
# Open Ontology & Endogenous Scale Condensation (`OpenOntology`, Tier B `#23`)

Track A `#23 OpenOntology`, 28 November 2026. Pure import-only root barrel
(`0` declarations, `0` commands) re-exporting all five submodules of `#23 OpenOntology`:
1. `OpenOntology.Core` (`L1`, `0` Mathlib imports, `0` authored axioms),
2. `OpenOntology.ScaleCondensation` (`L1`, `0` Mathlib imports, `0` authored axioms),
3. `OpenOntology.ContinuousCondensation` (`L2`, Mathlib slow-manifold & headroom condensation),
4. `OpenOntology.OperatorTower` (`L3`, Mathlib inductive Type I subalgebra tower & disturbance walls),
5. `OpenOntology.CrossLayerCondensation` (`L1 ↔ L2` W1 condensation bridge and coupled 3-layer witness).

## Scope & Limitations (Rule 2 Admission Card)
- **Scope:** Formalizes endogenous ontology synthesis, Moore bisimulation scale condensation (`Core`, `ScaleCondensation`), continuous slow-manifold condensation (`ContinuousCondensation`), Type I operator towers (`OperatorTower`), and three-layer condensation lifts (`CrossLayerCondensation`).
- **Limitations / What Is Not Proved:** Does not establish empirical existence of exact behavioral congruences or slow-manifold time-scale separations in noisy physical systems (Rule 2), nor derive normative entity status from condensation stability (Firewall 2).
-/
