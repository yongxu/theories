# Row NP, stage B: the remaining module and package names

30 November 2026, Claude session (AI-written), at [Ren's words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-the-best-name-for-the-love-field-module.md): "pick the best name for wisdom for the whole", and "make sure the rest of the stage B is finished … and started at the right time". The first piece, `LoveField` → `NonPossessiveSupport`, is a payload of its own (`98c33afad`, see [NOTE](NOTE.md)). Two independent readers (Fable, read only) proposed these names from the Lean statements before the session chose; the session's choices and reasons are below.

## Names

| Now | Becomes | Why (what the statements prove) |
|---|---|---|
| package, folder and namespace `ConcernEmergence` (`concern-emergence/`) | `OpenConcern` (`open-concern/`) | Concern kept along every handoff chain (origin floor ≤ floor ≤ reserve, entities kept distinct) and never sealed (`open_concern_universal_non_sealing`; no fixed circle suffices). Preservation is a field of the pullback and widening is declared by the stage, so "emergence" is not earned; "open" is, by the non-sealing theorems, and it sits beside its base `OpenOntology`. |
| `ConcernEmergence.Core` | `OpenConcern.Core` | kept |
| `ConcernEmergence.ScaleConcern` | `OpenConcern.HarmAwareCondensation` | harm-refined congruence, the coarsest harm-lumpable class, minority erasure by dynamics-only condensation |
| `ConcernEmergence.ContinuousPhase` | `OpenConcern.ReplicatorThresholds` | replicator and discount thresholds between prestated types |
| `ConcernEmergence.CompositionalOpen` | `OpenConcern.NetworkHandoff` | coordinated handoffs on dissipative networks |
| `ConcernEmergence.QuantumConcern` | `OpenConcern.OperatorConcern` | ⋆-subalgebra stages with harm effects; "quantum" only at the Bell and Pauli witnesses |
| `ConcernEmergence.PeriodicTable` | `OpenConcern.CrossLayerCondensation` | the W3 harm-aware bridge (`Fin 3 ≃ MacroBlock dom4 w3HarmEq`), then a conjunction |
| `GenerativeViability.CognitiveFlow` | `GenerativeViability.ReserveCoupledReading` | reading, holding and refining draw on the reserve that acting draws on, both ways (`bidirectional_material_attentional_coupling`); nothing in a statement distinguishes a mind, so "cognitive" is a recognition, kept at the reading |
| `GenerativeViability.CognitiveBridges` | `GenerativeViability.ReserveCoupledReadingBridges` | `OrderedFlowSpec ℝ` at L2 and L3 |
| `OperationalSpace.PeriodicTable` | `OperationalSpace.FourQuadrants` | four quadrant conjunctions of earlier theorems, all hold (`four_quadrants_hold`) |
| `ScaleIrreducibility.PeriodicTable` | `ScaleIrreducibility.FourQuadrants` | one four-part conjunction |
| `OpenOntology.PeriodicTable` | `OpenOntology.CrossLayerCondensation` | the W1 bridge (`Bool ≃ MacroBlock dom4 eqLeft`), then a conjunction |
| `UniversalKernel.PeriodicTable` | `UniversalKernel.ClassicalitySeparations` | four classicality predicates, each holding classically and failing at a named qubit witness |

Nothing periodic is proved in any `PeriodicTable` module.

## Declarations

- `PeriodicDomainRow` → `LayerRow`;
- `scale_irreducibility_periodic_table` → `scaleIrreducibility_four_quadrants_hold`;
- `open_ontology_periodic_table` → `openOntology_cross_layer_conjunction`;
- `concern_emergence_periodic_table` → `openConcern_cross_layer_conjunction`;
- `universal_kernel_periodic_table_synthesis` → `universalKernel_root_conjunction`;
- `material_cognitive_metacognitive_periodic_table` → `reserveCoupledReading_cross_layer_witnesses`;
- `cognitiveFlow_evaluative_firewall` → `reserveCoupledReading_evaluative_firewall`;
- the declarations named for "concern emergence" (for example `ConcernEmergenceWitness`, `concernEmergence_evaluative_firewall`) → `OpenConcern…` / `openConcern…`.

The full list is fixed by a lister on the build's base before any edit. Records, labs and checkers follow by the repository's tools:
- record ids through `research.py rename-id`, with old ids kept in `former_ids`;
- the `concern-emergence` and `cognitive-flow` labs through `research.py move`;
- the package folder, checker, tamper suite and receipt names with them.

Record history notes keep the names of their time.

## When

The build starts after train TR-30B lands. TR-30B changes `lean-architecture.json`, the `Makefile` and `gate.py`, which the package rename edits too, and it refreshes every package receipt. The build is stacked on the `NonPossessiveSupport` payload, which changes the same concern-emergence imports and the generative-viability checker. It merges main, never rebases, and goes to the train after TR-30B as one payload with it. Row MI, which edits the same checkers, is not waited for: its owner's session is not running, and whichever lands second merges the few lines.

## Found, not done here

Each of the following is a further change with its own cost, kept for a later decision:
- The `PeriodicTable` master conjunctions add no mathematics; `concern_emergence_periodic_table` re-proves the other masters by calling them. Rule 4 argues for retiring them and keeping only the bridge theorems.
- `CognitiveFlow.lean` (4,495 lines) is an assortment: co-regulation, network propagation, plan transfer and options are capture and model-error results with no reading-reserve coupling. A split into modules may say more than one name can.
- `ContinuousPhase`'s handoff tail (`MeasuredReserveHandoff`, `SlackConcernPullback`) belongs with the handoffs in `Core`.
- `UniversalKernel.ClassicalitySeparations` invites a fold with `OperationalSpace.Classicality`.
