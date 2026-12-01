# Row NP, stage B: the remaining module and package names

30 November 2026, Claude session (AI-written), at [Ren's words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-the-best-name-for-the-love-field-module.md): "pick the best name for wisdom for the whole", and "make sure the rest of the stage B is finished … and started at the right time". The first piece, `LoveField` → `NonPossessiveSupport`, is a payload of its own (`98c33afad`, see [NOTE](NOTE.md)). Two independent readers (Fable, read only) proposed these names from the Lean statements before the session chose; the session's choices and reasons are below.

## Names

| Now | Becomes | Why (what the statements prove) |
|---|---|---|
| package, folder and namespace `ConcernEmergence` (`concern-emergence/`) | `OpenConcern` (`open-concern/`) | Concern kept along every handoff chain (origin floor ≤ floor ≤ reserve, entities kept distinct) and never sealed (`open_concern_universal_non_sealing`; no fixed circle suffices). Preservation is a field of the pullback and widening is declared by the stage, so "emergence" is not earned; "open" is, by the non-sealing theorems, and it sits beside its base `OpenOntology`. |
| `ConcernEmergence.Core` | `OpenConcern.Core` | kept |
| `ConcernEmergence.ScaleConcern` | `OpenConcern.HarmAwareCondensation` | harm-refined congruence, the coarsest harm-lumpable class, minority erasure by dynamics-only condensation |
| `ConcernEmergence.ContinuousPhase` | `OpenConcern.ReplicatorThresholds` | replicator and discount thresholds between prestated types |
| `ConcernEmergence.CompositionalOpen` | `OpenConcern.NetworkHandoffs` | coordinated handoffs on dissipative networks |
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

## Built (30 November 2026, after TR-30B landed)

Branch `claude/np-stage-b-20261130`. It is stacked on the `NonPossessiveSupport` payload `98c33afad` and merged with main `93b628111c`; that merge is `920ee1b31`.

**Done with the repository's tools.**
- Eighteen files were moved by `research.py move` (receipt `np-stage-b-2026-11-30`), and three record ids were renamed by `research.py rename-id` (same batch). The record ids are now `open-concern`, `reserve-coupled-reading` and `universal-process-kernel-and-classicality-separations`. The old anchors stay beside the new ones.
- Namespaces, modules, declarations, checkers, tamper suites, records, atlas entries and pages now carry the names in the table above.
- Five records got a history note each. All history notes and `former_ids` are kept as written.

**Kept, by the freezes.**
- The folder `concern-emergence/` keeps its name, and so do its checker, tamper suite and receipt. The foundation freeze (`FOUNDATION-FREEZE-v1.json`) pins the tamper-suite path. The lake package inside the folder is `OpenConcern` (`srcDir` unchanged).
- `experiments/concern-emergence-lab` keeps its name and bytes. It is a preregistered benchmark whose `FREEZE-SPEC.json` pins its files, and its frozen spec names the architecture `ConcernEmergence-HarmAware`.
- The breakage atlas's own "cross-substrate periodic table" (跨基底破缺周期表) is a different table and is not renamed.

**Row KJ's deferred names, taken here at its request.** Each is named at what its statement proves:

| Old name | New name |
|---|---|
| `open_careFieldGate_coalition_phase_transition` | `coalition_gate_regimes_conjunction` |
| `greedy_multi_entity_concern_barrier` | `greedy_trap_and_carer_cases_conjunction` |
| `hard_one_way_downstream_not_entails_wall` | `one_way_downstream_not_entails_and_conditional_bridges` |
| `assortment_phase_flip_witness` | `assortment_threshold_crossing_witness` |
| `bistable_hysteresis_irreversibility` | `bistable_hysteresis_basin_kept_after_parameter_return` |
| `constructive_synthesis_master_theorem` | `constructive_synthesis_seven_pillars_conjunction` |
| `l3_introspection_disturbance_vs_commuting_widening` | `l3_noncommuting_measurement_disturbs_commuting_widens` |

The eighth, `love_field_cross_layer_periodic_table`, became `nonPossessiveSupport_cross_layer_witnesses` in the first piece.

**Owed.**
- After the running train lands: one compile of the 22 modules downstream of the change against its finished library.
- An independent read.
- Owed to the train after that: the package refreshes with tamper suites for open-concern (folder `concern-emergence`), generative-viability, open-ontology, scale-irreducibility, operational-space, universal-kernel and constructive-synthesis; the record re-points; the render; the gate.

## Checked (30 November 2026, on main `9ada3bf08d` merged)

**Read.** An independent Opus reader found no change to any statement or proof (word-level diff of the 22 `.lean` files), and nothing frozen touched. It asked for:
- one name, `greedy_trap_learner_reversal_and_carer_cases_conjunction`, so that the learner reversal is named;
- docstrings and tellings that drop "master", "phase transition", "irreversible" and "cognition" where no statement proves them;
- §3.3 of the canonical map titled by what its table holds.

All were taken, along with `core_kernel_ii_master_synthesis` → `core_kernel_ii_root_conjunction`.

**Compiled.** The 76 package modules in the import closure compiled against a copy-on-write snapshot of TR-30C's library; the snapshot's package oleans predate TR-30C, so the closure was rebuilt from source. Four linter warnings on `OpenConcern.NetworkHandoff` showed that the module duplicated the namespace of its structure `NetworkHandoff`. The module is now `OpenConcern.NetworkHandoffs`, and no warning is left.

**Axiom reports.**
- Empty: the reserve-coupled-reading firewall and `greedy_trap_learner_reversal_and_carer_cases_conjunction`.
- Mathlib's standard three: the conjunctions of the Mathlib-side modules.

**Core.** Row AM's five comment-only edits (`UnitMatchings`, `Weightings`, `ModelStatements`, and the root `Becoming`) passed `scratch_build.py`: `unclean: []`, `with_axioms: {}`, with 978 steps reused for the root.

**Lab and records.** The reserve-coupled-reading lab reruns to identical outputs, and its 13 tests pass. `research.py links` finds broken links only in generated pages and in links to the renamed record pages, which the render writes. `research.py check` leaves the following, each owed to the train:
- proof bindings and aliases waiting on the refreshed package receipts;
- 70 source drifts. Most come from the four core comment edits, which every record citing those modules reads.

**Owed to the train.**
- The core run.
- Package refreshes with tamper suites for open-concern (folder `concern-emergence`), generative-viability, open-ontology, scale-irreducibility, operational-space, universal-kernel and constructive-synthesis.
- `proof_uses.py`, the re-points, the render and the gate.
