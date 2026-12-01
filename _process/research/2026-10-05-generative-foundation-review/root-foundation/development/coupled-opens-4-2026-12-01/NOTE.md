# Row CL4: what row CL3 left open in coupled composition across scales

Row CL3 (frozen at `fb1afb56bc`, [its note](../coupled-opens-3-2026-11-30/NOTE.md)) settled the stride question in two classes. It left open an iff for lax closings across strides, and whether a coarse macro can need the stride for one process. It also left the sealed path form, a domination law, lower path levels, and an instance of `aligned_kernel` with intervention-dependent macros.

## What is proved

### The restart tube and the unit lax iff (`StrideTube`)

- **The restart tube** (`LaxSim.restart_tube`): a unit-stride lax simulation onto a deterministic step, with the start in its fine epoch at `0` and absorbing `Δ`, keeps the reading tube at radius `Δ` from every reached state, over courses of every length.
  - So every restart defect along the reach is a radius the closing's margin must hold (`LaxSim.UnitCertifiesAt.restart_margin`).
  - `restart_defect` and `swap_unit_never_closes` are now its calls.
- **The unit lax iff** (`unitCertifiesAt_iff_crossRestart`): at unit stride, onto a deterministic step, with every reached state live, a lax closing in the sense of `UnitCertifiesAt` exists exactly when three things hold:
  - a monotone `α` and an `ε` absorbing `Δ`;
  - the cross-restart bound `CrossRestart`;
  - the orbit margin.

  Epochs, gains and certificate are free. Necessity is `LaxSim.crossRestart` and `UnitCertifiesAt.orbitMargin`, and `restartSim` builds the converse. This is the unit, deterministic half of the iff the kernel page listed as not proved. That `CrossRestart` does not measure contraction is argued, not proved.
- **With the macro free the question is trivial for floors** (`LaxSim.floor_unitCertifies`).
- **The phase witness** (`PhaseWitness`): the reading `40` recurs at phases `0` and `3`, with two-step outcomes `41` and `39`.
  - Stride two closes onto the held coarse macro `stepR` (`grid_certifies`).
  - No unit step whose second iterate agrees with `stepR` at the start's reading gives a unit lax closing (`root_unit_never_closes`).
  - Nor does any relational unit macro whose two-step traces from `40` end at `41` (`root_relational_never_closes`, through `LaxSim.restart_relational`).
  - The floor step closes at unit stride (`stride_needed_for_macro`). The need is therefore relative to the held coarse macro, not to the process.
  - On this witness the failure does not separate the restart route from orbit tracking (`root_iter_never_closes`). The swap witness of row CL3 does separate them.

### Domination by the coarsening formula (`StridedLaxComposition`)

- **The relation:** an open path simulation is within the coarsening of a unit-stride part (`OpenSubPathSim.CoarseLe`) when its gain, slack, one-step path bound and draw modulus are at most those of the coarsening formula. Coarsenings meet it by definition, and it passes to products and list composites (`CoarseLe.compose`, `composeListPathSim_coarseLe`).
- **The law:** the stride-1 closing gives the coarse closing of any such simulation (`coarsened_closing_of_coarseLe`), and `coarsened_closing_of_unit` is its case.
- **The three-part system:** the parts-first stride-2 closings at drift 0 and 1 are now calls on stride-1 evaluations, not `decide`s (`tripleSim2_coarseLe`, `triple2_closing`, `pair2_closing`). This joins the parts-first and closed-first routes at one premise.
- **Not proved:** the converse for `CoarseLe` parts.

### A sealed level read in blocks (`StridedLaxComposition`)

- **The tree bound at unit stride:** at stride bound 1 a tree of products and sealings has its inner conditions on and above the diagonal (`SealTree.inner_at_unit`), and its gain bound is exact on the diagonal (`SealTree.gain_eq_at_unit`).
- **The closing laws:**
  - At every drift, the coarse absorption gives the tree's premise at `ρ = Δ` under slack gaps at most 1 (`sealTree_coarsened_absorb_unit`).
  - The premise at `ρ ≥ Δ + δ` gives the coarse closing at drift `δ` (`sealTree_coarsened_closing`).
  - At drift 0 the two are an iff (`sealTree_coarsened_absorb_iff`).
- **Determinism:** it composes through sealed and paired macros (`sealedMacroProcess_det`, `pairPortProcess_det`). No law composing the epoch premises is built.
- **`SealedStrideWitness`:** the sealed pair read in blocks absorbs at 11 at drift 0 and fails at 10 at every drift. With phase weight 30 it fails at every `Δ ≤ 77` at every drift and absorbs at 78 at drift 0. Both hold at every block length. These are statements about the absorption premise; no kernel is built.
- **The threshold 78:** `heavy_phase_absorb_fails` gave it "from computation, not Lean". It is now evaluated inside `heavy_phase_coarse_threshold`'s proof, and that docstring points there.

### A lax causal abstraction restricted to a menu (`FamilyLaxViability`)

- **The restriction:** `LaxCausalAbs.restrict` is again a lax causal abstraction, so every such theorem applies on a menu.
- **The witness:** on `ModeMenuWitness`, three modes whose macro maps differ by intervention at stride two:
  - the menu `{drop, recover}` has a common certificate (`menu_cert`);
  - every sample-and-hold controller choosing from it on a sub-grid of the block starts, with first sample 0, keeps the guard (`menu_on_grid_kept`);
  - each mode alone keeps the guard, yet no certificate inside `39 ≤ q` of the pooled macro of all three contains 40, and an on-grid controller over all three leaves the guard (`members_not_menu`).
- **Scope:** no converse of `aligned_kernel` is proved. That the failure lies in the macro closed loop is argued.

## Method and checks

- **Design round:** five designers, five adversarial readers and a verdict on Fable, all reading only ([design-round.json](design-round.json), [VERDICT.md](VERDICT.md)). Vertical composition with a lower path level was dropped, with a sound new lead (path transport) kept open.
- **Build round:** four lanes in three chains in overlays, through the shared queue. Each lane was read adversarially, and Restart and Menu had fix passes ([build-round.json](build-round.json)).
- **Integration:**
  - the readers' remaining fixes;
  - a script check: no existing statement changed;
  - a joined scratch build of the four changed modules: nothing unclean, every axiom report empty, 311 theorems;
  - an environment audit: 947 constants, one pre-existing `.injEq` on `propext`.
- **A final read on Fable** ([FINAL-READ.md](FINAL-READ.md)): the Lean sound, both "becomes a call" claims hold, and eight tellings were fixed. Most were in the integration's sentences: dropped premises, the second-iterate agreement, and "proved as" for the 78.
- **Deferred to the train:** the core run, the full suite, `proof_uses.py`, the record bindings and the render.

## What remains open

- **The stride question:**
  - the stride-`(n + 1)` lax iff with an excursion gain;
  - an iff for relational unit macros;
  - whether `live` is necessary;
  - a contrast where a root closes in the path class at unit stride but not in the unit lax class, for a held coarse macro.
- **Vertical composition with a lower path simulation by path transport:** the pivot at the pushed lower path point, with a transport premise. See [VERDICT.md](VERDICT.md), "Kept open" 1. It waits for the next `MultiScaleViability` change.
- **The converse of domination** for `CoarseLe` parts (a member-extraction lemma for `listMax`), which would make `triple2_absorb_fails_six` a call. Also strictness of domination as a Lean witness.
- **Sealed levels:** epoch-composition laws through `hideEnv` and `compose`, with the block-length transfer for every sealed witness, and an iff at drift above 0.
- **Housekeeping:**
  - `laxSim_trace_epoch` retires with the next `PolyComposition` edit;
  - `ThreePartWitness.strict_id` moves to the root namespace;
  - a base structure for the repeated `coarsenPath` premise block.
