# Row CL3: what row CL2 left open in coupled composition across scales

Row CL2 (frozen at `341f578bfe`, [its note](../coupled-opens-2-2026-11-30/NOTE.md)) left five questions open. The leading one was row CL's: **is a coarser block stride ever needed?** Row CL2 had narrowed it three ways and found that closing coarsened parts gave 190 where reading the closed system in blocks gave 191.

## What is proved

### The slack inside the excursion max; closing coarsened parts reaches the unit closing (`StridedLaxComposition`, `LaxCoarsening`)

The coarsenings `SubstrateLaxSim.coarsenPath` and `OpenSubLaxSim.coarsenPath` now put each part's slack inside the excursion max: `β r = max r (gain r _ + ε)`, `η = 0`. Their own proof already held the tighter bound and then weakened it. Only bodies changed.

- **The three-part system:** closing the coarsened parts certifies **191** at stride 2, at drift 0 and at drift 1 (was 190 and 189), as stride 1 does. Eight `StrideTwoWitness` statements carry the new numbers and radii, and `uniform_drift_absorb_fails` now reads `Δ ≤ 122`.
- **The radius law:** where one step of the closing's path gain keeps `Δ`, every iterate from `Δ` is `Δ` (`closePathStepGain_iterMap_eq_of_le`). `triple2_radius` and `pair2_radius` are its calls, not decided coincidences.
- **The peak law:** iterating `x ↦ max x (f x)` for a monotone `f` gives the peak of the iterates of `f` (`iterMap_eq_peakIter`). For two coarsened parts, the iterates of the closing's path gain are the peak of the iterates of the larger of the two parts' fine one-step gains with their slacks (`closePathStepGain_coarsenPath_eq_peakIter`).
- **The closing data:**
  - The stride-1 closing at `Δ`, with coupling inputs raised by the drift, gives the closing of the coarsened parts at `Δ`, with in-block radius `Δ` (`coarsened_closing_of_unit`).
  - At drift 0 with slack gaps at most 1, the closing of the coarsened parts absorbs exactly when the unit closing does (`coarsened_closing_absorb_iff`).
  - It also absorbs exactly when the closed unit simulation read in blocks does, with both in-block radii `Δ` under absorption (`close_coarsen_absorb_iff`). This is evaluated at `Δ = 7` on the three parts read as one part (`three_part_close_coarsen_seven`).
  - These compare closing data, not macro certificates, and no iff is proved at drift above 0.

### The stride question in a class where it is not degenerate (new core module `StrideTube`)

- **The path class:** path closings along the iterates of a held macro step `stepQ` (`IterCertifies`; epochs, gains, certificate and radius free).
  - A closing exists exactly when every fine course stays, time for time, within some `D` in reading of the orbit of `stepQ`, and every state within `D` of that orbit meets the guard (`iterCertifies_iff_tube`).
  - Neither condition mentions the stride, so closability in the class does not depend on it (`iterCertifies_stride_iff`).
  - The converse is built with constant gains, so this closing notion measures no contraction.
  - A path closing along the orbit gives the tube at its margin radius, with every premise asked only on the orbit (`PathLaxSim.certifiesAt_tube`, through `tiedSet`).
- **The lax class:**
  - A unit-stride lax simulation onto a deterministic step must restart from every fine reading (`LaxSim.unit_step`, a call of `unit_chain`; `unit_restart_defect`; `UnitCertifiesAt.restart_defect`).
  - On `SwitchedDrainWitness`, member `true` with the held fine step `swapQ` (whose square is the macro there): stride two certifies, and no unit-stride lax simulation onto a process stepping by `swapQ` closes in the sense of `UnitCertifiesAt`, at any radius with any epochs and gains (`swap_unit_never_closes`, `stride_needed_for_swap_step`).
  - In the lax class a coarser stride is needed for that step. With the identity as the fine step, the unit stride closes.

### Block-aligned controllers as sub-laws of the dwell law (`FamilyLaxViability`, joined with `CausalAbstraction`)

- **The general law:** for a lax causal abstraction and a menu of interventions, one certificate of the pooled menu macro keeps every controller whose steps map to the menu's dwell law at a sub-grid of the block starts (`LaxCausalAbs.aligned_kernel`). It needs absorption, the margin, and the start in the fine epoch at `σ 0`. It is one call each of `LaxSim.dwell_lax_kernel`, `dwell_kernel_of_starts` and `Viability.kernel_of_stepMap`.
- **Its cases:** the sample-and-hold controller maps so (`sampled_kernel`), and so does the open-loop schedule under `Strict` (`scheduled_kernel`).
- **The older transfers:** they keep their own premises and are not cases.
- **The witness:** on `SwitchedDrainWitness` read as one interventional system (`lcW`), on-grid sampling keeps the floor. Off-grid sampling with blocks no shorter can leave the guard (`on_grid_not_off_grid`).

### Vertical composition of path simulations (`MultiScaleViability`)

- **The triangle core:** an upper path simulation, and a fine process tracked by traces of the middle level, give a path simulation onto the top by the triangle inequality alone (`PathLaxSim.compOf`).
- **The first route:** a block-start lower level under a path upper level, with a placement premise relating the upper path to a given path within `ρ`, is `LaxSim.compPath`.
  - `LaxSim.comp` is its case at the constant path with `ρ = 0` (`LaxSim.comp_toPath`, by `rfl`).
  - `comp` and `compAdditive` now run through `compOf`. Their importers (`LaxChain`, `CausalAbstraction`, `MultiScaleTowerBridge`) compiled unchanged.
- **The tower:** a two-level tower whose upper level is a coarsening closes at stride 4 (`PathTowerWitness.tower_certifies`). It does not show that a tower is needed.

## Method and checks

- **Design round:** five designers, five adversarial readers and a verdict on Fable, all reading only ([design-round.json](design-round.json), [VERDICT.md](VERDICT.md)). The sealed path form was deferred because the slack change moves its numbers.
- **Build round:** four lanes and a tower witness in overlays, through the shared queue. Each was read adversarially, and three had a fix pass ([build-round.json](build-round.json)).
- **Integration:**
  - The readers' remaining fixes were applied.
  - `Becoming.StrideTube` was registered (CORE 539, README, regions, root listing).
  - A script confirmed that exactly the eight allowed statements changed.
  - The joined scratch build covered eight modules, among them the importers sensitive to `compOf`'s definitional unfolding: nothing unclean and every axiom report empty (317 theorems).
  - The environment audit found 807 constants, with only three `.injEq` on `propext`.
- **A final read on Fable** ([FINAL-READ.md](FINAL-READ.md)): the Lean is sound. Ten tellings were fixed, most in the integration's own sentences. Two were stale 190s in the README and regions, and one was a docstring contradicted by its neighbour.
- **Deferred to the train:** the core run over `MultiScaleViability`'s cone, the full suite, `proof_uses.py`, the record bindings and the render.

## What remains open

- **A sealed level's path form, on top of the slack inside the max:**
  - the determinism laws for sealed macros;
  - `OpenSubLaxSim.hideCoarsenPath`;
  - the sealed closing data as calls of `coarsened_closing_absorb_iff`;
  - the heavy-phase threshold.

  See [VERDICT.md](VERDICT.md), "Kept open" 1.
- **A domination law:** closing the per-part coarsenings is dominated by coarsening the closing. With it, `tripleSim2`'s absorption would be a case of `coarsened_closing_of_unit`, not a `decide`.
- **Vertical composition with a lower path simulation:** a drift premise, or a block-indexed path that removes placement.
- **The stride question across classes:** an iff for lax closings in general, and whether a coarse macro can have no unit square root that gives a unit closing. Families with relational macro steps are also open.
- **An instance of `aligned_kernel`** whose macros depend on the intervention at stride 2 or more.
- **Housekeeping:**
  - `laxSim_trace_epoch` retires with the next `PolyComposition` edit;
  - `ThreePartWitness.strict_id` moves to the root namespace;
  - a base structure for the repeated `coarsenPath` premise block.
