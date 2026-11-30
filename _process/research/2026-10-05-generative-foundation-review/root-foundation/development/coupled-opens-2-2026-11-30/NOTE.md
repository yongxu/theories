# Row CL2: what row CL left open in coupled composition across scales

Row CL closed on main at `ef5373ce52` with its open questions in [its note](../coupled-opens-2026-11-30/NOTE.md#what-remains-open). This row takes them up. The leading one was row CL's own: **is a coarser block stride ever needed?** On the three-part system, stride 1 kept 191 at its least radius against stride 2's 190, but no theorem said why, or whether that is so in general.

## What is proved

### Reading a unit-stride simulation in blocks loses no radius (new core module `LaxCoarsening`)

A lax simulation at unit stride whose macro is a deterministic step `stepQ` can be read in blocks of `n + 1` fine steps. It is then a path simulation onto `stepQ` iterated `n + 1` times, with the path inside a block the macro step iterated (`LaxSim.coarsen`). **The coarsening closes at a radius `Δ` exactly when its source closes at `Δ`** (`LaxSim.coarsen_certifiesAt_iff`). "Closes" for the source means `LaxSim.UnitCertifiesAt`: a macro certificate, absorption, and a margin at `Δ` itself. The source's own `β` and `η` are not used; the usual closing premises give it one way (`unitCertifiesAt_of_closing`).

- One direction needs only `det`. A closing of the coarsening at `Δ` gives a unit-stride closing at the same `Δ` (`coarsen_certifiesAt_unit`). Its unit certificate is the block orbit of the coarse certificate: the macro values reached within a block from a certified one.
- The other direction needs `stepQ q` to be a step of `R` from every state of the certificate (`coarsen_closes`, premise `liveK`); the iff takes liveness everywhere.
- What carries it is a threshold law for monotone gains: **an `n + 1`-th iterate absorbs `Δ` exactly when one step does** (`iterMap_absorb_iff`). With a slack `c ≤ 1` it holds one way (`iterMap_absorb_slack`), and at `c = 2` it fails (`slack_two_contrast`, for the step `dropStep` at `Δ = 10`). Inside a block the path bound is the peak of the first `n + 1` iterates (`peakIter`), which is at most `Δ` under absorption (`peakIter_le_of_absorb`).

The design round had titled this "a coarser stride is never needed". The verdict refused that title, and rightly. The coarse simulation is built only from its source's data, so the iff says nothing about simulations given directly at a coarser stride.

### The block set: one fine certificate at every stride (`MultiScaleViability`)

What is reached inside a block from a certified block start (`PathLaxSim.blockSet`) is the set behind every lax closing.

- At every stride it lies inside every fine invariant containing the certified set (`blockSet_least`).
- When the macro certificate is closed and `α Δ + ε ≤ Δ`, it is itself a fine invariant (`blockSet_invariant`), hence the least one.
- With a margin at the offsets inside a block, it is a fine `Viability.Certificate` (`blockSet_certificate`).
- `path_lax_kernel_of_certificate` is now that certificate's kernel at the start; at unit stride the block set is the certified set (`blockSet_unit`), and `unit_stride_certificate` becomes its case. Two invariance proofs became one.
- Each block start is certified again at `Δ`, so the route uses neither `α_mono` nor `β_mono`.

### The dwell law on path simulations, and where the stride is needed (`FamilyLaxViability`)

- **Path dwell law** (`PathLaxSim.dwell_lax_kernel`): a family of path simulations with common epochs, common bounds and one shared macro path keeps the guard when members switch only at block starts. `LaxSim.dwellSim` is its constant-path case. A kernel of the dwell law is a kernel of each held member (`kernel_of_dwell`), and it moves to every coarser schedule of block starts (`dwell_kernel_of_starts`, through the pullback `Viability.kernel_of_stepMap`).
- **Alignment, not duration** (on `SwitchedDrainWitness`): switching only at the block starts `2k` keeps `39 ≤ x`. Under a minimum dwell `τ` whose switches are not tied to those starts (`minDwellLaw`), the reserve reaches `38` for every `τ` (`min_dwell_leaves`, `aligned_not_duration`). This corrects round 1's reading "dwell ≥ stride". It is shown on this family, not in general.
- **The stride is needed only relative to the epoch domain.** For member `true` alone, with the identity macro, reading and drop metric held, a unit-stride simulation with wide epochs absorbs no radius (`unit_wide_epochs_never_absorb`). The same wide epochs certify at stride two (`sim`, `uniform`). Epochs narrowed to the member's orbit certify the same guard at unit stride, at `Δ = 1` (`narrowSim`, `narrow_unit_certifies`).

### The three-part comparison settled as a case (`StridedLaxComposition`)

- Reading the closed stride-1 three-part system in blocks of two certifies **191 at stride 2** (`StrideTwoWitness.three_part_coarsened_certifies_191`, a call of `coarsen_certifiesAt_iff`). So stride 2 does not force row CL's 190. That number comes from coarsening the parts first and then closing them, not from the stride.
- A coarsened part absorbs exactly where its source does (`SubstrateLaxSim.coarsenPath_absorb_iff`, `OpenSubLaxSim.coarsenPath_absorb_iff`, with slack forms).
- In a closing whose parts' `ε` are within 1 of the larger, the coarse block absorption gives the stride-1 one (`coarsened_closed_absorb_unit`). It is evaluated on the built pair `simX240`, `partSim` (`part_coarsened_closed_absorb_unit`). Through block absorption, then, reading parts in blocks gains no radius in such closings; `slack_two_contrast` shows the lever would need a gap of 2.
- The held block step needs neither a deterministic macro step nor a time-free epoch (`SubstrateLaxSim.block_chain`, over the relation `heldRel`). `held_chain` is now its call.

## Method and checks

- **Design round:** six designers, six adversarial readers, and a verdict on Fable, reading the Lean only. It is recorded in [design-round.json](design-round.json) and [VERDICT.md](VERDICT.md). Four lanes were chosen; the rest were dropped or kept open with reasons.
- **Build round:** four lanes in overlays, with compile-only scratch builds through the shared queue. Each lane had an adversarial reader who did not build, and the one lane with telling findings had a fix pass. The record is [build-round.json](build-round.json).
- **Integration:**
  - the readers' minor wording fixes;
  - registration of `Becoming.LaxCoarsening` (CORE 537, README, regions, root listing);
  - a joined scratch build of the four modules. 100 modules were in the closure and 28 ran, including the importers on the path to `StridedLaxComposition`. Nothing was unclean and every axiom report was empty (197 theorems).
  - an environment audit of the four modules: 647 constants, only three `.injEq` on `propext`;
  - a script check that no existing statement changed;
  - the two static tests of the rule-9 suite, with CORE at 537.
  - a final independent read on Fable of the joined result ([FINAL-READ.md](FINAL-READ.md)): the Lean ready, seven tellings reworded (four in the integration sentences), and the four modules rebuilt clean after them.
- **Deferred to the train:** the cone build over `MultiScaleViability`'s importers, the core run, `proof_uses.py`, the record bindings, the render and the gate.

## What remains open

- **Whether a coarser stride is ever needed for one process and one guard,** with a stride-compatible macro, reading and metric held and the epochs and gains free. This round narrows it three ways:
  - never, relative to a simulation's own coarsenings (`LaxCoarsening`);
  - never through block absorption in closings with ε gaps at most 1 (`coarsened_closed_absorb_unit`);
  - on the switched-drain family, only relative to the epoch domain.

  The routes left are the certificate's reachable set and the path-measured margin. For families with common epochs the answer is yes (`stride_needed` with `uniform`).
- Why the parts-first route gives 190. The cause, `closePathStepGain` keeping `max(r, g r)`, is arithmetic outside Lean; tightening it with `peakIter` is a `PolyComposition` change.
- Joining the dwell law with `CausalAbstraction`'s block-aligned switching (`scheduledProcess`, `coarsenIndex`).
- A family with non-constant shared paths meeting the path dwell law's `hmid`, coupled or not; a coupled needed-instance at stride 2 or more.
- `comp` for `PathLaxSim` (two routes in [VERDICT.md](VERDICT.md)); path forms of `hide` and `SealTree`.
- Per-site sealing moduli (sum at a pair, restriction at a seal); one base structure for the repeated fields; `laxSim_trace_epoch` retired with the next `PolyComposition` change.
- Relational paths, time-exact letters, and whether `SubstrateLaxSim.coarsenPath` and `OpenSubLaxSim.coarsenPath` can become cases of `LaxSim.coarsen` after a closing.
