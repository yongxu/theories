# Row CL3: what row CL2 left open in coupled composition across scales

Claimed at the user's word "Continue, keep pushing the frontier" (30 November 2026), on a branch above row CL2's frozen payload (`claude/cl2-20261130` at `341f578bfe`; board rule 10: a handed-over branch is frozen). Row CL2's study, with what it proved and left, is [coupled-opens-2-2026-11-30](../coupled-opens-2-2026-11-30/NOTE.md).

## Candidates

- **(A)** Vertical composition of path simulations (`comp` for `PathLaxSim`), so towers close at strides of 2 or more, with `LaxSim.comp` a case where it can be.
- **(B)** A tighter path step gain (the peak of the iterates in `closePathStepGain`), so closing coarsened parts reaches what reading the closed system in blocks reaches (191, not 190); `laxSim_trace_epoch` retired in the same change.
- **(C)** A sealed level coarsens: path forms of `hide` and `SealTree`.
- **(D)** The dwell law joined with `CausalAbstraction`'s block-aligned switching.
- **(E)** Whether a coarser stride is ever needed for one process, in a form that is not degenerate, proved either way.

## Method

As in row CL2: a design round (a designer and an adversarial reader per candidate, a verdict on Fable), then lanes over disjoint files in overlays with compile-only scratch builds through the shared queue, an adversarial reader per lane, a joined build and environment audit, and a final independent read before freezing. What fails is kept here.
