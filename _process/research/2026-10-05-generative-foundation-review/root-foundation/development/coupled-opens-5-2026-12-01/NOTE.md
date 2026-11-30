# Row CL5: what row CL4 left open in coupled composition across scales

Row CL4 (frozen at `114a0c4cf2`, [its note](../coupled-opens-4-2026-12-01/NOTE.md)) proved the unit lax iff and left three questions: the lax iff at strides of two or more, the converse of domination, and sealed witnesses at every block length.

## What is proved

**The lax iff at every strict stride** (`StrideTube`):

- **The normal form:** a lax closing exists exactly when there are monotone gains with `r ≤ β r`, slacks and a radius absorbing `Δ`, a restart-closed block family, and a reach margin at `β Δ + η` (`laxCertifies_iff_blockRestartClosed`). The block family's restart condition is also the greatest fixed point of `BlockRestartOp` (`blockRestartClosed_gfp_iff`).
- **Deterministic macros:** the family condition is equivalent to the full-block and excursion bounds along restarted orbits (`blockCross_iff_blockRestartClosed`). This gives the iff at stride `n + 1` without `live` (`laxCertifies_iff_blockCross`).
- **The unit iff:** `unitCertifiesAt_iff_crossRestart` is now the σ = `id` case, and `live` is dropped from it and from `LaxSim.crossRestart`. `restartSim` is retired; `restartClosedSim` replaces it.
- **`live` still matters elsewhere:** `LiveWitness.live_needed` shows a partial deterministic macro closing at radius 0 while its successor orbit breaks the guard. So `live` is still needed for `orbitMargin`.
- **The phase witness:** `PhaseWitness.grid_restart` rebuilds the stride-two closing from its restarted orbits.

**The converse of domination at every drift** (`StridedLaxComposition`):

- **The generic law:** one reflection theorem gives coarse absorption to unit absorption, with coupling inputs `Δ + δ`, under the slack gap. The parts-first absorption is then an iff at every drift.
- **The three-part system:** `triple2_absorb_fails_six` becomes a call, and the three-part routes are equivalent at every drift.
- **Sharpness:** a witness shows domination is strict at the closing, and that the slack-gap bound of 1 is sharp.

**A held-step block composing through sealing** (`StridedLaxComposition`):

- **Composition:** the part-side premises of `coarsenPath` (a deterministic step, time-free epochs, epochs kept by the step) compose through `compose`, `drawShift`, `hideEnv` and `hideWith` (`OpenSubLaxSim.HeldStep` and its laws).
- **The nest:** it is read in blocks at every depth and every block length.
- **The sealed pair:** it absorbs at 11 for every drift up to 8 and fails at drift 9, at every block length; the tree bound reached only drift 1.
- **The env and leak witnesses:** they go by direct routes.

## Method and checks

- **The model change:** at Ren's word of 1 December ("use astra to do more work"), the lanes, reads, fixes and integration ran on Codex astra; Claude only designed, judged and integrated. The verdict ran on Opus, because the Fable limit was reached.
- **Design:** six designers, six adversarial readers and the verdict ([design-round.json](design-round.json), [VERDICT.md](VERDICT.md)).
- **Build:** three lanes in overlays through the shared queue, then an adversarial Codex read of each lane and a Codex fix pass on each. One Codex integration pass, an adversarial Codex read of its prose, and a fix pass on that. The Codex reports are kept as plain text in `codex/` (their links point into the worktree's `tmp/`).
- **Checks:**
  - The integrated Lean files match the read overlays byte for byte.
  - Existing statements are unchanged except the two `live` drops the verdict allowed; `restartSim` and `restartSim_certifiesAt` are retired.
  - The joined scratch build of `StrideTube` and `StridedLaxComposition` has nothing unclean and every axiom report empty.
  - The environment audit covers 192 + 263 constants with no axiom lines.
  - Links show 0 broken, and the front test is OK. The record check shows only the receipt-binding errors and source drift a core run clears.
- **Deferred to the train:** the core run, the full suite, `proof_uses.py`, the bindings and the render.

## What remains open

- **Vertical composition with a lower path simulation (path transport):** in [VERDICT.md](VERDICT.md), "Kept open". It waits for the next `MultiScaleViability` change.
- **The `PolyComposition` housekeeping:** `laxSim_trace_epoch`, `strict_id`, and rewiring `coarsenPath` to the held-step block. It waits for the next `PolyComposition` rebuild.
- **An iff for relational unit macros, and the branch witness.**
