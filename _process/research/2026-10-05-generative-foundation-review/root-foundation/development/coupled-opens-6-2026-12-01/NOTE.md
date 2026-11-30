# Row CL6: the three items row CL5 left open

At Ren's word of 1 December ("let's spawn astra agents to finish them"), the three items [row CL5](../coupled-opens-5-2026-12-01/NOTE.md) left open were designed and built by three Codex astra lanes. Each wrote its design first (`DESIGN-*.md` here), then implemented it in an overlay. Each lane then had an adversarial Codex read and a fix pass. The integration pass, an adversarial read of its prose and a fix pass also ran on Codex. This session checked, committed and froze the result.

## What is proved

### Vertical composition with a lower path simulation, by path transport (`MultiScaleViability`)

- **The law:** `PathLaxSim.compTransport` composes two path simulations. Its premises are a restart at upper block starts, compatible epochs, a monotone modulus bounding the upper projection, lower boundary absorption at `Δ₁`, and the transport inequality. The composite's boundary slack is `sim₂.ε + μ₂ Δ₁`; its excursion slack is `sim₂.η + (μ₂ (sim₁.β Δ₁ + sim₁.η) + ρ)`.
- **The bound:** `PathLaxSim.compBound` is the pivot bound.
- **The cases:** `PathLaxSim.compOf`, `LaxSim.compPath`, `LaxSim.comp` and `LaxSim.compAdditive` now run through these.
  - `LaxSim.advance_blocks` is a call of `PathLaxSim.advance_blocks`.
  - Five private helpers are retired.
  - Every public statement is byte-identical.
- **New reach (argued, not stated in Lean):** a Boolean flip at stride six, whose sixth power no unit map gives, is reached by the transport law and not by coarsening after composing. It is checked by exhausting the four unit maps in `DESIGN-transport.md`.

### The `PolyComposition` housekeeping (`PolyComposition`, `StridedLaxComposition`)

- **`laxSim_trace_epoch` retired:** a search of every Lean file under `experiments` found no caller.
- **`coarsenPath` through the held-step block:** `SubstrateLaxSim.HeldStep.coarsenPath` and `OpenSubLaxSim.HeldStep.coarsenPath` are the constructors. The old `coarsenPath` constructors and their comparisons are now their calls (`HeldStep.coarseGe`, `HeldStep.coarseLe`), with statements byte-identical.
- **`ThreePartWitness.strict_id` and `stride_id_le_one` stay:** a record and a statement cite them.

### The relational unit iff (`StrideTube`)

- **The iff:** `unitCertifiesAt_iff_restartGfp`. At a prescribed radius `Δ`, a unit-stride lax closing onto a relational macro exists exactly when two things hold: the guard margin holds on the macro reach, and there is a monotone gain `γ` with `γ Δ ≤ Δ` for which every reached fine reading lies in the greatest fixed point at its trace length. The deterministic unit iff now calls it.
- **The branch witness:** `AllTraceRestart` (every trace restarts) gives a restart-closed family (`allTraceRestart_iff_blockRestartClosed`). `BranchWitness.choice_needed` shows it can fail while a closing exists, because the closing chooses the branch `5 → 7 → 7`.

## Checks

- **The Lean:** the four integrated files match their read overlays byte for byte. No public statement changed, and the removals are `laxSim_trace_epoch` and five private helpers.
- **The joined scratch build:** eleven modules, among them the importers of `MultiScaleViability` and the `PolyComposition` cone up to `StridedLaxComposition`. Nothing unclean, every axiom report empty.
- **The environment audit:** 1,423 constants, only generated `.injEq` on `propext`.
- **Pages and records:** links 0 broken, the front test OK. The record check shows only the receipt-binding and drift errors a core run clears.
- **The Codex reports:** kept in `codex/` as plain text.
- **Deferred to the train:** the core run and the full suite.

## What remains open

The three items are closed. Leads in the lane designs: a transport instance in Lean (the Boolean flip), and a relational iff at strides of two or more (the normal form `laxCertifies_iff_blockRestartClosed` already covers relational macros at every stride; its relational closed form is not stated).
