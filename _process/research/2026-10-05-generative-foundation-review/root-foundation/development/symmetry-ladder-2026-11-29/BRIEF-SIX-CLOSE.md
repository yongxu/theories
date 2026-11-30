# Brief for the close of the sixth part of row SY (30 November 2026)

## What we are doing

The project (`~/theories`, see `AGENTS.md`) proves in Lean 4 a compositional mathematics of open adaptive systems. Row SY looked at what group theory, quantum physics and frontier physics add to it. Its sixth part (`BRIEF-11.md`, read it first: its "Rules for every agent" bind you here unchanged) pushed five recorded items, PAR, CHI, RAH, RES and KRA, and was joined in `joined-8/` (read `joined-8/RESULT.md`). A Fable critic (`review/SIX-CRITIC.md`) judged CHI, RAH, RES and KRA at their end and PAR not. Readers left findings open after two fix rounds (each lane's `lanes/six-<KEY>/REPORT.md`, section "Open findings left after two fix rounds").

Ren, the author, has said of this row: "long horizon, elegant outcome, please, finish". So this is the **close** of the sixth part, not a new part. It has four aims, and nothing beyond them:

1. **No wrong sentence stays.** Every finding of category `wrong`, `overstated`, `wording` or `citation`, and every defective wall, is corrected: the docstring brought to the Lean, or better the true sentence proved; a wall's witness repaired so it meets every other premise.
2. **PAR to its end.** The critic's "Remaining" list for PAR, items 1 to 4, in Lean; item 5 as register entries.
3. **One join, CHI with RAH** (new lane STJ, after both): a file `symmetry-ladder/StableJoin.lean` importing `IteratedChannel` and `PeripheralSpectrum`, stating under a faithful invariant state (`Φ.apply ρ = ρ`, `ρ` positive definite) that `(stableMultDomain Φ).toSubalgebra = stableZeroGap Φ`, that its submodule is `peripheral Φ`, and Rahaman's Thm 2.5 in full with his two-sided `M_{E^∞}` read as `stableMultDomain` (automorphism, splitting, spectrum), each part a call of the two files' theorems.
4. **Everything else still short is either pushed or recorded.** A `still-short` finding is pushed only if its end form is evident and costs about one Lean run; otherwise it is returned as a register entry: the theorem, what it states, the end form as one precise Lean line, and why it was not built now. The critic's cross-item joins 2, 3, 5 and 6 are register entries, not built (join 4, KRA's freedom carrying the gap and its sets, is built if it is one line, as the critic says). Ren's standing instruction: "a wrong statement can be two things, it can also mean that the prove is not at the end - so if you see this situations, instead of just "correct the name", push to the end, or at least, record them for later improvements".

A name that reads as an unconditional fact but carries a premise (RAH's faithful-state forms) is a `wording` finding: rename it to say its premise (for example the suffix `_of_faithful_state`) where no other file uses it, or else keep the name and make the docstring's first sentence state the premise. Names say what is proved.

The literature the critic named for RAH and CHI (Carbone and Jenčová, arXiv:1905.00857, on the decoherence-free algebra under a faithful invariant state; Frigerio and Verri 1982; Wolf's lecture notes, chapter 6; arXiv:2403.12926) was reached at abstract level only: cite it "as summarised in" or "known in substance in", never as a theorem number checked here. Remove any sentence saying the faithful-state forms were not found in the literature.

## Rules for this close

- Everything in `BRIEF-11.md`'s "Rules for every agent" holds. Lanes continue in their own copy `lanes/six-<KEY>/joined`; the new lane STJ copies `joined-8` to `lanes/six-STJ/joined` and then takes CHI's final `IteratedChannel.lean` and RAH's final `PeripheralSpectrum.lean` from their lanes (and their oleans, or rebuilds them).
- **At most 12 Lean runs per lane** (STJ at most 8), through the queue, one at a time. RES had used about 28 before this close; keep RES to what its findings need.
- Never weaken a statement; keep every public name used by another file; a statement strengthened by appending a conjunct or dropping a premise is fine.
- Return a short structured report. Its `summary` field, at most 250 words, is what the joiner and the critic read first.
