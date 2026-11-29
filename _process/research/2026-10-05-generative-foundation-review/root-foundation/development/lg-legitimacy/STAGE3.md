# LG stage 3: joined to the package

29 November 2026, at Ren's word "Start stage 3". AI-written. The payload is branch `claude/lg-stage3-20261129` at `20c795584`, ready for the integrator's batch. The leaf was first named `Becoming.Legitimacy`; at Ren's word "soundness is much better" it is `Becoming.Soundness`, and below the new name is used. No core run was made and no receipt moved. The core run, the proof-uses print and the render belong to the batch.

## What changed

**`Gated.lean`: one law below three.**
- `PreservedByAt` and `KeptByAt` let what is allowed depend on the configuration.
- `leaving_passes_allowed` is the law. Where the moves not allowed preserve `p`, and what is allowed is decided, a course leaving `p` splits at a configuration of the course where `p` still holds, with a step from it by a move allowed there.
- `leaving_passes_gate` and `change_passes_gate` are now proved as its cases, with their statements unchanged.
- The header had already called `change_passes_gate` a case of `leaving_passes_gate`; now the proof says so too.
- `KeptByAt.change_passes` is the case for a kept quantity.

**`BeyondCoupling.lean`: the World's law through Kernel I.**
- `Web.CouplingsAlike` names "alike through every member's couplings".
- A selection read off what couples in is exactly Kernel I closure under it (`Web.readOffCouplings_iff_closed`).
- `Web.not_tracks_of_alike_couplings` is `Kernel.Modal.agree_refutes_closed_cert` with that `Agree`. The last clause of `Clearing.counting_dweller_unselected` is re-derived through it, with its statement unchanged.
- `Web.sound_refuses_alike` follows from `Closed.not_entails`.
- The old `not_tracks_of_alike` keeps its statement, since record `selection-read-off-continuations` names it. It is now proved as the generic case of the same kernel law.

**`Becoming/Soundness.lean`: a new leaf.** It is registered in `Becoming.lean`, in `check_becoming.py`'s `CORE`, and in `regions.json` (region `significance`, base `general`).
- `SoundFor` and `BestSound` are Kernel I's guarded box and its greatest fixed point.
- `Web.best_readOffCouplings`: the best selection read off a group's couplings is itself read off them, and contains every sound one.
- Self-endorsement through a view, with `ClosedCapture`'s loop as a case.
- `ReRevisable` over `Gated.KeptByAt`, refuted by the failure kernel. `RuleCapture.turn_locked`'s lock is a case, for any failure every favouring rule meets (`ReRevisable.not_of_ruleCapture`); that favouring is failure is the stated premise `failsOf`.
- J3's frontier through `Agree`.
- Composition, including the delegated standard's nested best.

## Checks

- **Compile.** `scratch_build.py` built the three changed modules and the seven direct importers of the two edited ones (`AlignmentSpine`, `Copying`, `FromTheDynamics`, `HeldPossible`, `ReadingsPersist`, `ReadOffInTime`, `RuleHandoff`). That run covered 54 modules. All were clean, with empty axiom reports, and the signature checks of `Gated` and `BeyondCoupling` passed. Gated has 19 theorems, BeyondCoupling 30 and Soundness 24; after the rename, `Becoming.Soundness` was built again (clean, empty axiom report) and `test_theory_graph` passed again.
- **Theory graph.** `test_theory_graph` was run on the payload tree: 16 tests OK. A reader found that it would have failed without the `regions.json` entry.
- **Not run:** the core run, the other dependents of `Gated` (63 in all) and `BeyondCoupling` (21), and the full gate. Statements are unchanged, so dependents should not move, but only the core run shows it.

## What the reader found and what was done

One Opus reader read the folds without building.

**Done:**
- The `regions.json` entry, which `test_theory_graph` needs.
- The split form for `leaving_passes_allowed`. The first version's conclusion let the allowing configuration be any state, which brought back stage 2's "who is acted on" gap.
- The old `not_tracks_of_alike` proved through the kernel.
- `failsOf` as a premise of the capture case, and "does not lower the share" for `Raises`.
- `Web.best_readOffCouplings` at its root name, with its "best" conjunct.
- The `Gated` header's order and wording.
- One name for the couplings relation.
- "What soundness asks" in place of a market word.
- `lost_coarser`'s docstring, which now claims no premise it lacks.

**Left, with the reason:**
- **`origin`/`ReflectedBy` and `change_located` are not generalized** the same way. It would be consistent, but nothing here needs it.
- **No obstruction yet uses `ReRevisable.only`.** That is the handoff witness: a failing state from which no reachable move is allowed, with `RuleHandoff` narrowing who can revise.
- **`SoundFor` stays outside Kernel I** while the KJ/RA batch holds `Kernel/Modal.lean`. Once that batch lands, moving `SoundFor` and `refuses_blurred` into Modal in the next batch that touches Modal costs no extra rebuild. `Web.sound_refuses_alike` then becomes `refuses_blurred`'s case.
- **KJ/RA's `merged_refutes_judge`/`fiberDecode_exact_iff` refute exact judges, and `selfEndorsement_cannot_authorize_of_reads` refutes sound authorization.** Neither is a case of the other, and both rest on the same kernel law. Once both land, Soundness can cite them.
- **`odd` is defined a third time.** Two copies already exist, each in its own namespace.

**Changed from STAGE2's plan:**
- `exact_exists_iff` is dropped as a restatement of `factorizing_cert_iff_closed`.
- `keptByAt_of_keptBy` became `PreservedBy.allowed`.
- The dweller clause goes through `not_tracks_of_alike_couplings`, not `sound_refuses_alike`.
