# Lane lob (row MP, 30 November 2026): register

## What the lane proves

For the kernel box `Box R P x` (every `R`-successor of `x` satisfies `P`), Löb's axiom holds at `x` for every predicate exactly where `R` is transitive on the triangles from `x` and `x` ends on every branch (`«尽»`), with no classical principle (`lobAt_iff`; global form `lob_iff_frame`). Finite frames show that each clause does work and that Löb at a point is not inherited by its successors. Read through the grammar, Löb's axiom for the box over a pattern's lines is ending on every branch, and for the box over renewing-into it is ceasing (`«息»`); what ends has no infinite line of continuations, and what ceases has no infinite line of renewals. These are the two one-step corollaries that LOGIC.md L-09 lists as unstated. A modalized self-reading has at most one fixed-point value at `x` exactly where `x` ends on every branch; on any frame ranked into `Nat` it has exactly one fixed point up to pointwise `↔`, the finite iterate. Given six derivability conditions and a supplied Löb sentence, a proof of `□P → P` gives a proof of `P` (`lob_of_fixed`). Witnesses show that necessitation and four are each needed. Curry's paradox is the identity-box case, and the kernel box meets the conditions exactly on transitive frames. On the frame of finite depths, two FairBots, PrudentBot with itself, and PrudentBot with FairBot each have mutual cooperation as their only solution, and PrudentBot defects against CooperateBot from depth 2.

## Modules and count

The lane has three core leaf modules in `overlay/Becoming/`. All are `Init`-only. They hold 60 theorems:

| Module | Theorems | sha256 |
|---|---|---|
| `Becoming.LobFrame` | 36 | `34cb8a4c…711b` |
| `Becoming.LobDerivability` | 12 | `4c49e154…a037` |
| `Becoming.ModalAgents` | 12 | `809f284a…6518` |

Checks run:
- `build-r3.json`: `unclean: []`, `with_axioms: {}` for all three.
- This round changed docstrings only. With comments stripped, the code is the same as in round 2. The lister was rerun on the final bytes: exit 0, output identical (`lister/lister-out-r3.txt`).
- `rewire/Becoming/LobRewireCheck.lean` is a receipt module, not for landing: 4 theorems, exit 0, `with_axioms: {}`. It replaces the old `lister/BelowCheck` receipt, which was empty and had no exit status.

There were 5 Lean runs this round (one failed on a missing `open Generative` in the receipt module) and 16 in the lane. No core run, gate or full suite was run; they are deferred.

## Owed (outside this lane)

**Payload status (30 November, after the folds):** items 1 and 2 are done on the payload branch: `yan_of_line` moved into `GrammarMap`, `ProcessRepresentation.run_yan` calls it, and LOGIC.md L-09 says both one-step corollaries are stated. Item 3 and the records are the batch's (INSTALL.md).

1. **Rewire `run_yan` through `yan_of_line`.** Owner: the integrator, at landing (stock modules).
   - (a) Move `yan_of_line` unchanged from `LobFrame` into `Becoming/GrammarMap.lean`, right after `«延尽不并»` (namespace `Becoming`). Delete it from `LobFrame`. `ends_no_line` and `xi_no_line` then resolve to `Becoming.yan_of_line`; update the docstrings' and lister's name.
   - (b) In `Becoming/ProcessRepresentation.lean` (`run_yan`, line 513), replace the body with `yan_of_line r.state rfl fun n => ⟨⟨r.act n, r.step n⟩, trivial⟩`. This exact term is checked: `run_yan_by_line` in the receipt module.
2. **LOGIC.md L-09, the first "Known weaknesses" bullet.** Owner: the integrator or the dossier's owner. Replace "Neither one-step corollary is stated in Lean (…); the converses depend on the hypotheses of Q23." with "Both one-step corollaries are stated: `Becoming.LobFrame.ends_no_line` (from «延尽不并») and `Becoming.LobFrame.xi_no_line` (from «生生不息» and «生生即延»); the converses depend on the hypotheses of Q23 and are not stated."
3. **Crosswalk `cx-pal-lob-theorem`.** Owner: the integrator. Edit the source, `theories/becoming/results/atlas/entries/correspondences.json`, then re-render with `tools/research/atlas.py`; never hand-edit the generated `.md`.
   - Its Reading says "'Löb' is not in the account". Replace that with pointers to `LobDerivability.lob_of_fixed`, `trust_iff_proved` and `curry_of_lob`, `LobFrame.lobAt_iff`, and `ModalAgents`.
   - The result record and the chapter home for this lane are owed at landing too.

## Registered deviations (decided, not owed)

- **Test (6) / FREEZE rule 1.** `lob_excludes_reflexive` does not call `«诸承在内当且仅当自反»`: the pointwise form needs only `lobAt_irrefl`.
  - So the T-correspondence join is told, not proved.
  - `lob_iff_frame`'s call of `«诸承闭当且仅当传递»` is a seating.
  - The proof-term join to the 4-correspondence is `frame_derivability_iff`, which the tests did not name.
  - If the named call is wanted anyway, append `lob_and_inside_empty` from the receipt module to `LobFrame` after `lob_excludes_reflexive`. It is checked, but it is a seating.
- **Test (9)** is met only in stronger forms:
  - `prudentBot_pair_cooperates` and `prudentBot_fairBot_cooperate` are iffs; the frozen forms are their `.mp`.
  - `lob_needs_four` adds the conjunct ¬four.
- **Tests (3) and (11)** are met by construction.
- **`Below` at `rank := id`** is checked in the receipt module (`below_fixed_iff_approx`, `below_fixed_exists`). It is not written in `LobFrame`, where it would be an instance with no content.

## Left open (no owner yet)

- The converse of `ends_no_line`, from no infinite chain to `«尽»` (L-09, Q23).
- A decision procedure for the finite-frame agents' values (they are proved by hand).
- The PrudentBot values as instances of `modalized_fixed_iff_approx`.
- The syntactic de Jongh–Sambin theorem in GL.
- The arithmetic reading (Segerberg and Solovay completeness), which is cited only.
- Curry stays a recognition: `deeper/ReflectiveIdentity.lean` imports only `Std`, so `curry_fixed_point` cannot call `curry_of_lob`.

## Offered from outside the lane (30 Nov, about 04:10 WIB, corrected later the same night), not taken in this round

The session "Map structure and emergence patterns" sent a compiled scratch check at Ren's word "read the Löb lane and tell MP if they meet": `tmp/fit-check-kept-two-valued-2026-11-30/LobMeets.lean`. Its final bytes have sha256 `2455d62a…`, 5 theorems and an empty axiom report. It imports that session's unlanded `KeptTwoValued`. Its own reader corrected it to one meeting:
- `rankedSystem`, `rankedSystem_step`: `Ranked rank` is the step relation of a `DiscreteDissipative Nat natOrderedScale` (storage `rank`, draw 0, supply 1). This is the kernel's storage structure, not a law.
- `paying_storage_ends`: a storage system with `draw + 1 ≤ supply` ends on every branch of its steps (through `«尽之拉回»`, `ends_below` and `natOrderedScale_rightCancellative`).
- `paying_storage_lob`: hence `LobAt` wherever its steps are transitive.
- `two_valued_rank_depth_one`: a strictly falling rank into a two-valued scale allows no two steps in a row. That a Löb frame of depth two needs more than two values is that session's reading.

Withdrawn by its author: the reflexive corollary, which is this lane's `lobAt_irrefl`, and the DPI-on-Löb-frame claim, which uses transitivity only.

`paying_storage_ends` is the candidate proof-term join to `Kernel.DissipativeOpen`. Before landing it, check it against `Amounts.rests` and `Kernel.Enriched.BoundedRankChain`, and have someone who did not write it read it. Owner: row MP's next landing round or row KP. It is not done in this round.
