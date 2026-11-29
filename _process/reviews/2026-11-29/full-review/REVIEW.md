# Full review of the repository, 29 November 2026

Pinned at `104ab7c9a` (see [the pin's limits](#how-this-was-run-and-what-it-cannot-say)). Read-only: nothing was compiled or run, and nothing is committed. Every finding below was opened at its source by a second reader on a different model. Detail for each is in `FINDINGS-BY-LANE.md`, and the raw returns are in `review-data.json`, both beside this page.

## The judgment

No false theorem was found in any lane. The Lean is sound where it was read, the receipts bind to the bytes, and the home pages (`KERNEL.md`, the records, chapter 07) mostly say exactly what is proved.

What blocks the goals is the distance between that and what the project says it is:

1. **The kernel is not yet the reason for the results.** Unity is in the names and the folder layout, not in the proof terms.
2. **The north-star question is about half answered**, and the central alignment claim is not one theorem.
3. **Names sit above statements** in the newest packages.
4. **Empirical contact is honest but thin**, and nothing yet shows a principle from the map beating an equally informed simple rule.
5. **The fronts inflate one hop up** from sources that are exact.

The first two are where the next Lean should go. The other three are tellings and evidence, and most are cheap to fix.

## What holds

- **The proofs and their receipts.** The core receipt is a fresh run (1,896 steps, 0 reused). All 474 source hashes match the files. Every authored declaration has an empty axiom list, and the fronts state the `injEq`/`propext` split correctly. All 26 periphery receipts and all 2,349 proof bindings agree three ways.
- **Nothing was lost in the Wave 3 migration.** All 121,718 deleted paths are in `refs/salvage/pre-run-storage-migration` with identical blobs, and the 75 moves are byte-exact.
- **`KERNEL.md` against the Lean.** Of 67 load-bearing claims compared with signatures across the fronts, 57 match; `KERNEL.md` matched on 31 of 32.
- **Real mathematics with content:**
  - partial-observation synthesis (two-directional, with an executable twin);
  - Ville and the KT e-process, proved rather than assumed;
  - the base-norm data-processing law;
  - the finite Donsker–Varadhan identity, with both limits proved as limits;
  - the Barnum–Knill bound;
  - commuting-pair broadcasting;
  - `coupled_closed_lax_kernel`, the best single across-scale theorem;
  - blindness beyond the coupling closure, and the exact turning-in-time laws.
- **Firewall 2 is one law in proof terms**, and its home states its own reach and limits.
- **Failures are kept.** The three defeats of 29 November are told first and recompute exactly. The real-data failures lead the ledger.
- **The traditions are not made to agree.** In the crosswalk, divergence and contrary readings (108 of 204) outnumber agreement (43), and every classical quotation that could be placed was correct.

## 1. The kernel is not yet the reason for the results

You asked today why there are two cores and why they are not parts of one whole. Commit `46fbf84a5` answered by renaming the fronts to "one formal mathematical kernel". The Lean did not change, and in the Lean they are not one.

- **Few callers.** Outside `Becoming/Kernel/`, nine live Lean files name a kernel declaration (I re-checked this count myself). By the repo's own proof-uses atlas, 6 of 469 other core modules call a kernel theorem, and about 49 of its 116 theorems have any outside caller.
- **The dissipativity atom is the reason for nothing.** No file outside the kernel uses `DiscreteDissipative`, `neutral_pair_invariant` or `cyclic_pair_dissipative_invariant`. Three dissipativity laws stand beside each other: the kernel's, the L1 stock laws, and `OperationalSpace`'s Willems networks.
- **Core Kernel II is a consumer, not a floor.** Its import closure is 227 project modules, 202 outside both cores. Nothing outside its own adapters uses its base-norm half.
- **Two copies inside the kernel.** Core Kernel I re-declared vocabulary that already lived in `Frame` and `Viability`, joined by conversion maps: 49 declarations keep a same-named twin, and the firewall predicate has three names. Several "Rule 9 folds" are the identical statement moved.
- **Spine and ledger interleave.** The Flagship Spine's import closure is 263 of 471 modules, with ledger modules sitting between spine pillars. `CANONICAL-MAP.md:60` says it "sits cleanly above".

The ledger lane lists ten folds that would make one law the reason for another. The three that matter most:

1. One n-component cyclic-network law over `OrderedScale` in the kernel, with Willems' real version and the reserve-headroom bridge as instances.
2. `Viability`'s certificate laws as corollaries of `gfp_step_viability_iff_cert`, with finite iteration identified with `Gfp`.
3. The twin definitions in `Frame`, `Viability`, `Diagonal` and `EvaluativeIndependence` replaced by the kernel's.

Until those land, the true sentence is that the kernel is a clean, independently checkable statement of ten atoms, about half of which later results use.

## 2. The north-star question is about half answered

**Proved, across scales:**
- top-down lax abstraction (a coarse certificate gives fine safety);
- horizontal contract composition with a stated accumulation law;
- binary coupled small-gain composition;
- a viability floor kept through any number of gated upgrades.

**Not proved:**
- **No vertical law over three or more levels.** `towerSim` is a definition with no theorem about its accumulated slack, and its one instance has zero slack.
- **Coupled composition is not closed.** The small-gain theorem returns a closed system, so its output cannot be fed back in as a component. This is the most important missing theorem, and it matches the direction page's own "evolving compositional certificates" unknown.
- **The Stratum-1 fronts name none of the across-scale theorems.** The kernel atoms they do name for composition have no callers.

**The meta-attractor is a family of laws joined pairwise, not one theorem.** Blindness, drain and lock live in different models. No theorem was found whose hypotheses are coupling-blindness plus self-refit and whose conclusion is lock plus drain.

- The composed alignment spine does not take the lock as its plant; capture enters as four witness conjuncts.
- "What sustains keeps making a difference" is a hypothesis in the spine theorems, never a conclusion.
- The rule-shaping clause of the aim appears in no spine theorem.
- `lock_outlives_loss`, the weakest link, pairs a one-step invariant with an assumed outside counter.

One joined law would close the largest gap between the aim and the mathematics: an open component whose warning rule is read from the share, composed with a stock plant, viable exactly when the loss-reading window precedes both the majority crossing and the margin deadline.

## 3. Names above statements

All of these are true theorems told above their content.

| Name in the repo | What is proved |
|---|---|
| "Kramers metastability" (Pillar 5) | A Cramér–Lundberg crossing bound whose premise excludes a recurrent well; its only instance is a transient walk |
| Stochastic detection, filed as constructive | A converse and Type-I control; no achievability or delay bound, so "early enough" is unproved on this side |
| `ConcernEmergence` | Preservation of a concern circle that each stage supplies; widening is by a stage that declares the new entity concerned |
| "Pure-state no-broadcasting" | One fixed pair on one qubit (`KERNEL.md` says so; the docstrings and direction page do not) |
| `LoveField` L2/L3 bridges | Existing free-energy and Pauli facts placed side by side under new names |
| "Periodic Table", master theorems | Conjunctions of earlier cells or of hand-built witnesses |
| Firewall-2 "instances across L0–L3" | Each uses only that its law is inhabited; breadth adds no reach |
| "Closing the 80/20 imbalance" | No count behind it; pillars 1, 4 and 7 give a procedure, 3 and 6 are walls |

`ConcernEmergence` matters most here, because endogenous concern is on the direction page's list of unknowns while the record title reads as if it were shown.

## 4. Empirical contact

- **No learned-system result shows a principle beating an equally informed simple baseline.** Where such a baseline ran, it tied or won:
  - a rate-matched random veto tied the witness (1/20 each);
  - always-audit beat or matched headroom-adaptive audit;
  - the plain remaining-claim rule tied keyed receipts on all 288 workloads;
  - fixed midpoint beat the margin rule (67 against 71 false alarms).
- **LR-DISPATCH-1, the one "Passed" test of 29 November, could not have failed.** The keyed rule is optimal by construction on timely input and the comparator is the same rule fed shuffled bits. It is the decisive evidence cited for two of the six 9/10 decisions.
- **The three defeats are honest but carry little information.** In each, the map-guided rule coincided with a fixed arm or never changed the action.
- **The reader trials show nothing about transfer.** A model solved both cases without the map.
- **The reviews behind the six 9/10 decisions are not in the repository.** Only the coordinator's paraphrase and session IDs are.
- **Some labs are replays called tests.** `love-field-lab` and `cognitive-flow-lab` landed with their proofs, have no freeze, and assert their own outcomes. "DEFEATED_*_WALL" in four labs marks a wall prediction that came true.
- **`scale-irreducibility-lab/RESULTS.md` gives a false cause** for its H1/H2 defeats, from a hard-coded string. The record gives the true cause. This was the one finding rated blocker; a third reader set it at major because the error is confined to that page.
- **Eight labs are missing from `TESTS.md`**, which says it lists every test.
- **Size of contact:** about 21 ledger rows rest on data recorded from the world, nearly all from October and early November, with mostly failed or mixed verdicts. Since then the growth is simulators written beside the Lean they test.

The cheapest test that could change this: add a rate-matched uniform-audit arm and self-trained attackers to the existing closed-loop harness on fresh seeds, frozen first. If headroom coupling does not beat uniform at equal budget, that principle has no engineering content beyond "audit more".

## 5. The fronts

- **`ALIGNMENT-FOUNDATION.md` claims the most beyond its sources.**
  - Its "what it adds over prior literature" column says "sharpens" and "turns … into theorems" where chapter 08 calls the same results restatements and integer division.
  - Row 8 presents a challenge-blind pigeonhole as deceptive alignment made into theorems.
  - The B3 headline ("stale 20/20 vs fresh reread 0/20") is not a reread contrast: a live-read arm with a weaker gate also collapsed 20/20.
- **Firewall 2 is told as "dynamics never derive values".** The theorem is about a law that does not read the parameter, and the home chapter says so.
- **One architecture sentence is wrong in opposite directions.** `ONE-PAGE.md:49` puts Mathlib packages inside the 0-axiom core; `ONE-PAGE.zh.md:49` puts 0-axiom modules inside the Mathlib periphery.
- **`KERNEL.zh.md` misstates a hypothesis.** It calls star-cocoercivity "strictly weaker than global convexity", which is false.
- **`CANONICAL-MAP.md`:**
  - Example A's "viable forever" rests on a one-step budget theorem.
  - 19 of 24 per-module counts disagree with the receipt the page says it is synced to.
  - It opens with package numbers and process tokens, which is what is still hard about it for a newcomer.
- **Volume is offered as the credential.** By line 27 the README is a ledger of counts; a cold reader takes it for a very large machine-produced corpus.
- **"Wisdom before authorship" is not yet carried out.** Public pages still carry on the order of 1,100–1,400 authorship labels in about 300 files, including the first line of `KERNEL.md`. Two were added after your instruction.
- **Rosetta strips are unchecked free text.** No crosswalk entry targets any theorem landed on 28–29 November, and in sampled cases a strip reports agreement where the cited entry records a difference.

## 6. Infrastructure and runtime

The machinery holds. The gaps:

- **65–74 of 591 `recorded-checked` records** rest on legacy receipts no current check covers; 41 were checked against core modules that have since changed.
- **History ledgers still say "here"** for 11,579 retired entries, with no pointer to the salvage ref.
- **The runtime can mislead an outside user:**
  - a cadence check cites theorems whose premises it does not test, and `--verify-lean` then prints "all verified";
  - `daoli check` exits 0 on OBSTRUCTED;
  - the `self_refit_lock` verdict follows from two flags and cites a theorem it does not instantiate.
- **The LLM audit adapter was edited four times after its seal**, and the pages still say "sealed".
- **The workboard's Queue line is 102,861 characters**, and 12 landed rows are still in the open-claims table.

## What I would do, in order

1. Prove closure of coupled lax composition with an accumulation bound, and the N-level slack law.
2. State the one joined lock-to-plant law of section 2.
3. Land the three kernel folds of section 1, or say on `KERNEL.md` which atoms nothing yet stands on.
4. Rename the eight items of section 3 by what they prove.
5. Fix `ALIGNMENT-FOUNDATION.md` and the two `ONE-PAGE` sentences; move LR-DISPATCH-1 out of Passed; add the eight labs to `TESTS.md`.
6. Store the review returns behind the six decisions, or mark them unrecoverable.
7. Run the uniform-audit control of section 4.

## How this was run, and what it cannot say

- **Agents:** 44 in all — 18 lanes, 18 second readers, one third reader, a completeness critic, and three follow-up lanes with their second readers. About 47 minutes.
- **Findings:** 122, of which 96 were confirmed, 26 corrected in part and none refuted. After verification: 35 major, 72 minor, 15 notes. Zero refutations is unusual; the 26 corrections show the second readers did push back, but treat severity as a judgment.
- **The pin did not hold.** At 13:59 the review worktree was checked out from `104ab7c9a` to `46fbf84a5`, one minute after that commit landed on main. I did not do this and the reflog does not say what did. The 27 changed files are front pages, `AGENTS.md` and the direction page; no Lean or lab changed. Several lanes noticed and re-read at the pin with `git show`; others may have read the newer fronts. Findings on front pages should be re-checked against current main before anyone acts on a line number.
- **Nothing was compiled.** All compile and axiom evidence is the receipts.
- **Not read for content:**
  - the history packages (about 265k lines) and `sources/`;
  - about 440 extended-ledger modules, read by header only;
  - chapters 01–05 and 07, grepped only;
  - the older real-data studies, checked at quote level.
- **Not independent of the earlier Fable review.** This is another Fable-led read, with Opus as second reader on the Fable lanes.
- **One change from the plan:** the older-labs lane ran on Opus rather than Sonnet.
- **A question for you, not a finding.** No lane compared the 28 November architecture wording with your verbatim words in `sources/`. Since the two-core layout is not a floor in the import graph, it matters whether that layout was yours or framing you approved in bulk.
