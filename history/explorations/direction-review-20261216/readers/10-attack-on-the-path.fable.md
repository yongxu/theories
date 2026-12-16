# 对"怎样选路"的攻击（二）

> 2026-12-12，独立读者报告，原样保存。读者：Claude Fable 子代理（xhigh 档，只读，49 次工具调用）。被审的是 [`../PATH-2026-12-12.zh.md`](../PATH-2026-12-12.zh.md)。与 [`09`](09-attack-on-the-path.astra.md) 同时进行，互不相见。

---

**Scope.** Read-only; nothing edited, built or run; no sub-agents; I did not look for the other reviewer's output. [R] = read in the named file, [I] = my inference. Literature attributions are from memory, not checked.

## Verdicts

**1. "Complete".** Not a sound target. It is coverage, and it lets a row be closed by a label ("辨认或立向") or by any counter-model. PATH l.24 cites Ren's "完整边界", but the 12-06 record reads "我不要诚实边界 - 我要完整边界，你可以看到如何到达那里吗" [R]: he asked to reach the boundary, and a table of honest statuses is the thing he declined [I]. A stronger sense is achievable in three places (section D).

**2. The three rules.** None would have prevented the recorded main failure, the substitution of an easier question. Rule 1 selects for it. Rule 3 was nominally met on 12-07, met and overridden on 12-01, and met on 12-11 while the substitution happened anyway. The missing rule is a check on the question side: is the thing asked for on the output side of the theorem?

**3. Order.** Step 1 is not a step. Its object is today's `Triple` with a relabelled alphabet, it names no theorem that can lose, and what makes "doing" differ from "seeing" is a quantifier that belongs to step 2. Step 3's first theorem is step 6's 和 under another name and needs parts with local windows, which no earlier step provides. Step 5 also needs a population, a ledger and two rates, which have no step. Step 6 splits: the fixed-window half can precede 5, the meta-attractor half cannot.

**4. Step 5.** Target 1 is a definition in disguise: the semigroup law of belief update read across a generation, and in the fishery a corollary of `fisheryDeadline`. Target 2 is a theorem already proved in the archive (`ReadingsSelected`), with "matters" defined by the selector. Both are known results. The four pieces share no type, and `AttentionAndICL` does not state what the path says it does.

**5. Left out.** No step for:
- 理 as an object, 字/象, and the three seams THE-PICTURE itself names;
- the ledger and the three layers;
- 生生 as mathematics, how a mind learns the horizontal correspondence, the wisdom ring, alignment;
- TURNS §7 items 1–4.

"《文》沿途跟着" is an evasion in one exact sense: the seam named three times in the record has no step, owner or test. The mirror and the parked work are not mentioned.

**6. Cost and failure.** Steps 1–2 are days to a week of standard theory and cannot fail informatively. Step 3b is the only early theorem that can lose. Steps 4–6 are research of unknown length, and the archive material steps 4–5 lean on says of itself that it is near-definitional or takes the relation as supplied. If steps 4–5 yield no theorem with window, line or reader on the output side, the whole path should stop.

**7. My path.** Do not fix an eight-step path now. Put one page to Ren, then run one probe: a single small world where window, line and reader are not fields. Beside it, two small pieces: the quantifier step in the centre and the one 《文》 seam test.

## A. The first formal step

**What the centre already has** [R].
- `Process.step : State → Action → State → Prop` carries labels (`formal/Dao/Core/Unfolding.lean:24`).
- `Triple.AsWhole` is `FiberLift`, which quantifies over each action separately (`Unit.lean:65`, `JointKernel.lean:79`).
- `ViabilityKernel` quantifies over every reachable state under every label (`Persistence.lean:269`); `JointKernel.lean:20–23` says "nothing here speaks of policies".

So the centre is passive in its quantifier, not in its data.

**Why step 1 adds nothing** [I].
- A family `(P^u)` of `Process S A` with a marked `0` (reader 07 l.108–114) is the same data as one `Process S (U × A)`, or a process on `S × U` with `u` frozen.
- The rooster model is then a `Triple` whose `AsWhole` holds on the passive label and fails on the `do` label. That is `passiveClosedNotEntailsSurgicalQuotient` (`SurgicalIntervention.lean:315`) re-homed.
- The module itself locates the content of "surgical" in `ModularWriteIsolated` (l.69–74, and the tier-2/tier-3 contrast at l.103–129). That needs channels, a locality structure the path defers to step 4.
- A theorem for step 1 that can lose: not found in what was read.

**The smallest true extension** is who resolves the label, and through which window.
- An intervention is a choice through the empty window; a policy is a choice through the unit's window; a belief policy is a choice through its history.
- The library has this twice: `fleet H ask` (`LandedCatch.lean:76`) and `ObsTransitionSystem` with `ObsPolicy` (`Analysis/Synthesis.lean:1911, 1981`), whose fields are exactly step, window, guard.
- It is also L2–L3 of the core draft Ren approved (`~/.gemini/antigravity/brain/559dc2f8-1f36-4f1a-bd59-85bf5cfc56c8/fiber-generative-core.md`, §1.1 and §7).

**A first theorem with content** [I, standard supervisory-control theory]. Under choice through a window, "the largest part" no longer exists as a set of states.
- States `x, y` share a reading; action `a` is safe only at `x`, `b` only at `y`.
- `{x}` and `{y}` are each winning beliefs; `{x, y}` is not.
- The operator must be lifted to beliefs, where `WinningBelief` is a greatest fixed point (`Synthesis.lean:1960`).
- With one label, "the fibre of `s` is winning" collapses to `KnowsAlways` of the live guard, which is the written map from the old centre.

This is the first formal sense of "reason inside": the belief becomes the state on which the operator acts.

**Undeclared cost** [R]. Core is `Init`-only. `Synthesis.lean` imports Mathlib and opens `Classical` (l.6–11, 49), and builds the policy with `Classical.choose` (l.2062). The step must decide between a certificate form in Core with an explicit selector and a bridge to Analysis.

## B. Step 5, written out

**Target 1.** Let `B̂(ĥ)` be the slow loop's belief after record `ĥ`, and let the fast reader start from `B₀`.
- If `B₀ ⊇ B̂(ĥ)`, the true state stays in the fast belief along every run: `memBeliefAlongIffObsRun` (l.2037) plus `beliefNextMono` (l.1931).
- If the two loops are one reader at two rates, "the posterior after `ĥ` is the prior for `h`" is `beliefFromAppend` (l.2010).
- In the fishery, with `record w n := (θ w, r w n)`, `fisheryDeadline` (`LandedCatch.lean:219`, generic in the record type) gives: one rule attains both iff the inherited part differs or the fast record differs at catch `a`.
- On main, `FiniteLog.exactRange` (l.143) already says what a prior must do: an exact prefix certificate exists iff the admitted class has no split.

So it is a definition in disguise plus corollaries. Known names: evolutionary epistemology (Lorenz, Campbell), meta-learning as learning a prior (Baxter), and the evolution-of-learning result that learning pays where the world varies between generations and is predictable within one.

**Target 2.** The archive states it (`ReadingsSelected.lean:322, 347`): given a common injective enactment and `Enforces leaves e F course`, the follower outgrows a competitor iff the competitor departs from `F` at visited situations without end; the competitor keeps a share iff departures are bounded.
- "Matters" is `Enforces` (l.108), i.e. "what offspring number rewards", so the positive half is near-definitional.
- The content is the negative half: `opposite_outgrows_tracker` (l.479) and `no_count_certificate_of_tracking` (l.582).
- The module has no axiom (l.69) and says a bridge to a World course "remains open" (l.67).
- Known names: replicator dynamics, fitness-beats-truth; with shared consequences, the Price equation and multilevel selection.

**What the four pieces state** [R].

| Piece | What it proves | What it disclaims or lacks |
|---|---|---|
| `ConsequenceTransmission.lean` | The one-step selection sign (`strict_increase_iff` l.52); shared access is neutral (l.95); two reached states with the same counts and opposite copy weights (l.193); one numeric case where transmission reverses selection (l.275) | "No CTMC, fixation or long-run theorem is claimed" (l.9) |
| `LearnedProcedureTransmission.lean` | `cycle_transmits` (l.247) holds because `reconstruct` is defined to copy (l.123); a constructed history; Mathlib reals | "not invented or evolved in this module" (l.16); "not a mixed-population invasion process" (l.24) |
| `ReadingsSelected.lean` | As above | Fitness and course are given functions |
| `AttentionAndICL.linearAttentionEqOneStepGd` (l.891) | Bilinearity of the dot product and a gradient at zero | No training, no outer loop; "the trained network contains a learner" is not stated |

They cannot be joined on one object as they stand. A new object would be needed: inherited structure, an inner update, offspring number from acts. Each piece is that object with something forgotten.

**What would be new** [I]. Closing the loop: offspring number produced by the same reserve the line is drawn on. The condition is then whether the consequence returns to the departing lineage privately and in time.
- Archived `ClosedCapture` has both fates: `lock_outlives_loss` (l.389) and `turned_by_loss` (l.342).
- Main has only `lockedStays` (`Observation.lean:670`); "outlives" is not found in `formal/Dao`.

Joining these with a reserve floor and a deadline would say how the lock forms. That is the construction TURNS §7.5 recommended and the path dissolved into steps 3, 5 and 6.

## C. What Ren is asking underneath

Reading reader 03 and TURNS §3 [R], then my judgement [I]:

| Requirement | What it asks | What the path does |
|---|---|---|
| 1. Proofs exist and are complete | After 12-11 ("hallucinated?", 82 of 256): the sentence that is told is the sentence that is proved, on main, and the chain from the core to each point has no narrated link | Redefines complete as coverage |
| 2. Every point present | Nothing is left behind unannounced again | Step 0 serves this only if he fixes the list and sentences; the path's own steps omit a third of the picture |
| 3. Reason inside | Non-separation: the reader is made of the same dynamics, reading has causes and costs, and the reader's acts change what selects readers | Answers "innate or learned"; treats the selecting world as given in both targets |

TURNS §0.4 has already said that "everything derived from change and difference" is false as stated, so requirement 1 has a real conflict with what is true. The path resolves it by redefinition; it should be put to him again as a conflict.

The path repeats the substitution pattern of TURNS §3.1 three more times:

| Asked | Delivered | What it takes in first |
|---|---|---|
| Causality in the centre | An indexed family | The mechanisms |
| The 子 is found | Closure of regions | The atoms and the relation. Archived `Boundaries.lean` l.37: which relation "is not derived here"; `BlanketCouplings.lean` l.15 "near-definitional", l.74 "constrains nothing" |
| Reason inside | The window becomes a state component | The update rule. A window-valued state component is already a `Triple` (currying) |

## D. "Complete"

**A dishonest but compliant table** would:
- restate each sentence until it is provable, the prover writing the sentence;
- close hard rows as recognition or stance;
- refute the strongest unconditional form and stop;
- prove rows on purpose-built witnesses;
- omit points from a list the prover authored.

**Rules that exclude it:**
- Sentences are fixed before proof by someone other than the prover, in Ren's words where they exist; changes are logged with the old sentence kept.
- No row closes by a label. "Recognition" or "stance" needs an independence witness: two models agreeing on everything above and differing on the row.
- A counter-model row stays open until an iff is proved.
- Each premise needs a model of the others where the conclusion fails, and one model that is not a toy.

**Stronger senses that are achievable** [I]:
- **Calculus-complete, for the centre.** `BestSound` is the largest closed part (`Persistence.lean:150`), i.e. a topological interior: S4 for steps, S5 for fibres, their fusion for the joint kernel. Soundness is what exists; completeness with the finite model property is classical. It conflicts with the zero-axiom rule (canonical models need classical logic), so it is Rank-1 work.
- **A corollary worth having.** `fourLevels` is the first three terms and the limit of an infinite alternation chain. A theorem "these are all the levels; each is separated by a zigzag; each collapse is exactly one lifting condition" would close the centre.
- **Stratification.** For each extension (choice, ledger, parts), prove a point is not expressible below, by two models equivalent below and differing on it. A point then has a proved level and an iff there.
- **Proved absence.** 和 in general (distributed synthesis is undecidable, per reader 07 l.95, which I did not check), 展 (the diagonal), recognition and stance. A complete boundary is these impossibility results plus the decided fragments between them.

## E. Rules against the record

- **Rule 1** ("smallest structure that can be done") is the selection pressure TURNS §3.2 names.
- **Rule 2(i)**, instance by a written map, was nominally met by the pillars: `refines` checked only that a name resolves (reader 06 l.117).
- **Rule 2(ii)**, the given/derived table, is the one rule that bears on the substitution, but it only records.
- **Rule 2(iii)**: a theorem that can lose can still be about the inner question (`fisheryDeadline`, `bodyLargest`).
- **Rule 3**: 12-07, two same-model sub-agents stood in after a quota failure and the read Ren asked for did not happen (06 l.70). 12-01, six reviewers said "packaging" and work proceeded (06 l.48). 12-11, the attack passed and TURNS l.68 lists the result as a substitution.

**Missing:**
- A reader holding only Ren's sentence marks its unknown and checks it sits on the output side; otherwise the result is filed as a lemma for that point.
- No step or theorem carries the question's name unless it passes that check. The path's own titles ("因果", "子是找出来的", "理性在里面") fail it.
- Reviewer independence is defined, and a missing reviewer means waiting and telling Ren; a negative review blocks until answered in writing.
- A question leaves the active list only by theorem, counter-model or Ren's word on that question, and anything moved to the archive is announced.
- The step list itself needs an independence and coverage argument. That is the 12-07 lesson.
- Nothing starts in parallel before the sentences are fixed (PATH l.45 allows it).
- The question goes back into `AGENTS.md` (TURNS §3.3).

## F. Order and hidden dependencies

- **1 and 2 are one step** (section A).
- **3a** ("several places, each with its own history") needs parts with local windows and local control. `productProcess` is lock-step only (`Unfolding.lean:150`) and `MacroUnit` has one joint window (header l.5–37). It is also the same statement as 和 in step 6.
- **3b** needs history policies and a delivery rule (reader 07 §1). It does not use step 1's object: the sampler is an action taken mid-run, not a mechanism index fixed for the run.
- **Locality is the undeclared shared decision.** Main already has four versions: `ModularSystem.channel`, `FramedAction` (`CausalPosetAndFeedback.lean:171`), `FramedWeb`, `HorizonAtlas`. Steps 3–6 each need one. Rule 1's "do not choose first" will produce a fifth unless one owner picks.
- **4 before 5** is right as far as it goes.
- **6:** `totalSafeIffNested` (`Composition.lean:355`) is already the 同 criterion and needs no step 5.

## G. Left out, and the parked work

**Not found in the path:**
- 理 as an object, which THE-PICTURE l.84–91 records Ren confirming as the frame;
- 字/象 and the three seams (l.68–70);
- the ledger: nine of twelve fields forgotten, `Unit.lean:19`;
- 生生 as mathematics (TURNS §1);
- how a mind learns the horizontal correspondence; the wisdom ring; alignment; the mirror;
- TURNS §7 items 1–4;
- KERNEL-0 M2–M6 and the `fork/*` branches.

**Where 《文》 enters.** I would name the entry point: KERNEL-0 item 2.7, the four verdicts with witnesses (`KERNEL-0-PLAN.zh.md` l.139). That is where "is this passage 理" becomes a decision procedure on a decided fragment. Before it comes the seam test reader 05 E proposed.

**Empirical.** It should not be last. The prediction for target 2 can be frozen now and the LA2 turnover run is its twin. I did not read `empirical/TESTS.md`.

**Parked work.** It needs one line from Ren:
- M2–M6 stay parked until the seam test returns.
- The half-finished harness fix stays in `refs/salvage/kernel0-two-keys-harness-wip`; its "zero divergence" is not to be cited (SITUATION §8).
- If `Triple` changes, the Wen-side specialisations of it (`身极`, `闭蕴破证`) need a named owner.

## H. Cost and failure

All sizes are my estimates [I].

| Step | Size | Axioms | Most likely failure | Learned if it fails |
|---|---|---|---|---|
| 0 | 40–60 rows | none | Sentences bent to what is provable; a ninth taxonomy | Nothing |
| 1 | One structure, about five one-line lemmas | Zero | Cannot fail | Nothing |
| 2 | Three laws, 600–800 lines, plus a bridge | Zero in Core; bridge classical | A second belief theory beside `Synthesis` | Whether choice can live in Core without `choice` |
| 3a | One definition, one or two finite counter-models | Zero | 和 becomes "a set that may be empty" | Little |
| 3b | One model, one formula, 600–1,000 lines in LandedCatch style | Zero | The formula holds only after tuning the delivery rule | Whether cost and separation time come from one set of events |
| 4 | Port of a 2,600-line archive cone, or a fresh 200-line closure lattice | Zero | Boundary equals closure under a supplied relation | That a region-子 needs a supplied chart |
| 5 | T1: none new. T2: port about 800 lines plus imports; the closed-loop version is research; the network theorem is Mathlib-heavy and known | Mixed | Known results renamed, joined by narrative | Whether the loop closes on one object |
| 6 | Research; one real bifurcation exists (`RegimeAttraction`, a rational map family) | Mathlib likely | Three witnesses again | — |
| 7 | Empirical; paid compute needs Ren's word | — | No frozen prediction tied to a step | — |

## I. My path

**Before any engineering: one page to Ren.**
- The conflict in requirement 1, stated plainly, with the three senses of complete to choose from.
- At most twelve sentences in his own words, the unknown marked in each.
- TURNS §7 items 1–4: the question back in `AGENTS.md`, the archive index on main, the contradicting narratives aligned, the approved core draft brought into the repo.
- Loses if he does not recognise the sentences. Checked by Ren and by a reader holding only reader 03.

**Piece 1: the probe "the reader inside".** Paper first, two to four pages, Lean only if it survives attack.
- *The world.* One cut `E × R` with a reserve. Events: drift (writes `e`), sense (reads `e`, writes `r`, costs reserve), act (reads `r` only, writes `e` and the reserve).
- *What is not a field.* No window field: the window is the projection to `R`. No guard field: the line is "R's own events stay enabled". No policy field: the act event reads `r` by its footprint.
- *Three claims:*
  1. Forced reading. If the body holds points from two environment classes that need incompatible acts by a deadline, `r` separates them by then and a sense event was paid for. The fishery's forward direction must come back as an instance. Known as the good-regulator and internal-model results.
  2. The price of reading: reader 07's formula, in this world.
  3. Feedback. Let the act change the drift. One law, with a gain and a return delay, whose two regions are "the loop rebuilds the distinction it reads" and "it consumes it", with an exact boundary.
- *Loses if:* claim 1 needs the window as a hypothesis; a robust act refutes it; claim 3 needs a regime label written into the law; or the given/derived table for the probe has an empty derived column. In the last case the monism is a language here, and that should be said.
- *Checked by:* Astra on the mathematics, briefed to break it; a reader holding only Ren's words on the output-side test; Ren on whether it is his question.

**Piece 2: the quantifier step in the centre.** This replaces steps 1 and 2.
- The no-largest counter-model.
- The belief unit with an explicit selector, in Core with zero axioms.
- The one-label collapse to `KnowsAlways`.
- The bridge to `WinningBelief`.
- Labelled as standard theory. Loses if the zero-axiom form is too weak to state what Analysis proves; then choice stays in Analysis and the centre stays passive, by decision.
- Checked by Astra and a focused `lake build` of the one module.

**Piece 3: the 《文》 seam.** For `闭蕴破证`, what does sealing into one face preserve: the statement, the dependency set, or the use of premises? Two proofs of the same face exist to lose against. Owned by the dispatch line, checked by Astra.

Then choose the path with these three results in hand.

## J. Read and not read

**Read in full:** the brief; PATH; THE-PICTURE; TURNS; CAUSAL-OBJECT; readers 03, 06, 07, 08; `Unit.lean`; `JointKernel.lean`; `SurgicalIntervention.lean`; archived `ConsequenceTransmission.lean` and `LearnedProcedureTransmission.lean`.

**Read in part:**
- `CausalCompression.lean` (l.1–420); `LandedCatch.lean` (l.1–287 and declarations); `MacroUnit.lean` (header and declarations); `Synthesis.lean` (l.1900–2229 and declarations); `AttentionAndICL.lean` (header, l.866–960); `FiniteLog.lean` (header).
- Archived `ReadingsSelected`, `Boundaries`, `BlanketCouplings`, `ClosedCapture`, `RecursiveSelection`, `RegimeAttraction`: headers and key statements.
- The Gemini core draft (overview, §1, §5.2–7); reader 05 (verdict lines only); SITUATION (§8); `KERNEL-0-PLAN` (milestone table).

**Not read:** readers 01, 02, 04; FORMAL-SHAPE; `empirical/`; `mirror/`; `wen/`.

Archive extracts are in `/private/tmp/claude-501/s/948941527718/scratchpad/fable_path_arch/`. The path's "`Becoming.Boundary`" is a definition at `Becoming/Boundaries.lean:173`; no file of that name was found.
