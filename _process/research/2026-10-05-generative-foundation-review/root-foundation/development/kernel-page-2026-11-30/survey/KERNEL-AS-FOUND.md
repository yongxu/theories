# The kernel as found: a proposal

*Draft of 29 November 2026 for Ren, by the session "Theorem management strategy". It proposes; nothing here is built or decided, and no front page is changed.*

*How far it has been seen. Figures are counted on main at receipt `20261128T235219` from the proof-use print (a theorem used in a proof term; a use through a definition leaves no edge), so they describe the core package before the two kernel branches land. "Dependents" are the theorems whose proofs reach the named theorem through other theorems. An independent reader then checked every law's wording against its Lean statement and recomputed every figure; its nine findings are corrected below. The families come from the map of 29 November (`MAP.md`), which rests on single readers. Nothing was compiled.*

## The proposal in four sentences

The kernel is a short list of laws, each of which carries cases in several regions of the ledger, stated in one shared language; it is not a folder. Read that way, the kernel already exists: its language is the grammar of relations, and eleven laws are in the ledger with their cases, seven of them proved outside the `Kernel/*` files. The five files keep what they add (general forms on a process, and the control and network laws on the branches), and three of their statements are told as candidates until a case is found. Almost no new Lean follows: one union, a handful of recognition theorems, and a rewritten kernel page.

## The test

- **Language:** a notion belongs when laws on both sides of the ledger are stated in it.
- **Law:** a statement belongs when its dependents span several regions and it is not a case of another law on the list.
- **Recognition:** a definition elsewhere is joined to a kernel notion by one theorem (an unfolding or an equivalence). It is told as a recognition and saves no proof.
- **Library** (arithmetic, lists) and **the walls of the no-axiom rule** (what would need LPO, WLPO or Markov) are not kernel.

## The language: the grammar of relations

The ledger has two carriers that rarely meet. By RA's crude count, 137 core files speak only of a process with its runs and traces, and 165 only of levels over time on a web with a flow. One layer is under both: the grammar's relation `«际»`, its closure `«所闭»`, closed predicates `«闭»` and reach `«及»`.

| Notion | Evidence |
|---|---|
| closure of a relation, `«所闭»` | `«所闭之自反»` has 1,296 dependents in 164 modules: 550 on the process side, 362 on the web-and-flow side, 107 on both, 277 unclassified |
| what a closed predicate keeps, `«闭»` | `«闭之及»` (below) |
| on a process: `Run`, `Trace`, `Reach`, `Invariant` | `Invariant` is `«闭»` at the process's steps (`Frame.invariant_iff_closedUnder`, where `ClosedUnder` is `«闭»` by definition) |
| on a web: levels, `Flow.Balances`, a stock | `Flow.Balances.on` has 600 dependents in 83 modules |
| amounts (an ordered scale), iteration (`orbit`) | `Amounts.rests` below; `Law.orbit_add` has 626 dependents in 73 modules |

`Kernel.Modal` is built on the same grammar: its `Box` is the grammar's "held of the converse" by `Iff.rfl` (`Modal.lean:62`), and its `Closed` is `«闭»` by a proved equivalence with the arguments swapped (`:67`). So the shared language is not missing; the kernel page does not yet say that it is the grammar.

## The laws

The first column ties each law to the sentence in `AGENTS.md` that says what the project studies. Each figure is that of the one theorem named first in its cell, as dependents · other modules · regions.

| What we study | Law, with its premises | Theorem, and its figure | In `Kernel/*`? |
|---|---|---|---|
| persists | **Kept along reach.** A predicate closed under a relation, holding at x, holds at everything reached from x. | `«闭之及»` (GrammarLaws): 429 · 68 · 7. On a process, `Invariant.reach` (Frame): 294 · 47 · 6 | a copy on traces, `postFixed_trace_preserved` (6 dependents) |
| persists | **The kept region is greatest.** A set within a guard that every step keeps lies in the set of states from which the guard never fails; that set is itself within the guard and kept, and contains every such set. | `Viability.Certificate.kernel`: 183 · 27 · 4, process side. `kernel_largest` states the second half and has no dependent | as `Gfp` with `gfp_greatest`; `«生生»` unfolds to it (RA, by `rfl`) |
| drains | **Balance over a stretch.** If at each step of a stretch the new level plus what went out equals the old level plus what came in, the same holds summed over the stretch. | `Prelude.balance_over_stretch_on`: 433 · 46 · 8 (155 web and flow, 22 process, 34 both, 222 unclassified). Two weaker relatives: `le_over_stretch`, the ≤ form assuming the step inequality at every step (3 · 1 · 1), and `Amounts.losses_within`, a loss-only ≤ form over any amounts (16 · 7 · 3) | `nat_stretch_balance`, proved from `le_over_stretch`; no caller |
| drains | **Descent.** A quantity in an ordered scale that never rises from T, and loses at least ε at every step of a kind, with m·ε not within its level at T: steps of that kind do not recur without end. | `Amounts.rests`: 134 · 25 · 5. `falls_not_recurring` (Renewal) is proved from it, the whole-number case with ε = 1: 82 · 18 · 4 | no; by a reading on row RA, not compiled, `Enriched`'s rank laws are its corollaries |
| drains what sustains it | **Drawdown of a family.** Under balance, with only active formations giving, activity needing support, and renewal gated at a need m: n steps in which a family's uptake exceeds its replenishment, from a stock below n + m, leave nothing active that needs a member at m or more, from step T + n on. | `Flow.family_excess_ends` (Continuation): 48 · 14 · 5; nine modules by the 23 November note | no |
| selections go blind | **A judge through a summary exists exactly where the fibres agree.** A decoder from a summary to the answer in every context exists exactly when states with the same summary are alike in every context; and where two points agree, one with a property and one without, no certificate closed under that agreement is both sound and complete for it. | `Kernel.Modal.agree_refutes_closed_cert`: 22 · 9. `exactSummary_iff_fibers`: 2 · 1. For a step law, `Mechanism.carries_law_iff` (13 · 8) and `Learning.goAlike_iff_lumped` (46 · 15), proved apart | yes; widened on RA's branch to answers of any type on part of the carrier |
| selections go blind | **Alike off the closure of a difference.** Two balanced courses with the same presence, alike at the start on what couples into a region closed under coupling, and responding alike there, stay alike through that region at every step. | `Testing.Flow.alike_within_closed` (a 32-line induction): 84 · 20 · 5. Two sibling inductions with a conclusion of the same kind (`TimedResponse.levels_alike_before`, 38 lines; `Observation`'s `apart_only_downstream`, 40), and a third with the same skeleton and a different conclusion (`Thresholds`' `held_while`, 35: a constant gap held at one condition) | no; and no common statement yet |
| races lock | **The lock holds.** For a selection that does not lower the share under a favoured rule, a reading monotone in the share, and favour closed upward: once the rule in force is favoured and not above the reading of the current share, it stays so at every later step. | `RuleCapture.locked_stays`: 81 · 8 · 3 | no |
| what a law cannot say | **The firewall.** A law that does not read a parameter, and holds somewhere, cannot entail a target on that parameter which some value of it fails. | `Kernel.Modal.Closed.not_entails`: 59 · 17 · 5 (3 process, 8 web and flow, 17 both, 31 unclassified); all 37 theorems named `*not_entails` reach it | yes |
| what a family cannot say | **The diagonal.** For a map f that moves every value, the diagonal of a two-place family shifted by f is said by no member of the family. | `Kernel.Diagonal.gap_unsaid`: 26 · 2 · 2 | yes |
| finite recurrence | **Pigeonhole.** A sequence whose first n + 1 values lie in a list of length n repeats within them; a list of distinct items matched one to one into another is no longer. | `Prelude.revisits_within`: 239 · 50 · 5. `length_le_of_matched`: 130 · 16 · 5 | two wrappers of these |

Two rows are weaker than the rest and are listed so that they are a decision:

- **Turning too late** (the fourth clause of the sentence). `DeadlineCore.NoReturnAt.recoverable_iff` (recoverable at n exactly where n is before the point of no return) has 8 dependents in 3 modules; by the map, three more modules argue the same cut on their own. By the test it is a regional law today.
- **Composition across scales** (the fifth clause, and the north-star question). On main: certificates compose to a kernel through open interfaces (`OpenComposition`, `PolyComposition`, through `Certificate.kernel`), and a lax simulation transfers a kernel (`MultiScaleViability.lax_kernel_of_certificate`, 22 dependents in 7 modules). KJ's branch adds, by its own account, that a network of dissipative nodes is one dissipative component and a chain law for N lax links; I have not read those proofs. This row should be counted after that branch lands.

## The anchors that looked uncalled

A correction to what I reported earlier: "used by zero theorems" was true of the core print only. Checked against the periphery on main and against the two branches:

| Anchor | Callers on main | On the branches | What it is | Proposal |
|---|---|---|---|---|
| `nat_stretch_balance` | none | none, also in the joint run's print (RA); `StochasticDissipativity` names it in docstrings, and its `stochastic_stretch_balance` is an analogue in a per-step-slack form, not a call and not a case | proved from `Prelude.le_over_stretch` | keep; tell it as the run form of *balance over a stretch* |
| `nat_pigeonhole_bounded` | `ScaleIrreducibility.Core` wraps it and `OpenOntology` uses that | `UnitMatchings` (RA) | proved from `Prelude.revisits_within` | keep; tell it as the whole-number case |
| `no_injective_into_shorter_list` | none | `Refinement` (RA) | proved from `Prelude.length_le_of_matched` | keep; tell it as the function case |
| `storage_trace_le` | none | `WillemsDissipative` (KJ); `Stock` calls the new `trace_paired_le` | its own induction on a trace: under draw ≤ supply the storage does not rise | keep; a law of its own, with callers once KJ lands |
| `iterMap_mono` | none; `Viability` has a twin that `PolyComposition` calls | `Viability`'s becomes a call of the kernel's (KJ) | the kernel's is the law | settled by KJ |
| the anti-ranking law | `ScaleIrreducibility.Core` only | unchanged | the kernel sessions found no true instance in the ledger | tell as **stated, no case in the ledger yet** |
| `VSimulation`, `gfp_step_viability_iff_cert` | none | none found | no instance, no user (RA); KJ told RA it would state on the kernel page that `VSimulation` is the one-step case of `LaxSim`, and the page on the branches does not say that yet | the same |

So the honest sentence is: three anchor laws are proved from an older `Prelude` law that the ledger calls directly, and three statements have no case yet. Nothing needs moving; the page should say which is the law and which the case.

**After the joint core run (added the same evening, from RA and from the kernel page on its branch, not recounted by me).** The print of the joint run lists 171 theorems and proof fields of the kernel files, and 81 of them are called directly by proofs in 27 modules outside `Becoming/Kernel/`; on main the direct callers were in 6 modules. Still without a dependent outside the kernel files: the anti-ranking law (`total_refutes_crossed_relations`, `total_safe_iff_nested`), every `VSimulation` theorem, `gfp_step_viability_iff_cert`, and `nat_stretch_balance`. Now with one: `gfp_fixed`, `gfp_postfixed`, `gfp_mono`, `neutral_pair_invariant`, `BoundedRankChain.stabilizes`, `antitone_chain_stabilizes` and the four counting laws. The page on that branch already says which kernel laws no core proof calls. The table above should be recounted with `scripts/kernel_table.py` once that run is on main.

## What would change

1. **The kernel page** (`KERNEL.md`, after the joint run, with the kernel sessions since two branches touch it): section 1 told as the language and the laws above, each with its cases, in place of a tour of five files; the laws in `Prelude`, `Amounts`, `Continuation` and `RuleCapture` named where they sit; the candidates marked as such.
2. **Lean, small:** the one union worth building first (*alike off the closure of a difference*: one statement with the region as a parameter for the three inductions of one kind; whether `held_while` joins is to be found by a fit check), and recognition theorems where they are missing, one per notion.
3. **Nothing moved into `Kernel/*`.** RA rejected renaming a `Prelude` lemma into the kernel as a relocation, and I agree.
4. **Counts on the fronts:** the kernel described by its laws and their cases, not by files and theorem totals.

## What I am unsure of

- Whether *alike off the closure of a difference* is a case of the fibre law. It reads as its form on a web (what does not couple in makes no difference), but no statement joins them, and separate inductions of 32 to 40 lines suggest content of its own.
- Whether *descent* and *balance* should be one row. `Amounts.rests` is not proved from the stretch law.
- Dependents measure use, not being a case. A law with few dependents can be the reason for many results that prove their instance directly; the families of the map are the evidence for that, and they rest on single readers.
- The lock is on the edge of the test: 8 dependent modules in 3 regions. It is in the list because the sentence names it.
- The side figures leave many dependents unclassified (the census classes not every theorem), so "both sides" is shown clearly only for the grammar's closure laws.

## Three decisions

1. **The test.** Is "a law with cases across regions, in one shared language" the right meaning of kernel, in place of the five files and in place of the floor?
2. **The list.** Should the kernel page name the October laws (`«闭之及»`, balance over a stretch, `Amounts.rests`, the family drawdown, `revisits_within`) as kernel laws where they sit?
3. **The candidates.** Should the anti-ranking law, `VSimulation` and `gfp_step_viability_iff_cert` be told as "stated, no case yet"?
