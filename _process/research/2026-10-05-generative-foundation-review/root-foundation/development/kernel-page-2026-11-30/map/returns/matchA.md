Matcher A return: families across the regions (patterns kernel-facing)

Output: /Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/families/A.jsonl (32 families, A-01 to A-32). Scratch: map/scratch/matchA/ (st.py, a statement opener; build.py, the generator of A.jsonl).
Read: BRIEF, MATCH-BRIEF, KERNEL-REPLIES, all ten returns in full, digest A in full, digest B by keyword. About 90 statements opened through stmts.jsonl or sed on the kernel files, plus the proof-use print. About 45 tool calls. No Lean, lake or tests were run.
Coverage: 309 of digest A's 353 cards are placed in families. The other 44 stand alone (listed below). From digest B I took by content: P2-043 and P3-068 (deadline cards) into A-01; P7-080 (mark law) into A-11; P4-064 (account) into A-09; P2-035 (hull) into A-15; P4-044 and P4-074 (lock region) into A-16; P10-011 (Listing DistinctUnder) into A-22.
Counts of packets, modules and laws per family come from the cards (field counts_from_cards in A.jsonl), not from statements I opened. The large residue cards inflate some of them, A-15 and A-20 most of all.

The coordinator's late instruction is applied. Every family carries "join": by-proof, by-recognition or none. by-proof families also carry lines_going_estimate, taken from the proof_lines of the members I opened. The fixed-point families are entered as recognitions, with RA's round-C count.

FAMILIES, MOST VALUABLE FIRST
Value is the proof lines that would go, plus joins across the seam.

1. A-01. Two balanced courses stay alike off the closure of where they differ. (by-proof, about 70 lines go.) READ.
   - Uniting statement: two Nat level courses balanced per step. Let R t be a region family, either constant or antitone in t. Suppose the courses agree on R 0, and that agreement on R s for every s ≤ t makes the exchanges at t agree on R (t+1). Then they agree on R t at every t. An offset form gives held_while.
   - Four separate inductions have this one skeleton (strong induction, add_right_cancel, total_congr_on), and none calls another:
     - Testing.Flow.alike_within_closed, 32 lines, over a static closed region;
     - TimedResponse.levels_alike_before, 38 lines, over the complement of Spread;
     - Observation.apart_only_downstream, 40 lines, over the complement of Upstream;
     - Thresholds.held_while, 35 lines, with an offset d.
   - Web/Flow side only. Needs nothing from the kernel. Provable without axioms.
   - Not found in the 23 November note.
2. A-09 and A-10. Stretch balance, the inductions that do not call the general law. (by-proof, about 40 + 20 lines.) READ.
   - The windowed ≤ form already exists as Amounts.losses_within (Amounts.lean:158, any Amounts).
     - Reserve.Web.lasts_on (17 lines) and Novelty.Web.changes_le_stock (28 lines) are its cases at Amounts.whole, but only if M.sum there agrees with Prelude.total. I did not check that.
     - Prelude has no windowed ≤ form: le_over_stretch takes a global hypothesis.
   - The equality form is Prelude.balance_over_stretch_on (13 callers). Change.family_over_stretch (24 lines) is its case.
   - A-09 spans the seam: Stock.trace_falls and the kernel are on Process; Reserve, Novelty and Reproduction are on Web/Flow. But its uniting law is Amounts', not an anchor.
3. A-02. Bounded descent with witnessed lower bounds: RA's witnessed_rank_stabilizes. (by-proof, about 35 lines.) READ.
   - New cases for RA:
     - RenewalBound.renewal_within_rank_bound (12 lines, direct);
     - LastChange.still_within (14 lines; Steady := the orbit is fixed);
     - Countdown.exits (18 lines; glue for the partial run; INFERRED);
     - RegimeMargin.Coupled.Indexed.rests_by (CARDS).
   - These are not cases: CausalGrowth.ceases_of_bounded (it concludes «息»), Countdown.completes_iff (an exact iff), Handoff (a one-line step lemma).
4. A-08. Strict excess lowers the stock by n·d. (by-proof, about 20 lines.) READ.
   - The corollary the readers said the kernel lacks already exists twice in the ledger:
     - Amounts.falls_by_stretch (d = 1; used by Optimum and RegimeMargin);
     - Flow.deficit_bounded_prefix (any d; Continuation; it feeds excess_bounded and so family_excess_ends and joint_excess_ends).
   - RuleRebuilding.«恒取逾生则减» (22 lines) proves its bound by its own induction.
   - Union: one Nat lemma beside balance_over_stretch_on. It needs nothing from the kernel; a kernel copy would be a relocation.
   - Members span Web/Flow, bare sequences and a rule state. None is on Process.
5. A-12. Coming recurs iff ceasing recurs: three routes. (by-proof, about 25 lines; CARDS.) Listed.coming_of_ceasing (34 lines, through the grammar crest) could be gaining_of_losing applied to Listed.across. INFERRED.
6. A-05. A summary carries a step law iff its fibres go alike. (by-proof, about 10 lines; the rest is recognition.) READ.
   - The uniting law exists in the ledger: Mechanism.image_determined_iff and carries_law_iff, relational and choice-free.
   - ProjectedLaws.reduced_law_exists_iff (functional, with a section) and IdentificationRuns' part_identifiesAlike_iff would become calls.
   - Joining.lifts_iff (binary), Composition.liftsFromEach_iff (ternary), Weights.lumped_iff and Readout.futures_through_iff are other arities or forms. An arity-generic law would move statements, not proof bodies.
   - The fibre law "proved in eight modules" is therefore mostly a recognition. The judge-shaped forward halves are RA's.
7. A-11. Leaving a kept property needs a marked step. (by-proof, about 8 lines; joins across the seam.) READ.
   - Gated.leaving_passes_gate (an own Trace induction, Process side) and Gated.kept_along_iff state the grammar's «两端分则中有标» (Grammar.lean:697, relation side) on traces.
   - The join needs a trace-to-line bridge (ProcessRepresentation.trace_iff_li), which I did not open.
8. A-03 and A-04. The judge through a summary, positive and negative. Recognition except the fit part of EndogenousDetectionRace.watch_quiet_iff_fits (17 lines). READ.
   - New cases of RA's laws:
     - BeyondCoupling.not_tracks_of_alike;
     - Learnable.claim_not_right_on_both (reads := o = some a);
     - RuleHandoff.no_count_only_decision;
     - EndogenousDetectionRace.watch_quiet_iff_fits (the fit part);
     - Parting.not_right_on_both, PremiseRecognition.no_green_light_from_agreement and four periphery no_*_only_* witnesses (CARDS / WORDS);
     - Comparison.separates read on pairs (INFERRED).
   - These stay direct: World.standing_not_read and balance_needs_conservation, because Ψ ranges over types, as RA found; HeldForReading.cell_policy_iff and Inquiry.commonResponse_judge_iff, which have the common-response form.
9. A-13. Premises are kept by re-timing, idle removal and reordering. (by-proof, size unknown; CARDS from P8.) IdleRemoval.withoutIdle_premises is 34 lines and is not derived from the stutter law.
10. The other by-proof candidates are small or unopened:
    - A-20, simulation along courses (CARDS);
    - A-21, two own list pigeonholes;
    - A-23, Hexagram gluing as Contextual.glues_iff_agree;
    - A-25, chain coextinction (candidate only);
    - A-31, the gated sublevel and the one-step point of no return.

Recognitions. The union names one notion and saves almost no proof.
- A-15. The least closed set is reach.
  - Largest family on the cards: 10 packets, 54 modules, about 215 laws.
  - The relational case is already one definition: «所闭» = Frame.WithinClosure = EdgeClosure.Closure.
  - Its members' proofs are 1 to 5 lines; the largest is Valuation.forced_iff_reach at 5.
  - I found no member with a body over 5 lines that an Lfp induction would replace.
  - RA's round-C count stands: six grammar proofs as calls lose 8 lines, against about 22 lines of operators and a 117-line file, and the closure laws get longer.
- A-17. Core, SameFuture and 生生 as Gfp. Only «生生» is the Gfp by rfl (RA).
- A-18. The finite stages of an operator. Using them means re-basing Lasting's definitions.
- A-06. The Leibniz form of an equivalence and the converse of Closed's antitone law.
  - Proofs of 2 to 7 lines; the facts are one step.
  - It joins Selection, SelectionPool, Revision and Contacts to Modal, and saves nothing.
- A-07. Not-entails cases (vacuous_of_drop_invariant, Run.not_fixes_of_untaken). One-step instances.
- A-22. length_le_of_sub as length_le_of_matched at S := Eq.
- The readers' restricted-inclusion and strict-extension-of-a-preorder candidates are in digest B (ordering-ranking), but they fail the same test: they are recognitions, not savings.

THE THREE LISTS
Law counts come from the cards; theorem counts are the declarations I named as "would become a call" or "restatement".

Needs the kernel: A-02, A-03, A-06, A-15, A-17. About 405 laws on the cards; 20 named theorems.
- Only A-02 and A-03 carry proof savings, and both are RA's widened laws, already built.
- A-06, A-15 and A-17 are recognitions.

Needs nothing from the kernel: A-01, A-04, A-05, A-07, A-08, A-09, A-10, A-11, A-12, A-13, A-18, A-20, A-23, A-25, A-31. About 1,000 laws on the cards, with heavy overlap from witness cards; 46 named theorems.
- Held modules touched:
  - Frame, through A-04;
  - EvaluativeIndependence (KJ), through A-07 and A-20;
  - Stock (KJ), through A-09 and A-10;
  - RA's case modules, through A-04 and A-05;
  - PremiseRecognition, which is read-only.
- The others touch no held module.

Restatements: A-26, A-27, A-28, A-29. 43 laws on the cards; 6 named theorems.
- ScopeDynamics.scopeLaw_not_entails, UnifiedDrawdown.unifiedDrawdown_not_entails and MasterSpine re-say Significance.dynamicsLaw_not_entails.
- SeamLoop.agree_refutes_factorizing_cert re-says Frame's (proved by calling it).
- LineageRegimes.doubling_needs_of_draw duplicates MutualDependence's Flow.Balances.doubling_needs.
- Attraction's Law.* forms re-prove Branching's process forms, although the bridges exist.
- Listing.DistinctUnder.distinct and eq_of restate the kernel's distinct_of_distinctUnder and eq_of_rel_of_distinctUnder (filed in A-22).
- Not checked: whether the restating modules' headers say they restate.

Already joined (for the map only): A-14, A-16, A-19, A-21, A-22, A-24, A-30, A-32.

CASES OF RA'S TWO WIDENED LAWS (not already on RA's case_fit list)
- Rank law (witnessed_rank_stabilizes):
  - RenewalBound.renewal_within_rank_bound: READ, direct;
  - LastChange.still_within: READ, with glue;
  - Countdown.exits: READ statement; the fit is INFERRED;
  - RegimeMargin.Coupled.Indexed.rests_by and the pair's rests_by: CARDS.
  - BandRest.rests_on_band and RegimeMargin.rests_within come along, since they call still_within.
- Judge laws (judge_alike_on, merged_refutes_judge, realized_judge_exact):
  - BeyondCoupling.not_tracks_of_alike: READ;
  - Learnable.claim_not_right_on_both: READ;
  - RuleHandoff.no_count_only_decision: READ;
  - EndogenousDetectionRace.watch_quiet_iff_fits, fit part: READ;
  - Parting.not_right_on_both: CARDS;
  - PremiseRecognition.no_green_light_from_agreement: CARDS;
  - periphery CopyingRegistration, OrganizedScaleLoop, DevelopmentalAssociation and DevelopedResponse witnesses: WORDS;
  - Extension/Bundles Comparison.separates as a pair reading: INFERRED;
  - Mechanism.carries_law_iff forward half, per move: INFERRED, as RA found for ProjectedLaws;
  - GuardHorizon.uniform_policy_iff_fiber_feasible: claimed; CARDS.
  - OplaxHistory and SeamLoop already reach the kernel through Frame (READ in the print).

THE KERNEL AS FOUND

1. Confirmed: families whose uniting statement is an existing anchor.
   - Modal.Closed.not_entails and ParamIndep.not_entails: A-07 (7 packets, 29 modules, 57 laws; cards). The print shows EvaluativeIndependence calling ParamIndep. A recognition.
   - Modal.agree_refutes_closed_cert / factorizing_cert_iff_closed, with RA's merged_refutes_judge: A-04 (9 packets, 38 modules, 107 laws; cards). The only caller outside the kernel is Frame, which OplaxHistory and SeamLoop call. A recognition.
   - Modal.exactSummary_iff_fibers, widened by RA's judge_alike_on: A-03 (6 packets, 14 modules, 28 laws). by-proof, through RA's fold.
   - Kernel.Diagonal.gap_unsaid: A-19 (5 packets, 12 modules, 24 laws). The print shows Becoming.Diagonal calling it.
   - Enriched.witnessed_rank_stabilizes (RA branch): A-02 (5 packets, 17 modules, 53 laws). by-proof.
   - Modal.Gfp: A-17 (4 packets) and A-18. By rfl only «生生» (RA). A recognition.
2. Anchors with no case found, or only wrappers of an older lemma. Caller counts are READ from the proof-use print on main.
   - FiniteCounting:
     - nat_pigeonhole_bounded: 0 callers; wraps revisits_within (21 callers);
     - no_injective_into_shorter_list: 0 callers; proved from Prelude.length_le_of_matched (9 callers);
     - distinct_of_distinctUnder: restated by Listing.
   - DissipativeOpen:
     - nat_stretch_balance: 0 callers; proved from Prelude.le_over_stretch;
     - storage_trace_le: 0 callers on main (KJ's branch now has Stock calling trace_paired_le);
     - cyclic composition: no case among the composition cards (A-24).
   - Modal: postFixed_trace_preserved, closed_antitone_rel and closed_iff_process_invariant have callers only inside the kernel. Their ledger twins are Invariant.reach (58 callers) and «闭之及» (16 callers); see A-16.
   - Enriched:
     - VSimulation and trace_sim: 0 callers, no instance;
     - monotone_chain_stabilizes_within and BoundedRankChain.stabilizes: kernel-internal on main;
     - total_refutes_crossed_relations: no true instance (settled);
     - IsScaleDPI: no core instance (Propagation's gap ≤ carried has the shape; INFERRED).
3. Families that span regions or carriers and have no anchor.
   - With proof savings:
     - A-01, agreement off a closure: 7 packets, 23 modules, 93 laws; ~70 lines. A Nat-level Flow law, which I would not put in the kernel.
     - A-08, strict-excess drawdown: 6 packets, 33 modules; ~20 lines. It exists twice in the ledger.
     - A-09/A-10, stretch balance in its windowed ≤ and equality forms: 5 and 7 packets; ~60 lines. It exists in Amounts and Prelude. Putting it into DissipativeOpen is a relocation unless the kernel is named the floor (Ren's call).
     - A-11, the mark law across the Process/grammar seam: 2 packets.
   - Recognitions only:
     - A-15, Lfp: 10 packets, 54 modules. RA's count: about 8 lines saved against about 140 added. Not a law whose absence costs proofs.
     - A-06, Leibniz and the antitone converse: 4 packets.
     - A-05, arity-generic step descent: 6 packets.
   - Added by RA and confirmed by the cards (A-30): a constructive positive loss law, "from any N there is a step at which the event occurs unmet". Locality's recurs_iff_unmet and unmet_or_lower prove it by hand. I did not open them.

WHAT THE KERNEL WOULD HAVE TO CARRY for the "needs the kernel" list, in order
1. RA's witnessed_rank_stabilizes and the judge laws (judge_alike_on, merged_refutes_judge, realized_judge_exact), landed. Built; they carry the A-02 and A-03 savings.
2. Optional and recognition only: two Modal lemmas, the Leibniz form and the antitone converse for an equivalence (A-06).
3. Optional and recognition only: Gfp below Grammar (RA item 1) for A-17. An Lfp (A-15) only if Ren wants the definitions to be visibly one; it saves no proofs.

STANDING ALONE (44 cards, no relative found)
P1-006, P1-031, P1-032, P1-042, P1-061, P1-062, P2-022, P2-028, P2-040, P2-047, P2-048, P2-054, P2-060, P3-062, P3-075, P3-079, P4-028, P4-031, P4-036, P4-058, P4-060, P4-061, P4-076, P4-077, P4-097, P6-029, P6-042, P6-046, P6-072, P7-069, P8-021, P9-008, P9-014, P9-023, P9-052, P9-057, P9-058, P9-059, P10-021, P10-028, P10-037, P10-043, P10-060, P10-068.
- Examples: joinings' open maps, RelSpan Beck-Chevalley, HistorySums, DoubleKernel, Regulation, Joint difference-making, the Propagation carried amount, Sensitivity's least coupling, Reading's weakest sound reading, the need shortfall, the Copying machine, the Wholes, the hexagram nuclear law, LumpedSeeking.
- Two of them carry a small union of their own: RootForms (P10-028, P10-037) as the reason for GroupEnding.Flow.all_end, and LumpedSeeking's real laws as the cast of its Nat law. Both are WORDS.

WHAT I COULD NOT CHECK
- Whether M.sum at Amounts.whole agrees with Prelude.total (this decides A-09).
- The trace-to-line bridge for A-11.
- The internals of A-13, A-20, A-21, A-23, A-24 and A-25: those families are joined from the cards (seen: cards-only).
- Whether SelectsThrough unfolds to Closed of AlikeThroughUpTo (A-06).
- Whether Openness' rest route reduces to InAmounts' (A-30, unchecked premise).
- Whether «核» is literally a Gfp.
- Whether Diagonal.no_injection_of_predicates reaches the kernel.
- Whether the restating modules' headers say they restate.
- The lines_going estimates are half of the opened proof_lines where only part of a body would go, so they are estimates, not counts.
- Family law counts rest on the readers' sorting.
