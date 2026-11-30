# Keeping as the two-valued case of non-expansion and of zero-flow storage (a fit check passed on to row KP)

*Compiled in scratch on 30 November 2026 by the session "Map structure and emergence patterns", at Ren's word "Yes, pass it on" (about 04:05 WIB; [his words and the corrected telling](../../../../../../../sources/15-codex-theory-conversations/2026-11-30-is-there-something-more-whole.md)); taken into this study by row KP in its final bytes (`KeptTwoValued.lean` sha256 `96934e957591e9c9…`, `KeptAnyProp.lean` `a12b1d3fdd08b339…`). An independent Opus reader compared the files with the first telling and found four overstatements, corrected here. Not landed. The build log beside it also covers a third file, `LobMeets`, which belongs to row MP and is not in this folder.*

What the files prove (`KeptTwoValued.lean`: 14 theorems, empty axiom report):

- **Keeping is the two-valued case of non-expansion, by unfolding.** For a decidable reflexive transitive relation and a decidable predicate, the predicate is closed under the relation exactly when it is a map that does not expand from the relation's distance to the truth distance (`kept_iff_dpi`, the kernel's `IsScaleDPI` over `boolScale`). It is a recognition: unfolded, the right side is `closed_iff_respects` through `decide`; reflexivity and transitivity only make the relation a distance. `kept_iff_dpi_orSame` drops reflexivity on any transitive frame with decidable equality.
- **Keeping is also the zero-flow case of storage.** A kept predicate is a dissipative system with zero draw and supply whose zero sublevel is the predicate (`keptSystem`, `keptSystem_sublevel`, `keptSystem_closed`); and over any ordered scale, zero draw and supply on allowed steps give closed sublevels with no cancellation premise (`zero_flow_invariant`).
- **The neutral-pair law with flows does not reach truth values.** `boolScale` is not right-cancellative (`two_valued_not_cancellative`), and one system with draw ≤ supply has a sublevel that is not closed (`two_valued_neutral_not_invariant`): `false` absorbs under `&&`, so a draw and a supply of `false` make the dissipation inequality hold of every step.

`KeptAnyProp.lean`: the same iff for any predicate and relation over propositions as a scale; it uses `propext`, because the scale's unit laws and the distance's reflexivity are stated as equalities.

That keeping "sits with" the non-expansion laws more than with the accounting laws is a reading at most, not a proved reason.

## A second file: one inequality under both families? (`OneInequality.lean`)

*Passed on by the same session afterwards; sha256 `1c07d19e3ac93977…`, 11 theorems, empty axiom report, scratch only (`oneineq-build.log`). It imports row MP's unlanded `Becoming.LobFrame` for one theorem, so it builds only with MP's branch.*

- **Why keeping and accounting use different scales** (`idempotent_cancellative_trivial`): over any ordered scale, a sum that is idempotent and right-cancellative leaves every value both below and above zero. Truth values are idempotent; whole numbers cancel. The standard fact, two lines.
- **Tried and found short:** that the dissipation inequality lies under both families. By the passing session's independent reader, it reaches by unfolding the one-step form of *kept along reach*, and by proof in the kernel the ≤ relative of balance over a stretch and the pair composition; it does not reach the other laws on the list. So it is not a centre, and the file's head says so.
- Over truth values the dissipation inequality unfolds to an assume–guarantee step: draw ≤ supply at the same step fails to keep the sublevel (`selfConfirm_neutral_not_invariant`), while one step of delay is sound along a run (`delayed_loop_sound`). The `selfConfirm` theorems have had no second read.

## The laws sorted by what their proofs reach (`law-sort/`)

*Passed on by the same session at Ren's word "Yes, sort them"; read by an independent reader before it was told; scratch only. `LAW-SORT.md` is the corrected page; the ladder first drafted is not shown and is not to be taken from it. `LawUses.lean` is a lister that walks a theorem's statement and proof through every package constant, definitions included, and stops at the package's edge; it shows use, not need.*

- Joins by proof the 29 November table did not have: the closures of `RuleCapture.locked_stays` (through `PaceCore.stays_turned`) and of `lax_kernel_of_certificate` both hold `Invariant.reach`. Row KP checked the first against the train's proof-use print and read `stays_turned`: the lock's holding along the run is *kept along reach*, and its own content is that every turn keeps the locked region (`turn_locked`).
- Of the 78 pairs among thirteen laws (one first-named theorem each), 58 share no package constant; none is in more than six closures; the two in six are `«际»` and `«闭»`. Counting `closed_iff_grammar_closed`, "closed under a relation" is in eight of thirteen. `gap_unsaid`, `revisits_within` and `NoReturnAt.recoverable_iff` share nothing with any other.
- `Amounts.rests` and `Amounts.losses_within` use no cancellation; `Flow.family_excess_ends` and `Flow.alike_within_closed` do. `BoundedRankChain.stabilizes_within_slack` reaches subtraction lemmas that `Amounts.rests` does not, which bears against reading the rank laws as corollaries of descent.

## The laws and the kernel files placed against the root's edge (`edge-count/`)

*Passed on by "Map structure and emergence patterns (fork)" at Ren's word "Yes, count them", by the rules of the 1 November record (`u4-one-root-to-its-edge/DESIGN-BOUNDARY.md` §2), on main `e4b8fa24aa`; an independent reader read the first draft; the rerun has had no second read. `EDGE-COUNT.md` is the page.*

- Thirteen laws by first-named theorem: 1 a grammar law (`«闭之及»`); 4 connected (`Certificate.kernel`, `Amounts.rests`, `locked_stays`, `lax_kernel_of_certificate`); 2 balance in their statements (`Flow.family_excess_ends`, `Flow.alike_within_closed`); 6 without a standing by rule (`balance_over_stretch_on` and `revisits_within` read as counting; the judge, the firewall, the diagonal, the deadline cut). None derived.
- Five kernel files, 139 theorems: only the bridges reach the grammar (`closed_closure`, `gfp_guardBoxOp_iff_within_closure`; `closed_iff_grammar_closed`, `box_iff_grammar_held`, `contextEq_is_grammar_class`). The dissipation, distance, diagonal and counting files have none.
- Not to be compared with the record's "45 of 117": the measures are unlike.

## Constancy as self-simulation (`RootJoins.lean`)

*Passed on by the same fork session afterwards; sha256 `bebd149512a61428…`, 5 theorems, empty axiom report, built alone on main `8fd11bc7eb`; an independent reader read it and its head was rewritten to that read. Scratch only.*

- `constancy_iff_self_simulation`: for the process whose steps are a relation's pairs and any ordered scale, the grammar's constancy `«有常» R E` holds exactly when some `VSimulation` of that process by itself has `E` as its nearness, whatever the radius. Constancy is plain self-simulation: the case of `VSimulation` in which the radius, the gain and their monotonicity are unused. It needs no new idea and saves no proof; it would be `VSimulation`'s first instance outside `Kernel/Enriched.lean`.
- `constancy_along_traces` is one call of `VSimulation.trace_sim` at that instance; `core_iff_self_simulation` restates `«核»`'s definition through it.
- The file's second half restates `CommonResponse`'s `«映应共应当且仅当同读同应»` and adds nothing for the page.
