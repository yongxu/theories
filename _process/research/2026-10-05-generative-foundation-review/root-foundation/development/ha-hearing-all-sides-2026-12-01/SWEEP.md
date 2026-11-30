# Row HA: hearing all sides, the sweep and the verdict (1 December 2026)

AI-written (the row's Opus sweeper and designer). Read against main at `2ea9187231`. The Lean
files and records named below did not change between `c0a004adfe` (the HA claim) and that head,
checked with `git diff --stat`. Nothing here is compiled. Every Lean line below is a sketch that
has not been compiled.

*Kept by row HA's session as the row's record. The session checked that the declarations cited in the table exist on main and read `Kernel.Modal.widening_refines_separates` against the use made of it; no independent reader has read this note, and nothing in it is compiled. The four sayings are in the wisdom store: `s-chinese-hear-both`, `s-chinese-wei-zheng-wide-hearing`, `s-indian-kautilya-council` and `s-african-wiredu-asante-consensus` in row WD's main pass, and `s-abrahamic-prov-hearing` (Proverbs 18:17) in row WT's Abrahamic pass, read in row UR's pass; the sweeper searched for them by their words and did not find them by id.*

## Verdict: recognition only. No Lean.

Each of the five clauses is already in the stock (a), or it is a case of a stock declaration by
instantiation (b). Two clauses hold only in a corrected wording, and the candidate as worded
says more than is true (see "Two corrections" below). Two existence claims ("can lose", "gains
one") have no witness in what was read for the generic model, and one has none on the World. Each
missing witness is one instance with nothing new about how it works, so it does not warrant a
core module. Clause 4's witness is sketched below for `SelectionPool`'s owner, if that owner
wants it.

The order the row hoped to state is Kernel I's own order. A set of hearings `G` gives a joint
agreement `Agree_G s t := ∀ i, G i → r i s = r i t`. That agreement is antitone in `G`, and
`Kernel.Modal.Closed` is antitone in the agreement (`closed_antitone_rel`). The closed targets are
exactly what a decision reading `G` can track (`factorizing_cert_iff_closed`). On the World, the
same order is already stated with `group` as the hearing set: `Web.readOffCouplings_iff_closed`,
`Web.ReadOffCouplings.mono`, `Web.not_tracks_of_alike_couplings`, `Web.separates_all_iff`,
`Web.pool_adds`, `Web.pooled_iff_member`, `Web.majority_through_all` and `Web.majority_outvoted`.
Records `what-pooled-coupling-reaches` and `a-pool-read-by-its-majority` say clauses 1–4 of it.
Restating them as a new module would put a second copy beside the kernel (rule 4).

## Phase 0: what was read

**Opened and read, statement and proof:**
- `Becoming/Kernel/Modal.lean` §1–2 (lines 1–330): `Box`, `Closed`, `closed_iff_respects`,
  `closed_antitone_rel`, `factorizing_cert_iff_closed`, `agree_refutes_closed_cert`,
  `widening_preserves_closed`, `widening_pair_breaks_agree`, `widening_refines_separates`,
  `merged_reads_alike`, `judge_alike_on`, `merged_refutes_judge`, `realized_judge_exact`,
  `fiberDecode`, `fiberDecode_exact_iff`, `reads_off_iff_fibers`, `ContextEq`, `ExactSummary`,
  `exactSummary_iff_fibers`, `exactSummary_iff_closed_fibers`, `Closed.not_entails`.
  The kernel page's sentence "an exact wider certificate exists iff closed under the wider
  relation" is `widening_refines_separates` (lines 147–170). Its clause (2) refutes the coarse
  certificate, (3) gives the wide separation and (4) gives strictness. It takes the wide
  certificate's existence as the premise `hWide`.
- `Becoming/BeyondCoupling.lean` lines 140–290: `ReadOffContinuations`, `ReadOffCouplings`
  (defined as selected-alike on histories alike through every member's couplings),
  `CouplingsAlike`, `ReadOffCouplings.mono`, `readOffCouplings_alike_iff`,
  `readOffCouplings_iff_closed`, `not_tracks_of_alike_couplings`, `sound_refuses_alike`,
  `separates_continuations`, and the generic `not_tracks_of_alike` (a call of
  `agree_refutes_closed_cert` at "selected alike").
- `Becoming/SelectionPool.lean` lines 1–290: `pooledClass_selects`, `separates_all_iff`,
  `separates_all_iff_member` (listed members, `Decided` coupling), `admission_separates_all`,
  `pooled_iff_member`, `pool_adds`, `holdsCount` and its laws, `MajorityHolds`,
  `majority_through_all`, `majority_outvoted`. `SelectionPoolCore.member_separates_all`.
- `Becoming/PoolResponse.lean`: its header and declaration list (acts of a pool select through the
  pooled coupling; `acts_separate_member` listed and decided; the bound is exact under `ofClass`).
  `Becoming/PoolCourse.lean`: its header and declaration list (membership along a run;
  `RecruitsThrough.members_alike`, `alike_iff`, `selects_alike`).
- Records, the fields statement, laws, hypotheses, does_not_show and counterexamples:
  `what-pooled-coupling-reaches`, `a-pool-read-by-its-majority` (no counterexamples),
  `copied-witnesses-change-nothing` (does_not_show: "a witness which merely agrees with another,
  without copying it, adds nothing"), `reviewers-count-by-independent-causes`, `odd-jury-error`
  and `a-cascade-at-the-histories-reached`. Lean those records name, opened:
  `WitnessRefinementRuns.copied_witnesses_same`, `FaultEnvelopes.copied_roster_same`,
  `JudgingTogether.copy_share`, `Cascade.cascade_through`, `ReachedCascade.cascade_through_along`.

**Swept beyond the named list.** The `.lean` files of every package under
`experiments/.../generative-basis/lean/` were grepped, not `LEAN-INDEX.md`: 1 892 files, `.lake`
excluded. The searches were:
1. declaration names containing joint, pool, hear, consult, first, side, copy/copie, finer,
   coarse, refine, widen, track, separat, alike, agree, distinguish, witness;
2. Python regexes for the generic shapes `∀ i, G i → r i s = r i t`, `∀ i, r i s = r i t` and
   `∀ i ∈ l, …`;
3. every file that calls `factorizing_cert_iff_closed`, `agree_refutes_closed_cert`,
   `widening_refines_separates`, `widening_preserves_closed`, `reads_off_iff_fibers`,
   `fiberDecode_exact_iff`, `exactSummary_iff_fibers`, `closed_antitone_rel`,
   `not_tracks_of_alike`, `anticipates_iff`, `pooled_iff_member` or `majority_outvoted`.

The hits were opened and read where they bear on the clauses:
- `RobustReading.lean`: `RobustExact`, `robustExact_iff_cross_fibers`, `sound_iff_below_fiberBox`,
  `sound_withholds_iff`, `complete_grants_iff`, `two_sided_erases`, `each_model_exact_pool_erases`.
- `Readout.lean`: `LumpedOn`, `judges_iff_lumpedOn`, `ThroughParts`, `ReadsDirectly`,
  `agree_iff_parts`.
- `MoveFormation.lean`: `lumped_id`, `lumped_of_finer`, `lumped_const_iff`,
  `Parity.neither_alone`. `Learning.lean`: `Lumped`. `Learnable.lean` header (`Pair`).
- `Soundness.lean`: `BestSound`, `best_iff_closure`, `SoundFor.refuses_blurred`.
- `AdaptiveLoops.lean`: `race_pool_majority_of_lt`, `race_pool_silenced_via_majority_outvoted`.
- `NewPossibilities.lean` (root package): `AdequateOn`, `refinement_preserves_adequacy`,
  `query_pair_is_coarsest_sufficient_refinement`.
- `inquiry-root/SourceReliance.lean`: `copied_pair_has_opposite_compatible_targets`,
  `no_report_only_exact_answer_on_copied_pair`.

Headers only were read for `PooledSelection`, `PooledShares`, `StandpointReports`,
`Distinguishing`, `Likeness`, `RightsAndUnanimity`, `Frame`, `Granularity`, `Regrouping`,
`IdentificationRuns` and `Soundness`. None of them states one of the five clauses.

**Not found in what was read:**
- a generic named joint-agreement relation over an indexed family of readings, outside the World's
  `AlikeThroughAll` / `CouplingsAlike` and Kernel I's `ContextEq` (whose members are Prop-valued and
  whose pool is the whole index);
- a witness where a pool separates a pair that its majority reading takes alike (clause 4's "can");
- the converse of the gain clause in the generic model ("a gained target has a pair …").

## The sweep's table

Notation: readings `r : I → S → O`, a hearing set `G : I → Prop`, and
`Agree_G s t := ∀ i, G i → r i s = r i t`. "A decision reading `G`" is a certificate closed under
`Agree_G`, as the World defines reading-off (`Web.ReadOffCouplings`, `readOffCouplings_iff_closed`).

| clause | a/b/c | declaration (file) | premises |
|---|---|---|---|
| 1. tracks exactly where closed under the joint agreement | **a** on the World; **b** generic | World: `Web.readOffCouplings_iff_closed`, `Web.not_tracks_of_alike_couplings`, `Web.readOffCouplings_alike_iff` (BeyondCoupling). Generic: `Kernel.Modal.factorizing_cert_iff_closed` at `Agree := Agree_G`, refutation `agree_refutes_closed_cert`, `not_tracks_of_alike` | none beyond `group` (World) or `Agree_G` (generic). In decoder form, `reads_off_iff_fibers` at `q s := (r₁ s, r₂ s)` |
| 2a. hearing more never loses a target | **a** | `Kernel.Modal.closed_antitone_rel` / `widening_preserves_closed`; World `Web.ReadOffCouplings.mono`; summaries `MoveFormation.lumped_of_finer`; `NewPossibilities.refinement_preserves_adequacy` | `G ⊆ G'` (gives `Agree_{G'} ⊆ Agree_G` in one line) |
| 2b. gains one where the added member separates a pair the others take alike on which the target differs | **b** (needs a correction) | `Kernel.Modal.widening_refines_separates` at `AgreeCoarse := Agree_G`, `AgreeWide := Agree_{G+m}`; World `Web.pool_adds`, `Web.separates_all_iff_member`; strict witness `MoveFormation.Parity.neither_alone` (generic), `Clearing.pool_closes_gap` (World) | the target closed under `Agree_{G+m}` (the candidate omits this). The converse needs a listed carrier with decided target and agreement, as `separates_all_iff_member` does, or classical logic |
| 3. a copy adds none | **b**; **a** in the roster model | `closed_antitone_rel` both ways; World `Web.pooled_iff_member` (single-member form); rosters `WitnessRefinementRuns.copied_witnesses_same`, `FaultEnvelopes.copied_roster_same`; juries `JudgingTogether.copy_share` | the copy's reading is fixed by those already heard: `∀ s t, Agree_G s t → r c s = r c t` |
| 4. reading by majority can lose a target the pool tracks | **b** for the law; **witness not found** | `Web.majority_outvoted` + `BeyondCoupling.not_tracks_of_alike` (select := `MajorityHolds members read`); `Web.majority_through_all` (majority separates no more than the pool); pool side `Web.member_separates_all` | majority premise of `majority_outvoted` (more than half hold of both, or fail of both); a target differing on the pair |
| 5. a decision fixed by the first report errs exactly on pairs the second tells apart where the target differs | **b** (needs a correction) | `agree_refutes_closed_cert` at `Agree := Agree_{1}` (every such decision errs on one of each pair); `widening_pair_breaks_agree` at `AgreeWide := Agree_{1,2}` (such a pair is told apart by report 2); exactly, for the best decisions: `RobustReading.sound_withholds_iff`, `complete_grants_iff` at `I := Unit`; `Soundness.best_iff_closure`, `SoundFor.refuses_blurred`; "fixed by the first" from a cascade: `ReachedCascade.cascade_through_along` / `Cascade.cascade_through` at `k = 1` | target closed under `Agree_{1,2}`; "exactly" only for the greatest sound / least complete decision |

## The instantiations, written out (sketches, not compiled)

**Clause 1, generic (0 new lines).**
`factorizing_cert_iff_closed (Agree := fun s t => ∀ i, G i → r i s = r i t) (PropU := P)`.
With two members in decoder form,
`reads_off_iff_fibers (fun s => (r₁ s, r₂ s)) P` plus `Prod.mk.inj` / `congrArg Prod.fst`,
`congrArg Prod.snd` to turn `q s = q t` into `r₁ s = r₁ t ∧ r₂ s = r₂ t`. That is about 4 lines.
The decoder form over an arbitrary index `I` needs `funext` for `(∀ i, r i s = r i t) → q s = q t`,
and `funext` brings `Quot.sound`. This is why the closure form is the zero-axiom one, and why
the World defines reading-off as closure.

**Clause 2a (1 line).**
`closed_antitone_rel (fun s t h i g => h i (sub i g)) hClosed`, where `sub : ∀ i, G i → G' i`.

**Clause 2b (about 6 lines).** Take `G+m := fun i => G i ∨ i = m`. Call
`widening_refines_separates (AgreeCoarse := Agree_G) (AgreeWide := Agree_{G+m})` with the
refinement `fun s t h i g => h i (Or.inl g)`, the merged split `(s, t)`, and
`⟨P, hWideClosed, fun _ => Iff.rfl⟩`. This gives that `Agree_G` has no exact certificate and that
`¬ Agree_{G+m} s t`. The member separates the pair because `r m s = r m t` together with
`Agree_G s t` gives `Agree_{G+m} s t` (case on the `Or`, then `subst`). That is 3 lines.

**Clause 3 (about 6 lines).** From the copy premise `cp : ∀ s t, Agree_G s t → r c s = r c t`:
`Agree_G s t → Agree_{G+c} s t` (case on the `Or`; at `i = c` use `cp`), and the reverse by
`Or.inl`. So `Closed Agree_{G+c} P ↔ Closed Agree_G P` by `closed_antitone_rel` in each
direction. A literal copy `r c = r k` with `G k` meets `cp`, and so does any `r c = f ∘ r k`.

**Clause 4 (about 3 lines for the law).**
`not_tracks_of_alike (level := id) (select := MajorityHolds members read)
  (majority_outvoted most) holds fails`
gives `¬ ∀ l, MajorityHolds members read l ↔ P l` wherever more than half hold of both histories
(or fail of both) and `P` differs on them. Where that pair is told apart by a member,
`member_separates_all` gives a pooled selection that does track the member's class, so the pool
loses nothing there.

**Clause 5 (about 4 lines).** For a target `P` closed under `Agree_{1,2}` and a pair with
`r₁ s = r₁ t`, `P s` and `¬ P t`:
- `agree_refutes_closed_cert (Agree := Agree_1) … cert hClosed` shows that every first-report
  decision is unsound at `s` or incomplete at `t`;
- `widening_pair_breaks_agree hYes hNo hClosed12` gives `¬ Agree_{1,2} s t`, so `r₂ s ≠ r₂ t`.

The "exactly" holds of the extreme decisions. At `I := Unit`, `sound_withholds_iff` says that the
best sound decision withholds a first report exactly where some case with that report fails `P`.
`complete_grants_iff` says that the least complete decision grants exactly where some case with that
report has `P`. By `widening_pair_breaks_agree`, each such confusion is a pair report 2 separates.

## Two corrections to the candidate's wording

1. **Clause 2's "gains one exactly where…"** is false as worded. A pair that the added member
   separates and on which the target differs does not make the target trackable, because the
   target may also differ on another pair that nobody separates. The true statement is this. Let
   the target be closed under the enlarged agreement. Then it was not trackable before exactly
   when such a pair exists. The "only if" half needs a listed carrier with the target and the
   agreement decided, the premise `separates_all_iff_member` names, or classical logic.
   Constructively, it gives only `¬¬∃`.
2. **Clause 5's "errs exactly on"** is false for an arbitrary decision fixed by the first report.
   The constant "no" is closed under every agreement, and it errs at every case of the target,
   paired or not. Every such decision errs at one member of each such pair. Only the best sound
   decision and the least complete one err exactly there, each at one side.

## What a new module would and would not add

It would add the five calls above under one name. Everything in them is already the kernel's
law at `Agree_G`, plus 1–6 lines of relation bookkeeping each. There are two genuinely open
items, and both are witnesses, not laws:
- **Clause 4's "can".** `a-pool-read-by-its-majority` has no counterexample entry, and
  `AdaptiveLoops.race_pool_silenced_via_majority_outvoted` is not such a witness: there all five
  members fail at both histories, so the pool does not separate them either. Below is a sketch
  for `SelectionPool`'s owner, uncompiled. It uses `MajorityHolds` directly, with no `Web`:
  ```lean
  inductive Hearer | teller | other | another
  def heard : Hearer → (Nat → Unit → Nat) → Bool
    | .teller, l => Nat.beq (l 0 ()) 0
    | _, _ => true
  -- low := fun _ _ => 0, high := fun _ _ => 1
  -- Majority holds at both (3 < 2·3 and 3 < 2·2), while the teller reads them apart:
  -- MajorityHolds [.teller, .other, .another] heard low ∧
  --   MajorityHolds [.teller, .other, .another] heard high ∧ heard .teller low ≠ heard .teller high
  ```
  It is one instance, three hearers with one teller, and it should be told as nothing more.
  Whether to add it is the owner's call. It needs no new module.
- **Clause 2's strict gain, generic.** `Parity.neither_alone` already serves: neither reading
  alone lumps the move, and the pair does.

## The four sayings: what to read each against, and what each adds

None of the four sayings was found in the store in what was searched. That search covered
`git grep` on main and on the branches `claude/ws*`, `claude/wd*`, `claude/ur*` and `claude/wt*`,
plus `theories/becoming/results/wisdom/` and `tmp/`, for 兼聽 / 兼听 / 偏信 / Wei Zheng / 魏徵 /
Proverbs / Arthaśāstra / Kautilya / Akan / Wiredu. The links the row speaks of may sit under other
spellings, or in a pass not yet on those refs. The owners should place what follows against their
own link ids.

- **Wei Zheng, 兼聽則明，偏信則暗** (Zizhi Tongjian, to Taizong). Read against:
  - `factorizing_cert_iff_closed` / `Web.readOffCouplings_iff_closed` (clause 1);
  - `closed_antitone_rel` / `Web.ReadOffCouplings.mono` and `widening_refines_separates`
    (clause 2);
  - `not_tracks_of_alike_couplings` (what one side merges, no decision reading only it can track).

  The saying adds the following beyond the law. It claims actual clarity of an actual ruler: the
  law gives only what is trackable, and says nothing of whether the ruler reads well. It makes
  hearing a duty of the ruler. It assumes the added voices are not copies (clause 3, which bears
  on it: `copied_witnesses_same`, `copy_share`) and are not read by majority (clause 4). Its
  historical examples are of a reporter who filters what reaches the ruler. That is a premise on
  who controls `r`, outside every law here.
- **Proverbs 18:17**, the first to plead seems right until the other comes and examines him. Read
  against:
  - clause 5: `agree_refutes_closed_cert` at the first report's agreement, with
    `widening_pair_breaks_agree` at the joint one;
  - `sound_withholds_iff` / `complete_grants_iff` at one model;
  - `cascade_through_along` at `k = 1` for "fixed by the first".

  The saying adds "seems right", a claim about how the first plea appears. It also adds that the
  second voice is adversarial, chosen to examine. The law says nothing about which member is
  added, or whether it separates where the first errs.
- **Arthaśāstra 1.15** on counsel. Read against clauses 1–3 as for Wei Zheng, and against clause 4
  (`majority_outvoted`, `majority_through_all`). The `odd-jury-error` laws `jury_improves` and
  `jury_vs_one`, with the walls `mixture_wall` and `competence_and_tie_walls`, are a second,
  probabilistic sense of "more counsel is better". It holds for majority under independence and
  `q < p`, and it is not the exact-tracking sense of clause 4. The text adds the bounded number of
  counsellors (three or four), secrecy of counsel, and the cost of consulting many. None of these
  is on the map here: the laws count no cost of hearing.
- **Akan consensus (Wiredu).** Read against clause 4 (`majority_outvoted`: a minority's
  distinction is outvoted) and clause 2. A unanimity rule is also a function of the members'
  readings, and it can lose targets as majority does. So the law does not favour consensus as a
  voting rule. What the saying adds is deliberation that changes readings until they agree. That
  is a process on `r` itself, which no law here models. `PoolCourse` (membership formed through the
  pool) is the nearest stock on how the heard set itself forms, and it is not this.

## What could not be determined

- Where the four sayings sit in the store (see above).
- Whether the sketched lines compile. Nothing was compiled, by the brief: a build was only for "a
  small join".
- Whether a World-level witness for clause 4, a `Web` whose pool separates what its majority
  merges, exists in modules whose headers only were read.

## What a reader who did not write this should check first

1. Whether `widening_refines_separates` really carries clause 2b and clause 5 as written above,
   given its `hWide` premise. In particular, check that the second correction (clause 5 holds of
   the extreme decisions only) is right, and is not a misreading of "a decision fixed by the first
   report".
2. Whether the funext point is right: the decoder form over an indexed family brings
   `Quot.sound`, and the closure form does not. Check also whether any stock module already states
   a decoder-form pool law that avoids it, for example `Readout.agree_iff_parts` with `ThroughParts`.
3. Whether `Web.ReadOffCouplings.mono`, `pool_adds` and `pooled_iff_member` already make the
   row's "one order on hearings" stated, so that no record wording is owed either. If a sentence is
   owed, it belongs in `what-pooled-coupling-reaches`, through its owner.
