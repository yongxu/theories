# Amounts as a grain: what the review found (note)

30 November 2026, on main at `13e2be0333`. No Lean was built and no board claim was made. Drafted at [Ren's word](../../../../../../sources/15-codex-theory-conversations/2026-11-30-is-there-something-more-whole.md) ("Yes, draft it", section "Amount"), read by one independent reviewer (Opus, read-only) before it was told to him.

**Outcome.** The draft ([DRAFT-WITHDRAWN.md](DRAFT-WITHDRAWN.md)) is withdrawn. It proposed reading a World of numbers as a World of "things" (relata whose level is nothing or one) at a coarser grain. The reviewer's verdict, which the session takes: it restates "represented, not derived" one grain down, its main test is false as stated, and what is sound in it is already in the home or in [U1's design](../u1-balance-under-units/DESIGN.md). Nothing here should be built as a new item.

## What was wrong in the draft

1. **The fine structure is not a World.** A `Web F C` has levels over conditions and activity over formations. A `World` has one kind of relatum (`World.of`), so formations would need levels of at most one too. "An ordinary World, same structures, same premises" was false.
2. **The listing was ill-posed.** A thing given and taken within one step need not be listed, so the coarse reading depended on the listing chosen. Nothing kept a thing under one condition across steps. Which condition a thing belongs to was supplied, as U1's matchings were. The coarse World's `requires`, `need`, `active` and `draws` were not defined.
3. **"It is three relations" was false.** A thing's balance still compares totals over the list `present`, and one thing can be taken twice.
4. **The main test is false as stated.** One condition falling from two to nothing, `present = [f, f]`, `take f c = 1`, nothing given: it balances, and no World of things reads to it, since the one thing `f` takes would be taken twice. With `present` listed without repetition the sketched construction (positions filled from below, giving first, taking from the top) is sound.
5. **The tie to the root's grains was a loose analogy.** [01 §6](../../../../../../theories/becoming/chapters/01-ROOT.md#renewal-and-grains)'s coarse net is `L;(R ⊓ ¬L);L` for a class on the grammar's carrier. The draft's coarse reading is a sum. No test related the two, so no join in the map was advanced.
6. **"The home's 'not shown' would be met" was an overreach.** The draft quoted [01 §8.6](../../../../../../theories/becoming/chapters/01-ROOT.md#r-standings-not-read-off-the-occurrence-model) without its parenthetical: "on a carrier whose occurrences are the units, counts are lengths of supplied lists, and balance is a bijection of supplied units". The home had foreseen the move and said what it gives.

## What was already there, and not cited

- **Worlds whose members stand at nothing or one.** `OpenQueue.web` (`Counting.lean`): members stand, at level `mark`, and are active exactly while in a queue; with `OpenQueue.driven`, `openQueue` and `Standing.lean`'s `sourcedQueue`, every tally is counted by such a World. Checked by this session after the review.
- **Pairing by position.** U1's `KUnits.canonical`.
- **What the construction still lacks.** U1 §3.2 lists it as proposed, not established: a labelled exchange matching for a World's formations, attached to the frames' given and taken positions, with multiplicity in `present`.
- **Two matchings no correspondence relates.** U1 §3.5's one-standing, one-given witness; "lines are not World data" in 01 §8.6.
- **Residence.** U1 §3.7, proposed line laws.

So the buildable remainder is U1 §3.2's open proposal. It is U1's, and U1 says it could be a later item "if a purpose needs them".

## What remains of the question

The session's reading, not proved and not a change to any page. Ren's doubt and the home's sentence do not differ on a fact. The home says that on a carrier of units the counts are lengths of supplied lists; Ren says an amount is a recognition of things and a count of them. Both say that an amount needs something supplied: what counts as one. The root says the same of continuation, whose relation and class are supplied ([08 §7](../../../../../../theories/becoming/chapters/08-METHOD.md#r-premises-met-and-failed): "Each net's relation, class and center are supplied"). What differs is the telling: the home concedes the unit as something not yet derived ([08 §9](../../../../../../theories/becoming/chapters/08-METHOD.md#what-would-defeat-the-reading)), while the class is simply taken as given.

Whether the home's sentence should be told otherwise is Ren's to decide, and the chapters' to carry. No build settles it.

## For the next session

Before any try on amounts, read: 01 §7 (the *Balance* bullet), §8.6 with its two "not shown" lists and the parenthetical, §9.5; the record `whole-law-of-counting`; `Counting.lean` and `Standing.lean` for the queue Worlds; U1's design §3 and §5 to §7. The scratch check of the same day is `tmp/fit-check-kept-two-valued-2026-11-30/UnitsCensus.lean` (a translation, by its own head).
