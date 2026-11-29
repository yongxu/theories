# Lane S: the second order of widening (生生 as opening that keeps opening)

Folder: `tmp/deeper-themes-2026-11-29/opens/S/`. A scout first, then a new core leaf if the scout finds the target open.

**The wisdom.** 生生之谓易: generating and generating again. Ren's words: "the continuation may continue, and creates more and more future". This is not more held, and not the same kept.

**What the stock has** (read these records' laws, `does_not_show` and `next_delta`, then their modules):
- `eventual-widening`: first-order widening on late tails. It is a strict partial order, never reversing widening, reading only tails, dense both ways and "insulable against every record"; "生生's second order stays open".
- `what-keeping-widening-needs`: "no law here compares two, so the second-order direction of widening stays open".
- `comparing-two-courses-on-what-they-admit`: on a two-sided web, ranking every course keeping widening above every course admitting alike, wider at first and mixed with it, closes a cycle, only with unlisted static courses. This is an existing obstruction; find exactly what it proves.
- `what-a-course-keeps-reachable` (the lagged order), `widening-as-what-every-positive-weighting-ranks`, `comparison-by-widening`.
- `what-a-finite-stretch-verifies`, `what-a-finite-history-refutes`: open classes are the verifiable ones, closed the refutable ones.
- Round 1, lane R (`tmp/deeper-themes-2026-11-29/R/overlay/Becoming/RenewalOpening.lean`): `Reaching.IncludesWideningClasses`, a preorder that can reverse first-order widening (`WiderNow.Full.wideningClasses_reverse_range`).

**Target.** Push the second order to its end, and state exactly when an order on courses exists that does all of:
- (i) never reverses first-order eventual widening where both courses keep widening, or both stop;
- (ii) puts every course that keeps widening strictly above every course that stops;
- (iii) is a preorder (or a strict partial order) on the courses of a stated class.

The answer may be an existence with its construction. A lexicographic order is a candidate: first by whether the course keeps widening, then by eventual widening. Or it may be an impossibility that extends the existing cycle. Most likely it is both: an order exists exactly where some stated condition holds, with a witness on each side.

Then the record side. Prove that whether a course keeps widening is neither verifiable nor refutable by any finite stretch, in the sense of `what-a-finite-stretch-verifies` and `what-a-finite-history-refutes`, by proof term from them. So no finite record decides the second order: the second order is a recognition (Rule 2), not a measurement. Check first whether `eventual-widening`'s "insulable" already is this; if so, say so and make it a case.

**Tests that could fail.**
- The order's properties must be proved for every course of the stated class, not on witnesses.
- Any impossibility must use a witness meeting every other premise.
- If the lexicographic order is a re-packing of an existing order, withdraw it and say which one it is.
