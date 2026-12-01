# The kernel laws sorted by what their proofs reach

*30 November 2026, scratch, at Ren's word "Yes, sort them". Nothing built into the package, no board claim. This is the version after an independent read (Opus, read-only), which found the first draft's ladder largely made by the session's own choices. The last section, on what the laws share by proof, was computed after that read and has had no second reader.*

## The question and the result

Ren asked whether one thing connects the whole picture. The guess tested here was that the laws sort by one property each of the values they speak of (repeats for free, cancels, cannot fall forever, is finite, can refer to itself), and the first draft claimed instead a ladder of four nested rungs (nothing, an order, addition, cancellation).

**Neither is shown.** The reader's verdict, which the session takes: there is a real but thin pattern, and beyond it the ladder ranks particular proofs and instances, not laws. By proof the laws share very little: 58 of the 78 pairs of laws have no package constant in common.

## Method

1. The laws are those of the 29 November proposal (`tmp/theorem-stock-survey-2026-11-29/KERNEL-AS-FOUND.md`, eleven rows and two weaker ones), each by the theorem that proposal names first, with some named relatives and four kernel laws for comparison.
2. `LawUses.lean` walks every constant in a theorem's statement and proof, through every package constant it meets (theorems and definitions), and stops at constants outside the package. `uses.tsv` is its print for 27 theorems (working tree at main `b2a0f484f7`). The reader confirmed that the walk does this and that all 27 names resolved to the intended declarations.
3. `shared.py` reads the print and compares the laws' closures (`shared.txt`).

**Limits.** The lister reports what a proof reaches, not what it needs. It stops at the name of a core lemma, so cancellation by one (`Nat.succ.inj`, `Nat.le_of_succ_le_succ`) is not flagged. It cannot see a demand on the values that is made as a premise. It cannot tell an amount from a time step or a list length, since all are `Nat`. One theorem stands for each law, and a law's relatives can reach different things. Not sorted at all: `held_while`, `levels_alike_before`, `apart_only_downstream`, `postFixed_trace_preserved`, `nat_stretch_balance`, `storage_trace_le`, and `OpenComposition` / `PolyComposition` for the composition row.

## What the print shows, theorem by theorem

Each line was checked against `uses.tsv` by the reader unless marked.

| Theorem (law) | What its closure reaches |
|---|---|
| `«闭之及»` (kept along reach) | no constant outside the package |
| `Invariant.reach`, `Certificate.kernel`, `kernel_largest`, `gfp_greatest` (kept along reach; greatest kept region) | no `Nat` lemma; `List` only as lists of actions |
| `agree_refutes_closed_cert`, `exactSummary_iff_fibers`, `carries_law_iff`, `goAlike_iff_lumped` (judge) | no `Nat` lemma |
| `Closed.not_entails` (firewall) | one outside constant, `Not` |
| `gap_unsaid` (diagonal) | no `Nat` lemma. Its premise `Moves same f` is a demand on the values that the lister does not see |
| `NoReturnAt.recoverable_iff` (turning too late) | `Nat.le_trans`, `Nat.lt_or_ge`, on the step number; its content is the total order of time |
| `locked_stays` (the lock) | two `Ideals.Preorder`s (`le`, `refl`, `trans`); `Nat.add_succ`, `succ_add` on steps. Its proof is `Pace.stays_turned`, and its closure holds `Invariant.reach` |
| `dpi_scale_comp` (non-expansion composes) | the kernel's `OrderedScale.le` and `le_trans`; no outside constant |
| `lax_kernel_of_certificate` (coarse to fine) | `Viability.OrderedScale` (a separate copy of the structure); distances are `Nat` and are added (`Nat.add_le_add_right` on them); cancellation and subtraction lemmas, applied to the sampling index `σ`; its closure holds `Invariant.reach` |
| `balance_over_stretch_on`, `le_over_stretch` (balance) | `Nat.add_assoc`, `add_left_comm`, `add_right_comm` (and `add_le_add` for `≤`); no cancellation lemma by name |
| `Amounts.losses_within` (balance, any amounts) | `Amounts` fields `add`, `add_assoc`, `add_comm`, `add_le_add_right`, `zero_add`, the order; not `le_of_add_le_add_right`, not `zero_le` |
| `Amounts.rests` (descent) | `Amounts` fields `add`, `add_le_add_right`, `zero`, `zero_le`, the order; not cancellation, not commutativity. Its bound is a premise |
| `falls_not_recurring` (descent, whole numbers) | cancellation, but only because `Amounts` has it as a field and the whole-number instance must supply it |
| `Flow.family_excess_ends` (drawdown) | `Nat.lt_of_add_lt_add_left`, `le_of_add_le_add_right`, applied to replenishment, what is taken, and the stock |
| `Flow.alike_within_closed` (alike off the closure) | `add_right_cancel`, applied to what is taken |
| `neutral_pair_invariant` (storage) | the kernel's `OrderedScale` with `RightCancellative` as a premise |
| `cyclic_pair_dissipative_invariant` | stated over `Nat`; cancellation from `natOrderedScale_rightCancellative` |
| `BoundedRankChain.stabilizes_within_slack` | subtraction lemmas on ranks |
| `revisits_within`, `length_le_of_matched` (pigeonhole) | `List`; the order of `Nat`; cancellation by one on positions (`Nat.succ.inj`, `Nat.lt_of_succ_lt_succ`) |

From the fork of this session (its reader's reading, not from this print): the kernel's storage law needs cancellation only of the value actually supplied, and with nothing supplied it needs none (`neutral_invariant_of_cancels` in `Counted.lean`).

## What holds, and what does not

**Holds, thinly.**
- The two laws among the eleven that pass from flows to a level, or to two equal levels (drawdown, alike off the closure of a difference), use cancellation on amounts.
- The laws stated over predicates and relations alone (kept along reach, greatest kept region, judge, firewall) reach no arithmetic lemma.
- The balance laws and the general descent law reach no cancellation lemma by name. That balance does not *need* cancellation is true by a standard counterexample (with addition as maximum, equal sums do not give equal parts); the print shows use, not need.

**Does not hold.**
- *A ladder of nested rungs.* `Ideals.Preorder`, the kernel's `OrderedScale`, `Viability.OrderedScale`, `Amounts` and plain `Nat` are five separate structures with no maps between them. `Amounts` already has cancellation as a field, so the "no cancellation" laws are stated over values that cancel. The storage law's `OrderedScale` has neither commutativity nor a least value, which the "lower" laws use.
- *Rungs belong to laws.* By the proposal's own reading the rank law is a corollary of descent, yet it reaches subtraction and descent does not. The lock's proof is the kept-along-reach law applied to a predicate that mentions an order. So a rung describes a proof and how its predicate is phrased.
- *The diagonal and the firewall "ask nothing of the values".* Both make demands as premises (a map that moves every value; a counter-value).
- *"Below cancellation a law holds whatever is valued."* Not shown: those laws are stated over `Nat` or over `Amounts`.
- *The first guess was wholly wrong.* Two of its five properties do sort a law: "is finite" the pigeonhole, and "can refer to itself" the diagonal.

## What the laws share by proof (computed after the read; no second reader)

One theorem per law, thirteen laws, 78 pairs (`shared.txt`):

- **58 pairs share no package constant at all**, definitions included.
- No package constant lies in the closures of more than six laws. The two that lie in six are definitions of the grammar: `«际»` (a relation) and `«闭»` (closed under it), in kept along reach, greatest kept region, descent, alike off the closure, the lock, and coarse to fine. The judge and the firewall use the kernel's own `Modal.Closed`, which the kernel proves equivalent to `«闭»` (`closed_iff_grammar_closed`); counting that recognition, the notion "closed under a relation" is in eight of thirteen.
- The laws fall into groups by what they share: {greatest kept region, the lock, coarse to fine} (about forty constants each pair, the machinery of processes and traces; the last two hold `Invariant.reach`); {balance, drawdown, alike off the closure} (the machinery of webs and flows); {judge, firewall}; and three that share nothing with any other: the diagonal, the pigeonhole, turning too late.

So, by proof term and by this one-theorem-per-law sample: there is no law that the others are cases of, and the one thing most widely shared is a definition, "closed under a relation". This agrees with the 29 November survey (two carriers that rarely meet, joined by the grammar) and adds two joins by proof to its table: the lock and coarse-to-fine composition both pass through `Invariant.reach`.

## Files

- `LawUses.lean` (the lister), `ScratchLawSortStub.lean` (its imports), `uses.tsv` (sha256 `90c4327622520806…`)
- `shared.py`, `shared.txt`
