# L4 · Names lost in a total

Both ledgers start with the same base and empty receipts. Requests come in finitely many periods. Each liability has a stable identity with decidable equality and a fixed natural-number rate. An unseen request adds its rate to the standing assessment.

- `cleared_eq_retained_add_repeats` proves that clearing receipts at every boundary adds, over the retained assessment, the sum of **rate × (number of requesting periods − 1)** over distinct requested names.
- `strict_excess_iff_recurrence` allows zero rates throughout. The excess is positive exactly when some requested name occurs in at least two periods and has positive rate.
- `cleared_charges` sums each registry entry’s rate once per requesting period. `retained_charges` allows any initial receipts and counts each registry entry once if it is requested and initially unseen. Both lemmas allow arbitrary registries. The final assessments use Init’s `List.eraseDups` on the flattened stream.
- `periodCount_pos_iff` identifies positive period count with membership in the flattened stream. `retaining_eq_single_period` proves that retaining receipts gives the same assessment under any partition as processing the flattened stream in one period.
- `retained_single_request` gives the base plus the name’s rate. `retained_two_requests` adds the second rate if the two names differ and leaves the first assessment intact if they agree.

**The kernel join.** `total_cannot_decide_receipt` applies `Becoming.Kernel.Modal.exactSummary_iff_fibers` to two singleton histories. Distinct names at equal rates yield the same carried total, while the histories disagree about membership of the first name. No predicate of that total recognizes its receipt on both histories. L4 derives this instance from the kernel theorem. [Kernel statement](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L196) · [Call at line 210](NamesLostInATotal.lean.txt)

`total_update_cannot_match_both` applies that receipt theorem when the common rate is positive. An arbitrary update reading the carried total and next name must disagree with the retained assessment on at least one of `[[a],[a]]` and `[[b],[a]]`. Agreement on both would make “the update leaves the total unchanged” an exact receipt test. [Call at line 223](NamesLostInATotal.lean.txt)

**Worked cases.** `two_renewals_add_two` gives seven units cleared and five retained. Huang describes the renewed personal and household demand and the later service demand. The illustrative military merger ends with an empty period. `within_period_repeat_adds_no_excess` is a synthetic control with both assessments at six. `zero_rate_recurrence` has a recurring free liability and both assessments at three. [田制三, lines 115–116](../../../../../../../../sources/chinese-classical-texts/atlas-v9.1/evidence/texts/V3Q02.txt#L115)

**Review and landing.** Applied fixes 1–5, including the name `personAndHousehold` and removal of the historical citation from the synthetic control. For fix 6, the synthesis already names Yang Yan, the Single Whip and Ni Yuanlu. The receipt corollary is derived from the kernel law `Kernel.Modal.exactSummary_iff_fibers`, as board rule 9 asks, and the ledger model calls it. Folding the periphery’s `RelationsAcrossScales.no_total_only_protection` onto that kernel law belongs to its owners. [Corrected synthesis](../../README.md#L98)

The first fix-round build needed an explicitly typed singleton membership witness. The second queued build checked 13 theorems across 21 declarations with `unclean = []` and `with_axioms = {}`.
