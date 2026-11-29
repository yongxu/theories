# L6 reader: `Becoming.DeliveryThroughBranches`

*29 November 2026. Independent reader, Claude session, AI-written; read only. Lines are of `lean/all/…/DeliveryThroughBranches.lean` (identical to the L6 copy).*

**Verdict: sign with fixes.** The law is the card's law and the proofs carry it. The three fixes are all to the telling.

## 1. The law

- `Tree` (20–29) is a faithful finite out-tree. Each vertex is listed once, every non-root vertex has a parent, and the rank falls strictly from parent to child. With finitely many vertices, every parent chain therefore ends at the root, so the tree is connected. Fork `canal` (185–206) meets all the premises.
- `Delivers` (155–157) indexes flow and capacity by the child edge and bounds the root draw by the supply. Balance is exact, so each vertex withdraws exactly its promise. Over-delivery would give the same iff.
- `delivery_iff` (161–170) is the card's statement, and it does not hold by definition. Necessity comes from uniqueness: `inflow_eq_subtree` (80–90) shows that every balanced flow is `subtreeSum`. Sufficiency is `subtree_balances` (74–77). `through_eq` (64–71) shows that depth `rank v + 1` covers the whole subtree. I found no vacuous premise and no hidden strengthening.

## 2. The join is real but thin

- `balancing_of_local` (107–138) proves that the delivery is a `Continuity.Balancing` transfer, as the card asks. `adj` is symmetric, so this view forgets both direction and capacity.
- `balancing_iff` is in the proof term of `delivery_iff`, through `root_sum_eq_total` (146–151) and `conserved_of_local` (141–143). Only its `.mp` half is used, which is `conserved_of_balancing`, and only at the whole family (147). The routed construction plays no part. The use still does work: its double-sum swap supplies the step "each vertex is counted once in the root's subtree".
- Neither law is a case of the other. `delivery_iff` is capacitated and directed but holds only on trees. `balancing_iff` is uncapacitated and undirected but holds on any relation. Rule 9 therefore does not bind, and the row should record the module as a leaf. The fold owed below both is Gale's (1957) capacitated supply–demand feasibility. On an out-tree its cuts reduce to subtrees. Record line 44 ("their capacitated case is not stated") is now closed only for single-source out-trees.

## 3. The cases

- `two_farms_exceed_inlet` (212–220) and `three_farms_supplied` (222–229) are correct, and both are derived from `delivery_iff`.
- **Fix C.** Lines 212–214 call the bottleneck a "Design case after Lansing and Kremer (1993), figs. 7–10". The reading cites those figures for the schedule-copying simulation (row 9, §D.9), not for a canal capacity. Lines 231–233 call the second inlet a "Countercase … on the Soprong shared lateral". §E.2 reports no second inlet there. It reports rotation and some storage, and calls the claim "a one-period design question, not a measured shortfall there". Suggested wording for both: "Design case (reading §E.2). The reading takes the shared lateral from Soprong, where villages rotated and some storage existed; neither is modelled here."

## 4. The wall

`second_inlet_supplies_shortfall` (234–242) uses `f = 1` and `extra junction = 1`. The balance holds at every site:

- source: 0+1 = 1+0;
- junction: 0+2 = 1+1;
- each farm: 1 = 1.

All caps are respected, the draw of 1 is at most the supply, and the total of 2 still fits the supply. The junction's edge carries at most 1, below its subtree's 2. Only `extra = 0` is dropped, and the only condition that fails is the per-edge one. It is a wall.

## 5. The telling

- **Fix A.** Line 140 says "Every closed family conserves its total under the same directed delivery", and the note says the same at line 7. On a connected tree the only closed families are the whole and the empty one, so the theorem gives only that the draw equals the total withdrawal. "Directed" is not in `ConservedOn`. Suggested wording: "Conservation on every closed family; on this connected tree these are the whole and the empty family, so the root draw equals the total withdrawal."
- **Fix B.** Note lines 7 and 20 should say that the proof uses the balance-to-conservation half of `balancing_iff` (`.mp`, that is, `conserved_of_balancing`) at the whole family.

## 6. Names

The names are adequate. One optional change: rename `inflow_eq_subtree` to `inflow_eq_subtreeSum`.

## Second read

*30 November 2026, same reader; read only. The `all/` and `L6/` copies are identical. Lines refer to the revised module.*

**Verdict: sign.**

- **Fix A is met.** The docstring at 141–142 no longer says "directed". It now says that the whole tree is the family the proof uses, that it gives the root draw equal to total withdrawals, and that the empty family is the only other closed one. One optional nit remains: the docstring describes how the theorem is used, not what it states. Suggested opening: "Under local balance, the total is conserved on every closed family."
- **Fix B is met.** Note line 10 names `.mp`, which is `conserved_of_balancing`, and the whole-tree application. Its links point to the right lines (145 and 149).
- **Fix C is met.** Lansing–Kremer has been removed from the case docstrings. The module docstring (9–13) now reads them as a planting-schedule simulation. The docstring at 214–216 sets the bottleneck "beside the observed rotation". The docstring at 233–235 calls the inlet hypothetical and says that Soprong reports rotation and storage.
- **The fold is named.** Gale's theorem is recorded as owed, at module line 14 and note line 12. The statements and proofs are unchanged from the first read.
