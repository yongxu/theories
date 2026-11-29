# Delivery through branches

`delivery_iff` characterizes delivery in one period on a finite outward tree. Each site occurs once, each nonroot site has one parent, and a natural-number rank decreases downstream. The root is the sole inlet and can leave supply unused. With whole-unit amounts, exact withdrawals, and no loss or storage, a delivery exists exactly when the root supply covers total withdrawals and every edge can carry the sum promised in its child's subtree.

- `subtree_balances` constructs the delivery under those bounds. Sending the sum promised below each child balances withdrawal and outflow at every vertex. `inflow_eq_subtree` proves uniqueness from local balance alone, including the amount drawn at the root.
- Three private lemmas support the construction. `required_congr` shows that equal inflows at every child give equal amounts required at the parent for the same withdrawal. `through_eq` shows that any two depth cutoffs above a vertex's rank count the same sum there. `received` shows that a child's incoming transfer is counted once, at its parent.

## What the conservation theorem supplies

`balancing_of_local` turns a locally balanced flow into a `Continuity.Balancing` transfer from the initial root draw to the final withdrawals. `conserved_of_local` applies the balance-to-conservation half of `Continuity.balancing_iff` (`.mp`, implemented by `conserved_of_balancing`). On this connected tree the closed families are the whole tree and the empty family. `root_sum_eq_total` takes the whole tree to conclude that the root draw equals total withdrawals. Both directions of `delivery_iff` use that identity. [Call to the existing theorem](DeliveryThroughBranches.lean.txt) · [Whole-tree application](DeliveryThroughBranches.lean.txt)

Under board rule 9 this module is a leaf. The proof uses the existing theorem. Its full equivalence covers uncapacitated transfers on the symmetric adjacency of any finite relation. The new equivalence covers capacitated, directed transfers on single-source outward trees. The generalization still owed is Gale's (1957) capacitated supply–demand feasibility theorem for networks. On an outward tree its cut conditions reduce to the source and subtree bounds above. [Existing feasibility gap](../../../../../../../../theories/becoming/results/records/balance-from-conservation-along-a-relation.md#L44)

## Design cases and reader fixes

- `two_farms_exceed_inlet` gives two farms one unit of demand each. Supply is two, but their common inlet carries only one.
- `three_farms_supplied` gives the shared edge capacity three. The junction farm takes one unit and passes one to each terminal farm.
- `second_inlet_supplies_shortfall` adds a unit at the junction of the first example. The root supplies one, both farms receive one, and the original edge capacities hold.

Fixes A and B identify the precise implication and whole-tree application above. Fix C attributes the shared lateral, rotating turns and some storage to Soprong. The capacities, withdrawals and second inlet are design assumptions. The Balinese figures concern a simulation of planting schedules. All three fixes are applied. [Reading, §§D.9–10 and E.2](../../reads/unopened.md)

The original audit exposed axiom dependencies in the four-site example using `Fin 4`. The final examples use four named sites. The fix-round queued build passed on its first run with `unclean: []` and `with_axioms: {}` across 19 declarations, including 9 theorems.
