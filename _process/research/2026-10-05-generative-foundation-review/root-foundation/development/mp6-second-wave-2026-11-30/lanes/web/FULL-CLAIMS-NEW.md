# Lane web: the record at its whole claim

*AI-written, 30 November 2026. Written by the lane's reader (Opus), who did not write the Lean; the implementer checks it next. Only `record-draft.json` in this folder changed (its earlier bytes are kept at `records-work/record-draft.before-full-claims.json`); no Lean change, no build.*

Record `reach-on-a-web-of-bounded-degree-falls-geometrically-below-one-over-the-degree`. The id, dependencies, related records and declaration lists are unchanged.

## Old statement

Assume threshold one, N product steps p:q and one link up to reversal per position. Put D=p+q. In-degree ≤ Δ gives μ(first at b at n)D^n ≤ (Δp)^n D^N. For covering out-lists of length ≤ Δ and S entries listing all starts, c times reach mass summed over distinct vertices is ≤ S D^(N+1) if c+Δp=D.

## New statement

On a web of formations of any type that lists each formation's links in, each with a position of the course that keeps it, and on the courses of N independent true/false steps weighed by natural numbers p for a kept step and q for a dropped one, none assumed positive, write D = p + q and read reach from any start along kept links under the threshold-one law. A formation first arrives at distance 0 where it is a start, and at distance n + 1 where it is reached by step n + 1 and not by step n. The single-link premise is that each step names at most one link, up to reversal: two links listed on one position are the same link or one link and its reverse. (1) Under the single-link premise, if every formation has at most Δ links in, then for every start and every formation b, the mass of the courses on which b first arrives at distance n, multiplied by D^n, is at most (Δp)^n·D^N. (2) Under the single-link premise, with no in-degree bound but out-lists that hold every link in with its position, at most Δ entries in each, and a list of S entries containing every start, the mass of the courses on which some formation first arrives at distance n, multiplied by D^n, is at most S·(Δp)^n·D^N; the same bound holds for the sum of first-arrival masses at distance n over any list of formations without repetition. (3) Under the premises of (2), a list of formations without repetition and a natural number c with c + Δp = D, at every step t, c times the sum over that list of the masses of the courses on which each formation is reached by step t is at most S·D·D^N. This bounds the sum only where Δp < D; at c = 0 it says nothing. Where the list holds every formation, reach at the step equal to its length is connection by a kept chain of some finite length, which needs only that the list holds every formation, so under the premises of (3) the same bound holds for connection. Along the way, with no further premise, each first arrival at distance n has a kept chain through n + 1 distinct formations, each first arriving at its distance from the start; under the single-link premise its n positions are distinct. For k distinct positions all below N, the courses keeping all k weigh, multiplied by D^k, exactly p^k·D^N, and at most that if some positions are not below N. For any finite weighted list and any listed candidates with a test, the weighted count of passing candidates equals the sum of their passing masses. Each premise of (1) is needed: a path of two links on one position, with at most one link into each formation, and a hub with three leaves on three positions, meeting the single-link premise, each exceed the bound of (1) at Δ = 1 and p = q = 1.

## What was added, and from which Lean

- **Setting, from every theorem's binders:** formations of any type; the web as in-lists with positions; the courses of `N` steps with natural `p`, `q`, none assumed positive; any start; the threshold-one law; first arrival defined (`exactly`).
- **The single-link premise** worded as "each step names at most one link, up to reversal", with `OneLink`'s content (two links on one position are the same link or one link and its reverse). The same wording is now used in the laws, the hypotheses and the correspondence; `does_not_show` already used it.
- **(1) `target_bound`:** in-degree at most `Δ` and `OneLink`, for every start and every formation; the bound is on mass times `D^n`.
- **(2) `source_bound` with `sourceEvent_iff`, and `shell_mass_le`:** no in-degree bound, but covering out-lists of at most `Δ` entries, a start list of `S` entries (the factor), and `OneLink`; the sum form takes a repetition-free list.
- **(3) `reached_total_bound` and `connected_total_bound`:** the premises of (2), a repetition-free list, natural `c` with `c + Δp = D`, every step `t`; content only where `Δp < D`. The characterization of connection needs only a complete list; the bound needs the rest.
- **The supporting laws, with their own premises:** the chain (no premise; distinct positions under `OneLink`), the cylinder equality (distinct positions below `N`) and bound (distinct positions), the first-moment equality (no premise).
- **The walls**, with which premise of (1) each meets and which it drops, at `Δ = 1`, `p = q = 1`.

## Other fields

- **Laws:** the single-link wording in laws 2, 3, 4, 6, 8 and 9; law 2 now says the chain needs no premise on the web and holds from any start; law 6 now lists its premises for the total and that it bounds the sum only where `c > 0`.
- **Hypotheses:** the second item now says which law takes which premise, that the length of `srcs` with repeats is the factor, and which laws take none.
- **Validation scope:** rewritten to the final state: the lane's builds; the row's joint scratch builds at the payload and with the fold (43 theorems, 57 declarations, `unclean` empty, axiom reports empty); `env-audit.log`; the reads, including the final confirm of the placed file; the implementer's check of the drafts and the assembly's two readers; and that the train runs the core run and binds the proofs.
- **History:** one entry for this pass, before the draft line.

## Not changed, to flag

- **The reference's `sha256` pin is stale.** It is `0df3a5a4…fc7507`, the bytes of my first two reads. The placed file is `98926b36accb25a7172d5d25d1f526430ffc32a4566964c3b97a2f0d3bcbca62`, which differs in the header phrase and the `connected_total_bound` docstring. The rules forbid me to edit a pin; the assembly's re-pin at install must set it to the placed bytes. The implementer's `RECORDS-RETURN.md` names a third hash (`45ec6100…`), the lane copy after its docstring change and before the assembly's header phrase.
- **`next_delta`** (the non-backtracking count `Δ·(Δ−1)^(n−1)` on simple undirected webs, extending the decay range to `(Δ−1)p < p+q`) is still open after this row, so it stays.
