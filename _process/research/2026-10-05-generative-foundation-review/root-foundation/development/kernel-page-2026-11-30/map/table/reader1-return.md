# reader1: return

**Placed:** 778 of 778 kinds, each card id from the sheet exactly once in `reader1.tsv` (checked by script; `P8-052b` kept as written). **Opened in full:** 0 cards. Every kind was placed from its one sheet line. Sure: 124 at `2`, 482 at `1`, 172 at `0`. The counts below are by kind, not weighted by members.

## Count by row

| row | kinds |
|---|---|
| other | 291 |
| nolaw | 99 |
| judge | 80 |
| drawdown | 52 |
| alike | 46 |
| balance | 42 |
| descent | 38 |
| count | 37 |
| reach | 29 |
| kept | 24 |
| late | 19 |
| lock | 10 |
| firewall | 7 |
| diagonal | 4 |

That puts 388 kinds in a named row. Of those, 197 are in a putting-together column.

## Count by column

| column | kinds |
|---|---|
| run | 243 |
| one | 224 |
| parts | 138 |
| scale | 65 |
| rule | 57 |
| open | 28 |
| clock | 23 |

**Verdicts:** holds 300, iff 225, needs 99, na 99, fails 44, base 11.

## The most frequent `other` laws (97 distinct names)

| law | kinds |
|---|---|
| comparison of courses (retaining, widening) | 27 |
| bisimulation and coarsest quotient | 12 |
| constructive principle calibration | 12 |
| quantitative gap propagation bound | 9 |
| continuation condition characterization | 9 |
| causal growth stems and precedence | 9 |
| grounding of living significance | 6 |
| premises invariant under re-timing | 6 |

Ninth and tenth place is a six-way tie at 5 kinds each:
- selection raises favoured share
- topology of finite-stretch verification
- value of holding for a reading
- keeping widening of the possible
- invariance under re-identification
- symmetry preserved along runs and scores

Close behind, at 4 kinds each: multilevel selection decomposition, optima of rising orders draw beyond, transmission bound along descent.

## Rows and columns that were unclear or overlapping

**`judge` / `firewall` / `alike`.** All three say something like "what is not read cannot decide".
- P1-016 ("what a record does not read it cannot fix") and P2-031 ("a selection through the data leaves an unread input free") both have the firewall's shape: a law that does not read x cannot settle x. I put them in `judge` because x is an input, not a valuation parameter. A reader who takes the firewall row literally would put them in `firewall`.
- P1-034 and P5-019 (a selection through a reading or summary selects alike what is alike in it) can go in `judge` or `alike`. I split them: by the summary is `judge`; by couplings is `alike`.

**`judge`'s second clause** ("a law carried through a projection exactly where the fibres agree") overlaps the `bisimulation` laws I left in `other`.
- P1-021 (the coarsest description is the same future): a coarsest quotient, or a law carried through a map?
- P7-085 (going alike is constancy; lumping read on models): I put it in `judge`, and its neighbour P7-075 in `other`.

**`drawdown` / `late`.**
- P4-009 (a level falls to nothing exactly when below the point of no return H+y): its conclusion is drawdown, but the row `late` is named by "point of no return".
- P3-027 (a course drawn above its renewal falls below every need; below the point of no return it falls one a step): same split.

**`descent` / `drawdown` / `balance`.**
- P3-016 and P3-017 (recurring uptake needs recurring replenishment) are descent applied to a balanced stock, and could go under any of the three.
- P4-017 (storage plus everything drawn is at most the start) is balance as an inequality, or descent.

**`kept` / `reach`.**
- P2-014 (a reading kept along every reach iff closed; keeping a task) has both the reach and the kept clause.
- P1-005 (the largest region closed under a relation inside a requirement) is the greatest kept region, but is stated as a closure.

**`lock` / `late`.**
- P4-048 and P4-053 (the loss read in time turns the lock, or holds it) are about the lock's behaviour, but the verdict turns on a deadline. I put them in `late`.

**Column `parts` / `open`.**
- P1-035 (what lies beyond the closure under affecting shows nowhere within it): a withheld part beside the others, or what lies beyond a region?
- P3-022 (a finite family taken from without end draws from beyond): enclosure versus parts.

**Column `scale` / `clock`.**
- P1-028 and P1-029 (blocks and recipes translate into the finer frame): blocks of steps are `clock`, but the conclusion is about a fine and a coarse frame.

**Column `one` / `run`.** Many laws hold of a single step but are proved by induction, or the other way round. Examples: P7-020 (same steps iff same traces) and P2-013 (the least region closed under a step).

## What in the design may make the test easier or harder to pass than it should be

**Harder:**
- Whole strata have no row. These are:
  - the comparison and ethics laws (comparison of courses, the continuation condition, living significance, lexical priority, scores);
  - selection and evolution (Price, multilevel selection, drift, mutation-selection balance);
  - optimization and games (rising optima, drawer races, Nash);
  - bisimulation and process-equivalence laws;
  - order and trace theory (reorderings, causal growth).
  These alone take most of the 291 `other` kinds.
- `nolaw` is large (99), because the sheet carries many definition, library and periphery-bundle kinds.
- Some recurring kinds are constructive calibrations (a law for all instances iff EM/LPO). No row takes them, though they are laws about laws.

**Easier:**
- Several rows are broad. `judge` has two clauses (reading through a summary, and a law carried through a projection), so it absorbs identification, learning and lumpability. `alike` absorbs reach-in-time and sensitivity results.
- Witness bundles are placed in the row of the law they witness. That raises the named-row counts with `needs`/`fails` cells that contain no composed law.
- `parts` is broad: product, pool, network, coupling, joint plan, groups. Almost any web result can be read as parts to whole.

**Ambiguous:**
- The `one` / `run` boundary is soft, and `run` is reported apart. Where a reader draws that line moves kinds into or out of the putting-together share without changing any placement of row.
- Merged mixed kinds (for example P1-067, P2-060, P4-087) carry several laws on one line. One row for each is somewhat arbitrary. My placements of these are mostly sure `0`.
