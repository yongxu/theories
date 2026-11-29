# Row AU: alike off the closure of a difference, one law

*29 November 2026, the session "Theorem management strategy". Claimed on main at `1307c12b3` before any edit. Overlay in this folder; built against main with `scratch_build.py` (`logs/b4.log`): the new module and the four edited ones compile, every axiom report empty, no warning. Three builds before it failed on names not yet qualified (`logs/b2.log`, `b3.log`), fixed in the files. Not landed: the core run, `proof_uses.py`, registration, records and render wait until the joint KJ/RA run is on main.*

## What was built

**`Becoming.LevelsRelated`**, a new core module importing `Becoming.Flow`, imported by `Testing` (one added import line; `Response`, `Runaway` and through them the other three reach it):

- `related_until`, on processes: two runs stay related up to a horizon where each pair of steps keeps the relation (which may depend on the step) and the moves at each step are related wherever the runs have been related so far.
- `Flow.levels_related_until`, its case on flows: two flows balancing on a set of conditions that may shrink with time keep their levels related on that set, where the exchanges on it agree wherever the levels have been related so far; for any relation that adding the same amounts keeps (`Flow.KeptByExchange`; equality is `Flow.keptByExchange_eq`).

**The four cases**, each with its statement and every other declaration of its module unchanged (checked by script: same names, same statement text) and the module's theorem count equal to the receipt's:

| Theorem | The set of conditions | The relation | Body lines before → after |
|---|---|---|---|
| `Testing.Flow.alike_within_closed` | what couples into a member of a region closed under coupling | equality | 39 → 26 |
| `TimedResponse.levels_alike_before` | what a source has not spread to by the step, up to a deadline | equality | 44 → 29 |
| `Observation.apart_only_downstream` | what is not downstream of one condition by the readings formed so far | equality | 40 → 23 |
| `Thresholds.held_while` | every condition, up to a horizon | alike off one condition, a fixed offset at it | 35 → 21 |

## The count

- In the four modules: 131 lines removed, 73 added, net −58.
- The new module: 66 lines of code and 49 of documentation.
- So the lines do not fall: net +8 lines of code. What changes is that the four results now have one reason. The four separate inductions on time are gone, each with its cancellation step; in each module what remains is the part that is its own, why the exchanges agree on its set: the closure under coupling, the spread of a source, the readings downstream, the law giving alike.

## What it shows

- `held_while` fits only because the law takes any relation kept by adding the same amounts. With equality only, it would have stayed a separate proof; the fit check of the same evening had marked it as having "a different conclusion".
- The process law needed a step-dependent relation and a horizon, which the fit check's version did not have: `levels_alike_before` holds only up to a deadline, on a set that shrinks as the source spreads.
- Not tried: whether `GoAlike.runs_agree` and `Unfolding.exchange_runs_agree`, which ask for the same moves in both runs, are cases of `related_until`.

## To land

After the joint KJ/RA run is on main: rebuild the overlay against that main; register the module (root import, the checker's CORE list, the README row, `regions.json`, the architecture manifest's counts: the joint batch registers 462 core modules, so 463 with this one, per row RA); core run; `proof_uses.py`; a record for the law, and repointing the four records whose laws now call it; render; gate.

Checked by row RA against the joint branch at `dc246eac5` (a name check, not a statement diff): none of the four files is edited there, and the eight names they use (`total_congr_on`, `add_right_cancel`, `exchange_agrees_within`, `same_step`, `raise_step`, `totals_alike_of_each`, `before_mono`, `coupling_of_levels`) are each still declared in as many core files as on main. Row KJ's renames of its second round are `master_spine_multiscale_transfer`, the Kramers names, the module `DiscreteMetastability` and the `GenuineConcern`/`ScaleConcern` `*Law` predicates, none of them used here.
