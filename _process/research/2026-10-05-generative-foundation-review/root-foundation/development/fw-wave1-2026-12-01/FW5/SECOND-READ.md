I read the FW5 module against its docstrings, the implementer's report, board row `_process/board/rows/FW5.md` and Candidate 1 of `tmp/frontier-2026-12-01/w-measure.md`. I also read the landed modules it builds on (`DrawnBeyond.lean`, `Admission.lean`, `Dependence.lean`, the `Diversion` witness in `Selection.lean`) and the ring lists in `check_becoming.py`. I ran no build and no test.

**Verdict.** I found nothing that must be fixed before landing. Every main theorem proves what its docstring says, the main law is not vacuous, every wall holds, and the ring direction is clean. The problems are in the telling: eight sentences to fix in the module prose, the walls, the report and the row, plus one duplicated proof.

## 1. Main theorems against their statements

- **`Web.MetOn.short_of_falls` (l.76).** The statement matches the docstring. Its proof is the landed `MetOn.breaks_of_falls` proof, with the step after `t` replaced by any later step `T`. The landed proof never used that `T = t + 1`, so this is a free generalisation. Premises are not vacuous.
- **`Flow.Balances.excess_falls_short` (l.161).** This is exactly the candidate's statement (gainless on `ds ++ rest` over `[S, S+N)`, `MetOn (fun _ => f) rest S`, `fixed`, `above`, the conjunction as conclusion).
  - The premises can all hold together: `Overfull.excess_ends_bearer` meets them at `N = 1`.
  - Quantifiers are right: some `r ∈ rest`, at the one end step `S+N`.
  - The shortfall part uses neither `dependent` nor `fixed`; those two serve only the ending. The report says so.
- **`…_inflow` (l.141), `…_past_free` (l.175).** Correct. As the docstring and report say, the stretch forms do not count what the whole loses, so at `N = 1` the law is weaker than landed `breaks_beyond_ends`. That is stated honestly.
- **`not_active_of_short` (l.110).** Correct. Its `fixed` asks for all of `rest` although only the condition found is used. That is harmless.
- **`MetOn.cap_with_needs` (l.121).** A correct identity. No proof in the module calls it; it appears only in docstrings at l.32 and l.199. (Note)
- **`Balances.active_within_cap` (l.200).** Correct. It does **not** require that `f` requires `c`: the cap bounds any `c` whose whole `[c] ++ rest` is gainless. So the report's "self-naming enters only in the cap and FitsBand corollary, where `f` also requires `c`" is true of `active_fitsBand` only. (Note)
- **`Balances.active_fitsBand` (l.218).** Correct. The cap depends on the chosen `rest c`. With `rest c = []` it degenerates to "a condition that gains nothing does not rise" (cap = `level S c`); the report notes this. No witness instantiates it. One is easy in world `R` or `W`: `rest held = [beyond]`, `rest beyond = []`. (Note)

## 2. "Case" and "reproof" claims

- **`breaks_of_falls_as_stretch` (l.99): should fix.** Its statement is word for word the landed `Web.MetOn.breaks_of_falls`. The landed theorem still carries its own proof, which `short_of_falls` (l.81–94) duplicates almost line for line. So "`breaks_of_falls` is the case `T = t+1`" (report §3) is a twin reproof, not a join. Rule 4 points to the join: at landing, put `short_of_falls` in `DrawnBeyond.lean`, make `breaks_of_falls` its one-line case, and retire both the duplicated body and the twin.
- **`dweller_is_a_case` (l.398).** Literally an instance of the new law at `N = 1`. It rederives only the ending of `Dweller.rise_ends_dweller`, not the `Broken` part; the docstring says "the ending", which is accurate. `Diversion.web` indeed has the dweller not requiring the store.
- **"The cap of `FitsBand`, and with it `FitsBand.admits`, now follow from activity" (report §3); "So `Web.FitsBand.admits` follows as well" (docstring l.216–217): should fix.**
  - `FitsBand.admits` is a projection that holds of every `FitsBand`.
  - `Admits (level (S+N)) (S+N) f` already follows from `active` and `Dependent` alone (`supported_iff_admits` is `Iff.rfl`), with no cap.
  - Corrected: "The need side is `Web.Dependent`; the cap side is `Flow.Balances.active_within_cap`." Drop the `admits` sentence.

## 3. Walls

Each wall meets its other premises and fails the one it names. But several wall theorems do not state all the premises their docstrings say hold. Those premises do hold through `drawing_gainless`, `sparing_gainless` and `fixed`, but the reader has to assemble them. **Should fix:** add them to each conjunction, so each wall is one checkable statement.

| Wall | Missing from the statement |
|---|---|
| `unread_stays` (l.446) | gainless, `fixed`, the shortfall (docstring claims "the whole gaining nothing … the need as it was … all hold, the bearer is short of its need") |
| `weakened_stays` (l.464) | gainless, and the failure of `fixed` itself (`¬ need 0 ≤ need 1`, i.e. 2 ≤ 1) |
| `spared_stays` (l.490) | `fixed` |
| `at_cap_stays` (l.433) | gainless, `fixed` |

- **"This one witness carries three walls" (report §4) and the row's "maps where it fails (inflow, free stock, needs elsewhere)": should fix.**
  - "Needs elsewhere" is not a premise of any theorem here.
  - If the draw comes from a condition outside `rest`, then either `ds ++ rest` is not gainless (the inflow wall), or that condition sits in `rest` without a need (and `MetOn` fails).
  - In Lean, `spared_stays` is one wall (gainlessness) plus two exactness checks (the inflow cap and the free-stock cap, each reached with equality).
  - Corrected: "one witness: the gainless premise binds, and the inflow and free-stock caps are both reached exactly; drawing from what the bearer does not need is, seen from its whole, inflow."
- **"the cap rises by exactly that much" (module Reading, l.52): should fix.** The theorems give a threshold of start + slack + inflow (or + free stock). Only one witness shows it attained. Corrected: "the derived cap rises by that much, and in `spared_stays` it is reached."

## 4. Overstatements

- **Module l.35, "The excess at `c` is the bearer's shortfall beyond." Should fix, strongly.** This is the same "is" that the implementer's own report §6 flags as overstated in the candidate, and it stands in the module's main claims. Corrected: "An excess at `c` above this cap brings some condition beyond below the bearer's need." Line 49 ("过 at `c` is 不及 beyond") sits under "Reading (the AI's)", but should still read "brings" or "goes with", not "is".
- **"Ends the bearer itself" (header l.36–37, docstring l.382–386, report "the case where the bearer itself ends"): should fix.**
  - `Overfull` is `Diversion` with the names changed: mover/taker, bearer/dweller, held/store, beyond/source.
  - It has the same flow, the same activity read off need 2 at the source/beyond, and one extra requirement: the bearer requires `held` at **need 0**.
  - A requirement at need 0 is met at every level and plays no part in any proof. So in Lean the "self" case differs from the "other" case only by an idle label, and the main law cannot tell them apart.
  - Suggested fix: give `held` a positive need (e.g. `held` 1 → 2 at need 1, `beyond` 2 → 1 at need 2), so both sides of the band are live at `c`. Optionally let the bearer do the drawing itself, so "its own going past" is its own take.
  - Also reword "what a bearer holds more of" (l.47): "holds" is only "requires" here.
- **Row FW5, "It turns `DrawnBeyond`'s `rise_bounded_by_beyond` and `breaks_beyond_ends` … on the bearer itself": should fix.** `breaks_beyond_ends` is not used (the report says so), and the main law does not involve the bearer requiring the family. Corrected: "It joins `DrawnBeyond`'s `rise_bounded_by_beyond` to a shortfall and an ending, with one bearer named on the whole beyond."
- **Row FW5, Kural's axle among the "Sayings it would place": should fix.** The module (l.57–58) says a cap from a structural cost, an axle's strength, "is not this law", and Candidate 1b was not attempted. Drop the axle, or mark it as awaiting 1b.
- **Row FW5, "`Web.FitsBand`, now a definition from which nothing follows": should fix (minor).** `FitsBand.admits` and `fitsBand_iff_within_margins_at` (Admission l.671) follow from it. Corrected, as the candidate had it: "a definition under which nothing followed from standing above the cap."
- **Report §5, "The module uses no `rw`, so no generated constants can enter": note.** Its `match` expressions do generate auxiliary constants. They are axiom-free in practice, but the coordinator's full checker audit, not this sentence, is the evidence. (Scratch builds are known to miss generated-constant axioms.)
- **Report §6 is accurate** in its corrections of the candidate: disjointness unused, self-naming absent from the main law, `fixed` and `Dependent` needed only for the ending, the cap relative to `S`.

## 5. Ring direction

Clean. The module imports `Becoming.DrawnBeyond` and `Becoming.Admission`. Neither is in `INSTANCES` or `APPLICATIONS` (`check_becoming.py` l.140–141). I also computed the transitive import closure (42 modules): it contains no module from either list.

## 6. Simpler statements or joins missed (optional)

- **The quantitative form that would earn the "is" (note).**

  ```
  W.stock ds (S+N) + W.stock rest (S+N) ≤ W.stock ds S + W.slack (fun _ => f) rest S + total rest (fun r => W.need S f r)
  ```

  This is `rise_bounded_by_beyond` plus `MetOn.stock_eq`, a few lines. It says the excess over the cap is at most the total shortfall beyond: 过 measured against 不及. It would also give the uncalled `cap_with_needs` its use. The report lists this as "argued, not stated".
- **Join `short_of_falls` into `DrawnBeyond`** (see §2). This is the one real redundancy.
- **A stretch "unsettles" form, like `breaks_beyond_unsettles` (note).** The bearer ends, or its need weakens, or the dependence dissolves. It would hold `weakened_stays`'s lesson as a theorem rather than a wall.
- **Instances (note).** No witness instantiates `active_fitsBand`, `…_inflow` or `…_past_free`; `spared_stays` checks the two caps' exactness only in prose. `ExcessElsewhere.first` duplicates `Diversion.first` (Selection.lean l.798).

**On size, plainly.** The new Lean is a free generalisation (`short_of_falls`), two- and three-line compositions with landed bounds, and the `FitsBand` corollary. That is a sound join, and it makes the cap a consequence under stated premises. The prose should not present it as more than that.