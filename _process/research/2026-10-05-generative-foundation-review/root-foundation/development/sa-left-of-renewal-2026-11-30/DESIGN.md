# Row SA design: success that spends what sustains it alternates, or rests where demand meets renewal

Written 30 November 2026 before any proof. Searches: `search.py`, `search_unified.py`,
`search_carried*.py`, `search_settles*.py`, `search_drops.py` in this folder; each checks the premises
of the statement it tests by program.

## What was read

- `Becoming/Reversal.lean` whole and record `when-success-spends-its-reserve.json` whole. `funded_turn`
  derives the rise of take and the emptying of the reserve, with success adding what it takes
  (`s (t+1) = s t + a t`). The return (`cycle`) comes from release, refill and restart rules taken as
  the model's `refill`. No scalar step there reverses order; no order reversal is derived.
- `Becoming/RunTurns.lean` whole and record `where-a-run-turns.json` whole. `reversing_period_two`
  assumes `anti : ∀ a b, a ≤ b → b ≤ hi → g b ≤ g a` and `keeps : ∀ y, y ≤ hi → g y ≤ hi`, and calls
  `orbit_twice`, `step_after_twice` and `BandRest.rests_on_band`. Its record's does_not_show: "That a
  run turns: a step sending every level to one level reverses the order and holds there." `ThreeCycle`
  is period three on a step that neither keeps nor reverses.
- `Reserve.lean` (header: a reserve as `Web.Carries`, lagged ending), `LockedReserve.lean` (header: a
  locked selection draining a hidden reserve, `RegimeMargin.Coupled.Indexed.step`), `RegimeMargin.lean`
  (`step g H x = (x - H) + g (x - H)`: a standing draw `H`, not one rising with the level;
  `Adjusted.step` carries recent giving, not a reserve), headers of `TurningInTime`,
  `EndogenousTurning`, `Regulation`, `TwoCycles`, `PerfectInTurn`. `LEAN-INDEX.md` has no line on
  "antitone", "period two", "overcompensat", "alternat" beyond `Alternatives`. Not found in what was
  read: a step whose order reversal is derived from a demand rising with the level against a renewal
  that does not, and a run that moves, reaches the top of its band and rests there.

## The model (whole numbers)

- `d : Nat → Nat` demand at a level; `R : Nat → Nat` renewal at a level.
- `Rises d := ∀ a b, a ≤ b → d a ≤ d b` (demand rises with the level, weakly).
- `Renews R := ∀ a b, a ≤ b → R b ≤ R a` (renewal is no larger at a higher level: it refills more,
  or as much, while the level is low).
- `spend R d x := R x - d x` (natural subtraction): the level after a step is what this level's demand
  leaves of the renewal this level gets. Nothing is carried to the next step but the level.
- `Rest R d p := spend R d p = p`.
- The same model with a carried reserve (`carry R d C (x, r) = (left, min left C)`,
  `left = r + R x - d x`): what is left is the next level, and up to `C` of it is kept as reserve. With
  `C = 0` its level is the run of `spend` (`carry_zero`).
- The other reading of the level, Reversal's (success adds what it takes): `fund R d hi x =
  min (x + min (d x) (R x)) hi`.

## Statements (Lean, module `Becoming.SpendingAlternates`)

1. **The reversal, derived.** `reverses (rises : Rises d) (renews : Renews R) : ∀ a b, a ≤ b →
   spend R d b ≤ spend R d a`; and `within (renews : Renews R) (y) : spend R d y ≤ R 0` (the band is
   derived too: no `keeps` premise). Calls `Naturals.sub_antitone`, `Nat.sub_le_sub_right`.
   Premises: `Rises d`, `Renews R`, and the model's reading itself (next level = what is left).
2. **`orbit_twice` applied.** `period_two (rises) (renews) {x} (high : x ≤ R 0) : ∀ n, R 0 + R 0 ≤ n →
   orbit (spend R d) x (n+1+1) = orbit (spend R d) x n` is a call of
   `RunTurns.reversing_period_two` (which is where `orbit_twice` and `step_after_twice` are used: the
   call is of the theorem that applies them, so nothing of them is re-proved). `period_two_any`: from
   any start, the same from step `R 0 + R 0 + 1` (via `Law.orbit_shift`).
3. **The dichotomy.**
   - `rest_iff p : Rest R d p ↔ d p + p = R p ∨ (p = 0 ∧ R p ≤ d p)`: a rest is exactly a level whose
     demand plus itself is its renewal, or the zero of collapse where demand takes all renewal.
   - `rest_unique (rises) (renews) : Rest R d p → Rest R d q → p = q`.
   - `rests_or_alternates (rises) (renews) (high : x ≤ R 0)`: with `N = R 0 + R 0`, either the level at
     `N` is a rest and the run stays there (`∀ k, orbit (N+k) = orbit N`), or for every `k`
     `orbit (N+k+1) ≠ orbit (N+k)` and `orbit (N+k+2) = orbit (N+k)`: alternation without end.
   - `straddles (rises) (renews) : Rest R d p → spend a = b → spend b = a → a < b → a < p ∧ p < b`:
     an alternation runs between a level below the rest and one above it.
   - **The condition that separates the cases, for a fixed renewal.** `reached_only_from` (strictly
     rising demand, constant renewal `c`, positive rest `p`): a run that is ever at `p` started at `p`.
     `never_settles`: then from every start up to `c` other than `p` the run alternates without end.
     A falling renewal (or a demand flat somewhere) is what lets a run turn and then settle:
     witness `Settles` (renewal 3 at nothing and 2 above, demand `x - 2`: run 0, 3, 1, 2, 2, ...).
4. **The walls, as named witnesses.**
   - `Climb` (row WD's): `fund (fun _ => 2) Nat.succ 3` from 0: 0, 1, 3, 3, ...; demand strictly
     rises, renewal constant (both premises of 1 hold), the take is drawn from the renewal, but the
     level adds what it takes. It moves, reaches 3 (the top of its band) at step 2, rests there
     for ever, never falls, and its step does not reverse the order (`fund 0 = 1 < fund 1 = 3`).
   - `Carried`: `carry R d 1` with `R x = 1 - (x - 1)`, `d x = x - 1`, from `(0, 0)`: (1,1), (2,1),
     (0,0): period three, levels 0, 1, 2. Both premises of 1 hold; one unit carried breaks the
     dichotomy.
   - `Swing`: constant renewal 4, demand `x`: from 1 the run is 1, 3, 1, ...; the rest 2 is never
     reached (a case of `never_settles`).

## Attack on the design

- *The reversal assumed under another name?* The premise carrying it is the reading: the next level is
  what this level's demand leaves of the renewal. It is a statement about one step (later success is
  funded by what remains), not about order; the order reversal follows from it with `Rises d` and
  `Renews R` by `sub_antitone`. Dropping the reading (`fund`: success adds what it takes) keeps both
  other premises and the run climbs and holds (`Climb`). So the reading is needed and is the carrier;
  `Rises`/`Renews` alone do not give it. Honestly: the mathematics is elementary (a monotone demand
  subtracted from a non-rising renewal is antitone); what is new to the stock is that the scalar
  step is derived from a demand/renewal coupling and that its rest, its straddle and its
  non-settling under fixed renewal are stated.
- *Weakest premise of 1, dropped:* `Rises d` dropped (constant renewal 2, demand (0,2,1,0,0,...)) gives
  period three (0, 2, 1); `Renews R` dropped (renewal (1,2,0,...), demand 0) gives period three
  (0, 1, 2) (`search_drops.py`). Both are of the kind of the stock's `RunTurns.ThreeCycle`; not built
  again.
- *Longer periods under the same premises?* Not for `spend` (68 796 regime-start pairs on levels to 4:
  all antitone, all period ≤ 2 from `2 R 0`, rest unique, alternation straddles the rest). Yes as soon
  as a reserve is carried (periods 3 to 7 found; `Carried` is period three). Reversal's `cycle`
  (period `n + M`) is the stock's carried case with release and restart. So the theorem's separating
  condition is: nothing carried beyond the level.
- *Settling monotonically under the same premises?* A non-constant run of an order-reversing step
  cannot move one way twice: a rise is followed by no rise. It can turn and then settle (`Settles`);
  with fixed renewal and strictly rising demand it cannot (`never_settles`).
- *`x ≤ R 0` dropped:* every level is within `R 0` after one step (`within`), so `period_two_any` holds
  from any start one step later.
- *Shorter or sharper than the two halves side by side?* Read side by side, `funded_turn` and
  `reversing_period_two` say nothing on a demand/renewal coupling's rest, which level it is, that an
  alternation straddles it, or when a run never settles; `RunTurns`' `anti` and `keeps` become
  derived here. The verdict is left to the reader below.

## Built (30 November 2026, 22:55 WIB)

`overlay/Becoming/SpendingAlternates.lean`, imports `Becoming.RunTurns` only. Scratch build against
main `9140dc0710` (the modules read are unchanged since `8716121759`; the two records changed only in
a receipt hash): `"unclean": []`, 29 theorems, 42 declarations, `"with_axioms": {}`.

Changes from the design: `Swing.swings` calls `reached_only_from` (the run from one is never at two)
rather than restating `never_settles`; the two `where` helpers (`Settles.turns_then_rests.stays`,
`Climb.holds.top`) are the rests of the witnesses. Nothing else in the design fell.

## Round 2 (30 November 2026, after an independent read and the coordinator's points A to D)

Round 1's file stays at `overlay/Becoming/SpendingAlternates.lean`. The new module is
`overlay/Becoming/LeftOfRenewal.lean` (`Becoming.LeftOfRenewal`; imports `Becoming.RunTurns`,
`Becoming.ReflexivePrediction`).

What changed in the reading. Round 1 told the order reversal as "derived from the coupling". It is
the form of the step restated: a non-decreasing demand subtracted from a non-increasing renewal
reverses the order. The module now says that `RunTurns`' two premises are met by this form of step,
and that this is elementary. The model has no reserve: the next level is what the level's demand
leaves of the renewal at that level.

The one real law, pushed to its end (finding 6 of the reader, checked): with demand rising strictly
and renewal not rising, `left` is injective onto positive values (`left_injective_pos`; the reader's
argument holds, with `d z < R z` read off positivity), so a run at a positive rest started there
(`reached_only_from`, now for every non-rising renewal), and `collapses_or_never_settles`: either
`R 0 ≤ d 0` and every run is at zero after one step, or every start that is not a rest moves at every
step for ever, with period two from `2 R 0` for starts up to `R 0`. No premise that a rest exists
(`NoRest`).

Which model gave which periods (programs in this folder; premises checked by program):

| model | next level | carried | periods found | search |
|---|---|---|---|---|
| `left` | `R x - d x` | nothing | 1 and 2 only (68 796 regime-start pairs) | `search.py`, `search_unified.py` (C = 0) |
| `withMemory` (round 1 `carry`) | what is left | up to C of what is left, counted again | 3 to 5 for C ≥ 1 | `search_unified.py` |
| `conserve` (the row's two-stock model) | the take | the reserve, conserved (or capped at C) | 3 to 5 uncapped and C ≥ 1; 3 at C = 0 | `search_conserved.py`, `search_carried*.py` (3 to 7 over table-valued R, d) |

`conserve` does not reduce to `left`: with the reserve held at nothing (cap 0) its level step is
`min (d x) (R x)`, which already has period three for `d = succ`, `R = 2 (2 - x)` (search; not built).
The Lean witness `ConservedPeriodThree` is uncapped and balances exactly (`conserve_balances`); its
cap-0 analogue (`min (x + x) (4 - x)`) rests at two from one, so its period three uses the reserve.

The climbing wall now gets its top from the dynamics (renewal `3 - x` is exhausted at three); no clamp.
`Nat.min_zero` has `propext` in its axiom report (checked by a build); `min_nothing` replaces it.

## Round 3 (30 November 2026, after the reader's re-read of round 2)

Round 2's file is kept at `round2/LeftOfRenewal.lean` (outside the overlay, as the new file has the
same module name). Changes, no new Lean:

- `withMemory`, `memory_zero`, `MemoryPeriodThree` retired: the weaker of two period-three walls;
  `min_nothing` went with them (nothing else used it). The header keeps one sentence: a one-step
  memory of what is left also gives period three (searched, not built).
- `conserve` is "a two-stock model, conserving, with the level the take", not the row's model:
  `Reversal`'s level is accumulated success. The unbuilt example `min (d x) (R x)`, `d = succ`,
  `R = 4, 2, 0`, checked by script: from 0 the run is 0, 1, 2, 0, 1, 2, ... (period three).
- "never damps" became "an alternation that never comes to rest". The amplitude example in "What is
  not shown" checked by script: `R = 6 - x`, `d = x`, from 1: 1, 4, 0, 6, 0, 6, ...
- `alternation_on_band` told as agreement on a band both keep; the Boolean negation line marked as a
  reading; `TurnsThenRests.renewal` docstring and header citations corrected; "What is not shown"
  extended (the accumulating model untested; the witness does not separate reserve from take reading;
  `ClimbsToExhaustion` depends on renewal being nothing at the top; Plato and Ibn Khaldūn outside; the
  flatness condition proved only in the witness and, by the strict case, in one direction).

Build: `"unclean": []`, 41 theorems, 56 declarations, `"with_axioms": {}`.
