# Row MP, lane equilibria: register (30 November 2026, finishing fix)

## What the lane proves

Games are read relationally (`dev i p q` = member `i`'s unilateral moves, `better i` = its own order).
A better-response rule rests exactly at the equilibria. A course along which some quantity rises at
every improving step, staying at most `B`, reaches an equilibrium within `B - Φ start` steps and stays
there (through the kernel's `BoundedRankChain.stabilizes_within_slack`). With no improvement cycle on
listed profiles, every course rests by step `rest.length` (through `LastChange.changes_lt`). An
equilibrium exists with no rule given under weak decidedness, and asked of all such games that is
exactly weak excluded middle. Where improvement is Bool-decided, a potential exists iff there is no
improvement cycle. Over `Nat`-enumerated profiles, bounded existence is exactly LPO. Every 2×2 `Nat`
game has a pure `PureNash` or a fully mixed one on fixed-total weights. Witnesses: restraint, stag
hunt, matching pennies, coordination, hawk-dove, rock-paper-scissors. One-dimensional Sperner is
derived from `Gluing.Cycle.telescope`.

## Module and build

- `Becoming.Equilibria`, `overlay/Becoming/Equilibria.lean`: 1507 lines, sha256 `e9693832…5dc770a`.
- 92 theorems, 131 declarations. `unclean: []`, `with_axioms: {}`, no warnings (`build-run16.log`,
  copied to `build-Equilibria.json`). No Mathlib file (the critic cut it).
- The lister was rerun after the final edit (`lister/lister-out.txt`). `TELESCOPE_TYPE_TWINS` is `[]`.
- The lane has used 17 Lean runs in all, 2 of them in this fix. The full suite and gates were
  deliberately not run.

## Fixed in this round (the second reader's new findings)

- `no_long_path`: its docstring now says that `changes_lt` counts the changes of an infinite run of
  any process, so a finite path would have to be clamped first. It also says the acyclic bound is
  reached twice.
- `Restraint.every_exact_is_takers`: reworded to say every exact potential measures the number
  taking. Two theorems push it to its end:
  - `Restraint.improves_adds_taker`: every improving move adds exactly one taker.
  - `Restraint.ordinal_not_takers`: `skewPot` = (0, 1, 5, 6) is a generalized ordinal potential, yet
    it is not `takers` plus a constant. This is checked in Lean.
- `StagHunt.rule_decides`: now reads "not by the pays alone".
- `MatchingPennies.only_mixed`: the statement now has the conjunct
  `∀ x y, ¬ PureNash matcher mismatcher (fun _ => true) (fun _ => true) x y`. No other lane cites the
  name.
- `acyclic_existence_iff_weakly`: the docstring now says it repeats the four-line `Opposed` case
  analysis rather than calling `exists_undominated_iff_weakly`.

## Owed (exact edit, owner)

**Payload status (30 November, after the folds):** item 1 was done in the joint (`OpenGamesOneShot.pennies_no_pureNash` is a case of `Equilibria.MatchingPennies.no_equilibrium`). Item 2 is done on the payload branch: `Improves`, `Equilibrium`, `byPay`, `BetterResponse` and `rests_iff_equilibrium` moved into the new `Init`-only module `Unilateral`, below `Training`, and `Training.LocalSearch.rests_iff` is their one-member case.

1. **F9, overlap with lane open-games.** Owner: the joiner of row MP's payload, whichever of the two
   lands second. In either order the edit goes in `open-games/overlay/Becoming/OpenGamesOneShot.lean`,
   because `Equilibria` imports no open-games module.
   - Add `import Becoming.Equilibria`.
   - Prove `pennies_no_pureNash` as `fun ⟨x, y, h⟩ => Equilibria.MatchingPennies.no_equilibrium.2 x y h'`.
     Here `h'` moves each inequality of `h` along the identities `(Pennies.pay a b).1 = matcher a b`
     and `(Pennies.pay a b).2 = mismatcher a b`, each `by cases a <;> cases b <;> rfl`, one point at a
     time. Use no `funext`, which needs `Quot.sound`. Keep the `par_none` route in its docstring.
   - Add the join `(oneShot …).Equil ((), ()) (oneShotClose r₁ r₂) p ↔ Equilibria.Equilibrium
     (twoDev menu₁ menu₂) (byPay (twoPay r₁ r₂)) (p.1 (), p.2 ())`, for on-menu moves. It is
     `par_decisions_equil_iff_pureNash` followed by `(Equilibria.two_equilibrium_iff_pureNash h₁ h₂).symm`.
2. **F3, `Training.LocalSearch.rests_iff` as a case.** Owner: the integrator at landing. It is a stock
   edit to `Training.lean`.
   - Move `Improves`, `Equilibrium`, `byPay`, `BetterResponse` and `rests_iff_equilibrium` into a
     module below `Training`.
   - Prove `LocalSearch.rests_iff` as `(rests_iff_equilibrium (localSearch_iff_betterResponse.mp search)).trans`,
     using the one-member unfolding and `Nat.le_of_not_lt`.
   - Then drop the "told, not derived" sentence in `localSearch_iff_betterResponse`.
3. **The kernel lemma for any `f`.** Owner: the kernel page (row KP) or the integrator. It is a stock
   edit to `Kernel/Enriched.lean`.
   - Add `strict_ascent_lower_bound_of (f : Nat → Nat) : ∀ L, (∀ k < L, f k < f (k+1)) → f 0 + L ≤ f L`.
   - Prove `BoundedRankChain.strict_ascent_lower_bound` as its case, `C.rank`.
   - Then `improvements_le` can call it directly and drop the `Settling.extend` clamp.
4. **Optional folds, this lane at landing.**
   - (a) `acyclic_existence_iff_weakly` forward. Build the one-member game on the listed menu as a
     subtype, then call `exists_undominated_iff_weakly.mp`. This saves four lines.
   - (b) `no_long_path`. State the clamped path as a `Run` of the step "stay or improve", get
     `¬ Settling.ChangesInLoop` from acyclicity, and bound it by `changes_lt`. Then the acyclic bound
     is proved once.
5. **Reading test (4).** Owner: row MP's review stage, before landing. An independent reader still has
   to read the five reworded docstrings above, the two new `Restraint` theorems, and the module
   docstring's `Restraint` line.

## Not proved here (limits, stated in the docstrings)

- Mixes are only weights of one fixed total, not all mixes.
- The uniqueness of exact potentials is shown game by game, not as a general law.
- No existence is given for `Optimum.MutualBest`.
- Not covered: Nash beyond 2×2, minimax, and Sperner beyond one dimension.
- `equilibrium_of_lpo` needs an onto `Nat` enumeration.
- `potential_of_acyclic` needs improvement decided by a Bool function. Whether a potential exists
  under weak decidedness alone is not proved.
- The Monderer–Shapley, Blume and Young credits are by content and were not checked against the papers.
