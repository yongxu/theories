# Read 3: the third part of THE-LADDER.md against lanes F, G, H

Independent read, 29 November 2026. Statements read in the Lean source; nothing was run.

1. **"at a coarse enough step what persists is what returns"** (opening answer; also the heading of H, "At a coarse enough step, what persists is what returns").
   Theorem: `inCore_iff_returns`. Statement: for `IdempotentScale T k` (`1 ≤ k` and `coarser T k ∘ coarser T k = coarser T k`), `InCore T k x ↔ Law.Returns T x`.
   Idempotent scales are not "every large enough `k`". For the three-cycle, `k = 3` is an idempotent scale (`cycle3_core`), but at `k = 4` the 4-fold step is `T`, `T ∘ T ≠ T`, the core at 4 is empty, and every configuration returns. So "coarse enough" read as "large enough" is false, with a witness in the lane's own file.
   Verdict: **wrong** (as naturally read). Smallest rewording: "at an idempotent scale (a `k` whose `k`-fold step, taken twice, lands where it lands once), what that step fixes is what returns".

2. **"In a closed finite system, what persists through every coarser step is what returns"** (Reading block).
   It is marked as a reading, but its mathematical core is checkable, and it is false. A configuration fixed by the `k`-fold step for every `k ≥ 1` is fixed by `T` itself (take `k = 1`), so it is a fixed point, not every returning configuration. In the three-cycle all three return and none is fixed by the 1-fold step. The theorem is about one idempotent scale.
   Verdict: **wrong** (inside the reading). Rewording: "In a closed finite system, what the step at an idempotent scale keeps is what returns".

3. **"One sum of squares is behind the first two: the expected squared change of a reading over one step, which is what the square of a reading conserved on average gains."**
   Theorems: `commutator_sum_sq` (F) and `avg_sq_of_conserved` / `gap` (G). No theorem links them. G imports only Mathlib, redefines `avg`, `Stochastic`, `gambler` and `position` on its own, and never mentions Kraus operators. F's `conserved_and_square_iff_by_kraus` goes through `fixed_and_sq_iff_commute_of_hermitian` and `diagonal_commute_single_iff`, not through G's `gap`. No theorem says that `commutator_sum_sq` at `classicalChannel` is `diagonal (gap P f)`.
   Verdict: **unmarked reading** (an unproved join presented as fact). Rewording: "*Reading.* One sum of squares seems to be behind the first two … ; no theorem yet shows that F's commutator sum at the classical channel is G's gap." Also add that to "Still open".

4. **"So commuting gives both covariance and conservation on average, and neither of those gives commuting; they are not three notions in a line."**
   Theorems: `covariant_of_commute`, `fixed_and_square_iff_commute` (→ fixed), `ampDamp_covariant_not_commuting`, `wall_fixed_not_square`. The first clause is right. "Not three notions in a line" also needs conservation on average not to give covariance. `ampDamp` refutes only covariance ⇒ conservation. No theorem shows a channel that fixes `A` and is not covariant under `X ↦ A X Aᴴ`; `wallChannel` is not checked for covariance under `A3`.
   Verdict: **overstated**. Rewording: "… and neither of those gives commuting, and covariance does not give conservation (amplitude damping). Whether conservation on average gives covariance is not stated." Add the missing witness to "Still open".

5. **"Lane H … like rung 5 it needs a finite list of configurations for its idempotent scale"** ("What is weak"; line 133's "an idempotent scale needs a finite list of configurations" says the same of rung 5).
   Theorem: `idempotent_scale_of_list` (a list gives a scale). Every H theorem takes `IdempotentScale T k`, or only `1 ≤ k`, as a premise. A finite list is sufficient, not needed. A constant map on any type has idempotent scale 1, for example, and `merge3_core` uses scale 1 with no list.
   Verdict: **wrong** (it understates the result's reach). Rewording: "Lane H assumes an idempotent scale, which a finite list of configurations supplies (`idempotent_scale_of_list`); no other source of one is given."

6. **"Where every state reaches an absorbing state by positive-probability steps, a reading conserved on average is fixed by its values at the absorbing states (`eq_zero_of_absorbing`, `eq_of_agree_absorbing`)."**
   This follows "For every matrix whose rows sum to one" in the same paragraph. Both theorems take `Stochastic P` (nonnegative entries and rows summing to one) on a finite `ι`. Nonnegativity is used in `succ_eq_of_max`. As written, the sentence inherits only the row-sum premise.
   Verdict: **overstated** (dropped premise). Rewording: "For a finite transition matrix (nonnegative entries, rows summing to one) in which every state reaches …".

7. **"The second part's finite-chain statement is now proved as the commutative case, by proof term (`conserved_and_square_iff_by_kraus`)."**
   The new theorem has exactly the statement of `SymmetryLadderD.conserved_and_square_iff` (same `Stochastic`, `avg`; I checked) and really calls `fixed_and_sq_iff_commute_of_hermitian`. It is a second theorem, though. `conserved_and_square_iff` in `MarkovConserved.lean` keeps its own direct proof by `spread_eq_zero`, and nothing makes it a call of the quantum law. "Is now proved" reads as if the old proof were replaced, the way `kept_unseen_kept` was.
   Verdict: **overstated** (slightly). Rewording: "The second part's finite-chain statement is proved again, as the commutative case, by a proof term that calls the quantum law (`conserved_and_square_iff_by_kraus`); the original keeps its direct proof."

8. **"Each step spends the spread by exactly its square gap"** (heading of G) and **"a chain spends its spread by exactly its square gap"** (opening).
   Theorem: `avg_spread`. It holds only for `f` with `P f = f`, and `m`, `M` are arbitrary constants. The opening drops the conservation premise. The substance: `avg_spread` is `avg_sq_of_conserved` (`P f² = f² + gap`, the one-step Doob identity) with the affine terms `(M + m) f - M m` added. The constants do no work, and `V` is a "spread" (nonnegative) only where `m ≤ f ≤ M`, which `avg_spread` does not assume. The identity is true and the hypotheses are met non-trivially (`gambler_witness`), but its content is `avg_sq_of_conserved`.
   Verdict: **overstated** (opening, dropped premise) plus **missing weakness**. Rewording, opening: "for a chain, a reading conserved on average spends its spread by exactly its square gap". Add to "What is weak": "`avg_spread` is the one-step identity `P f² = f² + gap` with constants added; it is algebra, and `V` is nonnegative only under `m ≤ f ≤ M`, which only `telescope_le` assumes."

9. **"The powers of `T` on the core are an invertible `MapFamily`, so reach among core configurations returns (`coreFamily_invertible`, `core_reach_returns`)."**
   The statement is right. The substance is thin and not listed as weak. `coreFamily_invertible` is "`k` steps are the identity on the core" (`coreLaw_period`, which is the definition of `InCore`) plus `n + j n = k n`. `core_reach_returns` follows from the same period directly. No law beyond `k`-periodicity is used, and the core law's `Lossless` is not used for invertibility. The contentful theorem of lane H is `inCore_iff_returns`. Its other half, returning ⇒ in the core, uses idempotence. It also shows that the core does not depend on which idempotent scale is chosen, which the page does not say. `core_erased_eq` and `core_step_injective` need only `1 ≤ k`, not idempotence.
   Verdict: **missing weakness**. Add to "What is weak": "`coreFamily_invertible` is the core's `k`-periodicity restated as a `MapFamily`; the content of lane H is `inCore_iff_returns`."

10. **"so they say which lock a run ends in"** (Reading block).
    It is marked as a reading, but it relies on something not proved and not listed: that a run of the chain ends in an absorbing state, that is, absorption with probability one. Lane G proves only that conserved readings are fixed by their absorbing values (deterministic, on readings), not anything about runs.
    Verdict: **missing weakness** ("Still open"). Add: "That a run is absorbed (with probability one) is not stated; the lock reading rests on it."

11. **Lane G duplicates definitions** (not on the page).
    `OpennessStorage.lean` redefines `avg`, `Stochastic`, `gambler` and `position` ("copied from `MarkovConserved.lean`") instead of importing them, so G's theorems and the second part's `conserved_and_square_iff` concern distinct `Stochastic` structures with no link. This is a Rule 4 duplication, and it is why item 3 cannot be a proof term as the files stand.
    Verdict: **missing weakness**. Add to "What is weak" or "What waits": "Lane G restates `avg`, `Stochastic` and the three-state chain of `MarkovConserved` instead of importing them; joining must unify them."

12. **"For open quantum systems, commuting is what conservation with its square means."** (heading of F)
    Theorem: `fixed_and_square_iff_commute`, for one finite-dimensional trace-preserving Kraus family `KrausChannel ι n n` and commuting with its listed operators. "Open quantum systems" names the subject the theorem is read as covering, and the heading carries no mark.
    Verdict: **overstated** (mild). Rewording: "For a trace-preserving Kraus channel, commuting with every Kraus operator is what a reading fixed with its square means."

Sentences in the checked scope found right: 27. They include all of F's statements of `fixed_and_square_iff_commute` (every matrix, `AᴴA`, no invariant state), `covariant_of_phase`/`covariant_of_commute`, both walls, G's `telescope`/`telescope_le`/`swap_wall` and its "not proved" line, H's `core_erased_eq`, `reaches_returning_of_list`, `orbit_unlisted_of_never_returns` (checked: it is `unlisted_of_new` of `new_of_never_returns`), `merge3_b_not_returns`, "no choice or double negation" (with `with_axioms: {}` as reported), the theorem counts (F 22, H 22 in 26; G prints axioms for 8), and "lane H's overlay carries copies of the four core modules, unmodified" (`diff` confirms all four).

Checks completed: 1–4 for the third-part section, the opening answer, and the third-part lines of "What is weak", "What waits" and "How it was checked". Not read: the rest of the page beyond those lines, `GeneratorExchange.lean` (only `ampDamp`, `Zm` used by name), `KrausChannel`'s definition in the operator layer (taken from F's header and its `tp` uses), and of `Recurrence.lean` only `Returns`, `Lossless`, `lossless_iff`, `returns_iff`, `lossless_of_returns`, `unlisted_of_new`. No Lean was run.
