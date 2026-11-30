I found nothing that must be fixed before FW7 lands. Every main theorem proves what its docstring says, and no premise is vacuous. The problems are in the prose: three "case of" or "join" claims that the Lean does not prove, an imprecise "n times the lone block", and walls proved at one instance while the prose states them in general. One wall, `ruin_wall`, does not refute the conclusion it is filed against.

As the brief requires, I read only and ran no builds or tests. I compared `tmp/frontier-wave1-1201/FW7/Becoming/PooledDraws.lean` (1256 lines, 99 theorems) with its docstrings, `FW7/REPORT.md`, `_process/board/rows/FW7.md`, Candidate 2 in `tmp/frontier-2026-12-01/w-ruin-and-time.md`, and the landed `RuinAndTime`, `SurvivingDraws`, `ConditionalWeights`, `FreeEnergyCounting` and `Situations`.

## 1. Main theorems against their words

- **`mean_kept` (l. 248): correct.** It proves (a) the pooled sum is `(m+1)^T` times the lone sum, (b) the lone sum is the `RuinAndTime.mean` total times `((p+q)^m)^T`, and (c) the whole weight. It has no premise. The pooled member's holding is the pooled product over `n^T`, so "equal weighted endpoint sum" is exactly (a).
- **`ruin_deferred` (l. 364) and `ruin_in_time` (l. 396): correct.** Survival weight is `((p+q)^(m+1) − q^(m+1))^T` against `(p·(p+q)^m)^T` for the first bearer, on the same course space. `ruin_in_time` says: for every `r` there is an `N` such that for every `T ≥ N`, `r·survival < whole`. Both the quantifier and the premises (`u > 0`, `q > 0`) are right. "Exactly the courses in which every step has a win" is carried pointwise by `survives_groups` via `positive_course`; the theorem itself states only the weights. *Note.*
- **`copied_no_gain` (l. 439) and `copied_factor` (l. 469): correct.**
  - The theorem covers survival at `d = 0` and the factor on a replicate step.
  - No theorem compares typical growth on copied draws. `copied_factor`, with `copied_event` (whose support is the replicate steps), gives it pointwise.
  - "Shared draws give nothing" is therefore proved for survival and per step, not as a block theorem. *Note.*
- **`block_raised` (l. 650): correct.**
  - Premises: `n = m+2`, `p, q, u, d > 0`, `u ≠ d`. Each is used: `p` and `q` give positive weight to the mixed step `t0`, and `u` and `d` give positive pooled factors.
  - The lower side is the block of `fun t => n * lone u d t`, which is `n^N · u^(p·S^(n−1)) · d^(q·S^(n−1))`. That is the `have lone_block`, not a stated theorem.
- **`typical_order_parts` (l. 1026): correct and general.** Its conclusion is: there is a `C` such that for every `T`, `T · mass{∏g ≤ ∏f} ≤ C · W^T`. Positive part factors are a real restriction, and they are stated.
- **`pooled_ahead` (l. 1173): correct.** The event `∏pooled ≤ n^T · ∏lone` is exactly "the pooled member's holding is at most the first bearer's own holding on the same course". The `C/T` bound gives "ahead on a share tending to one".
- **`sign_turns`, `lone_ruined`, `pooled_grows_witness`: correct.** I checked the arithmetic by hand:
  - 15·6 = 90 < 100.
  - 30·21·21·12 = 158760 < 160000.
  - 45·36³·27³·18 = 743,847,338,880 > 30⁸ = 656,100,000,000. That is the reader's 113,374,080 > 10⁸ multiplied by 3⁸.

  The event `∏pooled ≤ 30^T` is "the pooled member ends at or below its start of 10".

## 2. "Case of", "reproves" and "join" claims

1. **Should fix: `typical_order_parts` docstring, l. 1024–25.** It says: "its two-outcome case with positive factors is the case `xs = bits` with the classes "win" and "loss"".
   - No theorem derives `RuinAndTime.typical_order` (positive factors) from it.
   - The two statements live on different course types: `draws bits T` against `Typicality.courses T`, with `weight v z w ≤ weight u d w`.
   - The report is right that this is "not literally a case relation". The docstring still asserts one.
   - Corrected: "Its two-outcome form with positive factors is the same comparison read on `draws bits T` with the classes "win" and "loss"; that `RuinAndTime.typical_order` is a case of it is not proved here (it would go through `pushforward`)."
   - Making it literal is a short theorem via `pushforward`, which would justify "extends".
2. **Should fix: module docstring l. 23–24 and `ruin_deferred` docstring l. 362.** Both say "`SurvivingDraws.mass_all` (the constant case of `ConditionalWeights.mass_meetsEach`)".
   - `mass_all` is proved through `restrict` and `whole_draws`, not from `mass_meetsEach`.
   - The two live on different course types (`draws` against `courses moves all` with `independentWeight`).
   - Corrected: "`SurvivingDraws.mass_all` (the same product count as `ConditionalWeights.mass_meetsEach` at one repeated event, on `draws`; not derived from it)."
3. **Should fix: row FW7.** It says: "It joins `RuinAndTime` (one bearer) with `ConditionalWeights.mass_meetsEach` and `SurvivingDraws`."
   - The module never uses `mass_meetsEach`.
   - Corrected: "It joins `RuinAndTime` (one bearer: `mean`, `allIn`, `G`, `below_every_fraction`, and `typical_order` extended) with `SurvivingDraws` (`mass_all`, `copied_does_not_decay`, `mass_any_le`), `ConditionalWeights.deviates_bound` and `FreeEnergyCounting.mean_two`."
4. **Note: "bet-hedging's spatial twin"** (report §3, row). This is a reading. `bet_hedging` compares two types on one shared course; nothing here is proved as its case.

## 3. Walls

- **`raised_walls`: valid for `block_raised`.** Each conjunct meets every other premise and fails exactly one:
  - `u = d = 3`: fails only `u ≠ d`.
  - `q = 0` at `(p, u, d) = (1, 3, 1)`: fails only `q > 0`.
  - `n = 1`: fails only `n ≥ 2`.
  - `d = 0`: fails only `d > 0`; both blocks are 0, so strictness fails.

  One counterexample refutes a universal statement, so instances suffice here. The prose is wider than the Lean, though:
  - **Should fix:** module l. 52 says "The block gap fails at `u = d`, at `q = 0`, and with one bearer (equal blocks)", and the docstring at l. 1232 says the same. Each is proved at one instance. Corrected: "At one instance each of `u = d`, `q = 0` and one bearer, the blocks are equal; at one instance of `d = 0`, both are 0."
  - **Optional:** the general forms are one-liners. At `u = d`, `pooled u u t = n·u = n · lone u u t` pointwise on `tuples n`.
- **Should fix: `ruin_wall` (l. 1250) does not refute what it is filed against.**
  - `ruin_in_time` is eventual in `T`. Refuting it needs an `r` for which the survival share stays at or above `1/r` at arbitrarily late `T`. `ruin_wall` checks only `n = 2`, `T = 2`.
  - The general wall follows from `ruin_deferred` at `q = 0`: `((p+0)^(m+1) − 0^(m+1))^T = ((p+0)^(m+1))^T` for every `T`. Replace the `decide` instance with this all-`T` statement.
  - Otherwise, module l. 55–56 ("At `q = 0` the pooled group survives every course") states unproved what only an instance shows.
- **Should fix: the unlike-bearer wall** (the last conjunct of `raised_walls`, module l. 53–55) is outside the model.
  - The Lean is `G 1 1 26 15 < G 1 1 20 20`, i.e. 390 < 400. The module's `pooled u d` cannot express unlike bearers.
  - Reducing the pair to a two-outcome block, on the grounds that the holder's draw does not matter, is a correct argument made on paper.
  - Corrected: "In counts, a holder at `(10, 10)` pooled with `(16, 5)` multiplies by 26 or 15 per pair, by the second bearer's draw alone. Their two-outcome block, `G 1 1 26 15 = 390`, is below the holder's `20·20` (the reduction to the second bearer's draw is argued, not modelled here)."
- **Note: the reader's "equality exactly where u = d or pq = 0"** is half proved.
  - Proved direction, read off `block_raised`: equality with `n ≥ 2` and positive `u`, `d` forces `u = d` or `pq = 0`.
  - The converse is shown only at instances.
  - The report states this correctly.

## 4. Overstatements in the prose

1. **Should fix: module l. 29–30.** It says: "strictly above `n` times the lone block, `n^N·G(u,d)^((p+q)^(n−1))`".
   - The lower side is the block of the factor `n·lone`, which is `n^N` times the lone block, not `n` times it.
   - The `G` form appears in no theorem. `lone_block` gives `u^(p·S^(n−1))·d^(q·S^(n−1))`, which equals `G p q u d ^ S^(n−1)` only by one more `pow_pow` step.
   - Corrected: "strictly above the block of `n` times the lone factor, `n^N` times the lone block `u^(p(p+q)^(n−1))·d^(q(p+q)^(n−1))`, which is `G(u,d)^((p+q)^(n−1))`."
   - Better: state `lone_block`, with the `G` rewrite, as its own theorem.
2. **Note: `block_raised` docstring l. 645–47** ("typical factor … the block's `(p+q)^n`-th root over `n` … `G` to the `1/(p+q)`"). This is a real-valued reading. Mark it as one.
3. **Should fix: row FW7.** It says: "with u ≠ d positive the pooled geometric block exceeds the lone one".
   - Corrected: "with n ≥ 2, p, q > 0 and positive u ≠ d, the pooled geometric block exceeds that of n times the lone factor (weighted AM–GM, per step)".
   - The implementer flagged this too. `raised_walls` shows that each added premise is needed.
4. **Note: `pooled_grows_witness` docstring l. 1203–05.** It combines with `lone_ruined` as "the stake that takes each bearer alone below every fraction … takes the pooled member above its start".
   - `lone_ruined` is on `RuinAndTime`'s one-bearer courses; `pooled_grows_witness` is on `groups 3 T`.
   - That a bearer's view of the group course is the one-bearer course is true but not proved here, so the joined sentence is a reading.
5. **Note: report figures.** It says 1249 lines; the file has 1256. Its 99 theorems match my count.

## 5. Ring direction: clean

- The module imports only `Becoming.RuinAndTime` and `Becoming.SurvivingDraws`.
- I walked the transitive imports by grep against the `INSTANCES` and `APPLICATIONS` lists in the live `check_becoming.py`. None of the 12 instance modules or 7 application modules is in the closure.
- The file contains no `sorry`, `axiom`, `native_decide` or Mathlib import.

## 6. Missed simpler statements or joins (optional)

- **`pushforward`, `deviation_mass` and `close_class` repeat existing content.** `Situations.sum_event` and `event_typical` (and `SituationTraces.event_traces_typical`) already prove "an event of a finite alphabet, read through independent steps, is a two-outcome course, and Chebyshev holds there", on the `finer` representation. FW7 re-proves this on `SurvivingDraws.draws`. Under rule 4, either cite the parallel or make one a case of the other.
- **`typical_order` as a case.** Deriving the positive-factor case of `RuinAndTime.typical_order` from `typical_order_parts` via `pushforward` would make "extends" literal (see §2.1).
- **General walls.** State the walls in general: `u = d` and `pq = 0` give equal blocks, and `q = 0` gives survival at every `T`. Each is a few lines.
- **Two pooled bearers.** `sign_turns.2.1` with `typical_order_parts` (`f` = pooled, `g` = constant 20) would give the matching negative witness: two pooled bearers at (15, 6) still end at or below their start on a share tending to one.

## Ratings

- **Must fix:** none.
- **Should fix:**
  - §2.1: the `typical_order` case claim.
  - §2.2: "constant case of `mass_meetsEach`".
  - §2.3: the row's join.
  - §3: `ruin_wall` refutes no eventual statement.
  - §3: wall prose wider than its instances.
  - §3: the unlike-bearer wall is a reading.
  - §4.1: "n times the lone block" and the unstated `G` form.
  - §4.3: the row's missing premises.
- **Notes:**
  - §1: set and weight in `ruin_deferred`; scope of the copied-draws claims.
  - §2.4: spatial twin.
  - §3: half of "equality exactly where".
  - §4.2, §4.4, §4.5: the real-valued reading, the cross-space join, the line count.
  - §6: the missed joins.