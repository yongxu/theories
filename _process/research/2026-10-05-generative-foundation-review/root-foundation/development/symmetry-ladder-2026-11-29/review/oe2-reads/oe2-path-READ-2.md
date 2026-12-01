# Read 2 of PathUnique.lean (row OE2, lane oe2-path), a recheck

Read only (file reads, grep, diff against the .bak). Nothing run. Covered: the whole file (1046 lines), the head, every docstring, the diff against PathUnique-before-fix1.lean.bak, AxiomsPathUnique.log (52 lines), PathUnique.log (empty), runs.log, and row OE's PathMeasure.lean (head, theorem list, statements of variance_eq_sup, tsum_gaps, integral_limit_comp, measureReal_enter).

## READ-1 findings: all six answered rightly
1. integral_limit_comp_mix (line 862): statement matches the proposed one, no measurability premise, ClassReps premise present, head's wrong sentence removed. Right.
2. tsum_gaps_mix (880): three clauses as proposed; entering statements also lifted (ae_enter_mix 950, ae_limit_of_enter_mix 961, measureReal_enter_mix 974, tendsto_enter_mix 984). Right.
3. eq_mix_iff docstring (685 area): now "finite measure ... for ν >= 0". Right.
4. variance_limit_mix (910): the statement is the one proposed; the algebra needs hν1 and has it. Right.
5. condExp_shift_of_integrable (532): derives integrability under mu through map_shift; condExp_shift is now the bounded case. Right.
6. Head "For ν ≥ 0" sentence: now separates mixMeasure_isFinite and ae_mix_iff (no sign premise, checked: weights are ofReal) from the rest. Right.

## New findings, most severe first

### 1. (medium) "Not reached" bullet 1 is stated as exhaustive and is not
- Where: head, "Not reached here", first bullet (about lines 112-117).
- Sentence: "Of row OE's statements on the path measure from one start, those not lifted to the mixture are the intermediate ones (`ae_stays`, `ae_stays_reach`, `ae_eventually_const`, `ae_enter_recurrent`, `variance_eq_classes`, and the square-increment statements `condExp_sq_increment`, `integral_sq_increment`, `martingale_sq_sub_gaps`, `predictablePart_sq`)."
- What the Lean states: this list is not all of PathMeasure's unlifted statements. Not in PathUnique and not in the list: `martingale_iff`, `martingale_iff_at` (the "premise is exactly what is needed" converse, a headline claim of PathMeasure's own head), `ae_reach`, `integral_step`, `sum_gaps_eq_integral`, `gaps_sum_tendsto_sq`, `integral_limit_dc`, `integral_limit_indicator`, `tendsto_integral_comp`, `measurableSet_enter`. Some are subsumed by what is proved (for example the E[L^2] form follows from `variance_limit_mix`'s ingredients; the indicator form from `final_value_mix`), but PathUnique has no statement of them under the mixture or under `IsChainStep`, and the sentence says "those not lifted ... are".
- Fix: reword to "among those not lifted are ..., and also the converse `martingale_iff`/`martingale_iff_at`, `sum_gaps_eq_integral`, `gaps_sum_tendsto_sq`, `integral_limit_dc`, `integral_limit_indicator` (the last two are the cases of `integral_limit_comp_mix` for convex and indicator `Φ`, so lifted in content, not by name)". Or state the missing converse, which is in reach: for `ν ≥ 0`, `Martingale (fun n ω => f (ω n)) piLE (mixMeasure P hP ν) ↔ ∀ x, 0 < ν x → ∀ s, Reach P x s → avg P f s = f s` (from `martingale_iff_at` by `ae_mix_iff`/`integral_mix`; for a probability vector the `←` direction is already `martingale_mix`).

### 2. (low) A sharper square-increment form is in reach and the head defers it to "by our reading"
- Where: same bullet.
- Sentence: "By our reading the almost-sure ones lift by `ae_mix_iff` and the others by `integral_mix` or `IsChainStep`; this is not written or checked."
- Lean: nothing. The reading is honestly labelled. But the squared increment is a statement about the one-step property alone, like `condExp_next`, and holds for every finite `μ` with `IsChainStep P μ`, so it covers `pathMeasure` and every mixture at once.
- Fix (theorem): `theorem condExp_sq_increment_of_step {P} {μ} [IsFiniteMeasure μ] (hs : IsChainStep P μ) (f : ι → ℝ) (n : ℕ) : μ[fun ω => (f (ω (n+1)) - f (ω n))^2 | Filtration.piLE n] =ᵐ[μ] fun ω => gap P f (ω n)` (proof: expand with `condExp_next` for `f` and `f^2`, same shape as `condExp_next`). Then `integral_sq_increment`, `integral_sum_gaps` and `martingale_sq_sub_gaps` for `μ` follow.

### 3. (low) `condExp_shift_of_integrable` still needs integrability from every start, where less is in reach
- Where: head "Not reached" bullet 2 and docstring at line 527-531.
- Sentence: "a Φ integrable only under the starts that the law of X n charges is not treated."
- Lean: premise `hΦi : ∀ i, Integrable Φ (pathMeasure P hP i)`. Honest, but the weaker premise is within reach by the same proof: `hΦi : ∀ i, 0 < μ.real {ω | ω n = i} → Integrable Φ (pathMeasure P hP i)`. `map_shift` already has weights `μ (univ ∩ {X n = i})`; the `smul_measure` integrability step is the `integrable_mix` pattern (`ofReal`/zero-weight case) and the right side needs `c i` only a.e. (the set `{X n = i}` of zero measure is null).
- Fix: add that statement, derive `condExp_shift_of_integrable` as the case where all starts are charged, or reword the head to "it is a premise, not proved to be dispensable".

### 4. (low) Head: "any `Φ (L)` is integrable from every start" overstates
- Where: head, "Row OE's other statements" bullet.
- Sentence: "any `Φ (L)` is integrable from every start, `integrable_comp_limit`".
- Lean (834): for a fixed `x` such that `f (X n) → L` almost surely under `pathMeasure P hP x` (premise `hL`), `Φ (L)` is integrable under it. Under the mixture the limit is known only at starts of positive weight (`ae_mix_iff`), and the lemma is used only there.
- Fix: "integrable from every start at which `f (X n) → L` almost surely, hence from every start of positive weight under the mixture".

### 5. (low) Docstrings of `ae_enter_mix` and `measureReal_enter_mix` name more than the theorem states
- Where: `ae_enter_mix` docstring (about line 944-949); `measureReal_enter_mix` docstring (line 970-973).
- Sentences: "...and on entering the class of a recurrent `c` the final value is `f c`" (ae_enter_mix); "and it is the limit of `∑ x, ν x · (Pⁿ 1_C) x` for every set `C` closed under the chain's steps ..." (measureReal_enter_mix).
- Lean: `ae_enter_mix` has two clauses (enters some class of `R`; enters at most one). The final-value clause is `ae_limit_of_enter_mix`, which has its own docstring and needs `hf` and `hL`. `measureReal_enter_mix` states only the equation `P(∃ n, c reaches X n) = ∑ ν x · classLimit c x`; the limit is `tendsto_enter_mix`.
- Fix: delete the clause about the final value from the `ae_enter_mix` docstring (or say "see `ae_limit_of_enter_mix`"); in `measureReal_enter_mix` say "the limit statement is `tendsto_enter_mix`".

## Checks that came out right
- Every new declaration's statement matches its docstring: integrable_mix, integral_limit_comp_mix, tsum_gaps_mix, variance_limit_mix, ae_limit_of_enter_mix, tendsto_enter_mix (premise `hC : ∀ i j, C i → 0 < P i j → C j` is what "closed under the steps" means), condExp_shift_of_integrable.
- Premises: `ae_enter_mix`, `ae_limit_of_enter_mix`, `ae_mix_iff`, `mixMeasure_isFinite`, `integrable_mix` carry no sign condition and the head says "any ν"; the others carry `hν0`, `variance_limit_mix` and `final_value_mix` also `hν1`, as the head says.
- variance_limit_mix is not vacuous and the head's formula is the one stated; the hypothesis `hL` is satisfiable (`ae_tendsto_of_step` supplies it) and `m = E[L]` uses `hν1` (present).
- integral_limit_comp_mix: no measurability premise on `Φ`, and the head says so.
- tsum_gaps_mix: all three clauses are those of row OE's `tsum_gaps`, under the mixture.
- condExp_shift_of_integrable: integrability under `μ` is derived (lines 540-548 via `map_shift`, `integrable_finsetSum_measure`, `integrable_map_measure`), as the docstring says; `condExp_shift` is a one-line corollary with the same statement as before.
- Targets of the brief: 1 (both forms, "which from which" right), 2 (mixture, time-0 law, E[g(X n)], martingale, gaps, final value), 3 (`condExp_ahead` for every `g, n, m`; whole-future form for bounded and for integrable `Φ`), 4 (the "Not proved here" list: uniqueness and distribution start answered; rate left, as the head says). The remaining "Not reached" items other than bullet 1 (strong Markov, larger filtrations, rate) are precise.
- Nothing hidden-vacuous found: `IsChainStep` is satisfied by `pathMeasure` and every mixture; ν-weights of zero are handled by `ofReal_of_nonpos` in `integral_mix`, `integrable_mix`, `ae_mix_iff`.
- Axioms: AxiomsPathUnique.log has 52 lines; the names match the 52 declarations of PathUnique.lean exactly (checked by diff); each depends on `[propext, Classical.choice, Quot.sound]`; the head claims 52 (the summary) and nothing stronger. No `sorry`, `admit`, `axiom`, `set_option` or `maxHeartbeats` in PathUnique.lean (grep). PathUnique.log is empty and newer-built than the source (log 01:55, source 01:54, olean 01:55).
- Names cited in the head and not in the file are all in PathMeasure (`ae_stays`, `ae_stays_reach`, `ae_eventually_const`, `ae_enter_recurrent`, `variance_eq_classes`, `condExp_sq_increment`, `integral_sq_increment`, `martingale_sq_sub_gaps`, `predictablePart_sq`, `integral_limit`, `variance_eq_sup`, `tsum_gaps`): checked by grep.
