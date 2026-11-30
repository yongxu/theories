# Read 1 of PathUnique.lean (row OE2, lane oe2-path)

Read only: file reads and grep. Nothing was run. The read covers all 829 lines, the module head, every docstring, the Axioms log and runs.log, and the relevant parts of PathMeasure.lean (the "Not proved here" list, `final_value`, `integral_limit_comp`, `tsum_gaps`).

## Findings, most severe first

No high-severity finding. Every statement the head makes about what is proved matches the Lean. The defects are two places where a sentence says less or more than the Lean states, and three places where the head stops short of something in reach.

### 1. (medium) "Not reached" understates what is in reach, and misdescribes `integral_limit_comp`
- Where: the head, bullet 2 of "Not reached here" (lines about "Row OE's other statements on the final value", roughly lines 83-88).
- Sentence: "by our reading it would give `integral_limit_comp` for measurable `Φ` through `integral_map`".
- Lean: row OE's `integral_limit_comp` (PathMeasure line 928) holds for every `Φ : ℝ → ℝ`. It has no measurability or boundedness premise, because `L` takes finitely many values almost surely. The lane's `final_value_mix` already carries `map_limit` for the mixture, so the lift is one `integral_map` or `integral_mix` step. It is not written.
- Fix (the wording): "`integral_limit_comp` for every `Φ : ℝ → ℝ` (no measurability premise, as in row OE) is not lifted; `tsum_gaps` and the entering statements are not lifted." Better, push it to the end with this statement:
  `theorem integral_limit_comp_mix (hP) (hν0) (hν1) {R} (hR : ClassReps P R) {f} (hf) {L} (hL : ∀ᵐ ω ∂mixMeasure P hP ν, Tendsto (fun n => f (ω n)) atTop (𝓝 (L ω))) (Φ : ℝ → ℝ) : ∫ ω, Φ (L ω) ∂mixMeasure P hP ν = ∑ x, ν x * ∑ c ∈ R, classLimit P c x * Φ (f c)`
  Proof sketch: `integral_mix` (integrability at ν x > 0 from the a.e. finite range of `L`), then `Path.integral_limit_comp` at each such `x`, with `ae_mix_iff` supplying `hL` at each start of positive weight.

### 2. (medium) `tsum_gaps` for the mixture is in reach and the head only says it "would lift"
- Where: the same head bullet, and the closing sentence "the others would lift the same way ... none of this is written or checked".
- Sentence: "the others would lift the same way (weight by `ν`, use `ae_mix_iff`)".
- Lean: nothing. The sentence is an argument, and the head says so. The statement is honest. It stops short of an end in reach, because `ae_mix_iff`, `integral_mix` and the `hVi` integrability pattern are already in `final_value_mix`.
- Fix (theorem to add): `theorem tsum_gaps_mix ... (hf) (hL : ∀ᵐ ω ∂mixMeasure P hP ν, Tendsto ... (𝓝 (L ω))) : (∀ᵐ ω ∂mixMeasure P hP ν, Summable fun t => gap P f (ω t)) ∧ Integrable (fun ω => ∑' t, gap P f (ω t)) (mixMeasure P hP ν) ∧ ∫ ω, ∑' t, gap P f (ω t) ∂mixMeasure P hP ν = ∫ ω, (L ω - f (ω 0)) ^ 2 ∂mixMeasure P hP ν`. The `ae` clause is `ae_mix_iff`. Integrability follows from `integral_mix`'s positive-weight case. The equality uses row OE's `tsum_gaps` at each start, and the same `f (ω 0) = f x` rewrite as `V` in `final_value_mix`.

### 3. (low) Docstring of `eq_mix_iff` is narrower than the Lean, and disagrees with the head
- Where: PathUnique.lean line 643-644 (docstring), theorem at line 645.
- Sentence: "A probability measure on paths is the mixture exactly when its time-`0` law is `ν` and it has the one-step property."
- Lean: `μ` is any finite measure (`[IsFiniteMeasure μ]`) and `ν` only needs `0 ≤ ν x`. It does not need `∑ ν = 1`. The head states it correctly ("the unique finite measure"). The docstring says "probability measure", which is the special case.
- Fix: "A finite measure on paths is the mixture exactly when its time-`0` law is `ν` (for `ν ≥ 0`) and it has the one-step property. For a probability vector `ν` this is a statement about probability measures."

### 4. (low) Variance of `L` under the mixture is stated as "not written" but is one step away
- Where: head, "Not reached" bullet 1.
- Lean: the lane has `E[(L - f (X 0))²] = ∑ ν x (sup_n (Pⁿ f²) x - (f x)²)` and `E[L] = ∑ ν x f x`. The law of total variance completes it.
- Fix (theorem to add): `∫ ω, (L ω - ∑ x, ν x * f x) ^ 2 ∂mixMeasure P hP ν = ∑ x, ν x * ((⨆ n, avgPow P n (fun j => f j ^ 2) x) - f x ^ 2) + (∑ x, ν x * f x ^ 2 - (∑ x, ν x * f x) ^ 2)`. Proof: expand `(L - m)² = (L - f(X0))² + 2(L - f(X0))(f(X0) - m) + (f(X0) - m)²`. The cross term has mean 0 because `E[L | X 0 = x] = f x` (row OE's `integral_limit`), and `integral_mix` and `integral_start` do the rest. Not blocking. The head's description of why the two differ is correct.

### 5. (low) `condExp_shift` is stated for bounded `Φ`, and the head says so honestly; a stronger form is in reach
- Where: `condExp_shift` (line 511), head "Not reached" bullet 3.
- Lean: `Φ` measurable with `|Φ ω| ≤ C` everywhere. The head states this correctly. A stronger form is available by truncation (or by monotone class on the cylinders already handled through `map_shift`): `Integrable (fun ω => Φ (shift n ω)) μ → condExp = ∫ Φ d(pathMeasure at X n)` a.e. Not a defect of wording.
- Fix: none needed in the wording. Optional theorem: `condExp_shift'` with `hΦ : ∀ i, Integrable Φ (pathMeasure P hP i)` and `Integrable (Φ ∘ shift n) μ`.

### 6. (nit) Head says "For `ν ≥ 0`" over a list that includes `ae_mix_iff` and `mixMeasure_isFinite`
- Where: head, Target 2 bullet (line 58).
- Lean: `mixMeasure_isFinite` and `ae_mix_iff` have no `ν ≥ 0` premise (the `ofReal` weights make them true for every `ν`). `measureReal_mix`, `integral_mix`, `start_law_mix`, `isChainStep_mix`, `eq_mix_iff` and the rest do need it. The sentence claims less than the Lean, so it is safe. Fix: "For `ν ≥ 0` (`mixMeasure_isFinite` and `ae_mix_iff` need no sign condition)".

## Checks that came out right
- `ext_cyl` (line ~80): the head's premise "finite measures, same chances on every cylinder for every word and every n" matches the hypothesis exactly. Proof uses `IsProjectiveLimit.unique` and `Measure.ext_iff_singleton` as the head says.
- `IsChainStep`: defined with no premise on `P`, as the head says. `eq_of_step` and `measureReal_cyl_of_step` and `integral_block` carry no premise on `P`, as stated.
- `eq_pathMeasure_iff`: "probability measure" is a necessary premise, not decoration. A finite non-probability `μ` such as `2 • pathMeasure` has X 0 = x a.s. and the step property, so the head is right to require it. The "↔" is a real iff: both directions are proved.
- `eq_pathMeasure_of_cyl` and `eq_pathMeasure_iff`: "which from which" in the head is correct (`ext_cyl` against `measureReal_cyl` for the cylinder form; against `measureReal_cyl_of_step` for the Markov form). Both targets of item 1 are met.
- `condExp_ahead` is for every `g`, `n`, `m`, with `IsFiniteMeasure` and `IsChainStep` only; no `Stochastic` premise, as claimed. `condExp_shift` and `map_shift` do need `Stochastic P`, and the head says "for `Stochastic P`" there.
- `map_shift`, `map_shift_eq_mix`, `map_shift_pathMeasure`, `condExp_shift` match the head's statements (event `B` decided by time `n`; weights `μ(B ∩ {X n = i})`; start `i ↦ (Pⁿ 1_{i}) x`).
- `final_value_mix`: all five clauses of row OE's `final_value` appear with `ν`-weights (a.s. convergence, `E[L]`, expected gaps tending to `E[(L - f(X0))²]`, the sup formula, the law of `L` under any `ClassReps R`), plus the measure-valued `map_limit` as the sixth conjunct under `R`. "Lifts all five" is accurate. The clause on expected summed gaps is stated as `∫ ∑ gap` rather than `∑ avgPow ... gap`, and the head's wording ("the expected summed gaps") matches.
- Item 4 of the brief: PathMeasure's "Not proved here" list has three items (uniqueness, start from a distribution, rate). The head claims the first two and leaves the third, which is honest. The head also says `Kernel.eq_traj` is not what it used; it used projective-limit uniqueness. That is not misstated (the PathMeasure note only calls `eq_traj` "the tool").
- "Not reached" items 3-5 (strong Markov, natural filtration only, rate) are precise and match what the Lean states.
- Axioms: AxiomsPathUnique.log has 42 lines, one per declaration, each `[propext, Classical.choice, Quot.sound]`. The file has 42 declarations (theorem, instance, def). No `sorry`, `admit`, `axiom`, `set_option` or `maxHeartbeats` in PathUnique.lean (grep). `PathUnique.log` is empty and the last `runs.log` lines for PathUnique and AxiomsPathUnique both exit 0. The head's and summary's claims hold.
- Nothing vacuous found: `IsChainStep` is satisfiable (by `pathMeasure`, `isChainStep_pathMeasure`) and by every mixture; the `ν x > 0` integrability premise in `integral_mix` is used only where the weight is positive, and the zero-weight case is handled by `ofReal_of_nonpos`.
