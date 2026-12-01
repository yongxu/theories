# Row MP10: the independent reads

One GPT Astra session that wrote none of the Lean read three times (a separate session from the implementer; Fable was at its limit and Opus was kept for decisions). Each report is given as returned, links into the working folder replaced by plain text; it ran no build. Its last check's wording was applied to the README bullet.

## First read and drafts

**ready after fixes**

All 21 source declarations meet the frozen mathematical targets, including both optional least-degree results. The fixes are to the telling. The report confuses the number of samples with the number of checks, and the header can read as though certification supplies a positive-degree monic. The four drafts use the narrower, source-supported wording.

## Findings, most serious first

1. **UNCLEAR — Report, G5.** “The check on `Fin (2 * d)`” gives the wrong index type if “check” means the quantified test. The **record** has type `Fin (2 * d) → U`. The premise `pass` quantifies over **`t : Fin d`**. The separate prefix-agreement theorem uses natural indices `n < 2 * d`. Proposed wording: “The candidate passes all `d` residual checks computed from the first `2*d` samples.” Report, G5 · Finite residual

2. **UNCLEAR — Module header.** “Its positive-degree monic companion” follows a claim about a certified candidate. Certification works for arbitrary polynomials, and even a *least passing monic* can have degree zero. For the zero signal, `1` passes and has least degree. Proposed wording: “If the passing candidate is monic and has positive degree, adding its error-driven companion makes the augmented controller carry the model.” The chain theorem itself has both premises. Header · Chain premises

3. **OVERSTATED — Brief, motivation for the wall.** “Without a bound no finite record certifies anything” exceeds G3. The witness defeats one particular inference, and its position depends on both the candidate and the window. Proposed wording: “For every monic `b` and every `N`, passing the first `N` residual checks alone does not imply that `b` annihilates the sequence.” The impulse at `N + b.natDegree` gives residual **one at `N`**. The proof already establishes that value, so the statement could expose it at essentially no cost. Frozen brief · Wall and proof

4. **STOPS SHORT — The two meanings of “least.”** `exists_least_passing` compares a witness with **bounded passing monics**. `least_dvd_iff_annihilates` assumes minimality among **all globally annihilating monics**. A short corollary could join them. The finite witness kills the signal by `annihilates_of_check`. Every bounded global monic annihilator passes by `recordResidual_eq`, and every monic of degree greater than `d` already has degree greater than the witness. That would give a finite-record witness whose multiples are exactly the global annihilators. The last theorem also uses `hm : b.Monic` only through `hm.ne_zero` in its proof. `b ≠ 0` would suffice there if the same degree comparison with monics were retained. Finite minimum · Global divisibility

5. **STOPS SHORT — Transfer on a proper orbit span.** `orbit_annihilates_iff_step` asks for `cyclicSpan S w = ⊤` to reach the whole world step. For an observable orbit, `orbit_annihilates_iff_start` already composes with the earlier `aeval_cyclic_restrict_eq_zero_iff` to give `p ⋆ o = 0 ↔ p(S restricted to cyclicSpan S w) = 0`, even when the span is proper. This is the missing intermediate statement. Also, the implications from `p(S) = 0` or `p(S)w = 0` to a silent signal use neither observability nor spanning. Those premises do work in the reverse direction. Orbit transfer · Earlier restriction theorem

## What I checked and found right

All declarations are in `Becoming.LearnedInternalModel`. In the inventory below, every row binds implicit `{𝕜}` with `[Field 𝕜]`. Each listed space `X` is an implicit type with `[AddCommGroup X] [Module 𝕜 X]`. Unused spaces from the file’s `variable` block drop out. Braces in the last column mark additional implicit arguments. All degrees below are `natDegree`.

| Declaration | Spaces | Other binders, premises and result |
|---|---|---|
| `augmentStep` | `Z V` | Explicit `M F H`. The step is `(z,v) ↦ (M z, F v + H z)`. |
| `augmentInput` | `Y Z V` | Explicit `N₀ G`. The same error `y` gives `(N₀ y, G y)`. |
| `augment_carries` | `W Z Y V` | `{M N₀ S}`, a proof that `(M,N₀)` carries `S`, and arbitrary `F G H`. Projection onto `Z` preserves both maps, so the augmented pair carries. |
| `augment_companion_carries` | `W Y V` | `{b S}`, `b.Monic`, `0 < deg b`, `b(S) = 0`, and arbitrary `F G H` of the indicated types. The augmentation by this companion carries. |
| `shift_apply` | `U` | Explicit `p s t`. The residual is the weighted sum of `s(t+i)` for `0 ≤ i ≤ deg p`. |
| `zero_of_zero_start` | `U` | `{a r}`, `a.Monic`, `a ⋆ r = 0`, and `r(t) = 0` for every `t < deg a`. The conclusion is `r = 0`. |
| `HasBoundedAnnihilator` | `U` | Explicit `d o`. The witness `a` is existential inside the definition, with `a.Monic`, `deg a ≤ d`, and `a ⋆ o = 0`. |
| `annihilates_of_check` | `U` | `{d o}`, the signal bound, arbitrary explicit `b`, and `(b ⋆ o)(t) = 0` for every natural `t < d`. The conclusion is whole-sequence equality `b ⋆ o = 0`. |
| `recordResidual` | `U` | `{d}`, explicit `b`, `deg b ≤ d`, `record : Fin (2*d) → U`, `t : Fin d`. Computes the weighted sum at `t+i`. |
| `recordResidual_eq` | `U` | `{b d}`, `deg b ≤ d`, explicit `o` and `t : Fin d`. Restricting `o` to the finite record gives exactly `(b ⋆ o)(t)`. |
| `check_eq_of_prefix` | `U` | `{b d o o′}`, `deg b ≤ d`, agreement for every natural `n < 2*d`, explicit `t` and `t < d`. The two residuals agree at `t`. Neither signal needs an annihilator here. |
| `exists_least_passing` | `U` | `{d o}` and the signal bound. Produces a monic bounded passing `b` of least degree among all monic bounded passing `c`. The proof uses classical existence. |
| `delayed_impulse_wall` | Field only | Explicit `b`, `b.Monic`, `N : ℕ`. The scalar sequence is fixed by a `let` at these arguments. It passes at every `t < N` and `b ⋆ o ≠ 0`. |
| `orbitOutput` | `W U` | Explicit `S Γ w t`. The value is `Γ(S^t w)`. |
| `shift_orbitOutput` | `W U` | `{S Γ w}`, explicit `p`. The residual sequence is the orbit output from `p(S)w`. |
| `orbit_annihilates_iff_start` | `W U` | `{S Γ w}`, observability on the orbit span, explicit `p`. Signal annihilation is equivalent to `p(S)w = 0`. |
| `orbit_annihilates_iff_step` | `W U` | The same binders and observability, plus `cyclicSpan S w = ⊤`. Signal annihilation is equivalent to `p(S) = 0` as a linear map. |
| `minpoly_signal_bound` | `W U` | `{S Γ w d}`, **`[FiniteDimensional 𝕜 W]` and `finrank 𝕜 W ≤ d`**. The minimal polynomial of `S` is monic, has degree at most `d`, and kills the signal for every `Γ,w`. No observability or spanning premise. |
| `learned_internal_model` | `W U Y V` | `{S Γ w d b}` and all ten included arguments detailed below. Concludes `b(S) = 0`, carrying by the companion, and carrying by the augmented pair. |
| `learned_regulates` | `W U Y V P I` | The same arguments, plus arbitrary `A B C K` and the closed-loop nonresonance premise below. Concludes `∀ E D, Regulates L S E D`. |
| `least_dvd_iff_annihilates` | `U` | `{b o}`, `b.Monic`, `b ⋆ o = 0`, `deg b ≤ deg q` for every monic global annihilator `q`, and arbitrary explicit `p`. Both implications hold in `b ∣ p ↔ p ⋆ o = 0`. |

The **ten included arguments** of both learning theorems are `obs` (only zero on the orbit span has silent future output), `span` (that span is all of `W`), `bound` (some global monic signal annihilator has degree `≤ d`), `hm` (`b` monic), `hd` (`0 < deg b`), `hb` (`deg b ≤ d`), `pass` (all `t : Fin d` residuals vanish on the orbit record), and arbitrary linear `F : V → V`, `G : Y → V`, `H : (Fin (deg b) → Y) → V`. The observed signal takes values in `U`. The companion takes its error in `Y`. These spaces can differ.

**Any controller and feed** means any linear `F,G` and any linear `H` from the added state into the original state, with the displayed block step. Carrying is independent of the controller output map because the predicate only mentions the step, error input and world step. For regulation, `A : P → P`, `B : I → P`, `C : P → Y`, and `K : ((Fin (deg b) → Y) × V) → I` are all arbitrary linear maps. For each such choice the corollary **assumes `Nonresonant (loopStep L) S`**. Its conclusion gives a linear invariant zero-error course for each `E : W → P` and `D : W → Y`. Carrying and regulation definitions · Regulation corollary

I found no unintended vacuity in the targets. At `d = 0` the residual test is empty, but the signal-bound premise already forces `o = 0` because the only monic of degree zero is `1`. At `N = 0` the wall still has a nonzero residual at time zero. For a nonzero example of learning, take the scalar world `S = Γ = id`, `w = 1`, `d = 1`, and `b = X − 1`. Its two observations are both `1`, its one residual vanishes, and the orbit is observable and spanning.

I compared every declaration docstring with its statement and read the proof bodies. The `annihilates_of_check` docstring correctly says **any polynomial**. Its proof propagates the residual using the bounded annihilator `a`. The separate bound on `b` ensures the largest accessed index is at most `(d−1) + deg b < 2*d` when `d > 0`. All 23 Lean excerpts in the implementer’s report match the source text.

## What I did not check

I did not run Lean, Lake, a build, or an axiom audit. The reported 32 compiled constants and three standard axioms remain the implementer’s receipt. My independent count is of the 21 named source declarations. I did not check the historical correspondences against external sources.

## Files and check output

Record draft · Chapter paragraph · README bullet · ASCII scope · Check script

```text
record.json parses and matches the MP9 field shape
Lean source: 21 names (16 theorems, 4 definitions, 1 abbreviation)
Law bindings: 21/21 exactly once; proof reference: 21/21 exactly once
Chapter citations: 21/21; title, anchor and draft links match
scope.txt: one ASCII paragraph, no backticks or double quotes
```

## Confirm read of round two, and the drafts revised

**ready**

Findings 2–5 are closed in the revised module. Finding 1 is closed in the header, round-two report, and drafts. Its original wording survives in the round-one report table. I found no new discrepancy between the revised header, docstrings, and statements.

## First-read findings

1. **UNCLEAR — Historical G5 wording remains.** The round-one table still says “the check on `Fin (2 * d)`.” The signature distinguishes `(record : Fin (2 * d) → U)` from `(t : Fin d)`. Round two states this correctly. If the old table is reused, use “all `d` residual checks on the first `2*d` samples.” Round-one table · Residual signature

2. **Closed — Positive-degree companion.** The header now says “if the passing candidate is monic and has positive degree, adding its error-driven companion makes the augmented controller carry the model.” This matches the separate premises `(hm : b.Monic) (hd : 0 < b.natDegree) (hb : b.natDegree ≤ d)`. The generator may have degree zero. Regulation still requires `Nonresonant (loopStep L) S → ∀ E D, Regulates L S E D`. Header · Chain and corollary

3. **Closed — Finite-window wall.** For every monic `b` and natural `N`, the scalar unit impulse at `N + b.natDegree` now satisfies `(∀ t < N, (b ⋆ o) t = 0) ∧ (b ⋆ o) N = 1 ∧ b ⋆ o ≠ 0`. The docstring identifies the precise failed inference, and the statement gives the value at the first unchecked time. This includes `N = 0`. Wall

4. **Closed — The finite record and the global generator.** `exists_passing_generator` assumes `HasBoundedAnnihilator d o` and concludes
   ```lean
   ∃ b : 𝕜[X], b.Monic ∧ ∃ hb : b.natDegree ≤ d,
     (∀ t, recordResidual b hb (fun i => o i) t = 0) ∧ ∀ p : 𝕜[X], b ∣ p ↔ p ⋆ o = 0
   ```
   The proof takes a least-degree passing monic. Every bounded global monic annihilator passes those same tests, and every monic above the bound has larger degree. This licenses “the first `2*d` samples determine the monic generator” under the supplied bound. The declaration gives classical existence with the divisibility characterization. Separately, `least_dvd_iff_annihilates` now assumes `b ≠ 0`, `b ⋆ o = 0`, and `∀ q : 𝕜[X], q.Monic → q ⋆ o = 0 → b.natDegree ≤ q.natDegree`. Its conclusion remains `b ∣ p ↔ p ⋆ o = 0` for arbitrary `p`. Only the comparison polynomials `q` must be monic. Generator · Divisibility theorem

5. **Closed — Proper orbit span.** `orbit_annihilates_of_start` takes `h : aeval S p w = 0`, and `orbit_annihilates_of_step` takes `h : aeval S p = 0`. Each concludes `p ⋆ orbitOutput S Γ w = 0` for any linear readout `Γ`, without observability or spanning. With `obs : ObservableOnOrbit S Γ w`, the new equivalence is `p ⋆ orbitOutput S Γ w = 0 ↔ aeval (S.restrict (cyclicSpan_invariant S w)) p = 0`. It applies to a proper span. The equivalence for the **whole** step retains `cyclicSpan S w = ⊤`. Two implications · Restricted and whole steps

The source comparison found 19 original declarations identical in statement and proof, two revised, and four added. All six round-two statement excerpts match the Lean source. The build and axiom count are the coordinator’s verification. I ran only the source and draft checks.

## Drafts and check

I revised all four drafts to give the exact wall witness, the finite-record generator under its supplied bound, and the proper-span result under observability. The record binds all four new theorems, removes the completed finite-to-global join from `next_delta`, and adds the requested history sentence. Record · Chapter paragraph · README bullet · ASCII scope · Check script

```text
record.json parses and matches the MP9 field shape
Lean source: 25 names (20 theorems, 4 definitions, 1 abbreviation)
Law bindings: 25/25 exactly once; proof reference: 25/25 exactly once
Chapter citations: 25/25; title, anchor and draft links match
scope.txt: one ASCII paragraph, no backticks or double quotes
```

## Check of the README bullet as the coordinator rewrote it

**ready after fixes**

- **“Growing a copy of the world’s motion”** suggests that the record identifies the world’s step itself. Use “A keeper can come to carry the model by adding an error-driven copy of a recurrence certified from a bounded record.”
- **“Any keeper with an added part that copies the world’s step and is driven by the error carries the model”** drops the condition on how the error enters. Use “If the added part already carries the model, the enlarged keeper carries it for any linear feed from that part into the rest. The error-driven companion of a positive-order recurrence that holds for the world’s step is one such part.”
- **“Every other being a multiple of it”** gives one direction of the generator result. Use “Those readings determine the recurrence of least order, and its multiples are exactly the polynomials that kill the whole signal.”
- **“If the world is observable and shows all of itself from its start …”** leaves out the proper-span result and attaches positive order too early. Use “If the reading is observable on the span reached from the start, a recurrence holds for the signal exactly when it holds for the world’s step on that span. If the span fills the world, any passing recurrence of positive order gives an error-driven companion that makes any keeper carry the model. For every body and keeper output map whose loop shares no mode with the world, every coupling admits a course with zero error.”
- **“Fails at the first step after it”** leaves out the exact witness and can blur the check time with the sample time. Use “For every candidate of order `k` and every window of `N` checks, a unit impulse at `N + k` gives residual zero before `N` and one at `N`.”
- **“Remains open”** could claim a field-wide open problem. Use “Choosing a keeper whose loop with a given body shares no mode with the world remains open here.”
