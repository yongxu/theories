# Row MP12: learning a finite-state world from a finite record within a bound, in the axiom-free core

You are the implementer of one Lean lane (Lean 4, **no Mathlib**). An independent reader will read your statements afterwards. Work only in `/Users/ren/theories/tmp/mp12-2026-12-01/`, writing `overlay/Becoming/ListedReadings.lean` (namespace `Becoming.ListedReadings`; replace the placeholder).

## What we are doing

This repository proves its claims in Lean; a telling says only what is proved, with its premises. Its core is **axiom-free and `Init`-only**: every declaration must have an **empty axiom report** (not even `propext`, `Quot.sound` or `Classical.choice`). The build prints each declaration's axioms (`with_axioms` must stay `{}`). In practice:
- no `Classical`, no `by_contra`/`by_cases` on undecided propositions, no `funext` (it uses `Quot.sound`), no `propext`;
- `simp`, `omega`, `decide` and some library lemmas can introduce `propext`; check the build's report after every change, and replace any offending step with an explicit term proof or a core lemma (the core has many: grep under `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/`, e.g. `Prelude.lean` and `CoreHelpers`);
- decidability is a hypothesis where needed (`[DecidableEq O]` and the like), never classical.

Read the modules you build on: `Becoming/InternalModel.lean` (its header, `frozen`, `held_runs_frozen`, `world_returns`, `listed_orbit_returns`, `listed_world_eventually_periodic`), `Becoming/Recurrence.lean`, `Becoming/Prelude.lean` (`revisits_within`, `Law.orbit` if that is where it lives; find how iterates are written in the core and use the same).

Rows MP8 to MP10 proved, for **linear** systems, that a polynomial of degree at most `d` checked on the first `2d` samples of a signal that obeys some recurrence of order at most `d` holds for the whole signal, and that without a bound no finite record certifies. The project owner asked what holds without linearity. Your lane proves the finite-state counterpart, in the core.

## The mathematics (argued on paper; you check it in Lean)

Let `f : A → A`, `g : B → B` be steps on any types, `r : A → O`, `s : B → O` readings into a type `O` with decidable equality, `a : A`, `b : B` starts. Write `x t` for the `t`-th iterate of `f` from `a`, `y t` for `g` from `b`. Suppose the orbits are listed: `x t ∈ la` and `y t ∈ lb` for every `t`, with `la.length = m`, `lb.length = n` (lengths as bounds; duplicates allowed). Decidable equality of `A` and `B` may be assumed if it helps.

**(a) The bound `m + n − 1` (classical, for autonomous Moore machines).** If `r (x t) = s (y t)` for every `t` with `t + 1 < m + n`, then `r (x t) = s (y t)` for every `t`.
A proof by refinement: on the states reached by the two orbits (at most `m + n` of them, counted with the lists), let two states be `k`-alike when their readings agree for the next `k` steps. Each step from `k`-alike to `(k+1)`-alike either refines the partition strictly (one more class) or fixes it forever; with at most `m + n` states and at least one class at `k = 1`, it is fixed by `k = m + n − 1`. The two starts are `(m+n−1)`-alike by the premise, hence alike forever. You may choose another proof (for example through eventual periodicity of both reading sequences with preperiod plus period at most `m` and `n`, and a Fine–Wilf-type argument); say which you chose. If the exact bound `m + n − 1` resists, prove the weaker bound `m * n` first (pigeonhole on the pair orbit: within `m * n` steps the pair repeats; agreement up to the repetition propagates), report it, and then try the exact bound.

**(b) The bound is right (a wall).** For every `n ≥ 1` there are a one-state machine and an `n`-state machine whose readings agree for the first `n − 1` steps and differ at step `n − 1` (`m = 1`: the constant reading `false`; the second: a path of `n − 1` states read `false` ending in a state read `true` that stays). So `m + n − 1` cannot be lowered to `m + n − 2` in general. Optional: a family for general `m`, `n` if you know one and it is cheap.

**(c) Without a bound no finite record certifies (a wall).** For every `N` there are two machines, each with finitely many states (give the lists), whose readings agree for the first `N` steps and differ at step `N`. (The same path construction with `N` states.)

**(d) A join to the core's regulators (wanted; drop if it costs more than about an hour).** In `InternalModel`, a regulator that holds its sensed value runs by the frozen map from step 1 (`held_runs_frozen`), and with listed internal and active parts its frozen orbit returns (`listed_orbit_returns`). State the learning theorem for two held regulators (or for a regulator's frozen orbit against a world's orbit) in the core's own vocabulary: two courses that each hold their sensed value, with regulator parts listed in lists of lengths `p` and `q` (pairs of internal and active parts: `pairsOf`, of length `is.length * as.length`), whose readings of the regulator state agree for the first `p + q − 1` steps from step 1, agree at every step from step 1. Choose the reading and the statement that the core's laws make natural; say what you chose and why.

## Targets

- **L1** (a), exact bound, in the form `∀ t, t + 1 < la.length + lb.length → r (x t) = s (y t)` implies `∀ t, r (x t) = s (y t)`. If you prove only the `m * n` bound, name it so and report.
- **L2** (b), the sharpness wall, as one theorem for every `n ≥ 1`.
- **L3** (c), the no-bound wall, as one theorem for every `N`.
- **L4** (d), the join, if in reach.
- A module header (`/-! … -/`) saying what is proved and what is not (no robustness over a family of entries; nothing about inputs, only autonomous steps; the bound is supplied), and a plain-English docstring on every declaration, saying no more than its statement.

## Rules

- `import` only core modules (`Becoming.*`, `Init`); no Mathlib, no Std unless the core already uses it (check `Becoming/Prelude.lean`'s imports).
- No `sorry`, no `axiom`, no `native_decide`, no `set_option` that weakens checking, no `private`. Every declaration's axiom report empty.
- Warnings are errors. Lines at most 100 characters.
- If a statement above is false or needs a further premise, prove the nearest true statement and report exactly what changed; never weaken silently.

## How to build (this machine is shared and loaded)

- `./build.sh` builds `overlay/Becoming/ListedReadings.lean` with the checker's own steps and prints, per declaration, its axioms (`with_axioms` must be `{}`) and the theorem count. A few seconds after the first build.
- Scratch experiments: put them in the same file temporarily, or in `overlay/Becoming/ListedReadingsScratch.lean` built with `cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/mp12-2026-12-01/overlay Becoming.ListedReadingsScratch`; delete the scratch file when done.
- Never run `lake` in any form. Do not touch anything outside `/Users/ren/theories/tmp/mp12-2026-12-01/`. Do not use git.

## Hand back

Write `REPORT.md` (in the lane folder) and give the same as your final answer: each declaration with its full statement and one line on its proof; L1–L4 each as proved as stated / proved differently (exactly how) / not proved (where it stopped); the last build's axiom report and counts; doubts.
