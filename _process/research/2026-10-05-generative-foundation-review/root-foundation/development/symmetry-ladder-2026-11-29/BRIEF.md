# Brief for the lanes of row SY (29 November 2026)

## What we are doing

The project (~/theories, see `AGENTS.md`) proves in Lean 4 a compositional mathematics of open adaptive systems. Ren asked whether it misses pieces from group theory, quantum physics and frontier physics, and whether they fit coherently. The answer drafted: the kernel's pairing between what may move and what is read gives group theory, Noether-type exchange, storage and scale as further premises on one ladder. Read `tmp/symmetry-ladder-2026-11-29/THE-LADDER.md` (10 minutes) and `tmp/symmetry-ladder-2026-11-29/overlay/Becoming/SymmetryLadder.lean` first. Ren then said: "please add and finish them all": the page's five long-term stages, **each with a test that could fail**. You implement one lane. A failed test, honestly reported, is a result. An inflated pass is the worst outcome.

`L` below is `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean`.

## Rules for every lane

- Write only inside your lane folder `tmp/symmetry-ladder-2026-11-29/lanes/<lane>/`. Edit no existing file of the repository. No git command that changes anything. Core modules go at `lanes/<lane>/overlay/Becoming/<Name>.lean`; if you import `Becoming.SymmetryLadder` copy that file unmodified into your overlay.
- This Mac is shared and loaded. Run Lean only through the queue script, one run at a time, at most about 25 runs: no full suite, no core run, no gate, no `lake build`.
  - Core (must end `unclean: []` and `with_axioms: {}`): `cd L/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py <your overlay dir> Becoming.<Name>` (about 10 s).
  - Mathlib side: `cd L && /Users/ren/theories/tmp/round-a-1129/leanq.sh lake env lean <your file>` (about 25 s and up). It resolves landed packages from `.lake/build`. A file that imports an unlanded core module needs the scratch build directory (printed as `build_dir`) put first in `LEAN_PATH` with plain `lean` (get the rest with `lake env printenv LEAN_PATH`); prefer not importing unlanded core from Mathlib-side files unless the lane says to.
- Core modules use only `Init` and the core's own modules: no Mathlib. `simp`, `omega`, `decide`, `Nat.add_left_cancel` and similar often bring in `propext`; the build prints it. Use term proofs, `rw`, `cases`, `calc`, and the lemmas in `Becoming.Naturals` (`L/becoming/Becoming/Prelude.lean`).
- No `sorry`, no `axiom`. Never weaken a statement silently or restate it so that it becomes trivial. If you must narrow a target, say exactly how in the report. If a target resists after honest effort, stop and report it as not proved, with the obstacle.
- No warnings. Docstrings in plain English: what is proved, with its premises. Do not call anything "Noether's theorem" or "renormalization" in a docstring unless the statement is that; say what it is.
- "By proof term" below means: the new theorem's proof calls the named existing theorem (or the reverse), not that two statements look alike.
- Final report as plain text, at most 300 words: files written; each theorem with a one-line statement; the last build's counts and axiom report; for each test, passed, failed or narrowed, and why; anything doubtful. No file dumps.

## Lane A (core, no axioms): `Becoming.WeightedCourses` (stage 2)

1. Lift section 4 of `SymmetryLadder.lean` from `Nat` to any `OrderedScale` (`L/becoming/Becoming/Kernel/DissipativeOpen.lean`), with the laws the proofs need (associativity and commutativity of `add`, and a cancellation law for the cycle bound) as explicit premises. Targets: the course bound, the cycle bound, one gaining cycle refutes every storage, two-way gives equality, same net between the same ends. Then state the `Nat` theorems `Storage.course` and `Storage.cycle` of `SymmetryLadder` again in your file and prove them by calling the general ones at `natOrderedScale`.
2. Weights in a group, with a minimal structure of your own (`mul`, `one`, `inv`, the group laws as fields; no Mathlib). A process with a weight `w : S → A → G` on each step; a course with its product; a potential `φ` with `φ y = mul (φ x) (w x a)` across each step. Targets: (a) a potential fixes the product of every course by its ends, so a course returning to its start has product `one`; (b) given a base `b` and a chosen course from `b` to every point, with all courses from `b` to one point having one product, the chosen products are a potential; (c) where every step has a reverse step with the inverse weight, courses from `b` agree exactly where every course from `b` back to `b` has product `one`.
3. **Test.** Read `L/becoming/Becoming/Gluing.lean` and `Context.lean`. Over the two-element group, Specker's three boxes and the CHSH game look like cycles of odd product. Try, by proof term, either to derive their no-global statements from your (a), or to derive your two-valued cycle obstruction from `ParitySystem.contradicts_noGlobal`. Say which direction works. The Mermin–Peres square has three claims to a context and is expected not to be a cycle of edges: confirm or refute, and say which of the two laws is then the more general on the two-valued side.

## Lane B (core, no axioms): `Becoming.CoarserSteps` (stages 4 and 1)

1. For a determined law `T : S → S` and its `k`-fold step (use `Kernel.Enriched.iterMap` or the core's own iteration; check `L/becoming/Becoming/Recurrence.lean` for `merged_stays` and call it where it fits). `Erased T x y`: some number of steps brings `x` and `y` to one configuration. Targets: (a) for `k ≥ 1`, the `k`-fold step erases exactly the pairs `T` erases; (b) a reading conserved by `T` is conserved by its `k`-fold step, and the inclusion can be strict (`Cycle3` at `k = 3`); (c) at an idempotent scale, `k` with the `k`-fold step applied twice equal to once at every configuration: `x` and `y` are erased exactly where the `k`-fold step sends them to one configuration, and that step, read as a reading, is conserved by itself. So what survives every coarser step is exactly what a reading conserved at that scale tells apart. (d) Optional: an idempotent scale exists where a list holds every configuration; if not reachable in budget, report it open.
2. **Test for stage 1.** Read `L/becoming/Becoming/Commuting.lean` (`Commutes.pairs_lumped`, `pairs_goAlike`, `keeps_fixed`), `Selection.lean` (`Equivariant.tied`), `WeightedCommuting.lean`. For each, try to prove its statement in your file by calling `SymmetryLadder.reaches_step` or `fibreConsistent_of_symmetry` with the family of the identity and the exchange. Report which are cases by proof term, and for each whether the call is shorter than the existing proof. If none is shorter, say so plainly.

## Lane C (core and Mathlib side): the conjugate pairing (stage 5)

1. Core module `Becoming.ConjugatePairing`, no imports beyond what it needs:
   - `structure Scale (V)`: `le`, `add`, `le_refl`, `le_trans`, `add_le_add` (no equations, so `Prop` can be an instance without `propext`).
   - `Fits M κ f g := ∀ t o, M.le (κ t o) (M.add (f t) (g o))` for `κ : T → O → V`.
   - `ConjOf M κ f g`: `g` fits `f` and is least among those that do. `ConjOf'` the same on the other side.
   - Laws: `Fits` is monotone in each argument; the conjugate is antitone; unique up to `le` both ways; the conjugate of the conjugate is below (`biconj_le`); the conjugate of the conjugate of the conjugate is the conjugate (`triconj`).
   - `propScale : Scale Prop` with `le a b := b → a` and `add := And`.
2. Core module `Becoming.KeptConjugate` (imports `SymmetryLadder` and `ConjugatePairing`): `Kept keeps G` is the conjugate of `G` and `Unseen keeps F` the conjugate of `F` at `propScale`; then `kept_unseen_kept`'s statement proved again by calling `triconj` and uniqueness.
3. Mathlib side, `lanes/C/ConjugateDV.lean`, importing `OperationalSpace.DonskerVaradhan` (read it: `dv_gap_eq_kl`, `donsker_varadhan_sSup`, `dvObjective_eq_riskSensitiveValue_iff`, `tiltedLaw`) and your core module (so the `LEAN_PATH` recipe is yours to get working; say exactly what worked). The real scale with the usual order and addition. Moves: simplex distributions on the finite support. Readings: losses. `κ q ℓ := ∑ q u * ℓ u`. **Test:** `ConjOf` of that pairing holds between `q ↦ KL(q ‖ π)/θ` and `ℓ ↦ Λ_θ(ℓ)`, proved from the existing theorems. Then try the other side (`KL/θ` as the conjugate of `Λ_θ`); it is expected to be hard where `q` has zeros: report how far it goes.
4. Say in the report, plainly: the exact identity `dv_gap_eq_kl` is stronger than any consequence of the general laws; what the test shows is only that the Donsker–Varadhan pair and `Kept`/`Unseen` are conjugates under one definition, and which general law (if any) does work in both instances.

## Lane D (Mathlib side): the generator exchange with content (stage 3)

No import of unlanded core. Two files in `lanes/D/`.

1. `GeneratorExchange.lean`, complex matrices on a finite type.
   - For `A * A = 1` and `B * B = 1`: `A * B * A = B ↔ B * A * B = A` (each side says the other is unchanged by conjugation).
   - For unitary `U` commuting with `A`: `trace (U * ρ * Uᴴ * A) = trace (ρ * A)`.
   - Amplitude damping on a qubit with Kraus operators `K₀ = diag(1, 4/5)`, `K₁ = (3/5)·|0⟩⟨1|` (so `γ = 9/25` and every entry is rational). Reuse the repository's channel types in `L/quantum-operator-layer/` if that is cheap; plain matrices otherwise. Targets: conjugation by `Z = diag(1, -1)` commutes with the channel on every matrix; the dual map does not fix `Z`; every matrix the dual map fixes is a multiple of the identity. So this channel has a symmetry generated by a reflection, and no conserved observable but the scalars.
2. `MarkovConserved.lean`. Finite `ι`, `P : ι → ι → ℝ` nonnegative with rows summing to one, `f : ι → ℝ`, `(P f) i := ∑ j, P i j * f j`. Target: `(∀ i, (P f) i = f i) ∧ (∀ i, (P (f^2)) i = (f i)^2) ↔ ∀ i j, 0 < P i j → f j = f i` (hint: `∑ j, P i j * (f j - f i)^2 = 0`). Wall: on three states, the chain that rests at the two ends and leaves the middle for either end with probability one half; `f = (0, 1/2, 1)` has `P f = f` and is not constant along the chain's steps. Docstring: this is known as a Noether theorem for Markov processes (Baez and Fong, 2013; cited from memory, not looked up).

## Lane E (Mathlib side): storage exists, and the two-state flow (stages 2 and 4)

No import of unlanded core. Two files in `lanes/E/`.

1. `StorageExists.lean`. Steps `step : S → A → S → Prop`, a real net supply `s : S → A → ℝ`. A storage is `φ : S → ℝ` with `0 ≤ φ` and `φ y ≤ φ x + s x a` across each step. A course with its total supply. Target: a storage exists exactly where, from each `x`, what courses from `x` can extract (minus their total supply) is bounded above; the least storage is the supremum (Willems' available storage). Corollary: a course returning to its start has nonnegative total supply.
2. `TwoStateFlow.lean`. The symmetric two-state chain `P λ = !![(1+λ)/2, (1-λ)/2; (1-λ)/2, (1+λ)/2]`. Targets: `P λ * P μ = P (λ * μ)`, so reading every second step is `λ ↦ λ^2` on the parameter; its fixed points are `0` and `1`; for `|λ| < 1`, `λ^(2^n) → 0`; the two rows of `P λ` differ by `|λ|` in total variation, so after `n` coarsenings the two starting states differ by `|λ|^(2^n)`.
