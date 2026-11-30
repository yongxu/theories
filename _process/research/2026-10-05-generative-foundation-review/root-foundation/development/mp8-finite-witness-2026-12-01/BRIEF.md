# Row MP8, implementer's brief: the finite-dimensional witness in `LinearInternalModel`

You are the implementer of one small Lean lane. You write Lean 4 with Mathlib; an independent reader will read your statements afterwards. Work only in the folder named below.

## What we are doing (the whole, in three sentences)

This repository (`/Users/ren/theories`) maps 道理 / wisdom formally: its invariants are proved in Lean 4 so that people and AI share one checkable common ground. A telling here says only what is proved, with its premises; where a sentence turns out to say more than the Lean, the preferred repair is to push the proof to the end, not to narrow the sentence. Your lane does exactly that for one sentence about the linear internal model principle.

## The gap

File: `lane/LinearInternalModel.lean` (a copy of `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LinearInternalModel.lean`, 397 lines; read all of it first). It already proves:

- `Generates F K z S Γ w`: the controller `(F, K, z)` and the exosystem `(S, Γ, w)` give the same output at every natural time.
- `cyclicSpan S w`, the span of the iterates `S^t w`; `mem_cyclicSpan_iff` (its members are exactly the `aeval S p w`); `cyclicSpan_invariant`.
- `ObservableOnOrbit S Γ w`: the only state of the excited span whose whole future output vanishes is zero.
- `Generates.annihilates_of_observable`: under generation and observability, `aeval F p z = 0 → aeval S p w = 0` (the transfer of annihilators), for a controller of any dimension.
- `not_observable_iff_shift_witness`: observability fails exactly when the transfer fails for one particular controller, the shift on the space of all output sequences `ℕ → U`. That space is infinite-dimensional (only argued in a docstring).

A record of this file used to say "observability is exactly the premise this transfer needs". For finite-dimensional controllers the Lean does not show that: the only general witness is the infinite-dimensional shift, and `observation_wall` gives a scalar witness for one exosystem only. Also, the equivalence "observable iff the transfer holds for every generating controller" is nowhere one theorem.

## The mathematics to formalize (argued on paper; you check it in Lean)

Write `o := fun t => Γ ((S ^ t) w)` for the output sequence and `σ := signalShift 𝕜 U`.

1. *Finite-dimensionality from an annihilator.* For any linear step `T` on a space and any start `v`: if `p ≠ 0` and `aeval T p v = 0`, then `cyclicSpan T v` is finite-dimensional. Reason: by division with remainder, `aeval T q v = aeval T (q % p) v`, so the span is the image of the polynomials of degree below `p.natDegree` (`Polynomial.degreeLT`, which is finite-dimensional) under the linear map `q ↦ aeval T q v`. The converse also holds (a finite-dimensional cyclic span gives a nonzero annihilator, e.g. from linear dependence of `v, T v, …, T^n v`, or from the minimal polynomial of the restriction).
2. *The cut-down controller.* Take the controller whose state space is `cyclicSpan σ o` (a submodule of `ℕ → U`), whose step is `σ` restricted to it (`cyclicSpan_invariant`), whose readout is "entry 0", and whose start is `o` itself. It generates the signal, whatever `S`, `Γ`, `w` are (as `signalShift_generates_at` shows for the unrestricted shift). For every polynomial `p`, `aeval` of the restricted step at `p`, applied to the start, is the sequence `t ↦ Γ ((S ^ t) (aeval S p w))`.
3. *The witness is finite-dimensional, with no premise on the exosystem's dimension.* If the excited span is not observable, there is `u = aeval S p w ≠ 0` whose future output vanishes; so `p ≠ 0` and `aeval σ p o = 0` (this computation is already inside the proof of `not_observable_iff_shift_witness`). By 1, `cyclicSpan σ o` is finite-dimensional. By 2, `p` kills the cut-down controller's start, and `aeval S p w = u ≠ 0`. So the transfer fails for a finite-dimensional generating controller.
4. Hence: observable ⟺ the transfer holds for every generating controller ⟺ the transfer holds for every finite-dimensional generating controller.

## Targets

Names are suggestions; keep them if they fit the file's style. The quantifier structure and premises are the point. Add what helper lemmas you need.

- **T1** `cyclicSpan_finiteDimensional_of_annihilated` (general `T : Module.End 𝕜 W`, `v : W`): `p ≠ 0 → aeval T p v = 0 → FiniteDimensional 𝕜 (cyclicSpan T v)`. If the converse comes cheaply, also the iff `FiniteDimensional 𝕜 (cyclicSpan T v) ↔ ∃ p : 𝕜[X], p ≠ 0 ∧ aeval T p v = 0`.
- **T2** the cut-down controller as definitions (for instance `signalSpan S Γ w`, `signalController S Γ w : Module.End 𝕜 (signalSpan S Γ w)`, `signalReadout S Γ w`, `signalStart S Γ w`), with
  - `signalController_generates : Generates (signalController S Γ w) (signalReadout S Γ w) (signalStart S Γ w) S Γ w`, no premise;
  - the computation of `aeval (signalController S Γ w) p (signalStart S Γ w)` as the sequence `t ↦ Γ ((S ^ t) (aeval S p w))` (state it in whichever form is cleanest: as an equality of the underlying sequences, or as "is zero iff the future output of `aeval S p w` vanishes").
- **T3** `signalSpan_finiteDimensional_of_not_observable : ¬ ObservableOnOrbit S Γ w → FiniteDimensional 𝕜 (signalSpan S Γ w)`, and
  `not_observable_iff_signalController_witness : ¬ ObservableOnOrbit S Γ w ↔ ∃ p : 𝕜[X], aeval (signalController S Γ w) p (signalStart S Γ w) = 0 ∧ aeval S p w ≠ 0`.
- **T4** the equivalence as one theorem, twice. The controller's space ranges over the universe of `U` (the witness lives there), so declare that universe explicitly:
  - `observable_iff_annihilators_transfer : ObservableOnOrbit S Γ w ↔ ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] U) (z : V) (p : 𝕜[X]), Generates F K z S Γ w → aeval F p z = 0 → aeval S p w = 0` where `U : Type u`;
  - `observable_iff_finite_annihilators_transfer`: the same with `[FiniteDimensional 𝕜 V]` among the binders.
- **T5** what the docstring of `Generates.cyclic_minpoly_dvd` only argues: if `cyclicSpan S w` is not finite-dimensional then `minpoly 𝕜 (S.restrict (cyclicSpan_invariant S w)) = 0`. An iff with finite-dimensionality is welcome if cheap. It should come from T1 (a nonzero polynomial killing the restriction kills `w`).
- **T6** (wanted, drop if it costs more than about an hour) the minimal-polynomial form of the failure: under `¬ ObservableOnOrbit S Γ w`, `aeval S (minpoly 𝕜 (signalController S Γ w)) w ≠ 0`. Reason: the controller's space is cyclic from its start, so a polynomial killing the start kills the controller, so the controller's minimal polynomial divides the witness `p`; if the minimal polynomial killed `w` under `S`, so would `p`. With `Generates.minpoly_annihilates_of_observable` this gives: observable iff for every finite-dimensional generating controller its minimal polynomial kills `w` under `S`; state that iff too if T6 is proved.
- **T7** (optional, independent) what the docstring of `not_observable_iff_shift_witness` only argues: `[Nontrivial U] → ¬ FiniteDimensional 𝕜 (ℕ → U)`. If you do not prove it, say so in your report; do not leave a false or stronger sentence anywhere.

Then bring the prose to what is now proved, and only that:
- the header's last sentences of its first paragraph ("If observability fails, the shift on the output sequence …");
- the docstring of `not_observable_iff_shift_witness` (its last three sentences say no finite-dimensional witness is constructed: now one is; name the theorem);
- the docstring of `Generates.cyclic_minpoly_dvd` ("Argued here, not proved in Lean: …": name the theorem that proves it, or keep "argued" for whatever part stays unproved).
Each docstring says what its theorem proves and under which premises, in plain English, no "we". Do not write a sentence stronger than the statement beside it.

## Rules

- **Every existing declaration keeps its statement byte for byte** (name, binders, type, up to `:=`). You may change proofs of existing declarations only if needed, and docstrings as said above. Check with: `python3 -B stmts.py < base/LinearInternalModel.lean > olean/a.txt; python3 -B stmts.py < lane/LinearInternalModel.lean > olean/b.txt; diff olean/a.txt olean/b.txt` — the diff may show only added declarations.
- No `sorry`, no `axiom`, no `native_decide`, no `set_option` that weakens checking. Only the three standard axioms may appear (`propext`, `Classical.choice`, `Quot.sound`).
- Warnings are errors (unused variables, unused `simp` arguments, deprecated names).
- You may add `import Mathlib.…` lines for specific modules you use (not `import Mathlib`).
- Place new material where it belongs in the file's order (T1 and T5 with the cyclic-span laws; T2–T4, T6, T7 after `not_observable_iff_shift_witness`).

## How to build (this machine is shared and loaded)

- Work only under `/Users/ren/theories/tmp/mp8-2026-12-01/`. Edit `lane/LinearInternalModel.lean`. Put scratch files (for `#check`, `exact?`, trying a lemma) in `lane/` too, e.g. `lane/Scratch.lean`, and delete them when done.
- Build with `./build.sh` (the main file, about 20 seconds), `./build.sh Scratch.lean` (a scratch file; it can `import LinearInternalModel` after a clean build of the main file), and `./build.sh --audit` at the end (prints the module's axioms).
- **Never run `lake`** in any form, and do not run `lean` except through `build.sh`. Do not touch anything under `experiments/`, `.lake/`, or outside this folder. Do not use git.
- One build at a time; `build.sh` refuses a second while one runs. If it says the shared Mathlib is missing, stop and report.
- To find Mathlib lemma names, search the sources read-only under `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/.lake/packages/mathlib/Mathlib/` (ripgrep is fine). Likely places: `Mathlib/RingTheory/Polynomial/Basic.lean` and `Mathlib/RingTheory/Polynomial/DegreeLT.lean` (`Polynomial.degreeLT`, `mem_degreeLT`), `Mathlib/Algebra/Polynomial/Div.lean` and `FieldDivision.lean` (`EuclideanDomain.div_add_mod`, `Polynomial.degree_mod_lt`, `modByMonic`), `Mathlib/LinearAlgebra/FiniteDimensional/` (`Module.Finite.map`, `Module.Finite.range`), `Mathlib/Algebra/Module/LinearMap/End.lean` or `Mathlib/Algebra/Module/Submodule/` (`LinearMap.restrict`, `Module.End.pow_restrict`), `Mathlib/FieldTheory/Minpoly/` (`minpoly.dvd`, `minpoly.eq_zero`, `minpoly.ne_zero`, `Algebra.IsIntegral.of_finite`).

## What to hand back

Write `lane/REPORT.md` and give the same as your final answer:
1. Each new declaration with its full statement, and one line on how it is proved (which existing or Mathlib laws it calls).
2. For each target T1–T7: proved as stated / proved in a different form (say exactly how it differs) / not proved (where it stopped and why).
3. The outputs of the last `./build.sh --audit` and of the statement diff.
4. Which docstrings and header sentences you changed, old and new.
5. Doubts: any place where the prose might say more than the statement, any premise you added that this brief did not have, anything on paper above that turned out wrong.
A target that does not go through is reported as such; do not weaken a statement silently to make it compile.
