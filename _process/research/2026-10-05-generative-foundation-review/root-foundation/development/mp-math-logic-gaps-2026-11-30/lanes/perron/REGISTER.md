# Row MP, lane perron: register (30 November 2026, finishing pass)

## What the lane proves

In the core (`Init` only, no axioms), one generation of the two-kind pool `ClosedCapture.Drawn.pool u v` multiplies the cross gap of two populations exactly by the rule's determinant gap. So every pair of courses forgets its start uniformly exactly where the others leave carriers or the carriers leave none (`pool_gap`, `uniform_forgetting`, `forgets_iff`). Where `order.le v u`, every course lies between the courses from `v` and from `u` (`bracketed`, `bracket_width`). One-way mutation (`Reproduction.Mutation.run`) is the case `v.carrier = 0`: its deviation from the balance is multiplied by exactly `w` each generation, and no number of generations brings every start close to the balance (`run_eq_course`, `mutation_deviation`, `mutation_not_uniform`). On the Mathlib side, the rate of a nonnegative matrix (`Representation.rate` of its sup-norm step) is read off positive profiles: it is the eigenvalue of every positive eigenvector, it lies below one exactly where some positive right or left profile falls, it bounds the modulus of every complex eigenvalue, and positive and primitive matrices have a positive Perron eigenvector unique up to scale (`rate_between`, `rate_eq_of_eigen`, `rate_lt_one_iff_profile`, `rate_lt_one_iff_left_profile`, `eigen_abs_le_rate`, `rate_is_spectral_radius`, `primitive_rate_is_root`, `pos_eigen_unique_of_primitive`). A falling left profile is a Willems storage whose sublevels are viability kernels (`storage_of_left_profile`).

## Modules and count

- `Becoming.ShareMixing`: core, at `overlay/Becoming/ShareMixing.lean`, 94 theorems. scratch_build `unclean: []`, `with_axioms: {}` (`build-ShareMixing.json`). sha256 `624dadf51274e09b7346d5c1b0b71b22913b676d2ec9814ee61f6f0eb2f2e813`.
- `Becoming.Representation.Perron`: Mathlib side, at `PerronCertificate.lean`, 55 theorems. `lake +leanprover/lean4:v4.30.0-rc2 env lean` gave exit 0 and empty output. No sorry, axiom or private (`build-PerronCertificate.txt`). sha256 `4674c4b0f87f9eeaf275a02d4a8c26fa52eec37383e2c5e340259bf1edee6d0e`.
- 149 theorems in all. The lane used 19 Lean runs; this pass used 2. The full suite was deliberately not run.

## Owed

**Payload status (30 November):** item 3 is done: the register step placed `Representation.Perron` as a root of the `Representation` lib with a manifest entry and a checker. Item 8's six statements were read by an independent reader on 30 November (verdict ready); its low points are in INSTALL.md.

1. **Bridge to Mathlib's matrix norm** (finding F10a). Owner: whoever builds row MP's payload at landing (the train integrator). Needs `Mathlib.Analysis.Matrix.Normed` compiled at the pin.
   - Add to `PerronCertificate.lean`, under `attribute [local instance] Matrix.linftyOpNormedRing`, a theorem `rate_step_eq_linfty (M) : rate (step M) = rate M`.
   - Proof: `‖M ^ n‖ = ‖step M ^ n‖`, from `Matrix.linfty_opNorm_eq_opNorm` (with `ContinuousLinearMap.mk (mulVecLin A) = step A` by `ext`) and `step_pow`. Or use `Matrix.linfty_opNorm_def` with `norm_step_le_iff`.
2. **Bridge to `Matrix.IsPrimitive`** (finding F10b). Owner: the same. Needs `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs` compiled at the pin.
   - `Matrix.isPrimitive_iff` (from `@[mk_iff]`) is exactly `(∀ i j, 0 ≤ M i j) ∧ ∃ k > 0, ∀ i j, 0 < (M ^ k) i j`.
   - Add the corollaries `IsPrimitive.exists_pos_eigen` and `IsPrimitive.rate_is_root`, calling `exists_pos_eigen_of_primitive` and `primitive_rate_is_root`.
3. **Placing the modules** at landing. Owner: the train integrator, through `_process/RESULT-WORKFLOW.md`.
   - `ShareMixing` goes into the core module list and audit.
   - `PerronCertificate.lean` goes into the `representation/` package as module `Representation.Perron`, with its lake target. It imports `Representation` and `OperationalSpace.WillemsDissipative`.
   - Then run proof_uses before the render.
4. **Rule-9 fold "the pool law below `Reproduction.Mutation`"** (OWED.md). This is not a derivation. The stock `Mutation.below_always` and `above_always` hold for every `k`, `m`, `w` and every count. The pool form (`below_always_through_pool`) holds only at `k = w + s` and `0 < m, w, d`, so the stock proof cannot be replaced without narrowing it.
   - Edit owed to stock `L/becoming/Becoming/Reproduction.lean`, in the docstring of `Mutation.run`. Add: "It is the course of `ClosedCapture.Drawn.pool ⟨k, m⟩ ⟨0, w⟩` wherever `m`, `w`, `d` are positive (`ShareMixing.run_eq_course`); at `k = w + s` its deviation from the balance is multiplied by exactly `w` each generation (`ShareMixing.mutation_deviation`)."
   - Owner: row MP's payload. Reproduction's owner approves.
5. **Record and chapter lines.** Owner: row MP at landing. The generated pages are not edited by hand.
   - `theories/becoming/results/records/what-discrete-steps-and-whole-amounts-represent.md:36` says "that the rate is the spectral radius" is not shown. Narrow it to: shown for nonnegative webs with a positive eigenvector and for primitive webs (`Representation.Perron.rate_is_spectral_radius`, `primitive_rate_is_root`); for other matrices only `‖μ‖ ≤ rate` (`eigen_abs_le_rate`).
   - `mutation-and-the-balance-it-sets.md` ("Next: Mutation both ways"): point it to `ShareMixing.uniform_forgetting` and `forgets_iff`.
   - `08-METHOD` Loops row (about lines 525-533): primitive webs now have a positive eigenvector at their rate. The settling of proportions is proved only for two kinds (`uniform_forgetting`, `bracketed`).
6. **Row SY** (owner: row MP, as a message to SY's session). `ShareMixing.pool_gap` is the count face of `TwoStateFlow.tv_gen`, the 2×2 determinant. Do not build it twice. A fold is possible after both land.
7. **Row KP** (owner: row MP, a kernel-page line):
   - `pool_gap` is a case of `Drawn.cross` and `Drawn.rearrange_eq`, and `Mutation.run` is a case of the pool (`run_eq_course`).
   - `rate_eq_of_eigen` is a case of `Representation.rate` and `vanishes_iff`.
   - `storage_of_left_profile` is a case of `Willems.sublevel_certifies_kernel`.
8. **Independent read** (owner: the integrator's reader). This pass's six new Mathlib-side statements have not been read by anyone who did not write them: `abs_rowsum_le`, `norm_step_le_iff`, `norm_complex_mulVec_le`, `complex_pow_mulVec_eigen`, `eigen_abs_le_rate`, `rate_is_spectral_radius`.
9. **Not proved, unowned** (no further MP round, by Ren's "finish"):
   - The Perron root's simplicity and its strict dominance over the other eigenvalues.
   - A nonnegative eigenvector at the rate in the reducible case.
   - Gelfand equality for matrices without a positive eigenvector.
   - Strict monotonicity in the strengths (`rate_mono` is non-strict).
   - The settling of `n`-kind proportions.
   - `countReinforced_rises`.
   - The `K` threshold of `selectThenMix`.
   - The golden-ratio limit and the Hilbert-distance reading of gap over spread.
