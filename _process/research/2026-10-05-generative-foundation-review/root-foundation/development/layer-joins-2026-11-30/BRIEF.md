# Row LJ: joins between the layers — shared brief for the lanes

## What we are doing, and why this row

The repository maps 道理 / wisdom formally: a zero-axiom relational core (`Becoming.*`, Lean's `Init`
only) and Mathlib-side packages for finite probability (`ObservationalFidelity`), base-norm spaces
(`OperationalSpace`), finite-dimensional quantum operators (`QuantumOperatorLayer`) and cross-layer
instances (`UniversalKernel`). The fronts call these L1, L2, L3.

On 30 November 2026 Ren asked why there are layers, and whether they are nature, representation, or
more unified. A read of the Lean found that some joins between them are carried by proof terms (one
blindness theorem called on quantum states; one base-norm data-processing inequality with two models)
and four are not. Ren said "Yes, claim it" to proving the missing joins. This row proves them, each
as a statement that could fail. A join that turns out narrower than stated here is a result: report
the narrower form exactly; do not bend the statement to pass.

Lean root (call it L): `experiments/integrated-correction/general-framework/generative-basis/lean`.

## Rules for every lane

- Write ONLY inside your own lane folder `tmp/layer-joins-2026-11-30/<lane>/`. Edit no existing file
  anywhere. Do not commit, stage, branch, or touch git. Do not touch `.lake`.
- Compile ONLY your one file, ONLY like this (it reads the built libraries and writes nothing):
  `cd L && /Users/ren/theories/tmp/round-a-1129/leanq.sh lake +leanprover/lean4:v4.30.0-rc2 env lean /Users/ren/theories/tmp/layer-joins-2026-11-30/<lane>/LayerJoins/<File>.lean`
  Never run `lake build`, never plain `lake` without the `+leanprover/lean4:v4.30.0-rc2` pin, never a
  test suite, a gate, or a checker script. This Mac is shared by many sessions; a full build takes
  hours and a wrong-toolchain build deletes shared libraries. A run may take a minute or more under
  load; run it in the foreground with a long timeout and do not start a second while one is alive.
- Your file imports only landed modules (they are built). Namespace `LayerJoins`.
- House style of the Mathlib-side packages (a strict scan enforces it): every declaration named and
  non-private; no `lemma`, `class`, `opaque`, `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`,
  no unnamed `instance`. Only Lean's three standard axioms may appear. Add at the end of the file
  `#print axioms <headline>` for each headline theorem and report what it prints.
- A statement's doc comment says what is proved and its premises, nothing more. If a theorem is an
  unfolding of an existing lemma, say "a recognition" in its doc comment.
- Sweep before saying something is absent: grep the owning module for an existing lemma before
  proving a helper. Prefer a CALL of an existing theorem to a second proof; the point of each lane
  is that the join is carried by a proof term that calls the other side's theorem. Name in your
  report, per headline, which existing theorems its proof calls.
- No word limit on the report. Return it as plain text: the final file path, the exact final
  statements (copied from the file), what compiled (the last compiler output), the `#print axioms`
  output, which target statements hold as written, which hold narrower (exact form), which you
  could not prove (and where it stops), and anything you found that contradicts this brief.

## Lane A — `A-sure/LayerJoins/SureSafety.lean`: what is sure is relational

Imports: `ObservationalFidelity`, `Becoming.Viability` (and what they need).
Known: `ObservationalFidelity.FinKernel X Y`, `FinDist`, `pushKernel`, `iterKernel` (line 512:
`iterKernel K (n+1) p = pushKernel K (iterKernel K n p)`), `diracDist`; core `Generative.Process`,
`Generative.Trace`, `Becoming.Reach`, `Becoming.Viability.Kernel P guard s := ∀ t, Reach P s t → guard t`,
`Becoming.Viability.Certificate`.

Targets:
1. `supportProcess K : Generative.Process X Unit` with step `s _ t` iff `0 < (K s).w t`.
2. `support_iterKernel`: `0 < (iterKernel K n (diracDist s)).w t` iff there is a trace of
   `supportProcess K` from `s` to `t` with exactly `n` steps.
3. `sure_iff_kernel` (headline): for a decidable guard,
   `Becoming.Viability.Kernel (supportProcess K) guard s` iff for every `n` the mass that
   `iterKernel K n (diracDist s)` puts outside the guard is `0`. No premise beyond finiteness and
   decidable equality.
4. `certificate_gives_sure`: a core `Certificate (supportProcess K) guard C` with `C s` gives the
   right side of 3. Its proof must call the core's certificate-to-kernel theorem (find it in
   `Becoming/Viability.lean`) and then 3; it must not redo the induction.
5. `same_support_same_sure`: two kernels with the same support relation have the same sure-safe
   configurations for every guard.
6. `support_forgets_amounts` (sharpness): two explicit kernels on `Bool` with the same support, a
   guard, a start and a step count at which the masses outside the guard differ (so "safe with
   probability at least 1 − ε" for some ε in (0,1) holds of one and fails of the other).
Fails if: 3 needs a premise beyond those named.

## Lane B — `B-sharp/LayerJoins/SharpCompatibility.lean`: a joint table exactly where two sharp readings commute

Imports: `OperationalSpace.Models.QuantumL3` (which brings `QuantumOperatorLayer`).
Known: `OperationalSpace.JointEffectCompatible` (`Classicality.lean:184`), `effectOfMatrix`
(`QuantumL3.lean:552`), `rieszHerm` and its lemmas, `l3_pauli_not_joint_effect_compatible`
(`QuantumL3.lean:601`, shows how a joint table of functionals becomes matrices),
`QuantumOperatorLayer.IsPosSemidef` and its lemmas in `QuantumOperatorBase.lean` (among them
`exists_gram`, `conj`, `eq_zero_of_trace_eq_zero`, `trace_eq_zero_iff`, `apply_eq_zero_of_diag_zero`),
`commuting_observables_joint_dist` (one direction, for families).

Targets:
1. `sharp_joint_iff_commute` (headline): for `P Q : Matrix n n ℂ` (finite `n`) each Hermitian with
   `P * P = P`, `Q * Q = Q`:
   `JointEffectCompatible (quantumBaseNormSpace n) (effectOfMatrix P ..) (effectOfMatrix Q ..) ↔ P * Q = Q * P`.
   Mathematics of the hard direction: a joint table gives `G` with `0 ≤ G ≤ P` and `0 ≤ G ≤ Q`;
   `(1 − P) G (1 − P)` is positive and `≤ (1 − P) P (1 − P) = 0`, so with `G = L† L` one gets
   `L (1 − P) = 0`, hence `G = G P = P G`; likewise `(P − G)` is positive, `≤ 1 − Q`, so it is
   annihilated by `Q`, giving `P Q = G = Q P`.
2. Stretch, state it only if proved: the same iff with only `P` sharp and `Q` any effect matrix
   (`0 ≤ Q ≤ 1`). If the stretch holds, 1 is its call.
3. `pauli_break_is_case`: `¬ JointEffectCompatible … projZ0Effect projXPlusEffect` obtained as a call
   of 1 plus the non-commutation of the two projectors (so the landed Pauli break is a case).
Fails if: the hard direction needs more than sharpness of both, or the effect-level predicate
admits a table the matrix argument does not cover. Report exactly where.

## Lane C — `C-context/LayerJoins/ContextJoin.lean`: the core's no-global-assignment, called on the classical model; the square shown by the quantum model

Imports: `Becoming.Context`, `Becoming.Quantum`, `OperationalSpace.Models.QuantumL3`,
`ObservationalFidelity`.
Known (zero-axiom core): `Becoming.Contextual`, `Contextual.Glues`, `Contextual.Respects`, `Local`,
`NoGlobal`, `Contextual.not_glues`, `Square.Cell`, `Square.Line`, `Square.support`,
`Square.local_`, `Square.noGlobal` (check the exact namespaces in `Becoming/Context.lean`);
`Becoming/Quantum.lean`: integer `Mat4`, its own `mul`, `obs : Cell → Mat4`, `obs_sq`,
`row_commute`, `column_commute`, `row_product`, `column_product`, `rowProduct`, `columnProduct`.

Targets:
1. `readoutWorld`: for readouts `obs : C → U → V` and any `within`, the `Contextual U K C V` whose
   contexts all show `obs c u`. `readoutWorld_glues`: it glues at every `u`.
2. `classical_respects_none` (headline, classical half): if `Local within support` and
   `NoGlobal support`, then at no point `u` does the readout world respect `support`. Its proof is a
   call of `Contextual.not_glues` with 1 (or of `NoGlobal` directly; say which and why).
3. `classical_not_sure`: for every `p : FinDist U` and decidable `support`, if the contexts are a
   finite type `K`, the masses of "context k's support fails" sum over `k` to at least `1`; hence
   some context holds with probability strictly below `1`. (No distribution over points shows a
   contextual family surely.)
4. `classical_no_square`: 2 at `Square.support`, a call of `Square.noGlobal`.
5. `toComplex : Mat4 → Matrix (Fin 4) (Fin 4) ℂ` (entrywise cast) and `toComplex_mul`: the cast of
   the core's `mul` is the matrix product. Then `quantum_square_lines`: for each line the product of
   its three cast observables is `1` or `-1` by the line's parity — proved by `toComplex_mul` and a
   CALL of the core's `row_product` / `column_product`, not by recomputing 4×4 products. Also the
   cast observables are Hermitian and square to `1` (from `obs_sq`), and commute along a line
   (from `row_commute`, `column_commute`).
6. `quantum_square_sure`: for every `ρ : DensityState (Fin 4)` and every line, the trace of the
   line product times `ρ.mat` is `1` or `-1` by the parity: every state shows every line's parity.
7. `square_separates` (headline): the conjunction of 4 (for every finite `U`, every readout family,
   every point) and 6.
Fails if: 5 cannot be made a call (then say it is a recomputation), or the core's `Same` relation
(entrywise equality as a `Prop`) does not transport without function extensionality problems
(`funext` is fine on the Mathlib side).
What this lane does NOT claim: that `JointEffectCompatible` fails for some pair of the nine
(lane B's iff plus the core's `off_line_anticommute` would give it; add it as
`square_off_line_incompatible` only if lane B's statement is available to you as text and you can
prove the anticommuting-implies-not-commuting step for the cast; otherwise leave it and say so).

## Lane D — `D-diagonal/LayerJoins/DiagonalImage.lean`: the classical model is exactly the diagonal states

Imports: `OperationalSpace.Models.QuantumL3`.
Known: `QuantumOperatorLayer.DensityState`, `diagState` (`QuantumCommutativeBridge.lean:50`),
`diagState_mat`, `IsPosSemidef.diag_nonneg`, `l3_commutative_recovers_l2`.

Targets:
1. `diagonal_iff_classical` (headline): for `ρ : DensityState U`,
   `(∀ i j, i ≠ j → ρ.mat i j = 0) ↔ ∃ p : ObservationalFidelity.FinDist U, ρ = diagState p`.
2. `commutes_with_diagonals_iff_classical`: `ρ.mat` commutes with every diagonal 0/1 projector
   `Matrix.diagonal (fun k => if k = i then 1 else 0)` iff `ρ` is in the image of `diagState`.
3. `diagState_injective`.
Fails if: the image is strictly smaller than the diagonal states.
