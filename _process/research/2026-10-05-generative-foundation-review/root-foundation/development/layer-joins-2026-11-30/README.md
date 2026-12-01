# Row LJ: joins between the layers (study folder)

Board row LJ, claimed 30 November 2026 at Ren's word (`sources/15-codex-theory-conversations/2026-11-30-why-are-there-layers.md`). Five Mathlib-side Lean modules, each a join between the zero-axiom relational core and the probability or operator packages that the fronts call L1, L2 and L3. They are installed as the package `LayerJoins` at `experiments/integrated-correction/general-framework/generative-basis/lean/layer-joins/`, each with a checker and a receipt, and recorded as `joins-between-the-layers`. This folder keeps the lanes' brief and the independent reader's wording.

`BRIEF.md` is the lanes' shared brief with the first round's frozen targets; `BRIEF2.md` is the further round's. The files:

| File | What it proves, in the independent reader's words |
|---|---|
| `SureSafety.lean` | For a finite Markov kernel, a guard is surely kept (the law at every step puts zero mass outside it) from a point exactly when the point lies in the core's `Viability.Kernel` of the kernel's support process, and from any initial law exactly when every point it charges does (`sure_iff_kernel`, `sure_from_law`). A core `Certificate` gives this by one call (`certificate_gives_sure`); the verdict depends on the support alone (`same_support_same_sure`); two kernels with one support differ in the one-step probability of leaving the guard (`support_forgets_amounts`). Path measures and what must eventually happen are not treated. |
| `SharpCompatibility.lean` | On the finite-dimensional quantum base-norm space, a Hermitian idempotent effect and any effect have a joint table (`JointEffectCompatible`) exactly where their matrices commute (`sharp_effect_joint_iff_commute`, `sharp_effect_joint_iff_commute_all`; both sharp: `sharp_joint_iff_commute`). `pauli_break_is_case` has the statement of the landed `l3_pauli_not_joint_effect_compatible` and is a call of the general theorem; the landed theorem itself is untouched. |
| `ContextJoin.lean` | For the core's Mermin–Peres observables cast to complex 4×4 matrices: each line's eight joint spectral projectors form an orthogonal projection family (`lineProj_isOrthoProjFamily`) whose Born distribution, equal to the operator layer's `orthoProjDist`, puts mass one on the core's support of the line in every density state (`quantum_line_sure`), with marginals that agree at a cell shared by two lines (`lineDist_agree`); two cells' projector effects have a joint table exactly where a core line holds both (`square_joint_iff_same_line`, through `SharpCompatibility` and the core's `line_commute` and `off_line_anticommute`); and no distribution over deterministic context-free readouts on a finite type of points reproduces all six lines' joint outcome distributions of any density state (`square_not_classical`). The classical half (`classical_respects_none`) is a recognition: the definition of `NoGlobal` at a readout. The complex line products are calls of the core's `line_product`; only the symmetry of the integer observables is checked by evaluation (`obs_symm`). |
| `DiagonalImage.lean` | A density state is `diagState` of a finite distribution exactly where its off-diagonal entries vanish, equivalently where it commutes with every diagonal 0/1 projector in the computational basis, and `diagState` is injective. |
| `ClassicalFamilies.lean` | In the finite-dimensional quantum model, an effect is jointly measurable with every computational-basis projector exactly where its matrix is diagonal in that basis (`joint_with_basis_iff_diagonal`, through `SharpCompatibility` and the matrix lemma `commute_basisProj_iff_offDiag_zero`, placed below `DiagonalImage`'s commutation theorem, now its call). Any family containing those projectors is pairwise jointly measurable exactly where all its members are diagonal. Every pair of effects is jointly measurable exactly where the index type has at most one element. Two unsharp effects can be jointly measurable without commuting (`unsharp_joint_without_commuting`). |

## How it was checked

Each file was compiled alone against the built libraries (`lake +leanprover/lean4:v4.30.0-rc2 env lean <file>`, `ContextJoin.lean` with a scratch `.olean` of `SharpCompatibility.lean` on the search path), by its implementer and again by the row's session: no errors, no warnings, no `sorry`; every headline on Lean's three standard axioms, `classical_respects_none` and `classical_no_square` on none. No build, test suite or gate was run. One independent reader, who wrote none of it, read all five files against the definitions, the first four in three rounds and the fifth in one; the table above is that reader's wording. The first round's quantum half of `ContextJoin.lean` (a trace identity that used only `Tr ρ = 1`) was withdrawn after the first read and replaced.

## Still not joined

1. No general theorem links the core's `NoGlobal` and `JointEffectCompatible`; the link is proved on the square model only.
2. On a general base-norm space it is not shown that all pairs of effects are compatible exactly where the state space is a simplex. `ClassicalFamilies.lean` proves the form inside the quantum model and one basis; it does not tie the diagonal effects to a basis-free classical sub-model (a commutative subalgebra in any basis).
3. Classical models whose outcomes are random given the point are not excluded; only deterministic context-free readouts are.
4. Joint measurability beyond pairs has no operational predicate; a line's triple exists as a projection family and a distribution.
5. The cast observables are not compared with `QuantumOperatorLayer`'s own Pauli matrices.
6. There is no quantum analogue of the support process.
7. What must eventually happen ("with probability one" against "on every course") and path measures are not treated.
8. `supportProcess` is not related to the landed `UniversalKernel.detProcess (pushKernel K)`.
9. Rule 9 for `SharpCompatibility.lean`: `l3_pauli_not_joint_effect_compatible` and `pauli_xz_no_joint_povm` are not yet calls of the general theorem.

## Owed

Rule 9 for `SharpCompatibility` (item 9 above), at the next renewal of the operator and operational packages' receipts; the cells of the canonical map's §3.3 table brought to what is proved, after row NPC's retirement of the cross-layer conjunctions.
