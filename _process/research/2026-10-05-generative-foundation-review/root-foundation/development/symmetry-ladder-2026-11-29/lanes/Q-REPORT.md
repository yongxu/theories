# Lane Q (push lane of BRIEF-6): quantum gap, faithfulness, fixed points, multiplicative domain

AI-written, 29 November 2026. Saved by the coordinating session from the lane's final message, because the harness refused the lane's own write. Work copy `lanes/Q/joined/`; edited only `GeneratorExchange.lean`, `KrausConserved.lean`, `SchwarzGap.lean`; `ReflectionPairing.lean` recompiled unchanged. Nothing landed.

Counts: pushed 8 rows (G3, G4, G5, G25, G26, G27, G28, G29), wall 1 row (G39), derived 2 (G57, G58), plus the shared trace lemma and seven walls inside pushed rows. Recorded: G27 necessity (needs uniqueness of Kraus representations through the Choi matrix, not in the operator layer). No public name renamed, removed or restated; none of lane M's 14 new `SymmetryLadderD` names clashes.

## Rows

| Row | Outcome | New theorems, statement in one line |
|---|---|---|
| item 1 (trace lemma) | pushed | `psd_eq_zero_of_trace_mul_posDef : IsPosSemidef P → IsPosDef Q → (P * Q).trace = 0 → P = 0` |
| G4 | pushed; `faithful_of_unital` a case | `dualFaithful_iff_posDef : DualFaithful Φ ↔ IsPosDef (Φ.apply 1)`; `ampDamp_faithful_not_unital` (amplitude damping faithful, `Φ(1) = diag(34/25, 16/25) ≠ 1`); `faithful_of_unital` keeps its statement and is this call at `Φ(1) = 1` |
| G5 | (a) pushed, (b) wall | (a) `fixed_iff_commute_of_faithful_state : Φ ρ = ρ → IsPosDef ρ → (Φ* A = A ↔ ∀ i, A Kᵢ = Kᵢ A)`; its case `fixed_iff_commute_of_unital` is Arias–Gheondea–Gudder as stated in the citing papers; corollaries `fixed_square_of_faithful_state`, `covariant_of_fixed_of_faithful_state`. (b) `wall_fixed_not_covariant`: `wallChannel` fixes `A3` and at `X = \|1⟩⟨1\|` is not covariant under `A3` |
| G5, walls for (a) | walls | `faithful_state_wall` (`\|0⟩⟨0\|` invariant and PSD but not PD; `A3` fixed and not commuting); `wallChannel_no_faithful_state` from (a); `ampDamp_faithful_without_faithful_state` (the two faithfulness premises differ). Amplitude damping is not a wall for (a)'s conclusion: its fixed set equals its commutant |
| G25 | pushed, wall | `gap_eq_zero_iff_mul_right`; `gap_conjTranspose_eq_zero_iff_mul_left` for the left form; wall `ampDamp_left_mul_wall` (zero gap alone does not give the left form) |
| G26 | pushed, wall, docstring fix | `multDomain` a `StarSubalgebra`; `mem_multDomain_iff_mul`; `multDomainHom : →⋆ₐ[ℂ]`; wall `conj_multDomain_ne_fixed` (the multiplicative domain is not the fixed set) |
| G58 | derived, bound pushed | `mem_iterZeroGap_iff_forall` and the propagation lemma `mem_iterZeroGap_succ` need no faithfulness; `iterZeroGap_stable_from_sq` (constant from step `(card n)^2`, by calling `Becoming.Kernel.Enriched.antitone_chain_stabilizes`); `iterZeroGap_stabilizes`, `zeroGap_iterates_stabilize` now calls; `zeroGap_iterates_stabilize_by_sq` the explicit bound |
| G3 | pushed | `stableZeroGap` a Subalgebra equal to `⨅ k, iterZeroGap Φ k` and to step `n²`; under `DualFaithful`, `stableAut : stableZeroGap Φ ≃ₐ[ℂ] stableZeroGap Φ`, and `stable_automorphism` (into, injective, onto, multiplicative). Amplitude damping: stable set `!![c, d; 0, c]`, not closed under `ᴴ`, map `d ↦ (4/5)d` |
| G29 | pushed | `trace_conj_eq_iff_commute`; `heisenberg_fixed_iff_commute_of_isometry` needs only `Uᴴ U = 1` |
| G27 | sufficiency pushed, wall; necessity recorded | `covariant_of_mixing`; `covariant_of_phase` its diagonal case; wall `phase_modulus_wall` (phases equal to 2) |
| G39 | walls | `reflect_keep_wall_ha`, `reflect_keep_wall_hb`, `trace_conj_wall_hU`; also `reflect_keep_iff_commute` (no axioms) |
| G28 | pushed, wall; old theorem a case | `ampDampFam_symmetry_without_conserved` for every `a² + b² = 1` with `b ≠ 0`; wall `ampDampFam_wall_b_zero`; `ampDamp_eq_family`; `ampDamp_symmetry_without_conserved` the case `a = 4/5`, `b = 3/5` |
| G57 | derived | `adjoint_one`, `commutator_sum_sq` (the `B = A` case of `intertwine_sum_sq`, which moved), `commutator_sum_sq_by_intertwine`, `ampDamp_Z_covariant` (via the mixing law) now calls |
| G73 | wording fixed | module head and `mem_iterZeroGap_iff` docstring: faithfulness is used only to identify the chain with the iterates' zero-gap sets |

## Builds and axioms

All final builds exit 0, no warnings or errors.

| File | Theorems | Definitions |
|---|---|---|
| `GeneratorExchange` | 14 → 34 | 6 → 10 |
| `KrausConserved` | 22 → 30 | 8 → 13 |
| `SchwarzGap` | 45 → 90 | 9 → 14 |
| `ReflectionPairing` | 1 → 1 | 2 → 2 |

`axioms/LaneQAxioms.lean` prints 83 declarations: 81 on `propext`, `Classical.choice`, `Quot.sound`; `reflect_keep_iff_commute` and `reflect_keep_of_keep` on none; no `sorryAx`. 10 Lean runs (3 failed development builds of `KrausConserved`).

## Public names

Every declaration's statement compared with `joined/`: none changed. `SymmetryLadderI.intertwine_sum_sq` moved from `SchwarzGap` into `KrausConserved` with the same full name and statement. `SymmetryLadderF.Zm_conjTranspose` and `SymmetryLadderF.ampDamp_kraus_phase` are aliases of new `SymmetryLadderD` lemmas. `DualFaithful` and `psd_eq_zero_of_add_eq_zero` moved to another section of `SchwarzGap`, names unchanged. `SchwarzGap` now imports the landed core module `Becoming.Kernel.Enriched`.

## Page edits proposed (THE-LADDER.md, not edited)

Line 70: `trace_conj_eq_of_commute` is one direction of an iff; the Heisenberg form needs only `Uᴴ U = 1`. Line 100 (finding F): conservation does not give covariance (`wall_fixed_not_covariant`); under a faithful invariant state, fixed means commuting; cite Choi "as stated in Johnston's note and Rahaman §1"; say "through `fixed_and_sq_iff_commute_of_hermitian`". Line 118 (finding I): the "half closed" question is closed by `stableAut`; faithfulness is exactly `Φ(1) > 0`; the chain stops by step `n²`. Line 128: drop the stable-action, faithful-witness and bound items. Line 160: what remains open is a witness of strict nesting and the converse of `conj_zeroGap_top` (G30).

## Doubtful

`dualFaithful_iff_posDef` has no source found. The G5(a) faithful-state form is cited only for its unital case. No independent reader has checked these proofs or docstrings.
