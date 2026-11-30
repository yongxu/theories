# Index of the front's proved claims

*AI-written, 30 November 2026. One line per proved claim of [FRONT.md](FRONT.md), in its order. Paths are in `joined-9/` (stored as `.lean.txt`); `core` is `overlay/Becoming/`, `ml` is `symmetry-ladder/`. Core files have an empty axiom report; Mathlib-side files use at most `propext`, `Classical.choice` and `Quot.sound`.*

## 1. What returns is where a group lives

- What the scale fixes is what returns: `inCore_iff_returns`, core/RecurrentCore.lean:194; a determined law at an idempotent scale.
- Powers act as residues, onto: `coreFamily_eq_resAct`, core/RecurrentCore.lean:466; any member of the core family.
- Not always faithfully: `resAct_not_faithful`, core/RecurrentCore.lean:772; the three-cycle at scale 6.
- Faithful modulo the least period: `resAct_faithful_of_least`, core/RecurrentCore.lean:1210; `j + 1` the least period of the law on the configurations that return at scale `m + 1`; it divides `m + 1`, and the residues modulo it act faithfully.
- The least period found: `resAct_faithful_of_listed`, core/RecurrentCore.lean:1787; a list holding those configurations; for each listed `x` and each `s` with `1 ≤ s < m + 1`, decided whether `x` in them implies that `s` steps bring `x` back.
- The faithful form for every law is weak excluded middle with decided equality: `resFaithful_iff_wem_deceq`, core/RecurrentCore.lean:2196; every law on every type of one universe; `ResFaithful` asks for some modulus `r ≥ 1`.
- Classically, `ZMod r` acts faithfully: `residue_period`, ml/ResiduePeriod.lean:162; any map, any scale `m + 1`; `r` the least period.
- The nonzero spectrum of composition with the law: `compEigen_iff_of_onto`, ml/ResidueSpectrum.lean:237; some number `N` of steps brings every configuration onto a cycle (`OntoCycles T N`; an idempotent scale gives it, `ontoCycles_of_scale`, and a finite space has one, `exists_ontoCycles`); no injectivity; `c ≠ 0`; the finite form `compEigen_iff`, ml/ResidueSpectrum.lean:253.
- Periods are spectral exponents: `period_iff_spectral_exponent_of_onto`, ml/ResidueSpectrum.lean:261; `OntoCycles T N`.
- The residue group's order in the spectrum: `residue_order_spectral`, ml/ResidueSpectrum.lean:301, and `residue_order_least_exponent`, ml/ResidueSpectrum.lean:319; an idempotent scale `m + 1`, least period `j + 1` on the core, any configuration space; register J6's end form `comp_eigen_pow_least`, ml/ResidueSpectrum.lean:310; on a finite space with the faithful `ZMod (j + 1)`, `finite_residue_spectrum`, ml/ResidueSpectrum.lean:333.
- The classical channel's dual map makes every matrix diagonal: `classical_adjoint`, ml/ResidueSpectrum.lean:386; a finite space with decided equality, Kraus operators `|T s⟩⟨s|`; an eigenvector for a nonzero eigenvalue is diagonal, `classical_eigenvector_diagonal`, ml/ResidueSpectrum.lean:405.
- Its nonzero spectrum: `classical_spectrum_iff`, ml/ResidueSpectrum.lean:460, in Mathlib's spectrum by `mem_spectrum_adjointLin_iff`, ml/ResidueSpectrum.lean:355; all of modulus one with peripheral eigenvectors, `classical_eigen_peripheral`, ml/ResidueSpectrum.lean:448.
- The residue group's order on the channel: least positive common exponent of the spectrum of modulus one, `residue_order_least_peripheral_exponent`, ml/ResidueSpectrum.lean:495; least positive number of steps of the dual map fixing the peripheral part, `classical_peripheral_least_order`, ml/ResidueSpectrum.lean:544; the scale and least period as above; the dual map keeps the peripheral part (`adjoint_mem_peripheral`, ml/PeripheralSpectrum.lean:1072).
- Its decaying part: `classical_decaying_iff`, ml/ResidueSpectrum.lean:556; the matrices whose diagonal vanishes at every configuration that returns.
- Its peripheral part is what the dual map fixes in `j + 1` steps: `classical_peripheral_iff_fixed`, ml/ResidueSpectrum.lean:612; explicitly the diagonal matrices of the functions `f` with `f ∘ T^[j + 1] = f`, `classical_peripheral_iff_diagonal`, ml/ResidueSpectrum.lean:641, which are the functions read after the scale, `s ↦ g (T^[m + 1] s)`, `classical_peripheral_iff_after_scale`, ml/ResidueSpectrum.lean:662; an idempotent scale `m + 1`, least period `j + 1` on the core.
- Its stable set: `classical_stable_iff`, ml/ResidueSpectrum.lean:723, from its zero-gap set `classical_gap_eq_zero_iff`, ml/ResidueSpectrum.lean:694; the matrices whose column at each configuration in the range of `T` vanishes off the diagonal; it holds the peripheral part, `classical_peripheral_le_stable`, ml/ResidueSpectrum.lean:741; a finite space with decided equality.
- The stable set is the peripheral part exactly where `T` is onto: `classical_stable_eq_peripheral_iff`, ml/ResidueSpectrum.lean:757; exactly where every configuration returns, `classical_stable_eq_peripheral_iff_returns`, ml/ResidueSpectrum.lean:801; and exactly where the classical channel has a faithful invariant state, `classical_faithful_state_iff`, ml/ResidueSpectrum.lean:812 (one way through RAH's `stable_eq_peripheral_of_faithful_state`, ml/PeripheralSpectrum.lean:1613); a finite space with decided equality.
- When a scale exists: `idempotent_scale_iff`, core/CoarserSteps.lean:319; all orbits share a pre-period and a period.
- Returning is reachability at every step: `returns_iff_reachable_of_returning_after`, core/RecurrentCore.lean:236; every orbit returns from one common step on.
- The older statement as one call: `returns_iff_always_reachable_as_case`, core/RecurrentCore.lean:523; a list holds every configuration. The landed `Law.returns_iff_always_reachable` keeps its own proof.

## 2. Every finite reading goes blind on an open course

- A consistent listed reading eventually returns: `eventually_returning`, core/ReturnInReadings.lean:143; the reading commutes with a reduced law, a list holds its values.
- Every finite family is blind: `family_blind_on_open_course`, core/ReturnInReadings.lean:338; the readings take values in a listed space, no iterate of the start returns. Landed as `Law.family_blind_on_open_course` in `Becoming/Recurrence.lean`.
- From every step on, one reading: `blind_from_every_step`, core/ReturnInReadings.lean:203; the stages are pairwise different, the reading's values along the course are held by a list; the pair lies within a window the list's length. Landed as `Law.blind_from_every_step` in `Becoming/Recurrence.lean`.
- Together the counters tell apart, each is blind: `successor_witness`, core/ReturnInReadings.lean:554; the successor on the naturals.

## 3. Symmetry and conservation in quantum channels

- Conserved with its square iff commuting: `fixed_and_square_iff_commute`, ml/KrausConserved.lean:170; a trace-preserving Kraus channel, any matrix `A`, with `Aᴴ * A` in place of the square (the Hermitian form: `fixed_and_sq_iff_commute_of_hermitian`, ml/KrausConserved.lean:197).
- A conserved isometry is a symmetry: `covariant_of_fixed_isometry`, ml/KrausConserved.lean:238; `Aᴴ * A = 1`, the dual fixes `A`.
- A conserved Hermitian observable need not generate a symmetry: `wall_conserved_not_symmetry`, ml/KrausConserved.lean:785; the three-state `tiltChannel` at time π (it has no faithful invariant state: `tilt_no_faithful_state`, ml/SchwarzGap.lean:1499).
- Under a faithful invariant state, conserved iff commuting: `fixed_iff_commute_of_faithful_state`, ml/SchwarzGap.lean:681; `Φ ρ = ρ` with `ρ` positive definite.
- The gap is a sum of squares: `gap_eq_sum_sq`, ml/SchwarzGap.lean:150; `∑ Kᵢᴴ Kᵢ = 1`.
- Zero gap iff intertwining: `gap_eq_zero_iff`, ml/SchwarzGap.lean:186; the same.
- Faithfulness iff the image of the identity is positive definite: `dualFaithful_iff_posDef`, ml/SchwarzGap.lean:639.
- The stable automorphism: `stable_automorphism`, ml/SchwarzGap.lean:1256; `DualFaithful Φ`; on the subalgebra `stableZeroGap Φ`, not the whole matrix algebra.
- The channel taken `k` times: `iterChannel`, ml/IteratedChannel.lean:252; its zero-gap set is the right multiplicative domain of `Φ.adjoint^[k]`: `coe_zeroGap_iterChannel`, ml/IteratedChannel.lean:420; its multiplicative domain the two-sided one: `coe_multDomain_iterChannel`, ml/IteratedChannel.lean:432; any channel, no premise.
- The stable set as the meet of the iterates' zero-gap sets: `stableZeroGap_eq_iInf_zeroGap`, ml/IteratedChannel.lean:515; no premise.
- Two parts for every channel: `isCompl_peripheral_decaying`, ml/PeripheralSpectrum.lean:1166; the span of the dual map's eigenspaces for eigenvalues of modulus one, and the matrices whose iterates tend to `0`; no premise.
- Under a faithful invariant state, the stable set is the first part: `peripheral_splitting_of_faithful_state`, ml/PeripheralSpectrum.lean:1735; `Φ.apply ρ = ρ` with `ρ` positive definite; closed under conjugate transpose: `conjTranspose_mem_stable_of_faithful_state`, ml/PeripheralSpectrum.lean:1661.
- On Rahaman's two-sided object: `stableMultDomain_rahaman_of_faithful_state`, ml/StableJoin.lean:281; the same premises; the inverse sends `B` to `Φ.apply (B * ρ) * ρ⁻¹`; the unital case, inverse `Φ.apply`: `stableMultDomain_rahaman_of_unital`, ml/StableJoin.lean:301.
- Unitary freedom: `kraus_unitary_freedom`, ml/KrausFreedom.lean:665; finite families on one index type, rectangular matrices, no trace preservation; `uᴴ * u = 1`.
- Covariance as mixing: `covariant_iff_mixing`, ml/KrausFreedom.lean:789; any matrix `A`; the converse half is the earlier `covariant_of_mixing`.
- Zero gap everywhere exactly at a unitary conjugation: `zeroGap_eq_top_iff_conj`, ml/KrausFreedom.lean:1583; no premise.
- Every matrix peripheral exactly at a unitary conjugation: `peripheral_eq_top_iff_conj`, ml/ChannelJoins.lean:297; no premise; nothing decays exactly there: `decaying_eq_bot_iff_conj`, ml/ChannelJoins.lean:319; every eigenvalue of the dual map of modulus one exactly there: `spectrum_norm_eq_one_iff_conj`, ml/ChannelJoins.lean:333; every matrix stable exactly where every matrix has zero gap: `stableZeroGap_eq_top_iff`, ml/ChannelJoins.lean:225.
- A positive power keeps the two parts: `peripheral_decaying_iterChannel_succ`, ml/ChannelJoins.lean:175; every channel, every `k`, the `(k + 1)`-fold channel; at the 0-fold power exactly at a unitary conjugation: `peripheral_decaying_iterChannel_zero_iff_conj`, ml/ChannelJoins.lean:397.
- The spectrum of a positive power is the powers of the spectrum: `spectrum_adjointLin_iterChannel_succ`, ml/ChannelJoins.lean:194; its part of modulus one likewise: `peripheral_spectrum_iterChannel_succ`, ml/ChannelJoins.lean:203.
- A positive power is a unitary conjugation exactly where the channel is: `conj_iff_iterChannel_succ`, ml/ChannelJoins.lean:369; as zero gap everywhere: `zeroGap_iterChannel_succ_eq_top_iff`, ml/ChannelJoins.lean:378.
- One map, one pair of parts: `peripheral_decaying_eq_of_apply_eq`, ml/ChannelJoins.lean:89; two Kraus families on any finite index types with the same map.
- The symmetry group: `symmetryGroup`, ml/ChannelJoins.lean:616; the unitaries under which the channel is covariant, a subgroup of Mathlib's `unitary (Matrix n n ℂ)`; products by `covariant_mul`, ml/ChannelJoins.lean:452, from covariance under each factor, with no unitarity premise; inverses by `covariant_conjTranspose_self`, ml/ChannelJoins.lean:443.
- Its representation by conjugation: `conjRep`, ml/ChannelJoins.lean:640; the dual map intertwines it: `adjointLin_comp_conjRep`, ml/ChannelJoins.lean:657; for one covariant unitary: `adjoint_conj_of_covariant`, ml/ChannelJoins.lean:468, `Uᴴ * U = 1`.
- Every symmetry keeps each eigenspace of the dual map: `conjRep_mem_eigenspace_iff`, ml/ChannelJoins.lean:668; and each of the zero-gap set, the stable set, the multiplicative domain, the peripheral part and the decaying part: `symmetryGroup_keeps_sets`, ml/ChannelJoins.lean:680; for one covariant unitary `U` with `Uᴴ * U = 1`: `covariant_keeps_sets`, ml/ChannelJoins.lean:588.

## 4. The square gap measures how openness is spent

- The spread falls by the gap: `avg_spread`, ml/OpennessStorage.lean:92; rows sum to one, `P f = f`.
- The summed gaps converge: `gaps_sum_tendsto`, ml/LocksAndSpread.lean:499; `P` stochastic, `P f = f`.
- Their limit is a variance over closed classes: `gaps_sum_tendsto_classes`, ml/LocksAndSpread.lean:749; `P` stochastic, `R` a set of class representatives, `P f = f`. The weights are nonnegative, sum to one and have mean `f i` (`classLimit_nonneg`, `sum_classLimit_eq_one`, `conserved_eq_sum_classes`).
- Conserved readings are values on closed classes: `conserved_eq_sum_classes`, ml/LocksAndSpread.lean:721, and `sum_conserved_classes`, ml/LocksAndSpread.lean:694; the same premises.
- Commutation form: `baezFong_thm3`, ml/MarkovConserved.lean:255; `P` stochastic.
- The chain form as the commutative quantum case: `conserved_and_square_iff_by_kraus`, ml/KrausConserved.lean:881; `P` stochastic; through `fixed_and_sq_iff_commute_of_hermitian`. The classical gap as the diagonal quantum gap: `classical_gap_of_conserved`, ml/SchwarzGap.lean:419.

## 5. Potentials, loops and contextuality

- Potential iff trivial loops: `potential_iff_loops_trivial`, core/WeightedCourses.lean:471; every step reversible with inverse weight, a chosen course from the base to every point; the potential is the products along the chosen courses.
- Specker and CHSH as odd cycles: `Specker3.noGlobal`, core/WeightedCourses.lean:521, and `CHSH4.noGlobal`, core/WeightedCourses.lean:558.
- The boundary with nothing decided: `readings_iff_evenClosed`, core/WeightedCourses.lean:2592; no decidability, no premise on the listing or on the required parity; `EvenClosed`: the all-true assignment has even sum, and assignments with even sum are closed under conjunction.
- Up to a double negation, a sum even under every assignment or the sum of two listed claims: `evenClosed_iff_two`, core/WeightedCourses.lean:2616.
- Without the double negation, weak excluded middle: `two_form_iff_wem`, core/WeightedCourses.lean:3375; the premise `fe` (the two constant maps to `Bool` from a refuted proposition are equal); the form asked of every even-closed context whose counted claims are, up to a double negation, equal or separated by a map to `Bool` (`CountedApart`).
- Two premises located, not walled: for claims listed without repetition, the two-claim form without `CountedApart` lies between the separation principle, which gives it (`distinct_form_of_separated`, core/WeightedCourses.lean:3412), and the double negation of weak excluded middle, which it gives under `pe` and `fe` (`two_form_distinct_gives_nn_wem`, core/WeightedCourses.lean:3509; whether it is exactly the separation principle is open, `review/REGISTER-SIX.md` P1); and the stability premise of the general law `readings_of_uniform_form` (core/WeightedCourses.lean:2400), which parity contexts meet with no premise (`support_stable`, core/WeightedCourses.lean:2526), is reduced exactly, for every set on one claim, to the principle that every proposition is the solvability of a two-valued process (`uniform_readings_iff_solvability`, core/WeightedCourses.lean:2478), which gives double-negation elimination where solvability is stable under double negation (`uniform_readings_give_dne_of_stable_solvability`, core/WeightedCourses.lean:2493); the wall `uniform_form_needs_stable` (core/WeightedCourses.lean:2729) is for the sister theorem without hidden configurations, `potential_set_iff_uniform_form`.
- The exact count: `readings_iff_oddCounted`, core/WeightedCourses.lean:1456; `[DecidableEq C]`.
- Every Mermin–Peres line outside: `MerminPeres.line_not_edges`, core/WeightedCourses.lean:1540.
- The converse is double-negation elimination: `closure_symm_iff_dne`, core/SymmetryLadder.lean:342; over the types of one universe. With the double negation kept, axiom-free: `closure_symm_unrefuted`, core/SymmetryLadder.lean:282.

## 6. A storage exists exactly where no returning course gains

- Finite form: `storage_exists_iff_of_finite`, ml/StorageExists.lean:289; `[Fintype S] [Fintype A]`, real supplies, nonnegative storages.
- Infinitely many actions are not enough: `Fan.no_storage`, ml/StorageExists.lean:213; two states.
- General form: `storage_exists_iff`, ml/StorageExists.lean:105; nonnegative storages, bounded extraction from each state.
- The core bounds: `Storage.course` (core/WeightedCourses.lean:233; needs `AddLaws`: associative and commutative addition) and `Storage.cycle` (250), `no_storage_of_gaining_cycle` (259) (also `RightCancellative`); one-way bounds, not the "exactly where" form.
- Each premise needed: `Walls.assoc_needed` (core/WeightedCourses.lean:1788), `Walls.course_needs_commuting` (1619), `Walls.cycle_needs_commuting` (1694), `Walls.cancellation_needed` (1844), `Walls.antisymmetry_needed` (1881, for the two-way conserving form).

## 7. One conjugate for truth values and for relative entropy

- `Kept` and `Unseen` are conjugates: `kept_conj`, core/SymmetryLadder.lean:134, and `unseen_conj`, core/SymmetryLadder.lean:140; at the truth-valued scale.
- Log-moment and relative entropy over θ are conjugates: `logMoment_conj`, ml/ConjugateDV.lean:73, and `klCost_conj'`, ml/ConjugateDV.lean:136; simplex distributions on a finite support, a full-support prior, `θ > 0`.
- Shared laws: `conj_unique` (core/ConjugatePairing.lean:96), `conj'_unique` (101), `triconj_le_both` (131), `biconj_le_both` (143).
