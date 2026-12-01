# The sixth part: completeness critic (Fable), 30 November 2026

*Saved by the row SY session from the workflow's structured output. Read-only critic; ran no Lean.*

## PAR: at its end = False

The main law is at its end: `readings_iff_evenClosed` and `potential_set_iff_evenClosed` need no decidability, no premise on the listing and none on the parity, and the count forms are cases of them. The double negation in the two-claim form is walled exactly (`two_form_iff_wem`, given `fe`), and `CountedApart` for every type is walled to a separation principle and to not-not-WEM (given `pe`). Two premises still end in prose, which the brief says is not an end: `stable` of `readings_of_uniform_form`, and `apart` of `evenClosed_iff_two_apart` with `distinct` kept. RESULT.md says the reader findings were handed to the join and not acted on. I checked the reader's route for `apart` by hand and it holds in sketch: the four points of `Prop x ((A -> Bool) (+) (B -> Bool))` are distinct by the first component or the side; under not-WEM every map `Prop -> Bool` is constant (`wem_of_separating`); then `not A` makes the first two inseparable and `not B` the last two; `Z` gives `not A` through `evalLeft a`, and a pair is decoded as in `two_form_gives_de_morgan`.

**Remaining.** 1. `two_form_distinct_gives_nn_wem (pe) (fe) (h : forall K C S k, Distinct S.claims -> EvenClosed S k -> Z or Pair) : not not (forall Q : Prop, not Q or not not Q)`, and beside it `(forall C x y, not x = y -> not forall e : C -> Bool, e x = e y) -> h`. That brackets the Distinct-only form between the separation principle and not-not-WEM. Whether it equals the separation principle stays open and goes in the register.
2. `uniform_readings_iff_solvability`: the form of `readings_of_uniform_form` without `stable`, at `Unit`, is equivalent to SOLV (`forall Q, exists C' A P w, Q <-> exists phi, Potential parityGroup P w phi`). Beside it, the one-premise wall `(h : form without stable) (ss : forall C' A P w, not not (exists phi, Potential ..) -> exists phi, Potential ..) : forall Q, not not Q -> Q`. The docstring should say that SOLV gives neither WEM nor DNE (three-world fork, argued), so no named decision principle is reachable; that argued part is a register entry.
3. `even_of_unseparated_needs_conj`: four claims of `Bool x Bool`, all counted, even parity. The all-true clause holds, the indicator of one claim meets `respects`, and it is odd. The module head now reads as if two different premises were walled; both walls hit the all-true clause.
4. Walls for `add` and `conj` of `nn_interpolate` and for `closed` of `evenClosed_uniform_form` (one counted claim with odd parity). Drop the redundant premise `zero` of `nn_interpolate`.
5. Register entries, not docstring prose, for the three argued model facts: not-not-WEM is unprovable (sheaves on the reals); the separation principle holds in finite Kripke models; SOLV fails on the two-world chain.

## CHI: at its end = True

Every clause of the brief's end has a theorem, by the module head and the signatures I opened (the lane report was cut off, so this rests on those, not on the lane's words). The k-fold channel is `iterChannel Φ k : KrausChannel (Fin k → ι) n n`, with `iterChannel_apply` and `iterChannel_adjoint_eq`. Choi at every step is `gap_iterChannel`, `coe_zeroGap_iterChannel` (the right multiplicative domain of `Φ.adjoint^[k]`) and `coe_multDomain_iterChannel` (the two-sided one). The stable set with no premise is `stableZeroGap_eq_iInf_zeroGap`. The two-sided `stableMultDomain` equals it exactly where the stable set is closed under the conjugate transpose (`stableMultDomain_toSubalgebra_eq_iff`), with amplitude damping as the wall. The false target (one unital iterate gives a unital channel) is walled by `square_unital_wall`, and its strongest true form is `iterChannel_apply_one_iff_minimalPeriod_dvd`. Each premise of nesting and stabilisation has a wall (shift, `bounce3`, `swing4`).

**Remaining.** Nothing inside the item. One join is owed across items: under `Φ.apply ρ = ρ` with `ρ` positive definite, `(stableMultDomain Φ).toSubalgebra = stableZeroGap Φ`. It is one call of `stableMultDomain_toSubalgebra_eq_iff` with RAH's `conjTranspose_mem_stable_of_faithful_state`. It is not a statement of the tree, and its scratch check was built against an older `PeripheralSpectrum.lean`.

## RAH: at its end = True

All four parts are theorems under a faithful invariant state: (i) `gap_eq_zero_of_peripheral` and `peripheral_le_stable`; (ii) `disjoint_stable_decaying`; (iii) `isCompl_stable_decaying`; (iv) `spectrum_stable_eq`. The unital case is Rahaman's. Beyond the brief, the splitting peripheral ⊕ decaying holds for every channel (`isCompl_peripheral_decaying`), and (iii) has an exact condition (`isCompl_stable_decaying_iff`, `stable_eq_peripheral_iff`). The premise has walls that meet every other premise (amplitude damping, lazy gambler, flip), and it is shown sufficient and not necessary (`absorb_split_without_faithful_state`). No spectral machinery was left out, so the brief's fallback clause did not apply. I checked the mathematics of the power bound, the nilpotent step and the two-sided disjointness by hand; they are sound.

**Remaining.** Nothing inside the item. Two corrections to the telling:
- The head says the faithful-state forms "were not found in `review/LITERATURE.md`". They are known in substance (see frontier), and the head should cite or name that literature.
- The reading of Rahaman's two-sided `M_{E^∞}` as `stableZeroGap` "is not a theorem here". With the CHI join above it becomes one, and the join file should state it.

## RES: at its end = True

(a) Under a least period `j + 1`, `resAct_faithful_of_least` gives that it divides the scale, that residues act alike exactly modulo it, and that `residueGroup j` acts faithfully. `exists_leastPeriodOf_of_listed` and `resAct_faithful_of_list` find it under a list and decisions against the list. (b) The wall is exact, not one-way: `resFaithful_iff_wem_deceq` (every law, axiom-free: WEM together with decided equality of every type), `resFaithful_listed_iff_decEq`, `resFaithful_decEq_iff_wem`, `resFaithful_iff_agree_decided`. The form holds up to a double negation, and `period_decided_without_holds_iff` shows the list is needed. (c) `residue_period` and `finite_residue_period` give `ZMod (j + 1)` acting faithfully; the period is `orderOf`, and on a finite core the lcm of cycle lengths; `kernel_iso` gives the kernel as maps. I opened the signatures and they say what the head says.

**Remaining.** Nothing.

## KRA: at its end = True

(i) `kraus_unitary_freedom` on one index type, and `kraus_two_way_freedom` and `kraus_isometric_freedom` on two, with no trace preservation and with the size wall. (ii) `covariant_iff_mixing` and `covariant_iff_conj_mixing` are iffs whose reverse half calls the landed `covariant_of_mixing`. (iii) `zeroGap_eq_top_iff_conj` is G30 with no premise. The Gram step is proved, with an ℓ² wall for dropping both finiteness premises. The unitarity premises are walled. The one recorded item (a common phase family for unitaries commuting up to a phase) is outside the brief's three ends. I checked that it is true and routine: both transposed mixings keep the kernel of `c ↦ ∑ c i • K i`, commute on its orthogonal complement because conjugation by `U V` and by `V U` agree, and can be set to the identity on the kernel.

**Remaining.** Nothing of the brief. One recorded statement beyond it, still prose: for `K : ι → Matrix n n ℂ` and unitaries `U`, `V` with `U * V = ω • (V * U)`, if the map of `K` is covariant under both, then there are commuting unitaries `u`, `v` on the index that mix `K` for `U` and for `V`. With `exists_common_phase_family_iff` that gives a common phase family. It needs the restriction of a mixing to the row space of `krausRows K`.

## Cross-cutting

Four of the five items are at the brief's end; PAR is not. I read the brief, RESULT.md, the four new module heads and about forty signatures, and ran no Lean. The CHI, RAH, RES and KRA lane reports were cut off in the task text, so for those I judged from the heads and signatures. No reader has checked those heads against the proofs, and no call check was extended to joined-8.

**Joins not made**
1. **CHI–RAH, the one already named.** No file imports both `IteratedChannel` and `PeripheralSpectrum`. A small `StableJoin.lean` should state, under a faithful invariant state:
   - `(stableMultDomain Φ).toSubalgebra = stableZeroGap Φ`;
   - `Subalgebra.toSubmodule (stableMultDomain Φ).toSubalgebra = peripheral Φ`;
   - Rahaman's Thm 2.5 in full, with his two-sided `M_{E^∞}` read as `stableMultDomain`: the automorphism, the splitting and the spectrum.
2. **CHI's iterates against RAH's parts.** None of these is stated:
   - `peripheral (iterChannel Φ (k + 1)) = peripheral Φ` and `decaying (iterChannel Φ (k + 1)) = decaying Φ`, with no premise;
   - `decaying Φ` as the set of `A` with `(iterChannel Φ k).adjoint A → 0`;
   - the spectrum of `(iterChannel Φ k).adjoint` as the `k`-th powers.
   With these, RAH's exact condition for `Φ` and for its powers is one condition.
3. **KRA against CHI and RAH: the zero-gap-everywhere case.** KRA proves `zeroGap Φ = ⊤ ↔ Φ` is a unitary conjugation. The following are not stated (a grep for `= ⊤` and `= ⊥` on stable, peripheral and decaying found nothing):
   - `stableZeroGap Φ = ⊤ ↔ zeroGap Φ = ⊤`;
   - `zeroGap (iterChannel Φ (k + 1)) = ⊤ ↔ zeroGap Φ = ⊤`;
   - `peripheral Φ = ⊤ ↔ decaying Φ = ⊥ ↔ Φ` is a unitary conjugation. This one is true by my argument, not checked in Lean: a power-bounded dual map with all its spectrum on the circle has a subsequence of powers tending to the identity, so its inverse is completely positive.
4. **KRA's freedom against the gap.** There is no theorem that two Kraus families with the same `apply` have the same `adjoint`, gap, zero-gap set, multiplicative domain, stable set, peripheral part and decaying part. `mem_multDomain_iff_commute` is stated through the products `K i * (K j)ᴴ` of one family. `kraus_unitary_freedom` gives the invariance in one line and it should be stated.
5. **KRA's covariance against the sets.** There is no theorem that a covariant channel's symmetry `U` carries `zeroGap`, `stableZeroGap`, `peripheral` and `decaying` to themselves under `A ↦ U * A * Uᴴ` (grep found none).
6. **RES against RAH.** A map `T : S → S` on a finite type is a classical channel. Its dual map is composition with `T`. RES's core and the rest are then RAH's peripheral part and decaying part on diagonal matrices. The peripheral eigenvalues are roots of unity whose orders divide the least period `j + 1`, and `orderOf (corePerm T m)` is the order of the dual map on the stable set. Nothing links the two files. This is the only place the row's group (the residue group) and its spectrum (the peripheral part) would meet.

**Premises with no wall, and prose that is not a theorem**
- **PAR:** `stable`; `apart` with `distinct`; the conjunction clause of `EvenClosed`; `add` and `conj` of `nn_interpolate`; `closed` of `evenClosed_uniform_form`. Three model arguments are prose only (sheaves on the reals, finite Kripke models, the two-world chain).
- **PAR and RES together:** both wall to WEM, but PAR needs `fe` and `pe` as premises and RES needs neither. The reason should be said once, as a sentence: RES quantifies over a type that depends on `Q`, while PAR quantifies over a list, so undecided equality of listed points is its only source and needs extensionality.
- **KRA:** two claims in the head are prose only: "this Gram matrix is the transpose of the Choi matrix" ("not stated in Lean"), and that unitary freedom is "not verified against a source". The brief's item is named after Choi's matrix, and the Lean never defines it. A definition of the Choi matrix and that identity would close the name.
- **RAH:** the necessity of the faithful state is settled (sufficient, not necessary). The exact condition is stated through the peripheral part, not through a premise on the channel one can check without the spectrum; that is as far as it goes.

**Process**
- RESULT.md's four paragraphs follow the heads and should be marked as unread until a reader checks them.
- THE-LADDER.md's retelling is still owed.

## Frontier

Nothing here is a significant new theorem in the literature's sense. What is new is the machine-checked, axiom-audited form and a few exact constructive equivalences. I ran two web searches; the rest is from memory.

**Probably new, but routine**
- **PAR.** The classical content is elementary linear algebra over F₂: a parity hyperplane is a coset of a cut space exactly where 0 or 2 claims are counted. The decidability-free law (`readings_iff_evenClosed`) and the exact calibrations (`two_form_iff_wem`, `counted_form_iff_separated`, `counted_form_gives_nn_wem`) are very likely unwritten. They follow standard Brouwerian-counterexample technique, with points in `(A → Bool) ⊕ (B → Bool)`. Fairly sure they are new as statements; low significance outside constructive mathematics. The intermediate "separation principle" (distinct points are separated by a Bool-valued map), sitting strictly between nothing and not-not-WEM, is the one item worth a constructive-reverse-mathematics reader's eye. It would be settled by asking such a reader, or by searching the Ishihara, Diener and Hendtlass literature on WLEM for an equivalent named principle.
- **RES.** The classical part is textbook: index and period of a monogenic semigroup, `orderOf`, lcm of cycle type. The exact axiom-free calibration (`resFaithful_iff_wem_deceq`, `resFaithful_iff_agree_decided`: a least period for every law is WEM together with decided equality) is probably unwritten in this form. It is in the family of "least number principle is excluded middle" results. Routine.
- **KRA.** `exists_common_phase_family_iff` and the wall `two_symmetries_need_mixing` (two symmetries carried by phases in one Kraus family exactly where the two mixings can be chosen commuting) are a small observation I do not know from the literature. They are routine by simultaneous diagonalisation.
- **CHI.** `oscillation_wall` (for a non-faithful channel the multiplicative domains of the iterates alternate forever) and `iterChannel_apply_one_iff_minimalPeriod_dvd` are small and probably unstated. The second is trivial.

**Known, and should be cited rather than called reasoned here**
- **RAH and CHI under a faithful invariant state.** That the peripheral eigenvectors span a *-algebra on which the dual map is an automorphism, that it splits off the decaying part, and that it equals the stabilised multiplicative domain (the decoherence-free algebra) is known:
  - Carbone and Jenčová, "On period, cycles and fixed points of a quantum channel" (arXiv:1905.00857), work under exactly a faithful invariant state, with the decoherence-free algebra, the multiplicative domain and the peripheral eigenvectors. I saw the abstract-level summary only, not the theorem text.
  - Earlier: Frigerio and Verri (1982) for semigroups; Wolf's lecture notes, chapter 6 (from memory).
  - RAH's exact condition "(i) holds exactly where the peripheral part is closed under products" sits beside the attractor-subspace and Choi–Effros-product results: arXiv:2403.12926 and arXiv:2511.17770 (Amato, Facchi, Konderak). The first reports that the attractor subspace equals a Choi–Effros decoherence-free algebra exactly for faithful dynamics.
  - To settle it: open section 2 of 1905.00857 and the main theorems of 2403.12926, and compare them with `stable_eq_peripheral` and `peripheral_le_stable_iff_mul`.
  - RAH's one-sided results under `DualFaithful` alone (a stable decaying matrix is nilpotent; the one-sided stable set of amplitude damping does not split) I do not know from the literature, because the one-sided set is not the usual object. Moderately sure they are new; minor.
- **KRA (i)–(iii).** Unitary freedom is Nielsen and Chuang, Thm 8.2. Covariance as a unitary action on the Kraus index is standard in the covariant-channel literature. G30 is the standard fact that a unital completely positive map multiplicative on all of M_n is a unitary conjugation. The Gram lemma is standard. The value is that the pinned Mathlib lacked it.
- **CHI's core.** Choi (1974) applied to powers, and Rahaman (2017), Cor 2.4 and Thm 2.5.

Sources:
- [Carbone, Jenčová: On period, cycles and fixed points of a quantum channel](https://arxiv.org/pdf/1905.00857)
- [Decoherence-free algebras in quantum dynamics](https://arxiv.org/pdf/2403.12926)
- [Asymptotic dynamics in the Heisenberg picture: attractor subspace and Choi-Effros product](https://arxiv.org/html/2511.17770v1)
- [Rahaman: Multiplicative Properties of Quantum Channels](https://arxiv.org/pdf/1701.06205)
