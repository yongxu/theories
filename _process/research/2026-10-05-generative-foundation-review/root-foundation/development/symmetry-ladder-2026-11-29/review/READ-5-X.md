# READ-5-X: cross-model read of the board row's "Pushed (29 Nov)" paragraph

Reader X (Sonnet), independent of the authors. Read only; no Lean was run; nothing edited. Paths are under `/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/`. Scope: BRIEF-7 points 1, 2, 3 and 5 (statement against claim, end form reached, walls, vacuity) for each sentence of the board paragraph that says something is proved.

## Result in one paragraph

I opened the Lean statement behind each of the 19 "proved" clauses of the paragraph (Q 5, M 5, C2 4, P 5). **None is wrong, none has a defective wall, none is vacuous.** Every end form the register wrote out (G3, G4, G5(a)(b), G6, G7, G9, G10, G11, G14, G16, G17, G18, G19, G23, G2) is reached as written. Several are exceeded, which the lanes reported (the universe-polymorphic `line_not_edges`, `inCore_iff_reachable` with no list premise, the 2x2 results for every real `a b`). The findings are six places where the board sentence says more than the Lean, plus one end that is not yet stated. The Lean itself is sound at all of them.

Counts: wrong 0; wall defective 0; vacuous 0; narrowed silently 0 in the Lean (one narrowing, finding 2, is in the board sentence only); citation 0 (not in my scope); overstated 6; still short 1. Sound headline clauses: 13 with no remark, 6 sound with a wording remark.

## Findings, most serious first

1. **"walls for every storage premise" (board, P) is overstated: associativity has none.**
   - File: `joined-5/overlay/Becoming/WeightedCourses.lean`, `namespace Walls` (lines about 700 to 1075); module head item 4 says "Each premise of section 1 and of (c) is needed".
   - Category: overstated.
   - Lean: the premises of `Storage.course`, `Storage.cycle`, `no_storage_of_gaining_cycle`, `Conserving.same_net` are `AddLaws M` (a structure of `add_assoc` and `add_comm`), `RightCancellative M`, `Antisymmetric M`. The walls are `course_needs_commuting`, `cancellation_needed`, `antisymmetry_needed`, and `reverse_needed` for `Reversible`.
   - I checked each wall's witness premise by premise. `course_needs_commuting`: `listScale` has associativity (`append_assoc'`), a storage (`lineStore`) and a course, and fails the course bound. `cancellation_needed`: `orScale` meets `AddLaws`, `Antisymmetric`, `Storage` and `Conserving` and fails only `RightCancellative`; the cycle bound and `same_net` both fail. `antisymmetry_needed`: `looseScale` meets `AddLaws` and `RightCancellative` and fails only `Antisymmetric`. `reverse_needed`: `fork` has trivial loops and fails only `Reversible`. All four are sound walls.
   - The gap: `add_assoc` is the other half of `AddLaws`. Every wall keeps it true (`course_needs_commuting` states it as its first conjunct), and no wall shows it is needed.
   - Smallest correction: say "walls for commutativity, right cancellation, antisymmetry and reverse steps" and add "associativity not walled" to the module head. Or add one wall: a non-associative `OrderedScale` on which `Storage.course` fails.

2. **"potential sets characterized" (board, P) is narrower than the sentence.**
   - Files: `WeightedCourses.lean`, `potential_set_of_form`, `form_of_potential_set`, `potential_iff_of_member`.
   - Category: overstated (the narrowing is told in the lane report's "Doubtful" and the module head, not on the board).
   - Lean: `form_of_potential_set {X} {P : Process C A} {w} (rep : ∀ v, X v ↔ Potential parityGroup P w v) : (∀ v₀, X v₀ → ∀ v, X v ↔ ∀ x y, (∃ a, P.step x a y) → addParity (v x) (v₀ x) = addParity (v y) (v₀ y)) ∧ ¬¬((∀ v, ¬ X v) ∨ ∃ v₀ E, ...)`. `potential_set_of_form` is the converse.
   - What the statement says: for processes whose configurations are the claims themselves (no hidden `C'`, no map `ι`), a set is a potential set exactly where it is empty or the "differs alike across a relation" form. The forward direction holds around each member, and as a disjunction only under `¬¬`.
   - The board sentence beside `line_not_edges` covers hidden configurations. The characterization does not. On hidden configurations the readings of potentials are projections of such sets, and no characterization of those is stated.
   - Smallest correction: "potential sets characterized on the claims themselves, up to a double negation".

3. **"conservation without covariance as a wall" (board, Q) hides that the witness is not invertible.**
   - File: `joined-5/symmetry-ladder/KrausConserved.lean:412`, `wall_fixed_not_covariant : wallChannel.adjoint A3 = A3 ∧ wallChannel.apply (A3 * single 1 1 1 * A3ᴴ) ≠ A3 * wallChannel.apply (single 1 1 1) * A3ᴴ`.
   - Category: overstated.
   - What the statement says: a fixed (conserved) observable `A3 = diag(0, 1/2, 1)` for which `Φ(A X Aᴴ) = A Φ(X) Aᴴ` fails. It is the wall for `covariant_of_fixed_of_faithful_state`. Its witness fails exactly that theorem's premise "a faithful invariant state exists" (`wallChannel_no_faithful_state`), and meets the rest.
   - What the board implies: conservation does not give the symmetry. `A3` is not unitary, and not invertible. The docstring says "this leaves open whether a fixed unitary or its exponentials give covariance". For the unitary case the question the ladder asks is still open.
   - Smallest correction: "a conserved non-invertible observable without covariance as a wall (the unitary case is open)".

4. **"every line of the Mermin–Peres square outside the potential form" (board, P) is true, and it is a flip-symmetry fact.**
   - Files: `WeightedCourses.lean`, `oddCount_not_readings`, `readings_flip`, `parity_value_flip`, `MerminPeres.line_not_edges`.
   - Category: overstated (scope of the reading, not of the Lean).
   - Lean: `oddCount_not_readings (S : ParitySystem K C) {k} (odd : oddOver S.claims (S.counts k) = true) : ¬ ∃ C' A P w ι, ∀ v, S.support k v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)`. `line_not_edges` is its call with `line_counts_odd` (`rfl` on the three cells).
   - The reason is that the readings of potentials are closed under flipping every value (`Potential.translate true`), while a parity constraint on an odd number of claims is not. The theorem uses nothing else about the square. A single-cell constraint "`v c = false`" is outside the potential form for the same reason. The hypothesis is satisfiable (each line counts three cells), so it is not vacuous.
   - The docstring says that the whole square is not outside the form: its global set is empty, and the empty set is a potential set (`no_potential_of_point`). The board sentence leaves this out.
   - Smallest correction: add "(because a potential set is flip-closed; the square as a whole is not outside, its global set being empty)".

5. **"the core is what is reachable at every step, with no list premise" (board, C2) drops the scale premise.**
   - File: `joined-5/overlay/Becoming/RecurrentCore.lean:135`, `inCore_iff_reachable {T} {k} (scale : IdempotentScale T k) {x} : InCore T k x ↔ ∀ n, Law.Reachable T n x`.
   - Category: overstated.
   - The list premise of the register's end form (G19) is gone, which is what the register asked. It is replaced by `IdempotentScale T k`, and the board sentence reads as if there were no premise. `InCore T k` is defined per `k` (`coarser T k x = x`), so a scale is needed. Where none exists (`Nat.succ`, `succ_no_idempotent_scale`) the statement has no instance. The earlier board clause "an idempotent scale exactly where orbits share a pre-period and a period" (`idempotent_scale_iff`) says when one exists, but the two clauses are not joined.
   - Smallest correction: "the core at an idempotent scale is what is reachable at every step, with no list".

6. **"`Recurrence.present_forgets` as its case" (board, C2) is a case by statement.**
   - File: `ReturnInReadings.lean:206`, `present_forgets_as_case`; `Law.present_forgets` at `L/becoming/Becoming/Recurrence.lean:769`.
   - Category: overstated.
   - I compared the two signatures. They are the same statement, and `present_forgets_as_case` is proved by one call of `blind_from_every_step` at `T := Law.withHistory next`, `q := Prod.fst`. So the new theorem is a restatement proved by the general one. `Law.present_forgets` itself is unchanged and keeps its own proof (`revisits_from`). The lane's "Doubtful" says this, and the board omits it. On `main` the call goes the other way.
   - Smallest correction: "`Law.present_forgets`'s statement restated as a case (the original keeps its proof until `blind_from_every_step` is moved into `Recurrence`)".

7. **Still short: the end of the "double negation" claim is stated by prose only.**
   - File: `SymmetryLadder.lean:301`, `closure_symm_gives_dne : (∀ (S : Type) R, (∀ P, Closed R P → Closed R (¬ P ·)) → ∀ x y, «所闭» R x y → «所闭» R y x) → ∀ Q : Prop, ¬¬Q → Q`.
   - Category: still short.
   - I checked the proof. The witness `DNE.step Q` meets `neg` given `¬¬Q` in both cases, and the forced course back gives `Q`. The Lean states one direction. "This is the end of the axiom-free form" also rests on "classically the converse holds outright", which is a docstring sentence only. I checked by hand that it holds: the reach-set of `y` is closed, so under `neg` its negation is closed, which gives the return at once with `¬¬`-elimination.
   - End form in one line: `(∀ Q : Prop, ¬¬Q → Q) ↔ (∀ (S : Type) R, (∀ P, Closed R P → Closed R (¬ P ·)) → ∀ x y, «所闭» R x y → «所闭» R y x)`.
   - A second, smaller remark: the wall is universal. It is not a per-relation statement, and the board does not claim one.

## Sound as told (no remark beyond the above)

- Q: `dualFaithful_iff_posDef : DualFaithful Φ ↔ IsPosDef (Φ.apply 1)` is a true iff for a `KrausChannel` (the structure carries `tp`). `DualFaithful` is the faithfulness of the dual map on PSD matrices, so "faithfulness of a channel" is shorthand. `ampDamp_faithful_not_unital` meets `Φ(1) = diag(34/25, 16/25)`. `fixed_iff_commute_of_faithful_state` is exactly the register's G5(a). `faithful_state_wall` has `|0⟩⟨0|` invariant and PSD, and fails only positive definiteness; the fixed `A3` does not commute. `multDomain : StarSubalgebra`, `mem_multDomain_iff_mul` (both sides, all `X`) and `multDomainHom : →⋆ₐ` are as told. `iterZeroGap_stable_from_sq` holds with no faithfulness, from the kernel's `antitone_chain_stabilizes` at `f 0 = n²`; I checked `iterZeroGap_succ_eq_of_eq`. `stableAut : stableZeroGap Φ ≃ₐ[ℂ] stableZeroGap Φ` under `DualFaithful`; the stable set is not `*`-closed for amplitude damping.
- M: `baezFong_thm3` (all distributions `μ`, both `f` and `f²` kept, diagonal commutes) is Baez–Fong Thm 3 as `LITERATURE.md` S2 states it; the transposed convention is explained. `gaps_sum_tendsto` has only `Stochastic P` and `P f = f`. `gaps_sum_tendsto_classes` has any `ClassReps` and limit `∑ classLimit c i (f c - f i)²`. `classReps_exists` supplies the representatives, so no premise is hidden. `exists_recurrent`, `conserved_eq_sum_classes` and `sum_conserved_classes` are mutually inverse as the docstring says. `tv_coarsen_iter_gen`, `tv_tendsto_zero_iff_gen` and `coarsen_fixed_iff_gen` hold for all real `a b`, a superset of the stochastic two-state chains. `signed_lock_wall`: `signedL` has rows summing to one, only state 2 absorbing, every state reaching it, `f` conserved and zero at the absorbing state, and a negative entry; the conclusion `f = 0` fails at state 0, so only nonnegativity fails. `three_ends_wall` and `swap_square_wall` are sound (`three_ends_wall` for `(m, M) = (0, 1)` only, which is what a wall needs).
- C2: `rd_mod`, `division_unique`, `idempotent_scale_iff` (the iff of G18 exactly), `coreLaw_inverse`, `coreFamily_two_sided`, `coreFamily_residue`, `residueGroup` with all five laws and `resAct_mul`, `resAct_inv`, `coreFamily_eq_resAct`, and `blind_from_every_step` (the register's G17 end form exactly, `j ≤ N + l.length` included). The audit shows `with_axioms: {}` for all six core modules (`core-build-5.log`).
- P: `biconj_le_both : ConjOf' M κ f g₀ → ConjOf M κ f k → ConjOf' M κ h k → ∀ t, M.le (f t) (h t) ∧ M.le (h t) (f t)` is the register's G9 form. `klCost_biconj` and `logMoment_biconj` really call `biconj_le_both` and `triconj_le_both`. `exists_potential_iff` and `CycleEdges.potential_iff` are exact iffs.

## Read and not read

Read: the board paragraph, `BRIEF-7.md`, `REGISTER.md` rows G1–G29 and G58, the four lane reports, `RESULT.md`, and the Lean statements (most proofs) behind the 19 headline clauses in `SchwarzGap`, `KrausConserved`, `MarkovConserved`, `LocksAndSpread`, `OpennessStorage` (lock law only), `TwoStateFlow`, `CoarserSteps`, `RecurrentCore`, `ReturnInReadings`, `WeightedCourses`, `SymmetryLadder`, `ConjugatePairing`, `ConjugateDV`. Not read: `GeneratorExchange`, `ReflectionPairing`, `StorageExists`, `RealStorage`; the walls for G26, G25, G28, G27, G37, G38 and `reduced_law_needed` (not in the board paragraph); `review/LITERATURE.md` beyond S2 (no citation check was my scope). Nothing was compiled or run.
