| caller (file:line) | claimed callee | in proof text | matched as / note | claim made at |
|---|---|---|---|---|
| `Becoming.SymmetryLadder.kept_unseen_kept (SymmetryLadder.lean:147)` | `triconj_le_both` | yes | triconj_le_both | LADDER 29, 54; RESULT 20 |
| `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:113)` | `triconj` | yes | triconj | RESULT 20 ("which is triconj plus conj_unique") |
| `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:113)` | `conj_unique` | yes | conj_unique | RESULT 20 |
| `Becoming.SymmetryLadder.Storage.course (SymmetryLadder.lean:490)` | `WeightedCourses.Storage.course` | yes | WeightedCourses.Storage.course | LADDER 31, 76, 176; RESULT 22, 31 |
| `Becoming.SymmetryLadder.Storage.cycle (SymmetryLadder.lean:496)` | `WeightedCourses.Storage.cycle` | yes | WeightedCourses.Storage.cycle | same |
| `Becoming.SymmetryLadder.no_storage_of_gaining_cycle (SymmetryLadder.lean:501)` | `WeightedCourses.no_storage_of_gaining_cycle` | yes | WeightedCourses.no_storage_of_gaining_cycle | same |
| `Becoming.SymmetryLadder.conserving_of_two_way (SymmetryLadder.lean:513)` | `WeightedCourses.conserving_of_two_way` | yes | WeightedCourses.conserving_of_two_way | same |
| `Becoming.SymmetryLadder.Conserving.course (SymmetryLadder.lean:519)` | `WeightedCourses.Conserving.course` | yes | WeightedCourses.Conserving.course | same |
| `Becoming.SymmetryLadder.Conserving.same_net (SymmetryLadder.lean:525)` | `WeightedCourses.Conserving.same_net` | yes | WeightedCourses.Conserving.same_net | same |
| `Becoming.SymmetryLadder.dissipative_is_storage (SymmetryLadder.lean:566)` | `WeightedCourses.dissipative_is_storage` | yes | WeightedCourses.dissipative_is_storage | same |
| `Becoming.SymmetryLadder.Storage.pullback (SymmetryLadder.lean:576)` | `WeightedCourses.Storage.pullback` | yes | WeightedCourses.Storage.pullback | same |
| `SymmetryLadderRealStorage.course_by_weighted (RealStorage.lean:70)` | `WeightedCourses.Storage.course` | yes | WeightedCourses.Storage.course | LADDER 76; RESULT 56 |
| `SymmetryLadderRealStorage.cycle_nonneg_by_weighted (RealStorage.lean:76)` | `WeightedCourses.Storage.cycle` | yes | WeightedCourses.Storage.cycle | LADDER 76; RESULT 56 |
| `Becoming.WeightedCourses.Specker3.noGlobal (WeightedCourses.lean:401)` | `Potential.cycle` | yes (dot notation .cycle) | cycle | LADDER 35 ("follow from the potential law") |
| `Becoming.WeightedCourses.CHSH4.noGlobal (WeightedCourses.lean:438)` | `Potential.cycle` | yes (dot notation .cycle) | cycle | LADDER 35 |
| `Becoming.WeightedCourses.CycleEdges.even_of_potential (WeightedCourses.lean:476)` | `Gluing.Cycle.met_iff_even` | yes (bare name, namespace opened) | met_iff_even | LADDER 35 |
| `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:69)` | `dvObjective_le_riskSensitiveValue` | no | indirect through Becoming.ConjugateDV.fits_kl_logMoment | LADDER 54 |
| `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:69)` | `dvObjective_tiltedLaw` | yes | dvObjective_tiltedLaw | LADDER 54 |
| `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:69)` | `donsker_varadhan_isLUB` | no |  | LADDER 21, 144 ("is the landed donsker_varadhan_isLUB in conjugate form") |
| `Becoming.ConjugateDV.conj_eq_logMoment (ConjugateDV.lean:150)` | `conj_unique` | yes | conj_unique | LADDER 21 ("By uniqueness") |
| `Becoming.ConjugateDV.conj'_eq_klCost (ConjugateDV.lean:157)` | `conj'_unique` | yes | conj'_unique | LADDER 21 ("By uniqueness") |
| `Becoming.SymmetryLadder.entails_iff_within_kernel (SymmetryLadder.lean:175)` | `postFixed_guardBoxOp_iff` | yes | postFixed_guardBoxOp_iff | LADDER 60 |
| `Becoming.SymmetryLadder.not_entails_of_kernel (SymmetryLadder.lean:190)` | `entails_iff_within_kernel` | yes | entails_iff_within_kernel | LADDER 60 ("re-derives Closed.not_entails from it") |
| `SymmetryLadderG.gap_zero_by_markov (OpennessStorage.lean:265)` | `spread_eq_zero` | yes | spread_eq_zero | LADDER 98; RESULT 94 |
| `SymmetryLadderG.square_fixed_iff_gap_zero (OpennessStorage.lean:272)` | `avg_sq_of_conserved` | yes | avg_sq_of_conserved | LADDER 98; RESULT 94 |
| `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:308)` | `square_fixed_iff_gap_zero` | yes | square_fixed_iff_gap_zero | LADDER 98; RESULT 94 ("from the two") |
| `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:308)` | `gap_zero_iff_const_along` | yes | gap_zero_iff_const_along | same |
| `SymmetryLadderF.conserved_and_square_iff_by_kraus (KrausConserved.lean:379)` | `fixed_and_square_iff_commute` | no | indirect through SymmetryLadderF.fixed_and_sq_iff_commute_of_hermitian | LADDER 100 ("a proof term that calls the quantum law") |
| `Becoming.RecurrentCore.core_erased_eq (RecurrentCore.lean:130)` | `Law.Lossless.cancel` | yes | Law.Lossless.cancel | LADDER 104 ("by calls of Recurrence's laws") |
| `Becoming.RecurrentCore.coreLaw_lossless (RecurrentCore.lean:125)` | `Law.lossless_of_returns` | yes | Law.lossless_of_returns | LADDER 104 (same sentence) |
| `SymmetryLadderI.classical_gap_of_conserved (SchwarzGap.lean:299)` | `avg_sq_of_conserved` | yes | avg_sq_of_conserved | LADDER 118 |
| `SymmetryLadderI.commutator_sum_sq_by_intertwine (SchwarzGap.lean:132)` | `intertwine_sum_sq` | yes | intertwine_sum_sq | LADDER 118 ("the same sum at B = A") |
| `Becoming.ReturnInReadings.family_blind_on_open_course (ReturnInReadings.lean:263)` | `blind_on_open_course` | yes | blind_on_open_course | LADDER 122; RESULT 129 |
| `Becoming.ReturnInReadings.never_returns_of_unfolds (ReturnInReadings.lean:490)` | `Unfolds.never_returns` | no | indirect through Becoming.ReturnInReadings.stages_new_of_unfolds | LADDER 122 |
| `Becoming.ReturnInReadings.blind_on_open_course (ReturnInReadings.lean:159)` | `revisits_within` | yes | revisits_within | LADDER 162 ("is Recurrence's revisits_within") |
| `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:115)` | `reads_orbit` | yes | reads_orbit | LADDER 162 ("carried back by reads_orbit") |
| `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:115)` | `idempotent_scale_of_list` | yes | idempotent_scale_of_list | LADDER 162 ("the third part's core theorem at the reduced law"; callee read as the list theorem) |
| `SymmetryLadderReflection.reflectionPairing (ReflectionPairing.lean:30)` | `reflections_keep_mutually` | yes | reflections_keep_mutually | RESULT 51 |
| `SymmetryLadderJ.eq_zero_of_absorbing_as_case (LocksAndSpread.lean:127)` | `eq_zero_of_reach_set` | yes | eq_zero_of_reach_set | RESULT 123 ("the lock law and its case") |

39 claims, 35 yes, 4 other
