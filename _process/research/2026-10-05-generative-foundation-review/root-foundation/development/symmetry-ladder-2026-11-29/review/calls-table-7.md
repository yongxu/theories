Call check of the seventh part, against joined-7 (review/scratch/check_calls_7.py). Part 4: the
39 claims of calls-table.md; part 5: the 74 claims of lanes/{Q,M,C2,P}/REPORT.md; part 6: the 56
claims of lanes/{Q3,M3,C3,P3}/REPORT.md, all three re-run unchanged against joined-7; part 7:
the claims of lanes/{MQ4,CP4}/REPORT.md and of the docstrings of the theorems they name.

| part | caller (file:line) | claimed callee | in proof text | matched as / note | claim made at |
|---|---|---|---|---|---|
| 4 | `Becoming.SymmetryLadder.kept_unseen_kept (SymmetryLadder.lean:159)` | `triconj_le_both` | yes | triconj_le_both | LADDER 29, 54; RESULT 20 |
| 4 | `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:131)` | `triconj` | yes | triconj | RESULT 20 ("which is triconj plus conj_unique") |
| 4 | `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:131)` | `conj_unique` | yes | conj_unique | RESULT 20 |
| 4 | `Becoming.SymmetryLadder.Storage.course (SymmetryLadder.lean:730)` | `WeightedCourses.Storage.course` | yes | WeightedCourses.Storage.course | LADDER 31, 76, 176; RESULT 22, 31 |
| 4 | `Becoming.SymmetryLadder.Storage.cycle (SymmetryLadder.lean:736)` | `WeightedCourses.Storage.cycle` | yes | WeightedCourses.Storage.cycle | same |
| 4 | `Becoming.SymmetryLadder.no_storage_of_gaining_cycle (SymmetryLadder.lean:741)` | `WeightedCourses.no_storage_of_gaining_cycle` | yes | WeightedCourses.no_storage_of_gaining_cycle | same |
| 4 | `Becoming.SymmetryLadder.conserving_of_two_way (SymmetryLadder.lean:753)` | `WeightedCourses.conserving_of_two_way` | yes | WeightedCourses.conserving_of_two_way | same |
| 4 | `Becoming.SymmetryLadder.Conserving.course (SymmetryLadder.lean:759)` | `WeightedCourses.Conserving.course` | yes | WeightedCourses.Conserving.course | same |
| 4 | `Becoming.SymmetryLadder.Conserving.same_net (SymmetryLadder.lean:765)` | `WeightedCourses.Conserving.same_net` | yes | WeightedCourses.Conserving.same_net | same |
| 4 | `Becoming.SymmetryLadder.dissipative_is_storage (SymmetryLadder.lean:816)` | `WeightedCourses.dissipative_is_storage` | yes | WeightedCourses.dissipative_is_storage | same |
| 4 | `Becoming.SymmetryLadder.Storage.pullback (SymmetryLadder.lean:826)` | `WeightedCourses.Storage.pullback` | yes | WeightedCourses.Storage.pullback | same |
| 4 | `SymmetryLadderRealStorage.course_by_weighted (RealStorage.lean:70)` | `WeightedCourses.Storage.course` | yes | WeightedCourses.Storage.course | LADDER 76; RESULT 56 |
| 4 | `SymmetryLadderRealStorage.cycle_nonneg_by_weighted (RealStorage.lean:76)` | `WeightedCourses.Storage.cycle` | yes | WeightedCourses.Storage.cycle | LADDER 76; RESULT 56 |
| 4 | `Becoming.WeightedCourses.Specker3.noGlobal (WeightedCourses.lean:450)` | `Potential.cycle` | yes (dot notation .cycle) | cycle | LADDER 35 ("follow from the potential law") |
| 4 | `Becoming.WeightedCourses.CHSH4.noGlobal (WeightedCourses.lean:487)` | `Potential.cycle` | yes (dot notation .cycle) | cycle | LADDER 35 |
| 4 | `Becoming.WeightedCourses.CycleEdges.even_of_potential (WeightedCourses.lean:525)` | `Gluing.Cycle.met_iff_even` | yes (bare name, namespace opened) | met_iff_even | LADDER 35 |
| 4 | `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:73)` | `dvObjective_le_riskSensitiveValue` | no | indirect through Becoming.ConjugateDV.fits_kl_logMoment | LADDER 54 |
| 4 | `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:73)` | `dvObjective_tiltedLaw` | yes | dvObjective_tiltedLaw | LADDER 54 |
| 4 | `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:73)` | `donsker_varadhan_isLUB` | no |  | LADDER 21, 144 ("is the landed donsker_varadhan_isLUB in conjugate form") |
| 4 | `Becoming.ConjugateDV.conj_eq_logMoment (ConjugateDV.lean:154)` | `conj_unique` | yes | conj_unique | LADDER 21 ("By uniqueness") |
| 4 | `Becoming.ConjugateDV.conj'_eq_klCost (ConjugateDV.lean:161)` | `conj'_unique` | yes | conj'_unique | LADDER 21 ("By uniqueness") |
| 4 | `Becoming.SymmetryLadder.entails_iff_within_kernel (SymmetryLadder.lean:239)` | `postFixed_guardBoxOp_iff` | yes | postFixed_guardBoxOp_iff | LADDER 60 |
| 4 | `Becoming.SymmetryLadder.not_entails_of_kernel (SymmetryLadder.lean:257)` | `entails_iff_within_kernel` | no |  | LADDER 60 ("re-derives Closed.not_entails from it") |
| 4 | `SymmetryLadderG.gap_zero_by_markov (OpennessStorage.lean:307)` | `spread_eq_zero` | no |  | LADDER 98; RESULT 94 |
| 4 | `SymmetryLadderG.square_fixed_iff_gap_zero (OpennessStorage.lean:314)` | `avg_sq_of_conserved` | yes | avg_sq_of_conserved | LADDER 98; RESULT 94 |
| 4 | `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:337)` | `square_fixed_iff_gap_zero` | no |  | LADDER 98; RESULT 94 ("from the two") |
| 4 | `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:337)` | `gap_zero_iff_const_along` | no |  | same |
| 4 | `SymmetryLadderF.conserved_and_square_iff_by_kraus (KrausConserved.lean:881)` | `fixed_and_square_iff_commute` | no | indirect through SymmetryLadderF.fixed_and_sq_iff_commute_of_hermitian | LADDER 100 ("a proof term that calls the quantum law") |
| 4 | `Becoming.RecurrentCore.core_erased_eq (RecurrentCore.lean:239)` | `Law.Lossless.cancel` | yes | Law.Lossless.cancel | LADDER 104 ("by calls of Recurrence's laws") |
| 4 | `Becoming.RecurrentCore.coreLaw_lossless (RecurrentCore.lean:234)` | `Law.lossless_of_returns` | yes | Law.lossless_of_returns | LADDER 104 (same sentence) |
| 4 | `SymmetryLadderI.classical_gap_of_conserved (SchwarzGap.lean:419)` | `avg_sq_of_conserved` | yes | avg_sq_of_conserved | LADDER 118 |
| 4 | `SymmetryLadderI.commutator_sum_sq_by_intertwine (SchwarzGap.lean:168)` | `intertwine_sum_sq` | no | indirect through SymmetryLadderF.commutator_sum_sq | LADDER 118 ("the same sum at B = A") |
| 4 | `Becoming.ReturnInReadings.family_blind_on_open_course (ReturnInReadings.lean:338)` | `blind_on_open_course` | yes | blind_on_open_course | LADDER 122; RESULT 129 |
| 4 | `Becoming.ReturnInReadings.never_returns_of_unfolds (ReturnInReadings.lean:755)` | `Unfolds.never_returns` | no | indirect through Becoming.ReturnInReadings.stages_new_of_unfolds | LADDER 122 |
| 4 | `Becoming.ReturnInReadings.blind_on_open_course (ReturnInReadings.lean:215)` | `revisits_within` | no |  | LADDER 162 ("is Recurrence's revisits_within") |
| 4 | `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:143)` | `reads_orbit` | yes | reads_orbit | LADDER 162 ("carried back by reads_orbit") |
| 4 | `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:143)` | `idempotent_scale_of_list` | yes | idempotent_scale_of_list | LADDER 162 ("the third part's core theorem at the reduced law"; callee read as the list theorem) |
| 4 | `SymmetryLadderReflection.reflectionPairing (ReflectionPairing.lean:30)` | `reflections_keep_mutually` | yes | reflections_keep_mutually | RESULT 51 |
| 4 | `SymmetryLadderJ.eq_zero_of_absorbing_as_case (LocksAndSpread.lean:104)` | `eq_zero_of_reach_set` | no | indirect through SymmetryLadderG.eq_zero_of_absorbing | RESULT 123 ("the lock law and its case") |
| 5 | `SymmetryLadderI.faithful_of_unital (SchwarzGap.lean:673)` | `dualFaithful_iff_posDef` | yes | dualFaithful_iff_posDef | Q G4 ("this call at Φ(1) = 1") |
| 5 | `SymmetryLadderI.fixed_iff_commute_of_unital (SchwarzGap.lean:706)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 ("its case") |
| 5 | `SymmetryLadderI.fixed_square_of_faithful_state (SchwarzGap.lean:712)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 ("corollaries") |
| 5 | `SymmetryLadderI.covariant_of_fixed_of_faithful_state (SchwarzGap.lean:720)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 ("corollaries") |
| 5 | `SymmetryLadderI.wallChannel_no_faithful_state (SchwarzGap.lean:1464)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 walls ("from (a)") |
| 5 | `SymmetryLadderI.iterZeroGap_stable_from_sq (SchwarzGap.lean:1036)` | `Becoming.Kernel.Enriched.antitone_chain_stabilizes` | yes | Becoming.Kernel.Enriched.antitone_chain_stabilizes | Q G58 ("by calling") |
| 5 | `SymmetryLadderI.iterZeroGap_stabilizes (SchwarzGap.lean:1056)` | `iterZeroGap_stable_from_sq` | yes | iterZeroGap_stable_from_sq | Q G58 ("now calls") |
| 5 | `SymmetryLadderI.zeroGap_iterates_stabilize (SchwarzGap.lean:1074)` | `zeroGap_iterates_stabilize_by_sq` | yes | zeroGap_iterates_stabilize_by_sq | Q G58 ("now calls") |
| 5 | `SymmetryLadderI.zeroGap_iterates_stabilize_by_sq (SchwarzGap.lean:1063)` | `iterZeroGap_stable_from_sq` | yes | iterZeroGap_stable_from_sq | Q G58 ("the explicit bound") |
| 5 | `SymmetryLadderF.covariant_of_phase (KrausConserved.lean:207)` | `covariant_of_mixing` | yes | covariant_of_mixing | Q G27 ("its diagonal case") |
| 5 | `SymmetryLadderD.ampDamp_symmetry_without_conserved (GeneratorExchange.lean:485)` | `ampDampFam_symmetry_without_conserved` | yes | ampDampFam_symmetry_without_conserved | Q G28 ("the case a = 4/5, b = 3/5") |
| 5 | `SymmetryLadderF.commutator_sum_sq (KrausConserved.lean:132)` | `intertwine_sum_sq` | yes | intertwine_sum_sq | Q G57 ("the B = A case") |
| 5 | `SymmetryLadderF.adjoint_one (KrausConserved.lean:125)` | `adjoint_one` | yes | adjoint_one | Q G57 ("now calls"; the operator layer's lemma by dot notation) |
| 5 | `SymmetryLadderI.commutator_sum_sq_by_intertwine (SchwarzGap.lean:168)` | `SymmetryLadderF.commutator_sum_sq` | yes | SymmetryLadderF.commutator_sum_sq | Q G57 ("now calls") |
| 5 | `SymmetryLadderD.ampDamp_Z_covariant (GeneratorExchange.lean:288)` | `covariant_of_mixing` | yes | covariant_of_mixing | Q G57 ("via the mixing law") |
| 5 | `SymmetryLadderF.Zm_conjTranspose (KrausConserved.lean:373)` | `SymmetryLadderD.Zm_conjTranspose` | yes | SymmetryLadderD.Zm_conjTranspose | Q public names ("aliases") |
| 5 | `SymmetryLadderF.ampDamp_kraus_phase (KrausConserved.lean:378)` | `SymmetryLadderD.ampDamp_Z_phase` | yes | SymmetryLadderD.ampDamp_Z_phase | Q public names ("aliases") |
| 5 | `SymmetryLadderD.spread_eq_zero (MarkovConserved.lean:121)` | `gap_eq_zero` | yes | gap_eq_zero | M G45 ("a call of gap_eq_zero") |
| 5 | `SymmetryLadderG.succ_eq_of_max (OpennessStorage.lean:191)` | `succ_eq_of_local_max` | yes | succ_eq_of_local_max | M G44 ("one-line calls at A = Absorbing P") |
| 5 | `SymmetryLadderG.le_zero_of_absorbing (OpennessStorage.lean:248)` | `le_zero_of_reach_set` | yes | le_zero_of_reach_set | M G44 |
| 5 | `SymmetryLadderG.eq_zero_of_absorbing (OpennessStorage.lean:256)` | `eq_zero_of_reach_set` | yes | eq_zero_of_reach_set | M G44 |
| 5 | `SymmetryLadderG.eq_of_agree_absorbing (OpennessStorage.lean:263)` | `eq_of_agree_reach_set` | yes | eq_of_agree_reach_set | M G44 |
| 5 | `SymmetryLadderG.gap_absorbing (OpennessStorage.lean:281)` | `absorbing_off` | yes | absorbing_off | M G44 ("from absorbing_off") |
| 5 | `SymmetryLadderJ.eq_zero_of_absorbing_as_case (LocksAndSpread.lean:104)` | `SymmetryLadderG.eq_zero_of_absorbing` | yes | SymmetryLadderG.eq_zero_of_absorbing | M G44 ("is a call") |
| 5 | `SymmetryLadderD.conserved_and_square_iff (MarkovConserved.lean:153)` | `conserved_and_square_iff_at` | yes | conserved_and_square_iff_at | M G43 ("one proof, through the gap") |
| 5 | `SymmetryLadderD.conserved_and_square_iff_at (MarkovConserved.lean:131)` | `gap_eq_zero` | yes | gap_eq_zero | M G43 ("from gap_eq_zero and gap_eq_zero_iff_at") |
| 5 | `SymmetryLadderD.conserved_and_square_iff_at (MarkovConserved.lean:131)` | `gap_eq_zero_iff_at` | yes | gap_eq_zero_iff_at | M G43 (same) |
| 5 | `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:337)` | `SymmetryLadderD.conserved_and_square_iff` | yes | SymmetryLadderD.conserved_and_square_iff | M G43 ("are calls") |
| 5 | `SymmetryLadderG.gap_zero_iff_const_along (OpennessStorage.lean:328)` | `gap_eq_zero_iff_at` | yes | gap_eq_zero_iff_at | M G43 ("are calls") |
| 5 | `SymmetryLadderG.gap_zero_by_markov (OpennessStorage.lean:307)` | `SymmetryLadderD.gap_eq_zero` | yes | SymmetryLadderD.gap_eq_zero | M G45 (gap_zero_by_markov now calls gap_eq_zero, the lemma spread_eq_zero calls) |
| 5 | `SymmetryLadderD.square_le_iff_const_along (MarkovConserved.lean:177)` | `square_le_iff_const_along_at` | yes | square_le_iff_const_along_at | M G10 ("square_le_iff_const_along(_at)") |
| 5 | `SymmetryLadderJ.gaps_sum_tendsto_absorbed (LocksAndSpread.lean:868)` | `gaps_sum_tendsto_classes` | yes | gaps_sum_tendsto_classes | M G6 ("a case of the general") |
| 5 | `SymmetryLadderJ.conserved_eq_sum (LocksAndSpread.lean:845)` | `conserved_eq_sum_classes` | yes | conserved_eq_sum_classes | M G7 ("a call through classReps_absorbing, classLimit_absorbing") |
| 5 | `SymmetryLadderJ.conserved_eq_sum (LocksAndSpread.lean:845)` | `classReps_absorbing` | yes | classReps_absorbing | M G7 (same) |
| 5 | `SymmetryLadderJ.conserved_eq_sum (LocksAndSpread.lean:845)` | `classLimit_absorbing` | yes | classLimit_absorbing | M G7 (same) |
| 5 | `SymmetryLadderLaneE.TwoState.coarsen_fixed_iff (TwoStateFlow.lean:309)` | `coarsen_fixed_iff_gen` | yes | coarsen_fixed_iff_gen | M G16 ("calls through P_eq_gen") |
| 5 | `SymmetryLadderLaneE.TwoState.coarsen_fixed_iff (TwoStateFlow.lean:309)` | `P_eq_gen` | yes | P_eq_gen | M G16 |
| 5 | `SymmetryLadderLaneE.TwoState.tv_coarsen_iter (TwoStateFlow.lean:327)` | `tv_coarsen_iter_gen` | yes | tv_coarsen_iter_gen | M G16 |
| 5 | `SymmetryLadderLaneE.TwoState.tv_tendsto_zero_iff (TwoStateFlow.lean:333)` | `tv_tendsto_zero_iff_gen` | yes | tv_tendsto_zero_iff_gen | M G16 |
| 5 | `SymmetryLadderG.spread_absorbing (OpennessStorage.lean:298)` | `spread_eq_zero_of_end` | yes | spread_eq_zero_of_end | M G71 ("kept as a call") |
| 5 | `SymmetryLadderG.position_conserved (OpennessStorage.lean:368)` | `harmonic_not_constant_along_steps` | yes | harmonic_not_constant_along_steps | M G46 ("kept ... as an alias") |
| 5 | `Becoming.CoarserSteps.idempotent_scale_of_image_list (CoarserSteps.lean:328)` | `period_of_image_list` | yes | period_of_image_list | C2 G18 ("through period_of_image_list") |
| 5 | `Becoming.CoarserSteps.idempotent_scale_of_list (CoarserSteps.lean:348)` | `idempotent_scale_of_image_list` | yes | idempotent_scale_of_image_list | C2 G18 ("the cases N = 0") |
| 5 | `Becoming.CoarserSteps.period_of_list (CoarserSteps.lean:263)` | `period_of_image_list` | yes | period_of_image_list | C2 G18 ("the cases N = 0") |
| 5 | `Becoming.RecurrentCore.coreFamily_residue (RecurrentCore.lean:311)` | `coreLaw_orbit_mod` | yes | coreLaw_orbit_mod | C2 G14 ("through coreLaw_orbit_mod") |
| 5 | `Becoming.RecurrentCore.coreFamily_invertible (RecurrentCore.lean:293)` | `coreFamily_two_sided` | yes | coreFamily_two_sided | C2 G14 ("its left half") |
| 5 | `Becoming.ReturnInReadings.blind_on_open_course (ReturnInReadings.lean:215)` | `blind_from_every_step` | yes | blind_from_every_step | C2 G17 ("the case N = 0") |
| 5 | `Becoming.ReturnInReadings.present_forgets_as_case (ReturnInReadings.lean:232)` | `blind_from_every_step` | yes | blind_from_every_step | C2 G17 ("proved by the call") |
| 5 | `Becoming.CoarserSteps.survives_iff_told_apart (CoarserSteps.lean:188)` | `OperationRoles.merged_iff_all_invariant_readings` | no |  | C2 G22 and page edit line 11 ("is ... at coarser T k"; module off the build, lane: "not a new join") |
| 5 | `Becoming.ReturnInReadings.unfolding_new (ReturnInReadings.lean:784)` | `stages_new_of_unfolds` | yes | stages_new_of_unfolds | C2 G34 |
| 5 | `Becoming.ReturnInReadings.unfoldLaw_never_returns (ReturnInReadings.lean:793)` | `unfolding_new` | yes | unfolding_new | C2 G34 ("reproved through Prod.snd and unfolding_new") |
| 5 | `Becoming.RecurrentCore.reaches_returning_of_list (RecurrentCore.lean:465)` | `returns_from_list_length` | yes | returns_from_list_length | C2 G47 |
| 5 | `Becoming.RecurrentCore.returns_from_list_length (RecurrentCore.lean:457)` | `Law.returns_of_reachable` | yes | Law.returns_of_reachable | C2 G47 ("a call of") |
| 5 | `Becoming.RecurrentCore.unlisted_of_never_returns (RecurrentCore.lean:498)` | `orbit_unlisted_of_never_returns` | yes | orbit_unlisted_of_never_returns | C2 G48 ("a call of") |
| 5 | `Becoming.CoarserSteps.periodic_mul (CoarserSteps.lean:218)` | `Identification.periodic_whole` | yes | Identification.periodic_whole | C2 G53 ("a call of") |
| 5 | `Becoming.ReturnInReadings.orbit_succ (ReturnInReadings.lean:395)` | `Law.succ_orbit` | yes | Law.succ_orbit | C2 G55 |
| 5 | `Becoming.ReturnInReadings.succ_never_returns (ReturnInReadings.lean:399)` | `Law.succ_open` | yes | Law.succ_open | C2 G55 |
| 5 | `Becoming.ConjugatePairing.biconj_le_both (ConjugatePairing.lean:143)` | `triconj'` | yes | triconj' | P G9 ("by triconj' and conj'_unique") |
| 5 | `Becoming.ConjugatePairing.biconj_le_both (ConjugatePairing.lean:143)` | `conj'_unique` | yes | conj'_unique | P G9 (same) |
| 5 | `Becoming.SymmetryLadder.unseen_kept_unseen (SymmetryLadder.lean:170)` | `biconj_le_both` | yes | biconj_le_both | P G9 ("calls biconj_le_both") |
| 5 | `Becoming.ConjugateDV.klCost_biconj (ConjugateDV.lean:171)` | `biconj_le_both` | yes | biconj_le_both | P G9 ("calls biconj_le_both") |
| 5 | `Becoming.ConjugateDV.logMoment_biconj (ConjugateDV.lean:182)` | `triconj_le_both` | yes | triconj_le_both | P G9 ("calls triconj_le_both") |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:197)` | `kept_unseen_kept` | yes | kept_unseen_kept | P G50 ("kept_unseen_kept read through ...") |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:197)` | `kept_iff_unseen_of_symm` | yes | kept_iff_unseen_of_symm | P G50 (same) |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:197)` | `kept_congr` | yes | kept_congr | P G50 (same) |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:197)` | `unseen_congr` | yes | unseen_congr | P G50 (same) |
| 5 | `Becoming.WeightedCourses.MerminPeres.line_not_edges (WeightedCourses.lean:1461)` | `oddCount_not_readings` | yes | oddCount_not_readings | P G1 ("case of the general") |
| 5 | `Becoming.WeightedCourses.oddCount_not_readings (WeightedCourses.lean:605)` | `readings_flip` | yes | readings_flip | P G1 ("on readings_flip, parity_value_flip") |
| 5 | `Becoming.WeightedCourses.oddCount_not_readings (WeightedCourses.lean:605)` | `parity_value_flip` | yes | parity_value_flip | P G1 (same) |
| 5 | `Becoming.WeightedCourses.MerminPeres.row_not_edges (WeightedCourses.lean:1472)` | `line_not_edges` | yes | line_not_edges | P G1 ("is a call") |
| 5 | `Becoming.WeightedCourses.CycleEdges.exists_potential_iff (WeightedCourses.lean:560)` | `Gluing.Cycle.met_iff_even` | yes (bare name, namespace opened) | met_iff_even | P G23 ("by met_iff_even") |
| 5 | `Becoming.SymmetryLadder.MapFamily.reaches_symm (SymmetryLadder.lean:392)` | `MapFamily.reaches_symm_iff` | yes (dot notation .reaches_symm_iff) | reaches_symm_iff | P G12 ("is a call") |
| 5 | `Becoming.SymmetryLadder.closed_iff_storage_cost (SymmetryLadder.lean:806)` | `closed_iff_storage_levels` | yes | closed_iff_storage_levels | P G24 ("its case") |
| 5 | `Becoming.SymmetryLadder.not_entails_of_kernel (SymmetryLadder.lean:257)` | `Closed.not_entails` | yes | Closed.not_entails | P G49 ("not_entails_of_kernel := Closed.not_entails ...") |
| 6 | `SymmetryLadderD.heisenberg_fixed_iff_commute_of_isometry (GeneratorExchange.lean:109)` | `heisenberg_fixed_iff_commute` | yes | heisenberg_fixed_iff_commute | Q3 2 ("calls heisenberg_fixed_iff_commute") |
| 6 | `SymmetryLadderD.heisenberg_fixed_iff_commute_of_isometry (GeneratorExchange.lean:109)` | `mul_eq_one_comm` | yes | mul_eq_one_comm | Q3 2 ("with U * Uᴴ = 1 from mul_eq_one_comm") |
| 6 | `SymmetryLadderD.trace_conj_eq_iff_commute (GeneratorExchange.lean:117)` | `Matrix.ext_iff_trace_mul_left` | yes | Matrix.ext_iff_trace_mul_left | Q3 not counted (docstring names it) |
| 6 | `SymmetryLadderI.conj_fixed_iff_commute (SchwarzGap.lean:460)` | `SymmetryLadderD.heisenberg_fixed_iff_commute_of_isometry` | yes | SymmetryLadderD.heisenberg_fixed_iff_commute_of_isometry | Q3 not counted (head item 5 rests on conj_fixed_iff_commute; its docstring cites this) |
| 6 | `SymmetryLadderF.fixed_iff_commute_of_isometry (KrausConserved.lean:229)` | `fixed_and_square_iff_commute` | yes | fixed_and_square_iff_commute | Q3 1 (docstring: "so this is fixed_and_square_iff_commute") |
| 6 | `SymmetryLadderF.fixed_iff_commute_of_isometry (KrausConserved.lean:229)` | `adjoint_one` | yes | adjoint_one | Q3 1 (docstring: "fixed by adjoint_one") |
| 6 | `SymmetryLadderF.covariant_of_fixed_isometry (KrausConserved.lean:238)` | `fixed_iff_commute_of_isometry` | yes | fixed_iff_commute_of_isometry | Q3 1 (docstring: "by fixed_iff_commute_of_isometry") |
| 6 | `SymmetryLadderF.covariant_of_fixed_isometry (KrausConserved.lean:238)` | `covariant_of_commute` | yes | covariant_of_commute | Q3 1 (docstring: "and covariant_of_commute") |
| 6 | `SymmetryLadderI.apply_adjoint_of_gap_zero (SchwarzGap.lean:1232)` | `gap_eq_zero_iff` | yes | gap_eq_zero_iff | Q3 3 (docstring: "(gap_eq_zero_iff)") |
| 6 | `SymmetryLadderI.stableAut_symm_apply (SchwarzGap.lean:1243)` | `apply_adjoint_of_gap_zero` | yes | apply_adjoint_of_gap_zero | Q3 3 (docstring: "(apply_adjoint_of_gap_zero)") |
| 6 | `SymmetryLadderI.stableAut_symm_apply (SchwarzGap.lean:1243)` | `dualFaithful_iff_posDef` | yes | dualFaithful_iff_posDef | Q3 3 (docstring) |
| 6 | `SymmetryLadderI.stable_star_inverse_of_unital (SchwarzGap.lean:1325)` | `gap_conjTranspose_eq_zero_of_unital` | yes | gap_conjTranspose_eq_zero_of_unital | Q3 3 ("on the way") |
| 6 | `SymmetryLadderI.stable_star_inverse_of_unital (SchwarzGap.lean:1325)` | `iterate_adjoint_conjTranspose` | yes | iterate_adjoint_conjTranspose | Q3 3 ("on the way") |
| 6 | `SymmetryLadderI.stable_star_inverse_of_unital (SchwarzGap.lean:1325)` | `apply_adjoint_of_gap_zero` | yes | apply_adjoint_of_gap_zero | Q3 3 |
| 6 | `SymmetryLadderI.gap_conjTranspose_eq_zero_of_unital (SchwarzGap.lean:1289)` | `trace_adjoint_of_unital` | yes | trace_adjoint_of_unital | Q3 3 ("on the way") |
| 6 | `SymmetryLadderI.mem_multDomain_iff_gap_zero_of_unital (SchwarzGap.lean:1302)` | `gap_conjTranspose_eq_zero_of_unital` | yes | gap_conjTranspose_eq_zero_of_unital | Q3 3 ("on the way"; docstring) |
| 6 | `SymmetryLadderI.dualFaithful_of_faithful_state (SchwarzGap.lean:745)` | `psd_eq_zero_of_trace_mul_posDef` | yes | psd_eq_zero_of_trace_mul_posDef | Q3 4 (docstring) |
| 6 | `SymmetryLadderI.fixed_mem_multDomain_of_faithful_state (SchwarzGap.lean:758)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q3 4 (docstring) |
| 6 | `SymmetryLadderI.faithful_state_not_unital (SchwarzGap.lean:803)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q3 7 ("fixed_iff_commute_of_faithful_state applies") |
| 6 | `SymmetryLadderI.faithful_state_not_unital (SchwarzGap.lean:803)` | `classical_apply_eq` | yes | classical_apply_eq | Q3 7 ("helper classical_apply_eq") |
| 6 | `SymmetryLadderJ.gaps_sum_tendsto_spread (LocksAndSpread.lean:904)` | `gaps_sum_tendsto_absorbed` | yes | gaps_sum_tendsto_absorbed | M3 2 ("a call of gaps_sum_tendsto_absorbed") |
| 6 | `SymmetryLadderJ.gaps_sum_tendsto_spread (LocksAndSpread.lean:904)` | `conserved_eq_sum` | yes | conserved_eq_sum | M3 2 (same) |
| 6 | `SymmetryLadderJ.gaps_sum_tendsto_spread (LocksAndSpread.lean:904)` | `sum_absorbLimit_eq_one` | yes | sum_absorbLimit_eq_one | M3 2 (same) |
| 6 | `SymmetryLadderJ.gaps_sum_tendsto_spread (LocksAndSpread.lean:904)` | `two_valued_variance` | yes | two_valued_variance | M3 2 ("through the new two_valued_variance") |
| 6 | `SymmetryLadderJ.telescope_sq (LocksAndSpread.lean:480)` | `SymmetryLadderG.telescope` | yes (bare name, namespace opened) | telescope | M3 6 ("a call of SymmetryLadderG.telescope at m = M = 0") |
| 6 | `SymmetryLadderJ.telescope_sq (LocksAndSpread.lean:480)` | `avgPow_sub` | yes | avgPow_sub | M3 6 ("through avgPow_sub, avgPow_const") |
| 6 | `SymmetryLadderJ.telescope_sq (LocksAndSpread.lean:480)` | `avgPow_const` | yes | avgPow_const | M3 6 (same) |
| 6 | `SymmetryLadderD.const_along_iff_commute (MarkovConserved.lean:212)` | `SymmetryLadderD.const_along_nonzero_iff_commute` | yes (bare name, namespace opened) | const_along_nonzero_iff_commute | M3 7 ("const_along_iff_commute is a call") |
| 6 | `SymmetryLadderLaneE.TwoState.P_eigen_iff (TwoStateFlow.lean:303)` | `gen_eigen_iff` | yes | gen_eigen_iff | M3 8 (docstring: "the case a = b = (1 - l) / 2 of gen_eigen_iff") |
| 6 | `Becoming.CoarserSteps.period_of_image_list (CoarserSteps.lean:242)` | `Learning.lasso_of_held` | yes | Learning.lasso_of_held | C3 2 ("a call of Learning.lasso_of_held") |
| 6 | `Becoming.CoarserSteps.period_of_image_list (CoarserSteps.lean:242)` | `periodic_beyond` | yes | periodic_beyond | C3 2 ("through periodic_beyond") |
| 6 | `Becoming.CoarserSteps.orbit_lasso_of_list (CoarserSteps.lean:278)` | `Learning.lasso_of_held` | yes | Learning.lasso_of_held | C3 2 ("is lasso_of_held with the start raised") |
| 6 | `Becoming.ReturnInReadings.blockRead_not_eventually_periodic (ReturnInReadings.lean:675)` | `blockRead_not_periodic` | yes | blockRead_not_periodic | C3 7 ("from blockRead_not_periodic") |
| 6 | `Becoming.ReturnInReadings.blockRead_not_eventually_periodic (ReturnInReadings.lean:675)` | `Identification.periodic_whole` | yes | Identification.periodic_whole | C3 7 ("through Identification.periodic_whole") |
| 6 | `Becoming.RecurrentCore.core_reach_returns (RecurrentCore.lean:426)` | `MapFamily.reaches_symm` | yes (dot notation .reaches_symm) | reaches_symm | C3 8 ("keeps its MapFamily.reaches_symm proof") |
| 6 | `Becoming.RecurrentCore.core_reach_returns (RecurrentCore.lean:426)` | `inCore_orbit` | yes | inCore_orbit | C3 8 ("derived inside by inCore_orbit") |
| 6 | `Becoming.ReturnInReadings.revisits_from_within (ReturnInReadings.lean:190)` | `revisits_within` | yes | revisits_within | C3 9 (docstring: "the core's pigeonhole lemma revisits_within read from step N") |
| 6 | `Becoming.ReturnInReadings.blind_from_every_step (ReturnInReadings.lean:203)` | `revisits_from_within` | yes | revisits_from_within | C3 9 ("blind_from_every_step is its call") |
| 6 | `Becoming.ReturnInReadings.blind_of_unfolds (ReturnInReadings.lean:761)` | `never_returns_of_unfolds` | yes | never_returns_of_unfolds | C3 10 ("still called by blind_of_unfolds") |
| 6 | `Becoming.ReturnInReadings.unfoldLaw_never_returns (ReturnInReadings.lean:793)` | `unfolding_new` | yes | unfolding_new | C3 10 (docstring) |
| 6 | `Becoming.RecurrentCore.returns_iff_reachable_of_period (RecurrentCore.lean:203)` | `idempotent_scale_iff` | yes | idempotent_scale_iff | C3 X5 ("through idempotent_scale_iff") |
| 6 | `Becoming.RecurrentCore.returns_iff_reachable_of_period (RecurrentCore.lean:203)` | `inCore_iff_returns` | yes | inCore_iff_returns | C3 X5 (docstring) |
| 6 | `Becoming.RecurrentCore.returns_iff_reachable_of_period (RecurrentCore.lean:203)` | `inCore_iff_reachable` | no |  | C3 X5 (docstring) |
| 6 | `Becoming.RecurrentCore.pred_no_uniform_period (RecurrentCore.lean:643)` | `Law.pred_drawn_keeps` | yes | Law.pred_drawn_keeps | C3 X5 ("by Law.pred_drawn_keeps") |
| 6 | `Becoming.RecurrentCore.pred_no_uniform_period (RecurrentCore.lean:643)` | `returns_iff_reachable_of_period` | yes | returns_iff_reachable_of_period | C3 X5 (wall for its premise) |
| 6 | `Becoming.ReturnInReadings.present_forgets_as_case (ReturnInReadings.lean:232)` | `blind_from_every_step` | yes | blind_from_every_step | C3 X6 ("proved by one call of blind_from_every_step") |
| 6 | `Becoming.WeightedCourses.readings_iff_counted (WeightedCourses.lean:1179)` | `readings_of_counted` | yes | readings_of_counted | P3 2 ("the if half readings_of_counted") |
| 6 | `Becoming.WeightedCourses.readings_iff_counted (WeightedCourses.lean:1179)` | `threeCounted_not_readings` | yes | threeCounted_not_readings | P3 2 ("the new step is threeCounted_not_readings") |
| 6 | `Becoming.WeightedCourses.readings_iff_counted (WeightedCourses.lean:1179)` | `oddCount_not_readings` | yes | oddCount_not_readings | P3 2 (docstring: "a count of one is odd") |
| 6 | `Becoming.WeightedCourses.threeCounted_not_readings (WeightedCourses.lean:1094)` | `Potential.and_differences` | yes (dot notation .and_differences) | and_differences | P3 2 ("via Potential.and_differences") |
| 6 | `Becoming.WeightedCourses.potential_set_iff_counted (WeightedCourses.lean:1195)` | `readings_iff_counted` | yes | readings_iff_counted | P3 2 ("the same iff with the claims themselves") |
| 6 | `Becoming.WeightedCourses.Walls.cycle_needs_commuting (WeightedCourses.lean:1615)` | `append_right_cancel` | no | indirect through Becoming.WeightedCourses.Walls.listScale_rightCancellative | P3 1 ("right-cancelling by the new append_right_cancel") |
| 6 | `Becoming.WeightedCourses.potential_set_iff_form (WeightedCourses.lean:703)` | `potential_set_of_form` | yes | potential_set_of_form | P3 3 (docstring) |
| 6 | `Becoming.WeightedCourses.potential_set_iff_form (WeightedCourses.lean:703)` | `form_of_potential_set` | yes | form_of_potential_set | P3 3 (docstring) |
| 6 | `Becoming.SymmetryLadder.closure_symm_iff_dne (SymmetryLadder.lean:342)` | `closure_symm_gives_dne` | yes | closure_symm_gives_dne | P3 4 (docstring: "the forward direction") |
| 6 | `Becoming.SymmetryLadder.closure_symm_iff_dne (SymmetryLadder.lean:342)` | `closure_symm_unrefuted` | yes | closure_symm_unrefuted | P3 4 (docstring: "the other") |
| 7 | `SymmetryLadderI.covariant_exp_of_fixed_of_faithful_state (SchwarzGap.lean:732)` | `SymmetryLadderF.covariant_exp_of_commute` | yes | SymmetryLadderF.covariant_exp_of_commute | MQ4 1 (docstring: "A call of SymmetryLadderF.covariant_exp_of_commute") |
| 7 | `SymmetryLadderI.covariant_exp_of_fixed_of_faithful_state (SchwarzGap.lean:732)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | MQ4 1 (docstring: "through fixed_iff_commute_of_faithful_state") |
| 7 | `SymmetryLadderI.exp_symmetry_state_wall (SchwarzGap.lean:1510)` | `SymmetryLadderF.wall_conserved_not_symmetry` | yes | SymmetryLadderF.wall_conserved_not_symmetry | MQ4 1 ("the same with no faithful invariant state"; docstring) |
| 7 | `SymmetryLadderI.exp_symmetry_state_wall (SchwarzGap.lean:1510)` | `tilt_no_faithful_state` | yes | tilt_no_faithful_state | MQ4 1 (the refuted premise; docstring "(the premise refuted)") |
| 7 | `SymmetryLadderI.tilt_no_faithful_state (SchwarzGap.lean:1499)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | MQ4 1 (docstring: "by fixed_iff_commute_of_faithful_state") |
| 7 | `SymmetryLadderI.tilt_no_faithful_state (SchwarzGap.lean:1499)` | `SymmetryLadderF.tilt_not_commute` | yes | SymmetryLadderF.tilt_not_commute | MQ4 1 (docstring) |
| 7 | `SymmetryLadderF.wall_conserved_not_symmetry (KrausConserved.lean:785)` | `tilt_exp_covariant_iff` | yes | tilt_exp_covariant_iff | MQ4 1 (docstring: "(tilt_exp_covariant_iff, e^{i pi} = -1)") |
| 7 | `SymmetryLadderF.tilt_covariant_diagonal_iff (KrausConserved.lean:724)` | `covariant_of_phase` | yes | covariant_of_phase | MQ4 1 (docstring: "so covariant_of_phase applies") |
| 7 | `SymmetryLadderF.wallChannel_covariant_diagonal (KrausConserved.lean:603)` | `wallChannel_apply_formula` | yes | wallChannel_apply_formula | MQ4 1 (docstring: "By the closed form") |
| 7 | `SymmetryLadderF.wallChannel_covariant_exp_A3 (KrausConserved.lean:637)` | `exp_smul_real_diagonal` | yes | exp_smul_real_diagonal | MQ4 1 (docstring) |
| 7 | `SymmetryLadderF.wallChannel_covariant_exp_A3 (KrausConserved.lean:637)` | `wallChannel_covariant_diagonal` | yes | wallChannel_covariant_diagonal | MQ4 1 (docstring: "wallChannel_covariant_diagonal applies") |
| 7 | `SymmetryLadderF.wall_fixed_invertible_not_covariant (KrausConserved.lean:552)` | `covariant_of_commute` | yes | covariant_of_commute | MQ4 not counted ("does not commute with every Kraus operator"; docstring "by covariant_of_commute") |
| 7 | `SymmetryLadderLaneE.storage_exists_iff_of_finite (StorageExists.lean:289)` | `cycle_nonneg_of_storage_exists` | yes | cycle_nonneg_of_storage_exists | MQ4 2 (docstring: "One way is") |
| 7 | `SymmetryLadderLaneE.storage_exists_iff_of_finite (StorageExists.lean:289)` | `exists_simple_le` | yes | exists_simple_le | MQ4 2 ("by cycle removal through SCourse") |
| 7 | `SymmetryLadderLaneE.storage_exists_iff_of_finite (StorageExists.lean:289)` | `SCourse.extract_le` | yes (dot notation .extract_le) | extract_le | MQ4 2 (docstring) |
| 7 | `SymmetryLadderLaneE.storage_exists_iff_of_finite (StorageExists.lean:289)` | `storage_exists_iff` | yes | storage_exists_iff | MQ4 2 (docstring: "storage_exists_iff applies") |
| 7 | `SymmetryLadderLaneE.exists_simple_le (StorageExists.lean:259)` | `SCourse.split_at` | yes (dot notation .split_at) | split_at | MQ4 2 (cycle removal; the split it removes at) |
| 7 | `SymmetryLadderI.mem_stable_iff_iterate_gaps_of_unital (SchwarzGap.lean:1341)` | `mem_iterZeroGap_iff` | yes | mem_iterZeroGap_iff | MQ4 3 (docstring: "By mem_iterZeroGap_iff") |
| 7 | `SymmetryLadderI.mem_stable_iff_iterate_gaps_of_unital (SchwarzGap.lean:1341)` | `faithful_of_unital` | yes | faithful_of_unital | MQ4 3 (docstring) |
| 7 | `SymmetryLadderI.mem_stable_iff_iterate_gaps_of_unital (SchwarzGap.lean:1341)` | `stable_star_inverse_of_unital` | yes | stable_star_inverse_of_unital | MQ4 3 (docstring: "the *-closure of") |
| 7 | `SymmetryLadderI.faithful_state_not_unital_not_scalar (SchwarzGap.lean:848)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | MQ4 4 (docstring: "so fixed_iff_commute_of_faithful_state applies to it") |
| 7 | `Becoming.RecurrentCore.returns_iff_reachable_of_period (RecurrentCore.lean:203)` | `returns_iff_reachable_of_returning_after` | yes | returns_iff_reachable_of_returning_after | CP4 1 ("is one call of it") |
| 7 | `Becoming.RecurrentCore.returns_iff_reachable_of_period (RecurrentCore.lean:203)` | `coarser_inCore` | yes | coarser_inCore | CP4 1 (docstring) |
| 7 | `Becoming.RecurrentCore.returns_iff_always_reachable_as_case (RecurrentCore.lean:474)` | `returns_iff_reachable_of_returning_after` | yes | returns_iff_reachable_of_returning_after | CP4 1 ("by one call") |
| 7 | `Becoming.RecurrentCore.returns_iff_always_reachable_as_case (RecurrentCore.lean:474)` | `reaches_returning_of_list` | yes | reaches_returning_of_list | CP4 1 ("with reaches_returning_of_list") |
| 7 | `Becoming.RecurrentCore.returns_iff_reachable_of_returning_after (RecurrentCore.lean:188)` | `Branching.Returns.reachable` | yes | Branching.Returns.reachable | CP4 1 (docstring) |
| 7 | `Becoming.RecurrentCore.returns_iff_reachable_of_returning_after (RecurrentCore.lean:188)` | `Law.reachable_iff` | yes | Law.reachable_iff | CP4 1 (docstring) |
| 7 | `Becoming.RecurrentCore.pred_no_uniform_period (RecurrentCore.lean:643)` | `returns_iff_reachable_of_returning_after` | yes | returns_iff_reachable_of_returning_after | CP4 1 (wall: "the new premise fails") |
| 7 | `Becoming.RecurrentCore.pred_no_uniform_period (RecurrentCore.lean:643)` | `pred_orbit_self` | yes | pred_orbit_self | CP4 1 ("each predecessor orbit returns from step y on") |
| 7 | `Becoming.RecurrentCore.Cycles.return_without_uniform_period (RecurrentCore.lean:697)` | `idempotent_scale_iff` | yes | idempotent_scale_iff | CP4 1 (docstring: "and so there is no idempotent scale") |
| 7 | `Becoming.WeightedCourses.readings_iff_oddCounted (WeightedCourses.lean:1377)` | `oddSystem_support` | yes | oddSystem_support | CP4 2 ("through oddSystem, oddSystem_support") |
| 7 | `Becoming.WeightedCourses.readings_iff_oddCounted (WeightedCourses.lean:1377)` | `distinct_oddClaims` | yes | distinct_oddClaims | CP4 2 (same) |
| 7 | `Becoming.WeightedCourses.readings_iff_oddCounted (WeightedCourses.lean:1377)` | `readings_iff_counted` | yes | readings_iff_counted | CP4 2 (same) |
| 7 | `Becoming.WeightedCourses.readings_iff_oddCounted (WeightedCourses.lean:1377)` | `oddSystem_count` | yes | oddSystem_count | CP4 2 (the count; proof text) |
| 7 | `Becoming.WeightedCourses.potential_set_iff_oddCounted (WeightedCourses.lean:1397)` | `potential_set_iff_counted` | yes | potential_set_iff_counted | CP4 2 (docstring: "potential_set_iff_counted at oddSystem S k") |
| 7 | `Becoming.WeightedCourses.potential_set_iff_oddCounted (WeightedCourses.lean:1397)` | `oddSystem_support` | yes | oddSystem_support | CP4 2 (same) |
| 7 | `Becoming.WeightedCourses.oddSystem_support (WeightedCourses.lean:1358)` | `oddOver_oddClaims` | yes | oddOver_oddClaims | CP4 2 (head: "a context's parity depends only on the claims it counts an odd number of times") |
| 7 | `Becoming.WeightedCourses.oddCounted_of_distinct (WeightedCourses.lean:1369)` | `oddClaims_length_of_distinct` | yes | oddClaims_length_of_distinct | CP4 2 (proof) |
| 7 | `Becoming.WeightedCourses.readings_within_form (WeightedCourses.lean:778)` | `Potential.joined` | yes | Potential.joined | CP4 3 (docstring: "and so along such chains (Potential.joined)") |
| 7 | `Becoming.WeightedCourses.Potential.joined (WeightedCourses.lean:765)` | `potential_iff_of_member` | yes | potential_iff_of_member | CP4 3 (docstring of readings_within_form: "(potential_iff_of_member)") |
| 7 | `Becoming.WeightedCourses.readings_iff_form_decided (WeightedCourses.lean:854)` | `readings_within_form` | yes | readings_within_form | CP4 3 (docstring: "readings_within_form one way") |
| 7 | `Becoming.WeightedCourses.readings_iff_form_decided (WeightedCourses.lean:854)` | `readings_of_form_decided` | yes | readings_of_form_decided | CP4 3 (docstring: "readings_of_form_decided the other") |
| 7 | `Becoming.WeightedCourses.readings_potential_set_decided (WeightedCourses.lean:866)` | `readings_iff_form_decided` | yes | readings_iff_form_decided | CP4 3 (docstring) |
| 7 | `Becoming.WeightedCourses.readings_potential_set_decided (WeightedCourses.lean:866)` | `potential_of_relation` | yes | potential_of_relation | CP4 3 (docstring) |
| 7 | `Becoming.WeightedCourses.readings_of_form_decided (WeightedCourses.lean:811)` | `extendAlong` | yes | extendAlong | CP4 3 (docstring: "(extendAlong)") |
| 7 | `Becoming.ReturnInReadings.revisits_from_within (ReturnInReadings.lean:190)` | `revisits_within` | yes | revisits_within | CP4 4 (docstring: "proved by the core's pigeonhole lemma revisits_within") |
| 7 | `Becoming.ReturnInReadings.blind_from_every_step (ReturnInReadings.lean:203)` | `revisits_from_within` | yes | revisits_from_within | CP4 4 ("blind_from_every_step adjusted") |
| 7 | `Becoming.CoarserSteps.period_of_image_list (CoarserSteps.lean:242)` | `Learning.lasso_of_held` | yes | Learning.lasso_of_held | CP4 5 (the bound kept from lasso_of_held) |
| 7 | `Becoming.CoarserSteps.orbit_lasso_of_list (CoarserSteps.lean:278)` | `Learning.lasso_of_held` | yes | Learning.lasso_of_held | CP4 5 ("only raises the start of lasso_of_held") |
| 7 | `Becoming.CoarserSteps.idempotent_scale_of_image_list (CoarserSteps.lean:328)` | `period_of_image_list` | yes | period_of_image_list | CP4 5 (adjusted to the new conjunct) |
| 7 | `Becoming.SymmetryLadder.closure_symm_gives_dne (SymmetryLadder.lean:308)` | `DNE.stepU` | yes | DNE.stepU | CP4 X4 ("through DNE.stepU on ULift Bool") |

Negative claims of parts 6 and 7 (expected: no)

| part | caller (file:line) | callee it should not name | in proof text | note | claim made at |
|---|---|---|---|---|---|
| 6 | `Becoming.ReturnInReadings.unfoldLaw_never_returns (ReturnInReadings.lean:793)` | `never_returns_of_unfolds` | no |  | C3 10 ("this one does not" go through it) |
| 6 | `Becoming.ReturnInReadings.unfoldLaw_never_returns (ReturnInReadings.lean:793)` | `unfolds_congr_stages` | no |  | C3 10 (same) |
| 7 | `SymmetryLadderJ.gaps_sum_tendsto_spread (LocksAndSpread.lean:904)` | `avgPow_spread_tendsto_zero` | no |  | MQ4 not counted (head: "it does not call avgPow_spread_tendsto_zero") |

"No other theorem calls it" (part 7; expected: no caller in any file of joined-7)

| theorem | callers found (any file) | claim made at |
|---|---|---|
| `avgPow_spread_tendsto_zero` | none | MQ4 not counted (docstring: "No other theorem here calls it") |

Claims by statement only (part 7; not call claims): which way the call goes

| theorem | the other | its proof names the other | claim made at |
|---|---|---|---|
| `Becoming.WeightedCourses.readings_iff_oddCounted (WeightedCourses.lean:1377)` | `readings_iff_counted` | yes | CP4 2 ("oddCounted_of_distinct makes readings_iff_counted its case by statement"); the call goes the other way |
| `Becoming.RecurrentCore.returns_iff_always_reachable_as_case (RecurrentCore.lean:474)` | `Law.returns_iff_always_reachable` | no | CP4 1 ("proves the landed statement"; "the landed theorem keeps its own proof"); the landed theorem is not in this tree |
| `Becoming.ReturnInReadings.revisits_from_within (ReturnInReadings.lean:190)` | `revisits_within` | yes | CP4 4 ("revisits_within is its case N = 0"); revisits_within is landed, so the call goes the other way |

Part 4: 39 claims, 28 yes, 11 other

Part 5: 74 claims, 73 yes, 1 other

Part 6: 56 claims, 54 yes, 2 other

Part 7: 51 claims, 51 yes, 0 other

All: 220 claims, 206 yes, 14 other
Negative claims: 3, 3 no as expected
"No other theorem calls it": 1, 1 with no caller as expected
