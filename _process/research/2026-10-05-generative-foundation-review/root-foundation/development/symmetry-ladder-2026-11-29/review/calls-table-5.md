Call check of the fifth part, against joined-5 (review/scratch/check_calls_5.py). Part 4: the
39 claims of calls-table.md, re-run unchanged; part 5: the claims of lanes/{Q,M,C2,P}/REPORT.md.

| part | caller (file:line) | claimed callee | in proof text | matched as / note | claim made at |
|---|---|---|---|---|---|
| 4 | `Becoming.SymmetryLadder.kept_unseen_kept (SymmetryLadder.lean:157)` | `triconj_le_both` | yes | triconj_le_both | LADDER 29, 54; RESULT 20 |
| 4 | `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:127)` | `triconj` | yes | triconj | RESULT 20 ("which is triconj plus conj_unique") |
| 4 | `Becoming.ConjugatePairing.triconj_le_both (ConjugatePairing.lean:127)` | `conj_unique` | yes | conj_unique | RESULT 20 |
| 4 | `Becoming.SymmetryLadder.Storage.course (SymmetryLadder.lean:708)` | `WeightedCourses.Storage.course` | yes | WeightedCourses.Storage.course | LADDER 31, 76, 176; RESULT 22, 31 |
| 4 | `Becoming.SymmetryLadder.Storage.cycle (SymmetryLadder.lean:714)` | `WeightedCourses.Storage.cycle` | yes | WeightedCourses.Storage.cycle | same |
| 4 | `Becoming.SymmetryLadder.no_storage_of_gaining_cycle (SymmetryLadder.lean:719)` | `WeightedCourses.no_storage_of_gaining_cycle` | yes | WeightedCourses.no_storage_of_gaining_cycle | same |
| 4 | `Becoming.SymmetryLadder.conserving_of_two_way (SymmetryLadder.lean:731)` | `WeightedCourses.conserving_of_two_way` | yes | WeightedCourses.conserving_of_two_way | same |
| 4 | `Becoming.SymmetryLadder.Conserving.course (SymmetryLadder.lean:737)` | `WeightedCourses.Conserving.course` | yes | WeightedCourses.Conserving.course | same |
| 4 | `Becoming.SymmetryLadder.Conserving.same_net (SymmetryLadder.lean:743)` | `WeightedCourses.Conserving.same_net` | yes | WeightedCourses.Conserving.same_net | same |
| 4 | `Becoming.SymmetryLadder.dissipative_is_storage (SymmetryLadder.lean:794)` | `WeightedCourses.dissipative_is_storage` | yes | WeightedCourses.dissipative_is_storage | same |
| 4 | `Becoming.SymmetryLadder.Storage.pullback (SymmetryLadder.lean:804)` | `WeightedCourses.Storage.pullback` | yes | WeightedCourses.Storage.pullback | same |
| 4 | `SymmetryLadderRealStorage.course_by_weighted (RealStorage.lean:70)` | `WeightedCourses.Storage.course` | yes | WeightedCourses.Storage.course | LADDER 76; RESULT 56 |
| 4 | `SymmetryLadderRealStorage.cycle_nonneg_by_weighted (RealStorage.lean:76)` | `WeightedCourses.Storage.cycle` | yes | WeightedCourses.Storage.cycle | LADDER 76; RESULT 56 |
| 4 | `Becoming.WeightedCourses.Specker3.noGlobal (WeightedCourses.lean:415)` | `Potential.cycle` | yes (dot notation .cycle) | cycle | LADDER 35 ("follow from the potential law") |
| 4 | `Becoming.WeightedCourses.CHSH4.noGlobal (WeightedCourses.lean:452)` | `Potential.cycle` | yes (dot notation .cycle) | cycle | LADDER 35 |
| 4 | `Becoming.WeightedCourses.CycleEdges.even_of_potential (WeightedCourses.lean:490)` | `Gluing.Cycle.met_iff_even` | yes (bare name, namespace opened) | met_iff_even | LADDER 35 |
| 4 | `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:73)` | `dvObjective_le_riskSensitiveValue` | no | indirect through Becoming.ConjugateDV.fits_kl_logMoment | LADDER 54 |
| 4 | `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:73)` | `dvObjective_tiltedLaw` | yes | dvObjective_tiltedLaw | LADDER 54 |
| 4 | `Becoming.ConjugateDV.logMoment_conj (ConjugateDV.lean:73)` | `donsker_varadhan_isLUB` | no |  | LADDER 21, 144 ("is the landed donsker_varadhan_isLUB in conjugate form") |
| 4 | `Becoming.ConjugateDV.conj_eq_logMoment (ConjugateDV.lean:154)` | `conj_unique` | yes | conj_unique | LADDER 21 ("By uniqueness") |
| 4 | `Becoming.ConjugateDV.conj'_eq_klCost (ConjugateDV.lean:161)` | `conj'_unique` | yes | conj'_unique | LADDER 21 ("By uniqueness") |
| 4 | `Becoming.SymmetryLadder.entails_iff_within_kernel (SymmetryLadder.lean:237)` | `postFixed_guardBoxOp_iff` | yes | postFixed_guardBoxOp_iff | LADDER 60 |
| 4 | `Becoming.SymmetryLadder.not_entails_of_kernel (SymmetryLadder.lean:255)` | `entails_iff_within_kernel` | no |  | LADDER 60 ("re-derives Closed.not_entails from it") |
| 4 | `SymmetryLadderG.gap_zero_by_markov (OpennessStorage.lean:307)` | `spread_eq_zero` | no |  | LADDER 98; RESULT 94 |
| 4 | `SymmetryLadderG.square_fixed_iff_gap_zero (OpennessStorage.lean:314)` | `avg_sq_of_conserved` | yes | avg_sq_of_conserved | LADDER 98; RESULT 94 |
| 4 | `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:337)` | `square_fixed_iff_gap_zero` | no |  | LADDER 98; RESULT 94 ("from the two") |
| 4 | `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:337)` | `gap_zero_iff_const_along` | no |  | same |
| 4 | `SymmetryLadderF.conserved_and_square_iff_by_kraus (KrausConserved.lean:505)` | `fixed_and_square_iff_commute` | no | indirect through SymmetryLadderF.fixed_and_sq_iff_commute_of_hermitian | LADDER 100 ("a proof term that calls the quantum law") |
| 4 | `Becoming.RecurrentCore.core_erased_eq (RecurrentCore.lean:181)` | `Law.Lossless.cancel` | yes | Law.Lossless.cancel | LADDER 104 ("by calls of Recurrence's laws") |
| 4 | `Becoming.RecurrentCore.coreLaw_lossless (RecurrentCore.lean:176)` | `Law.lossless_of_returns` | yes | Law.lossless_of_returns | LADDER 104 (same sentence) |
| 4 | `SymmetryLadderI.classical_gap_of_conserved (SchwarzGap.lean:369)` | `avg_sq_of_conserved` | yes | avg_sq_of_conserved | LADDER 118 |
| 4 | `SymmetryLadderI.commutator_sum_sq_by_intertwine (SchwarzGap.lean:133)` | `intertwine_sum_sq` | no | indirect through SymmetryLadderF.commutator_sum_sq | LADDER 118 ("the same sum at B = A") |
| 4 | `Becoming.ReturnInReadings.family_blind_on_open_course (ReturnInReadings.lean:312)` | `blind_on_open_course` | yes | blind_on_open_course | LADDER 122; RESULT 129 |
| 4 | `Becoming.ReturnInReadings.never_returns_of_unfolds (ReturnInReadings.lean:692)` | `Unfolds.never_returns` | no | indirect through Becoming.ReturnInReadings.stages_new_of_unfolds | LADDER 122 |
| 4 | `Becoming.ReturnInReadings.blind_on_open_course (ReturnInReadings.lean:191)` | `revisits_within` | no | indirect through Becoming.ReturnInReadings.blind_from_every_step | LADDER 162 ("is Recurrence's revisits_within") |
| 4 | `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:132)` | `reads_orbit` | yes | reads_orbit | LADDER 162 ("carried back by reads_orbit") |
| 4 | `Becoming.ReturnInReadings.eventually_returning (ReturnInReadings.lean:132)` | `idempotent_scale_of_list` | yes | idempotent_scale_of_list | LADDER 162 ("the third part's core theorem at the reduced law"; callee read as the list theorem) |
| 4 | `SymmetryLadderReflection.reflectionPairing (ReflectionPairing.lean:30)` | `reflections_keep_mutually` | yes | reflections_keep_mutually | RESULT 51 |
| 4 | `SymmetryLadderJ.eq_zero_of_absorbing_as_case (LocksAndSpread.lean:90)` | `eq_zero_of_reach_set` | no | indirect through SymmetryLadderG.eq_zero_of_absorbing | RESULT 123 ("the lock law and its case") |
| 5 | `SymmetryLadderI.faithful_of_unital (SchwarzGap.lean:609)` | `dualFaithful_iff_posDef` | yes | dualFaithful_iff_posDef | Q G4 ("this call at Φ(1) = 1") |
| 5 | `SymmetryLadderI.fixed_iff_commute_of_unital (SchwarzGap.lean:638)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 ("its case") |
| 5 | `SymmetryLadderI.fixed_square_of_faithful_state (SchwarzGap.lean:644)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 ("corollaries") |
| 5 | `SymmetryLadderI.covariant_of_fixed_of_faithful_state (SchwarzGap.lean:652)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 ("corollaries") |
| 5 | `SymmetryLadderI.wallChannel_no_faithful_state (SchwarzGap.lean:1122)` | `fixed_iff_commute_of_faithful_state` | yes | fixed_iff_commute_of_faithful_state | Q G5 walls ("from (a)") |
| 5 | `SymmetryLadderI.iterZeroGap_stable_from_sq (SchwarzGap.lean:815)` | `Becoming.Kernel.Enriched.antitone_chain_stabilizes` | yes | Becoming.Kernel.Enriched.antitone_chain_stabilizes | Q G58 ("by calling") |
| 5 | `SymmetryLadderI.iterZeroGap_stabilizes (SchwarzGap.lean:835)` | `iterZeroGap_stable_from_sq` | yes | iterZeroGap_stable_from_sq | Q G58 ("now calls") |
| 5 | `SymmetryLadderI.zeroGap_iterates_stabilize (SchwarzGap.lean:853)` | `zeroGap_iterates_stabilize_by_sq` | yes | zeroGap_iterates_stabilize_by_sq | Q G58 ("now calls") |
| 5 | `SymmetryLadderI.zeroGap_iterates_stabilize_by_sq (SchwarzGap.lean:842)` | `iterZeroGap_stable_from_sq` | yes | iterZeroGap_stable_from_sq | Q G58 ("the explicit bound") |
| 5 | `SymmetryLadderF.covariant_of_phase (KrausConserved.lean:180)` | `covariant_of_mixing` | yes | covariant_of_mixing | Q G27 ("its diagonal case") |
| 5 | `SymmetryLadderD.ampDamp_symmetry_without_conserved (GeneratorExchange.lean:481)` | `ampDampFam_symmetry_without_conserved` | yes | ampDampFam_symmetry_without_conserved | Q G28 ("the case a = 4/5, b = 3/5") |
| 5 | `SymmetryLadderF.commutator_sum_sq (KrausConserved.lean:105)` | `intertwine_sum_sq` | yes | intertwine_sum_sq | Q G57 ("the B = A case") |
| 5 | `SymmetryLadderF.adjoint_one (KrausConserved.lean:98)` | `adjoint_one` | yes | adjoint_one | Q G57 ("now calls"; the operator layer's lemma by dot notation) |
| 5 | `SymmetryLadderI.commutator_sum_sq_by_intertwine (SchwarzGap.lean:133)` | `SymmetryLadderF.commutator_sum_sq` | yes | SymmetryLadderF.commutator_sum_sq | Q G57 ("now calls") |
| 5 | `SymmetryLadderD.ampDamp_Z_covariant (GeneratorExchange.lean:284)` | `covariant_of_mixing` | yes | covariant_of_mixing | Q G57 ("via the mixing law") |
| 5 | `SymmetryLadderF.Zm_conjTranspose (KrausConserved.lean:259)` | `SymmetryLadderD.Zm_conjTranspose` | yes | SymmetryLadderD.Zm_conjTranspose | Q public names ("aliases") |
| 5 | `SymmetryLadderF.ampDamp_kraus_phase (KrausConserved.lean:264)` | `SymmetryLadderD.ampDamp_Z_phase` | yes | SymmetryLadderD.ampDamp_Z_phase | Q public names ("aliases") |
| 5 | `SymmetryLadderD.spread_eq_zero (MarkovConserved.lean:119)` | `gap_eq_zero` | yes | gap_eq_zero | M G45 ("a call of gap_eq_zero") |
| 5 | `SymmetryLadderG.succ_eq_of_max (OpennessStorage.lean:191)` | `succ_eq_of_local_max` | yes | succ_eq_of_local_max | M G44 ("one-line calls at A = Absorbing P") |
| 5 | `SymmetryLadderG.le_zero_of_absorbing (OpennessStorage.lean:248)` | `le_zero_of_reach_set` | yes | le_zero_of_reach_set | M G44 |
| 5 | `SymmetryLadderG.eq_zero_of_absorbing (OpennessStorage.lean:256)` | `eq_zero_of_reach_set` | yes | eq_zero_of_reach_set | M G44 |
| 5 | `SymmetryLadderG.eq_of_agree_absorbing (OpennessStorage.lean:263)` | `eq_of_agree_reach_set` | yes | eq_of_agree_reach_set | M G44 |
| 5 | `SymmetryLadderG.gap_absorbing (OpennessStorage.lean:281)` | `absorbing_off` | yes | absorbing_off | M G44 ("from absorbing_off") |
| 5 | `SymmetryLadderJ.eq_zero_of_absorbing_as_case (LocksAndSpread.lean:90)` | `SymmetryLadderG.eq_zero_of_absorbing` | yes | SymmetryLadderG.eq_zero_of_absorbing | M G44 ("is a call") |
| 5 | `SymmetryLadderD.conserved_and_square_iff (MarkovConserved.lean:151)` | `conserved_and_square_iff_at` | yes | conserved_and_square_iff_at | M G43 ("one proof, through the gap") |
| 5 | `SymmetryLadderD.conserved_and_square_iff_at (MarkovConserved.lean:129)` | `gap_eq_zero` | yes | gap_eq_zero | M G43 ("from gap_eq_zero and gap_eq_zero_iff_at") |
| 5 | `SymmetryLadderD.conserved_and_square_iff_at (MarkovConserved.lean:129)` | `gap_eq_zero_iff_at` | yes | gap_eq_zero_iff_at | M G43 (same) |
| 5 | `SymmetryLadderG.conserved_and_square_iff_by_gap (OpennessStorage.lean:337)` | `SymmetryLadderD.conserved_and_square_iff` | yes | SymmetryLadderD.conserved_and_square_iff | M G43 ("are calls") |
| 5 | `SymmetryLadderG.gap_zero_iff_const_along (OpennessStorage.lean:328)` | `gap_eq_zero_iff_at` | yes | gap_eq_zero_iff_at | M G43 ("are calls") |
| 5 | `SymmetryLadderG.gap_zero_by_markov (OpennessStorage.lean:307)` | `SymmetryLadderD.gap_eq_zero` | yes | SymmetryLadderD.gap_eq_zero | M G45 (gap_zero_by_markov now calls gap_eq_zero, the lemma spread_eq_zero calls) |
| 5 | `SymmetryLadderD.square_le_iff_const_along (MarkovConserved.lean:175)` | `square_le_iff_const_along_at` | yes | square_le_iff_const_along_at | M G10 ("square_le_iff_const_along(_at)") |
| 5 | `SymmetryLadderJ.gaps_sum_tendsto_absorbed (LocksAndSpread.lean:858)` | `gaps_sum_tendsto_classes` | yes | gaps_sum_tendsto_classes | M G6 ("a case of the general") |
| 5 | `SymmetryLadderJ.conserved_eq_sum (LocksAndSpread.lean:836)` | `conserved_eq_sum_classes` | yes | conserved_eq_sum_classes | M G7 ("a call through classReps_absorbing, classLimit_absorbing") |
| 5 | `SymmetryLadderJ.conserved_eq_sum (LocksAndSpread.lean:836)` | `classReps_absorbing` | yes | classReps_absorbing | M G7 (same) |
| 5 | `SymmetryLadderJ.conserved_eq_sum (LocksAndSpread.lean:836)` | `classLimit_absorbing` | yes | classLimit_absorbing | M G7 (same) |
| 5 | `SymmetryLadderLaneE.TwoState.coarsen_fixed_iff (TwoStateFlow.lean:260)` | `coarsen_fixed_iff_gen` | yes | coarsen_fixed_iff_gen | M G16 ("calls through P_eq_gen") |
| 5 | `SymmetryLadderLaneE.TwoState.coarsen_fixed_iff (TwoStateFlow.lean:260)` | `P_eq_gen` | yes | P_eq_gen | M G16 |
| 5 | `SymmetryLadderLaneE.TwoState.tv_coarsen_iter (TwoStateFlow.lean:278)` | `tv_coarsen_iter_gen` | yes | tv_coarsen_iter_gen | M G16 |
| 5 | `SymmetryLadderLaneE.TwoState.tv_tendsto_zero_iff (TwoStateFlow.lean:284)` | `tv_tendsto_zero_iff_gen` | yes | tv_tendsto_zero_iff_gen | M G16 |
| 5 | `SymmetryLadderG.spread_absorbing (OpennessStorage.lean:298)` | `spread_eq_zero_of_end` | yes | spread_eq_zero_of_end | M G71 ("kept as a call") |
| 5 | `SymmetryLadderG.position_conserved (OpennessStorage.lean:368)` | `harmonic_not_constant_along_steps` | yes | harmonic_not_constant_along_steps | M G46 ("kept ... as an alias") |
| 5 | `Becoming.CoarserSteps.idempotent_scale_of_image_list (CoarserSteps.lean:318)` | `period_of_image_list` | yes | period_of_image_list | C2 G18 ("through period_of_image_list") |
| 5 | `Becoming.CoarserSteps.idempotent_scale_of_list (CoarserSteps.lean:336)` | `idempotent_scale_of_image_list` | yes | idempotent_scale_of_image_list | C2 G18 ("the cases N = 0") |
| 5 | `Becoming.CoarserSteps.period_of_list (CoarserSteps.lean:254)` | `period_of_image_list` | yes | period_of_image_list | C2 G18 ("the cases N = 0") |
| 5 | `Becoming.RecurrentCore.coreFamily_residue (RecurrentCore.lean:253)` | `coreLaw_orbit_mod` | yes | coreLaw_orbit_mod | C2 G14 ("through coreLaw_orbit_mod") |
| 5 | `Becoming.RecurrentCore.coreFamily_invertible (RecurrentCore.lean:235)` | `coreFamily_two_sided` | yes | coreFamily_two_sided | C2 G14 ("its left half") |
| 5 | `Becoming.ReturnInReadings.blind_on_open_course (ReturnInReadings.lean:191)` | `blind_from_every_step` | yes | blind_from_every_step | C2 G17 ("the case N = 0") |
| 5 | `Becoming.ReturnInReadings.present_forgets_as_case (ReturnInReadings.lean:206)` | `blind_from_every_step` | yes | blind_from_every_step | C2 G17 ("proved by the call") |
| 5 | `Becoming.CoarserSteps.survives_iff_told_apart (CoarserSteps.lean:184)` | `OperationRoles.merged_iff_all_invariant_readings` | no |  | C2 G22 and page edit line 11 ("is ... at coarser T k"; module off the build, lane: "not a new join") |
| 5 | `Becoming.ReturnInReadings.unfolding_new (ReturnInReadings.lean:721)` | `stages_new_of_unfolds` | yes | stages_new_of_unfolds | C2 G34 |
| 5 | `Becoming.ReturnInReadings.unfoldLaw_never_returns (ReturnInReadings.lean:729)` | `unfolding_new` | yes | unfolding_new | C2 G34 ("reproved through Prod.snd and unfolding_new") |
| 5 | `Becoming.RecurrentCore.reaches_returning_of_list (RecurrentCore.lean:401)` | `returns_from_list_length` | yes | returns_from_list_length | C2 G47 |
| 5 | `Becoming.RecurrentCore.returns_from_list_length (RecurrentCore.lean:393)` | `Law.returns_of_reachable` | yes | Law.returns_of_reachable | C2 G47 ("a call of") |
| 5 | `Becoming.RecurrentCore.unlisted_of_never_returns (RecurrentCore.lean:424)` | `orbit_unlisted_of_never_returns` | yes | orbit_unlisted_of_never_returns | C2 G48 ("a call of") |
| 5 | `Becoming.CoarserSteps.periodic_mul (CoarserSteps.lean:214)` | `Identification.periodic_whole` | yes | Identification.periodic_whole | C2 G53 ("a call of") |
| 5 | `Becoming.ReturnInReadings.orbit_succ (ReturnInReadings.lean:369)` | `Law.succ_orbit` | yes | Law.succ_orbit | C2 G55 |
| 5 | `Becoming.ReturnInReadings.succ_never_returns (ReturnInReadings.lean:373)` | `Law.succ_open` | yes | Law.succ_open | C2 G55 |
| 5 | `Becoming.ConjugatePairing.biconj_le_both (ConjugatePairing.lean:137)` | `triconj'` | yes | triconj' | P G9 ("by triconj' and conj'_unique") |
| 5 | `Becoming.ConjugatePairing.biconj_le_both (ConjugatePairing.lean:137)` | `conj'_unique` | yes | conj'_unique | P G9 (same) |
| 5 | `Becoming.SymmetryLadder.unseen_kept_unseen (SymmetryLadder.lean:168)` | `biconj_le_both` | yes | biconj_le_both | P G9 ("calls biconj_le_both") |
| 5 | `Becoming.ConjugateDV.klCost_biconj (ConjugateDV.lean:171)` | `biconj_le_both` | yes | biconj_le_both | P G9 ("calls biconj_le_both") |
| 5 | `Becoming.ConjugateDV.logMoment_biconj (ConjugateDV.lean:182)` | `triconj_le_both` | yes | triconj_le_both | P G9 ("calls triconj_le_both") |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:195)` | `kept_unseen_kept` | yes | kept_unseen_kept | P G50 ("kept_unseen_kept read through ...") |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:195)` | `kept_iff_unseen_of_symm` | yes | kept_iff_unseen_of_symm | P G50 (same) |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:195)` | `kept_congr` | yes | kept_congr | P G50 (same) |
| 5 | `Becoming.SymmetryLadder.unseen_thrice (SymmetryLadder.lean:195)` | `unseen_congr` | yes | unseen_congr | P G50 (same) |
| 5 | `Becoming.WeightedCourses.MerminPeres.line_not_edges (WeightedCourses.lean:682)` | `oddCount_not_readings` | yes | oddCount_not_readings | P G1 ("case of the general") |
| 5 | `Becoming.WeightedCourses.oddCount_not_readings (WeightedCourses.lean:569)` | `readings_flip` | yes | readings_flip | P G1 ("on readings_flip, parity_value_flip") |
| 5 | `Becoming.WeightedCourses.oddCount_not_readings (WeightedCourses.lean:569)` | `parity_value_flip` | yes | parity_value_flip | P G1 (same) |
| 5 | `Becoming.WeightedCourses.MerminPeres.row_not_edges (WeightedCourses.lean:693)` | `line_not_edges` | yes | line_not_edges | P G1 ("is a call") |
| 5 | `Becoming.WeightedCourses.CycleEdges.exists_potential_iff (WeightedCourses.lean:524)` | `Gluing.Cycle.met_iff_even` | yes (bare name, namespace opened) | met_iff_even | P G23 ("by met_iff_even") |
| 5 | `Becoming.SymmetryLadder.MapFamily.reaches_symm (SymmetryLadder.lean:370)` | `MapFamily.reaches_symm_iff` | yes (dot notation .reaches_symm_iff) | reaches_symm_iff | P G12 ("is a call") |
| 5 | `Becoming.SymmetryLadder.closed_iff_storage_cost (SymmetryLadder.lean:784)` | `closed_iff_storage_levels` | yes | closed_iff_storage_levels | P G24 ("its case") |
| 5 | `Becoming.SymmetryLadder.not_entails_of_kernel (SymmetryLadder.lean:255)` | `Closed.not_entails` | yes | Closed.not_entails | P G49 ("not_entails_of_kernel := Closed.not_entails ...") |

Part 4: 39 claims, 28 yes, 11 other

Part 5: 74 claims, 73 yes, 1 other

All: 113 claims, 101 yes, 12 other
