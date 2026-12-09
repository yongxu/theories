open FiniteWitness

example : ∀ (m : FinModel) (cl : ClaimCore), NonDegenerate m cl → IndicesInBounds m →
  b1_replay m cl = true → ∃ bytes : List UInt8, emit_dcert_bytes m cl = .ok bytes ∧
  kernel_check_bytes (budget_for m cl) (negated_closed_goal cl) bytes = .ok cleanS1 := @target_b_replay_and_kernel_soundness
#print axioms FiniteWitness.target_b_replay_and_kernel_soundness

example : ∀ (m : FinModel) (cl : ClaimCore), NonDegenerate m cl → IndicesInBounds m →
  b1_replay m cl = true → ∃ bytes : List UInt8, emit_dcert_bytes m cl = .ok bytes ∧
  kernel_check_bytes (budget_for m cl) (negated_closed_goal cl) bytes = .ok cleanS1 := @«有限见证必过核»
#print axioms FiniteWitness.«有限见证必过核»

example : ∀ (m : FinModel) (cl other : ClaimCore) (bytes : List UInt8),
  cl ≠ other → emit_dcert_bytes m cl = .ok bytes →
  kernel_check_bytes (budget_for m cl) (negated_closed_goal other) bytes = .error .rootMismatch := @wrong_goal_cert_rejected
#print axioms FiniteWitness.wrong_goal_cert_rejected

example : ∀ (m : FinModel) (cl : ClaimCore), b1_replay m cl = true →
  ¬ (∀ bits : List Bool, bits.length = arity cl.kind → bits = cl.measured → (violation cl.kind).eval bits = false) := @replay_refutes
#print axioms FiniteWitness.replay_refutes

example : ∃ m : FinModel, NonDegenerate m (⟨.Modal, [true, true, false]⟩ : ClaimCore) ∧
  IndicesInBounds m ∧ b1_replay m (⟨.Modal, [true, true, false]⟩ : ClaimCore) = true := @modal_witness
#print axioms FiniteWitness.modal_witness

example : ∃ m : FinModel, NonDegenerate m (⟨.Enriched, [false, true]⟩ : ClaimCore) ∧
  IndicesInBounds m ∧ b1_replay m (⟨.Enriched, [false, true]⟩ : ClaimCore) = true := @enriched_witness
#print axioms FiniteWitness.enriched_witness

example : ∃ m : FinModel, NonDegenerate m (⟨.GfpScc, [true, true, false, false]⟩ : ClaimCore) ∧
  IndicesInBounds m ∧ b1_replay m (⟨.GfpScc, [true, true, false, false]⟩ : ClaimCore) = true := @gfp_scc_witness
#print axioms FiniteWitness.gfp_scc_witness

example : ∃ m : FinModel, NonDegenerate m (⟨.CompetingClocks, [true, false, true, true, true]⟩ : ClaimCore) ∧
  IndicesInBounds m ∧ b1_replay m (⟨.CompetingClocks, [true, false, true, true, true]⟩ : ClaimCore) = true := @competing_clocks_witness
#print axioms FiniteWitness.competing_clocks_witness

example : ∃ m : FinModel, NonDegenerate m (⟨.CoupledPairScale, [false, false, true, false, true, true, false, false]⟩ : ClaimCore) ∧
  IndicesInBounds m ∧ b1_replay m (⟨.CoupledPairScale, [false, false, true, false, true, true, false, false]⟩ : ClaimCore) = true := @coupled_pair_scale_witness
#print axioms FiniteWitness.coupled_pair_scale_witness

example : ∃ m : FinModel, NonDegenerate m (⟨.ParamIndep, [true, true, true, false]⟩ : ClaimCore) ∧
  IndicesInBounds m ∧ b1_replay m (⟨.ParamIndep, [true, true, true, false]⟩ : ClaimCore) = true := @param_indep_witness
#print axioms FiniteWitness.param_indep_witness

example : ∃ m : FinModel, NonDegenerate m (⟨.AntiRanking, [true, false, false, true]⟩ : ClaimCore) ∧
  IndicesInBounds m ∧ b1_replay m (⟨.AntiRanking, [true, false, false, true]⟩ : ClaimCore) = true := @anti_ranking_witness
#print axioms FiniteWitness.anti_ranking_witness
