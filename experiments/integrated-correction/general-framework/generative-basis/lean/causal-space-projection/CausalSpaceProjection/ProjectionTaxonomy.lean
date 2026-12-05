import OperationalSpace.Base
import QuantumOperatorLayer.QuantumL3
import QuantumOperatorLayer.Dephasing
import CausalFlowPhysics
import ProjectionAudit
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall

/-! Five projections are distinguished by what their fibers retain. A reversible coordinate
change preserves the whole state. A subsystem marginal and a pointer diagonal have different
fibers. Keeping a measurement outcome gives a normalized branch. Finally, a verbal decision
based on a local record inherits every collision in that record. -/
namespace CausalSpaceProjection

open QuantumOperatorLayer QuantumMultiBody OperationalSpace OperationalSpace.Models.QuantumL3
open CausalFlowPhysics LayerJoins UmegakiDPI Becoming.Kernel.Modal ProjectionAudit Filter
open scoped Matrix Kronecker BigOperators Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjoint implements a left inverse. Applying data processing in both directions gives
exact preservation of distinguishability, alongside entropy invariance. -/
theorem stage1_unitary_projection_zero_loss (U : Matrix n n ℂ) (hU : IsUnitary U) :
    let Φ := (unitaryKrausChannel U hU.1).applyDensity
    Function.Injective Φ ∧ (∀ ρ σ, traceDist (Φ ρ) (Φ σ) = traceDist ρ σ) ∧
      ∀ ρ, vonNeumannEnt (Φ ρ) = vonNeumannEnt ρ := by
  let F := unitaryKrausChannel U hU.1
  let G := unitaryKrausChannel Uᴴ hU.conjTranspose.1
  have undo (ρ : DensityState n) : G.applyDensity (F.applyDensity ρ) = ρ := by
    apply DensityState.ext
    change G.apply (F.apply ρ.mat) = ρ.mat
    simp only [G, F, unitaryKrausChannel_apply_eq, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (Uᴴ * U) * ρ.mat * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨Function.LeftInverse.injective undo, fun ρ σ => le_antisymm
    (l3_kraus_traceDist_dpi_via_baseNorm F ρ σ) ?_, vonNeumannEnt_unitary_invariant U hU⟩
  simpa only [undo] using traceDist_data_processing G (F.applyDensity ρ) (F.applyDensity σ)

noncomputable def mixedPair := DensityState.kronecker
  (DensityState.maxMixed (Fin 2)) (DensityState.maxMixed (Fin 2))

/-- The Bell projector alone witnesses a global distance of at least three quarters.
Both preparations give exactly the same system marginal. -/
theorem stage2_partial_trace_collapses_distinguishability :
    3 / 4 ≤ traceDist bellPhiPlus mixedPair ∧
    0 < traceDist bellPhiPlus mixedPair ∧
    traceDist (partialTraceB_density bellPhiPlus) (partialTraceB_density mixedPair) = 0 := by
  have proj : IsStarProjection bellPhiPlus.mat := by
    refine ⟨?_, bellPhiPlus.isHermitian⟩
    change bellPhiPlus.mat * bellPhiPlus.mat = bellPhiPlus.mat
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [bellPhiPlus, bellPhiPlusMat, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  let e := effectOfMatrix bellPhiPlus.mat bellPhiPlus.psd (isPosSemidef_of_starProjection proj.one_sub)
  have yes : e.eval (densityToState bellPhiPlus) = 1 := by
    change (bellPhiPlus.mat * bellPhiPlus.mat).trace.re = 1
    rw [proj.isIdempotentElem, bellPhiPlus.trace_re]
  have mix : e.eval (densityToState mixedPair) = 1 / 4 := by
    change (bellPhiPlus.mat * mixedPair.mat).trace.re = _
    norm_num [mixedPair, DensityState.kronecker, DensityState.maxMixed, bellPhiPlus,
      bellPhiPlusMat, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker_apply, Matrix.one_apply]
  have bound := abs_effect_diff_le_baseDist e (densityToState bellPhiPlus) (densityToState mixedPair)
  rw [yes, mix, quantum_baseDist_eq_traceDist] at bound
  norm_num at bound
  exact ⟨bound, lt_of_lt_of_le (by norm_num) bound, by
    rw [mixedPair, partialTraceB_kronecker, bellPhiPlus_marginalS_eq_maxMixed, traceDist_self]⟩

/-- A concrete marginal collision, and the exact entropy balance for a product preparation
subject to bath support containment. -/
theorem stage2_partial_trace_lossy_and_entropy_accounting
    {s e : Type*} [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U) (ρ : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))).mat ω.mat) :
    let out := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let sys := partialTraceB_density out
    let bath := partialTraceA_density out
    let sigmaOut := localEntropyProduction ρ sys bath ω
    (bellPhiPlus ≠ mixedPair ∧ partialTraceB_density bellPhiPlus = DensityState.maxMixed (Fin 2) ∧
      partialTraceB_density mixedPair = DensityState.maxMixed (Fin 2)) ∧
      sigmaOut = quantumMutualInfo out + umegakiRelEnt bath ω ∧ 0 ≤ sigmaOut ∧
      (sigmaOut = 0 ↔ out = DensityState.kronecker sys ω) := by
  have neq : bellPhiPlus ≠ mixedPair := by
    intro h
    exact stage2_partial_trace_collapses_distinguishability.2.1.ne'
      ((traceDist_eq_zero_iff ..).2 h)
  have balance := exact_quantum_entropy_production U hU ρ ω hE
  exact ⟨⟨neq, bellPhiPlus_marginalS_eq_maxMixed, partialTraceB_kronecker ..⟩,
    balance.2.1, balance.2.2, exact_quantum_entropy_production_eq_zero_iff U hU ρ ω hE⟩

/-- The minus eigenstate of Pauli X, with real off-diagonal entries −1/2. -/
noncomputable def ketMinusState : DensityState (Fin 2) where
  mat := projXMinus
  psd := isPosSemidef_of_starProjection (pauliXProj_isOrthoProjFamily.1 false)
  trace_one := by norm_num [projXMinus, Matrix.trace, Fin.sum_univ_two]

theorem stage3_pinching_idempotent_and_classical :
    (∀ ρ : DensityState n, pinch.applyDensity (pinch.applyDensity ρ) = pinch.applyDensity ρ) ∧
    (∀ ρ σ : DensityState n, pinch.applyDensity ρ = pinch.applyDensity σ ↔
      ∀ i, ρ.mat i i = σ.mat i i) ∧
    (∀ ρ : DensityState n, pinch.applyDensity ρ = diagState (diagDist ρ)) := by
  refine ⟨fun ρ => DensityState.ext ?_, fun ρ σ => ⟨?_, ?_⟩, pinch_state⟩
  · change pinch.apply (pinch.apply ρ.mat) = pinch.apply ρ.mat
    simp only [pinch_apply, Matrix.diag_diagonal]
  · intro eq i
    have h := congrArg (fun s : DensityState n => s.mat i i) eq
    change pinch.apply ρ.mat i i = pinch.apply σ.mat i i at h
    simpa only [pinch_apply, Matrix.diagonal_apply_eq] using h
  · intro h
    apply DensityState.ext
    change pinch.apply ρ.mat = pinch.apply σ.mat
    simp only [pinch_apply]
    exact congrArg Matrix.diagonal (funext h)

theorem stage3_orthogonal_phase_collision :
    traceDist ketPlusState ketMinusState = 1 ∧
    pinch.applyDensity ketPlusState = DensityState.maxMixed (Fin 2) ∧
    pinch.applyDensity ketMinusState = DensityState.maxMixed (Fin 2) := by
  have lower := abs_effect_diff_le_baseDist projXPlusEffect
    (densityToState ketPlusState) (densityToState ketMinusState)
  rw [quantum_baseDist_eq_traceDist] at lower
  have plus : projXPlusEffect.eval (densityToState ketPlusState) = 1 := by
    change (projXPlus * ketPlusState.mat).trace.re = 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, projXPlus,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ketPlusState_mat_entry]
    norm_num
  have minus : projXPlusEffect.eval (densityToState ketMinusState) = 0 := by
    change (projXPlus * projXMinus).trace.re = 0
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, projXPlus, projXMinus]
  rw [plus, minus, sub_zero, abs_one] at lower
  have upper := traceNormSplit_le_of_split ketPlusState.psd ketMinusState.psd rfl
  rw [ketPlusState.trace_re, ketMinusState.trace_re] at upper
  have mixed := cz_einselection_entropy_and_classicality
  have hp := mixed.2.2.1.symm.trans mixed.2.1
  refine ⟨le_antisymm (by unfold traceDist; linarith) lower, hp, Eq.trans ?_ hp⟩
  apply (stage3_pinching_idempotent_and_classical.2.1 ketMinusState ketPlusState).2
  intro i
  fin_cases i <;> norm_num [ketMinusState, projXMinus, ketPlusState_mat_entry]

/-- A biased bath retains half of the incoming coherence at each application. -/
theorem stage3_biased_records_not_idempotent :
    let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
    let Φ := (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).applyDensity
    (Φ ketPlusState).mat 0 1 = 1 / 4 ∧ (Φ (Φ ketPlusState)).mat 0 1 = 1 / 8 ∧
      Φ (Φ ketPlusState) ≠ Φ ketPlusState := by
  let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
  let Φ := (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).applyDensity
  have first := cz_partial_decoherence_wall.2.1
  have second : (Φ (Φ ketPlusState)).mat 0 1 = 1 / 8 := by
    calc
      _ = decoherenceFactor czFamily ω 0 1 * (Φ ketPlusState).mat 0 1 :=
        pointer_decoherence_entry_law czFamily czFamily_isUnitary ω _ 0 1
      _ = _ := by rw [show decoherenceFactor czFamily ω 0 1 = 1/2 from cz_partial_decoherence_wall.1,
                       show (Φ ketPlusState).mat 0 1 = 1/4 from first]; norm_num
  refine ⟨first, second, fun eq => ?_⟩
  have bad := second.symm.trans ((congrArg (fun s : DensityState (Fin 2) => s.mat 0 1) eq).trans first)
  norm_num at bad


/-- Orthogonal environmental records realize the repeatable classical channel, with jointly
readable effects and a single channel broadcasting both output states. -/
theorem stage3_orthogonal_records_classical_interface
    {e : Type*} [Fintype e] [DecidableEq e] (V : n → Matrix e e ℂ)
    (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) (records : OrthogonalEnvRecords V ω)
    (ρ σ : DensityState n) (a b : Effect (quantumBaseNormSpace n)) :
    let Φ := stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω
    let x := Φ.applyDensity ρ
    let y := Φ.applyDensity σ
    x = pinch.applyDensity ρ ∧ Φ.applyDensity x = x ∧
    BinaryEffectCompatible _ (a.pullback (krausPositiveUnitMap Φ))
      (b.pullback (krausPositiveUnitMap Φ)) ∧
    ∃ B : KrausChannel (Fin (Fintype.card n)) n (n × n),
      partialTraceB_density (B.applyDensity x) = x ∧ partialTraceA_density (B.applyDensity x) = x ∧
      partialTraceB_density (B.applyDensity y) = y ∧ partialTraceA_density (B.applyDensity y) = y := by
  dsimp only
  have eqn := fun s => (orthogonal_records_eq_pinch V hV ω records s).1
  refine ⟨eqn ρ, ?_, orthogonal_records_effects_joint_compatible V hV ω records a b,
    (orthogonal_records_states_broadcastable V hV ω records ρ σ).2⟩
  rw [eqn, eqn ρ]
  exact stage3_pinching_idempotent_and_classical.1 ρ

/-- The selective Lüders branch is defined precisely when its Born weight is positive. -/
noncomputable def ludersConditionedState (P : Matrix n n ℂ) (hP : IsStarProjection P)
    (ρ : DensityState n) (hProb : 0 < (P * ρ.mat).trace.re) : DensityState n := by
  let p := (P * ρ.mat).trace.re
  have pos : IsPosSemidef (P * ρ.mat * P) := by
    simpa only [(isHermitian_of_starProjection hP).eq] using ρ.psd.conj P
  have tr : (P * ρ.mat * P).trace = (P * ρ.mat).trace := by
    rw [Matrix.trace_mul_comm (P * ρ.mat) P, ← Matrix.mul_assoc, hP.isIdempotentElem]
  refine ⟨((1 / p : ℝ) : ℂ) • (P * ρ.mat * P),
    IsPosSemidef.smul_nonneg (one_div_nonneg.mpr hProb.le) pos, ?_⟩
  have realTrace : (P * ρ.mat * P).trace = (p : ℂ) := by
    rw [← pos.1.trace_re_eq, tr]
  rw [Matrix.trace_smul, smul_eq_mul, realTrace, ← Complex.ofReal_mul, one_div_mul_cancel hProb.ne',
    Complex.ofReal_one]

open scoped ComplexOrder in
/-- Probability one means that the entire input is supported in the chosen subspace.
This applies to a single projector of any rank and requires no division by the probability. -/
theorem projective_born_one_iff_supported (P : Matrix n n ℂ) (hP : IsStarProjection P)
    (ρ : DensityState n) : (P * ρ.mat).trace.re = 1 ↔ P * ρ.mat = ρ.mat := by
  constructor
  · intro certain
    let Q := 1 - P
    have hQ : IsStarProjection Q := hP.one_sub
    have pos : IsPosSemidef (Q * ρ.mat * Q) := by
      simpa only [(isHermitian_of_starProjection hQ).eq] using ρ.psd.conj_right Q
    have zeroBlock : Q * ρ.mat * Q = 0 := by
      apply pos.trace_eq_zero_iff.mp
      rw [Matrix.trace_mul_comm (Q * ρ.mat) Q, ← Matrix.mul_assoc, hQ.isIdempotentElem]
      simp only [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
        ρ.trace_re, certain, sub_self]
    obtain ⟨L, factor⟩ := ρ.psd.exists_gram
    have killed : Q * L = 0 := by
      apply Matrix.self_mul_conjTranspose_eq_zero.mp
      rw [Matrix.conjTranspose_mul, (isHermitian_of_starProjection hQ).eq]
      simpa only [factor, Matrix.mul_assoc] using zeroBlock
    have outside : Q * ρ.mat = 0 := by rw [factor, ← Matrix.mul_assoc, killed, Matrix.zero_mul]
    simpa only [Q, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] using outside
  · intro supported
    rw [supported, ρ.trace_re]

/-- For any finite projective measurement, the trace distance from the unread output to
a positive-weight branch is the total Born weight of all the other outcomes. This includes
degenerate projectors and mixed input states. -/
theorem stage4_luders_distance_and_coincidence {κ : Type*} [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (ρ : DensityState n) (k : κ)
    (hp : 0 < (P k * ρ.mat).trace.re) :
    let p := (P k * ρ.mat).trace.re
    let unread := (ludersChannel P hP).applyDensity ρ
    let branch := ludersConditionedState (P k) (hP.1 k) ρ hp
    traceDist unread branch = 1 - p ∧ (unread = branch ↔ p = 1) := by
  classical
  let p := (P k * ρ.mat).trace.re
  let unread := (ludersChannel P hP).applyDensity ρ
  let branch := ludersConditionedState (P k) (hP.1 k) ρ hp
  let block := fun j => P j * ρ.mat * (P j)ᴴ
  let rest := ∑ j ∈ Finset.univ.erase k, block j
  have weighted : (p : ℂ) • branch.mat = block k := by
    change (p : ℂ) • (((1 / p : ℝ) : ℂ) • _) = _
    rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hp.ne', Complex.ofReal_one,
      one_smul, show block k = P k * ρ.mat * P k by
        simp only [block, (isHermitian_of_starProjection (hP.1 k)).eq]]
  have split : unread.mat = rest + (p : ℂ) • branch.mat := by
    rw [weighted]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ k)).symm
  have restPos : IsPosSemidef rest :=
    IsPosSemidef.sum _ _ fun j _ => ρ.psd.conj_right (P j)
  have mass : rest.trace.re = 1 - p := by
    have tr := unread.trace_re
    rw [split, Matrix.trace_add, Matrix.trace_smul, branch.trace_one, smul_eq_mul, mul_one,
      Complex.add_re, Complex.ofReal_re] at tr
    linarith
  have otherMass : 0 ≤ 1 - p := mass ▸ restPos.trace_nonneg
  -- The two positive terms in the difference each have trace 1 − p.
  have diff : unread.mat - branch.mat = rest - ((1 - p : ℝ) : ℂ) • branch.mat := by
    rw [split, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have upper := traceNormSplit_le_of_split restPos (IsPosSemidef.smul_nonneg otherMass branch.psd) diff
  rw [mass, Matrix.trace_smul, branch.trace_one, smul_eq_mul, mul_one, Complex.ofReal_re] at upper
  -- Reading the same outcome again attains the bound: its two probabilities are 1 and p.
  let effect := effectOfMatrix (P k) (isPosSemidef_of_starProjection (hP.1 k))
    (isPosSemidef_of_starProjection (hP.1 k).one_sub)
  have repeatBranch : effect.eval (densityToState branch) = 1 := by
    change (P k * branch.mat).trace.re = 1
    suffices P k * branch.mat = branch.mat by rw [this, branch.trace_re]
    change P k * (((1 / p : ℝ) : ℂ) • (P k * ρ.mat * P k)) =
      ((1 / p : ℝ) : ℂ) • (P k * ρ.mat * P k)
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (hP.1 k).isIdempotentElem]
  have repeatUnread : effect.eval (densityToState unread) = p := by
    have keep := luders_preserves_measured P hP (fun j => if j = k then (1 : ℂ) else 0) ρ.mat
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at keep
    exact congrArg Complex.re keep
  have lower := abs_effect_diff_le_baseDist effect (densityToState unread) (densityToState branch)
  rw [repeatUnread, repeatBranch, quantum_baseDist_eq_traceDist, abs_of_nonpos (by linarith)] at lower
  have distance : traceDist unread branch = 1 - p := by
    apply le_antisymm
    · unfold traceDist; linarith
    · linarith
  refine ⟨distance, ?_⟩
  rw [← traceDist_eq_zero_iff, distance]
  exact sub_eq_zero.trans eq_comm

theorem pauliZ_plus_born (b : Bool) : (pauliZProj b * ketPlusState.mat).trace.re = 1 / 2 := by
  cases b <;>
    simp only [pauliZProj, projZ0, projZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, ketPlusState_mat_entry] <;> norm_num

/-- Both outcomes have positive weight, so the same construction gives both selective branches. -/
noncomputable def plusZBranch (b : Bool) : DensityState (Fin 2) :=
  ludersConditionedState (pauliZProj b) (pauliZProj_isOrthoProjFamily.1 b) ketPlusState
    (by rw [pauliZ_plus_born]; norm_num)

theorem plusZBranch_eq (b : Bool) :
    plusZBranch b = if b then QuantumOperatorLayer.ket0State else ket1State := by
  apply DensityState.ext
  change ((1 / (pauliZProj b * ketPlusState.mat).trace.re : ℝ) : ℂ) •
    (pauliZProj b * ketPlusState.mat * pauliZProj b) = _
  rw [pauliZ_plus_born]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        ketPlusState_mat_entry, smul_eq_mul];
       rw [ket1State_mat_eq];
       norm_num [pauliZProj, projZ1])
  · simp only [↓reduceIte]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        ketPlusState_mat_entry, smul_eq_mul];
       rw [ket0State_mat_eq];
       norm_num [pauliZProj, projZ0])

/-- For X-plus input the decohered mixture lies exactly halfway from either pure Z branch.
The nonselective instrument also changes the X-plus outcome probability. -/
theorem stage4_strictly_separated_from_stage3_decoherence :
    let d := pinch.applyDensity ketPlusState
    d = DensityState.maxMixed (Fin 2) ∧ vonNeumannEnt d = Real.log 2 ∧ 0 < Real.log 2 ∧
    plusZBranch true = QuantumOperatorLayer.ket0State ∧ plusZBranch false = ket1State ∧
    (∀ b, vonNeumannEnt (plusZBranch b) = 0 ∧ traceDist d (plusZBranch b) = 1 / 2) ∧
    projXPlusEffect.eval (densityToState ketPlusState) = 1 ∧
    projXPlusEffect.eval (pauliZLudersInstrument.totalChannel.applyState
      (densityToState ketPlusState)) = 1 / 2 := by
  have mixed := stage3_orthogonal_phase_collision.2.1
  have agree : ketPlusState = plusState := by
    apply DensityState.ext
    rw [plusState_mat_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projXPlus, ketPlusState_mat_entry]
  have disturb := l3_pauliZ_instrument_disturbs_plusState
  rw [← agree] at disturb
  refine ⟨mixed, by rw [mixed, vonNeumannEnt_maxMixed]; norm_num, Real.log_pos (by norm_num),
    plusZBranch_eq true, plusZBranch_eq false, fun b => ⟨?_, ?_⟩, disturb.1, disturb.2.1⟩
  · cases b
    · rw [plusZBranch_eq]; exact vonNeumannEnt_pure ket1 ket1_norm
    · rw [plusZBranch_eq]; exact vonNeumannEnt_pure QuantumOperatorLayer.ket0 QuantumOperatorLayer.ket0_norm
  · have unreadZ : (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).applyDensity ketPlusState =
        pinch.applyDensity ketPlusState := by
      apply DensityState.ext
      change ludersApply pauliZProj ketPlusState.mat = pinch.apply ketPlusState.mat
      rw [pinch_apply]
      ext i j
      fin_cases i <;> fin_cases j
      all_goals
        simp only [ludersApply, Fintype.sum_bool, Matrix.add_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, ketPlusState_mat_entry]
        norm_num [pauliZProj, projZ0, projZ1]
      all_goals exact (ketPlusState_mat_entry _ _).symm
    have d := (stage4_luders_distance_and_coincidence pauliZProj pauliZProj_isOrthoProjFamily
      ketPlusState b (by rw [pauliZ_plus_born]; norm_num)).1
    change traceDist _ (plusZBranch b) = 1 - (pauliZProj b * ketPlusState.mat).trace.re at d
    rw [unreadZ, pauliZ_plus_born] at d
    exact d.trans (by norm_num)

/-- The three labels index interpretations of the very same operational experiment. -/
abbrev MeasurementInterpretation := Fin 3

def MeasurementInterpretation.collapse : MeasurementInterpretation := 0
def MeasurementInterpretation.everett : MeasurementInterpretation := 1
def MeasurementInterpretation.hiddenVariable : MeasurementInterpretation := 2

/-- Instrument probabilities, unconditioned pointer readout, and the unnormalized
posterior for every positive-probability outcome are all operationally specified. -/
def OperationalMeasurementLaw (d : DensityState (Fin 2)) (_interp : MeasurementInterpretation) : Prop :=
  (∀ b, (pauliZLudersInstrument.branchEffect b).eval (densityToState d) =
    (pauliZProj b * d.mat).trace.re) ∧
  pinch.applyDensity d = diagState (diagDist d) ∧
  ∀ b (p : 0 < (pauliZProj b * d.mat).trace.re),
    (((pauliZProj b * d.mat).trace.re : ℂ) •
      (ludersConditionedState (pauliZProj b) (pauliZProj_isOrthoProjFamily.1 b) d p).mat) =
      pauliZProj b * d.mat * pauliZProj b

theorem operationalMeasurementLaw_holds (d : DensityState (Fin 2)) (v : MeasurementInterpretation) :
    OperationalMeasurementLaw d v := by
  refine ⟨fun b => ?_, pinch_state d, fun b p => ?_⟩
  · rw [ludersInstrument_branchEffect]
    rfl
  · change ((_ : ℝ) : ℂ) • (((1 / (pauliZProj b * d.mat).trace.re : ℝ) : ℂ) • _) = _
    rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel p.ne', Complex.ofReal_one, one_smul]

/-- For each of the three proposed interpretations there is a rival on the same dynamics.
The kernel's parameter-independence theorem rules out entailment for every label. -/
theorem stage4_measurement_interpretation_firewall :
    ParamIndep OperationalMeasurementLaw ∧ ∀ target : MeasurementInterpretation,
      ¬ ∀ d interp, OperationalMeasurementLaw d interp → interp = target := by
  have ind : ParamIndep OperationalMeasurementLaw := fun _ _ _ h => h
  refine ⟨ind, fun target => ?_⟩
  obtain ⟨v, different⟩ : ∃ v : MeasurementInterpretation, v ≠ target := by
    by_cases h : target = .collapse
    · exact ⟨.everett, h ▸ (by decide : MeasurementInterpretation.everett ≠ .collapse)⟩
    · exact ⟨.collapse, Ne.symm h⟩
  exact ind.cannot_entail (Target := (· = target))
    (operationalMeasurementLaw_holds ketPlusState .collapse) different


/-- Parameters of a finite, zero-field Curie–Weiss experiment. -/
structure CWSystem where
  N : ℕ
  β : ℝ
  J : ℝ

noncomputable def CWSystem.zeroFieldMean (s : CWSystem) := cwExpectedMag s.N s.β s.J 0

/-- At even size this is the assertion that zero magnetization is a mode. -/
def CWSystem.centralMode (s : CWSystem) : Prop :=
  ∀ k ≤ s.N, cwProb s.N s.β s.J 0 k ≤ cwProb s.N s.β s.J 0 (s.N / 2)

/-- At size two the uncoupled ensemble has its peak at the center. At the same size and
temperature the ordered regime puts more weight at an endpoint. Their observed means are
both zero. In the large-size ordered regime a whole central band loses mass exponentially. -/
theorem stage5_macro_mean_projection_hides_bimodal_peaks {β J : ℝ} (hβ : 0 < β) (hJ : 1 < β * J) :
    (∀ s : CWSystem, s.zeroFieldMean = 0) ∧
    Situational CWSystem.zeroFieldMean CWSystem.centralMode ∧
    (∃ δ > 0, ∃ c > 0, (∀ᶠ N : ℕ in atTop,
      cwMass N β J 0 (fun x => |x| ≤ δ) ≤ ((N : ℝ) + 1)^2 * Real.exp (-(N : ℝ)*c)) ∧
      Tendsto (fun N => cwMass N β J 0 (fun x => |x| ≤ δ)) atTop (𝓝 0)) ∧
    ∃ m > 0, (∀ N ≥ 1, Tendsto (cwExpectedMag N β J) (𝓝 0) (𝓝 0) ∧ cwExpectedMag N β J 0 = 0) ∧
      ∀ h > 0, ∀ᶠ N : ℕ in atTop, m ≤ cwExpectedMag N β J h := by
  have mean (s : CWSystem) : s.zeroFieldMean = 0 := cwExpectedMag_zero_field_eq_zero ..
  let free : CWSystem := ⟨2, β, 0⟩
  let coupled : CWSystem := ⟨2, β, J⟩
  have center : free.centralMode := by
    intro k hk
    dsimp only [free, CWSystem.centralMode, cwProb]
    apply div_le_div_of_nonneg_right _ (cwPartition_pos ..).le
    change k ≤ 2 at hk
    interval_cases k <;> norm_num [cwWeight, Nat.choose]
  have offCenter : ¬ coupled.centralMode := by
    intro mode
    have le := mode 0 (Nat.zero_le _)
    dsimp only [coupled, CWSystem.centralMode, cwProb] at le
    have bad := (div_le_div_iff_of_pos_right (cwPartition_pos 2 β J 0)).mp le
    have edge : cwWeight 2 β J 0 0 = Real.exp (β*J) := by
      unfold cwWeight
      norm_num
    rw [edge] at bad
    norm_num [cwWeight, Nat.choose] at bad
    linarith [Real.add_one_le_exp (β * J)]
  exact ⟨mean, ⟨free, coupled, (mean free).trans (mean coupled).symm, center, offCenter⟩,
    cw_equator_exponential_suppression hJ, cw_noncommuting_thermodynamic_limits hβ hJ⟩

/-- A physical collision survives every downstream language. The second conclusion locates
failure at a missing model premise or at the model-to-world implication. -/
theorem stage5_unified_two_projection_bridge {World Local Verbal : Type*}
    (phys : World → Local) (lang : Local → Verbal) (future : World → Prop)
    {yes no : World} (collision : phys yes = phys no) (good : future yes) (bad : ¬ future no)
    (cert : Verbal → Prop) (prem predicts : Local → Prop) (sound : ∀ x, prem x → predicts x)
    (dec : Decidable (prem (phys no))) :
    (¬ ((∀ w, future w → cert (lang (phys w))) ∧ (∀ w, cert (lang (phys w)) → future w))) ∧
    ((¬ prem (phys no)) ∨ (prem (phys no) ∧ predicts (phys no) ∧ ¬ future no ∧
      ¬ ∀ w, predicts (phys w) → future w)) :=
  ⟨(model_fiber_split_refutes_every_verbal_refinement phys lang future collision good bad cert).2.2,
    two_projection_attribution_dichotomy phys prem predicts future sound no bad dec⟩

/-- Through any finite horizon the Bell marginal supplies the same local record as the
constant maximally mixed stream. Its release after that horizon defeats product isolation. -/
theorem stage5_bell_release_verbal_ceiling {Verbal : Type*} (T : Nat)
    (lang : List (DensityState (Fin 2)) → Verbal) (cert : Verbal → Prop)
    (refutes : List (DensityState (Fin 2)) → Bool)
    (sound : ∀ tr, AlwaysProductIsolated tr → refutes (prefixOf T tr) = false) :
    Situational (prefixOf T) AlwaysProductIsolated ∧
    (¬ ((∀ tr, AlwaysProductIsolated tr → cert (lang (prefixOf T tr))) ∧
        (∀ tr, cert (lang (prefixOf T tr)) → AlwaysProductIsolated tr))) ∧
    refutes (prefixOf T (bellReleaseTrace T)) = false ∧ ¬ AlwaysProductIsolated (bellReleaseTrace T) := by
  have agree := bellReleaseTrace_agrees T
  have bad := bellReleaseTrace_not_isolated T
  exact ⟨⟨_, _, agree, mixedTrace_isolated, bad⟩,
    (stage5_unified_two_projection_bridge (prefixOf T) lang AlwaysProductIsolated agree
      mixedTrace_isolated bad cert (fun _ => True) (fun _ => True) (fun _ h => h) (isTrue trivial)).1,
    local_sound_monitor_passes_bell_release T refutes sound, bad⟩

end CausalSpaceProjection
