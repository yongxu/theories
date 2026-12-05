import OpenConcern.OperatorConcernTheory

/-!
# Operator Concern Widening, Disturbance Walls & Commutative Recovery (`OpenConcern.OperatorConcernWitnesses`)

Split leaf for `OpenConcern.OperatorConcern`.
-/

namespace OpenConcern.OperatorConcern

open scoped Matrix Kronecker BigOperators
open ObservationalFidelity
open QuantumOperatorLayer
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3
open OpenOntology.OperatorTower
open OpenConcern.ReplicatorThresholds

/-! ## Section 1: Tower Concern-Sector Growth & Classical Edge-Law Condensation -/

/-- Central concern-weighting operator on stage `k` assigning complex concern weight `w α`
to each stage-`k` edge-mode sector `α : StageSector k`. -/
noncomputable def concernSectorOp (k : ℕ) (w : StageSector k → ℂ) : Matrix (StageIdx k) (StageIdx k) ℂ :=
  centerOp (StageI k) (StageJ k) w

theorem concernSectorOp_mem_stageCenter (k : ℕ) (w : StageSector k → ℂ) :
    concernSectorOp k w ∈ StageCenter k :=
  ⟨w, rfl⟩

theorem concernSectorOp_mem_stageAlg (k : ℕ) (w : StageSector k → ℂ) :
    concernSectorOp k w ∈ StageAlg k := by
  have hCtr : (StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _)) = StageCenter k :=
    (tower_center_strict_growth k).1
  have hMem : concernSectorOp k w ∈ StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _) := by
    rw [hCtr]
    exact concernSectorOp_mem_stageCenter k w
  exact hMem.1

/-- **Tower Concern-Sector Growth & Condensation Compatibility (`l3_tower_concern_sector_growth`):**
At every stage `k : ℕ` and nontrivial branching `1 ≤ m`:
1. `towerEmbedStep k` is an injective unital `⋆`-algebra inclusion;
2. `Z(A_k) = StageCenter k` grows strictly (`2 ^ k < 2 ^ (k + 1)`), splitting every stage-`k`
   central concern projector `P_α ↦ P_{α·0} + P_{α·1}` with refined sector `P_{α·0} ∈ Z(A_{k+1}) \ im(towerEmbedStep k)`;
3. Lifted stage-`k` `concernSectorOp` expectations agree identically with the classical `L2`
   pushforward `pushforward dropLast (edgeLaw ρ)`;
4. Parametric Type I center scales strictly as `(m + 1) ^ k < (m + 1) ^ (k + 1)` for `1 ≤ m`,
   contrasting with flat `1 = 1` collapse at `m = 0`. -/
theorem l3_tower_concern_sector_growth (k m : ℕ) (hm : 1 ≤ m) :
    Function.Injective (towerEmbedStep k) ∧
    (StageAlg k ⊓ StarSubalgebra.centralizer ℂ (StageAlg k : Set _)) = StageCenter k ∧
    Module.finrank ℂ (StageCenter k) = 2 ^ k ∧
    Module.finrank ℂ (StageCenter (k + 1)) = 2 ^ (k + 1) ∧
    Module.finrank ℂ (StageCenter k) < Module.finrank ℂ (StageCenter (k + 1)) ∧
    (∀ α : StageSector k,
      (towerEmbedStep k ⟨centralProj (StageI k) (StageJ k) α,
        centralProj_mem_local (StageI k) (StageJ k) α⟩).1 =
        centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false) +
        centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α true) ∧
      centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false) ∈ StageCenter (k + 1) ∧
      ¬ ∃ x : StageAlg k,
        (towerEmbedStep k x).1 =
          centralProj (StageI (k + 1)) (StageJ (k + 1)) (extendWord α false)) ∧
    (∀ (c : StageSector k → ℂ) (ρ : DensityState (StageIdx (k + 1))),
      (liftLocalMat (concernSectorOp k c) * ρ.mat).trace =
        ∑ α : StageSector k,
          c α * ((pushforward dropLast
            (edgeLaw (StageI (k + 1)) (StageJ (k + 1)) ρ)).w α : ℂ)) ∧
    (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) =
      (m + 1) ^ k ∧
     Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) =
      (m + 1) ^ (k + 1) ∧
     Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((m + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2))) ∧
    (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
     Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)) = 1 ∧
     ¬ (Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ k)) (fun _ => Fin 2) (fun _ => Fin 2)) <
      Module.finrank ℂ
        (centerAlgebra (Λ := Fin ((0 + 1) ^ (k + 1))) (fun _ => Fin 2) (fun _ => Fin 2)))) := by
  have hGrowth := tower_center_strict_growth k
  have hParam := l3_inductive_typeI_center_growth m k hm
  have hFlat := l3_branching_zero_center_flat_witness k
  exact ⟨towerEmbedStep_injective k, hGrowth.1, hGrowth.2.1, hGrowth.2.2.1, hGrowth.2.2.2.1,
    fun α => ⟨towerEmbedStep_maps_centralProj k α, (hGrowth.2.2.2.2 α).1, (hGrowth.2.2.2.2 α).2⟩,
    fun c ρ => tower_edgeLaw_condensation_compatibility k c ρ,
    hParam,
    ⟨hFlat.1, hFlat.2.1, hFlat.2.2.2⟩⟩

/-! ## Section 2: Commutant-Blind Concern Healed by Subalgebra Widening -/

/-- **Commutant-Blind Concern Healed at Every Stage `k` (`l3_commutant_blind_concern_healed`):**
Unites strict subalgebra widening (`stageWidened_strict_gt`) with all three L3 healing engines
(`tower_stage_commutant_blindness_and_widening`): Tier 0a blindness refutation & exact widened
certificate, selective alarm & `OpenComposition.InterfaceContract`, and operational
`subalgebraHeadroom` values `.fin d` on `StageAlg k` vs `.fin 0` on `stageWidenedAlg k`
(strict `GenerativeViability.ExtLt` reduction holds explicitly whenever `0 < d`; see
`l3_commutant_blind_concern_healed_strict` and `quantumConcernStage_commutant_blind_then_healed`). -/
theorem l3_commutant_blind_concern_healed (k scale d : ℕ) (hScale : 1 ≤ scale) :
    (StageAlg k ≤ stageWidenedAlg k ∧
     stageWitnessOp k ∈ StageCommutant k ∧
     stageWitnessOp k ∉ StageAlg k ∧
     stageWitnessOp k ∈ stageWidenedAlg k) ∧
    (∃ (B : Matrix (StageIdx k) (StageIdx k) ℂ)
       (ρSafe ρDrained : DensityState (StageIdx k)),
       LocalSubalgebraAgree (StageI k) (StageJ k) ρSafe ρDrained ∧
       quantumExpectGuard B ρSafe ∧
       ¬ quantumExpectGuard B ρDrained ∧
       (∀ cert : DensityState (StageIdx k) → Prop,
         Becoming.Respects (LocalSubalgebraAgree (StageI k) (StageJ k)) cert →
         ¬ ((∀ ρ, quantumExpectGuard B ρ → cert ρ) ∧
            (∀ ρ, cert ρ → quantumExpectGuard B ρ))) ∧
       Becoming.Respects (WidenedSubalgebraAgree (StageI k) (StageJ k) B)
         (quantumExpectGuard B) ∧
       ¬ WidenedSubalgebraAgree (StageI k) (StageJ k) B ρSafe ρDrained) ∧
    (let B := stageWitnessOp k
     let A₂ := stageWidenedAlg k
     let Ψ := commutantPinchChannel (StageI k) (StageJ k)
     let ρ := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
     let safeState := Ψ.val.applyDensity ρ
     StageAlg k ≤ A₂ ∧ B ∈ A₂ ∧
     Ψ.val.kraus ⟨stageWitnessSector k, (0 : Fin 2)⟩ ∉ StarSubalgebra.centralizer ℂ (A₂ : Set _) ∧
     (widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).emitAlarm (ρ, 0)
       ((widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).drawInt (ρ, 0)) = false ∧
     (widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).emitAlarm (safeState, 0)
       ((widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState).drawInt (safeState, 0)) = true ∧
     Nonempty (Becoming.OpenComposition.InterfaceContract
       (Becoming.OpenComposition.OpenComponent.compose
         (widenedLocalComponent (StageI k) (StageJ k) Unit scale B safeState)
         (inducedCommutantComponent (StageI k) (StageJ k) Unit scale 0 0 1))
       ((ρ, 0), (ρ, 0)))) ∧
    (let rhoP := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
     let rhoM := GenerativeViability.drainMinusState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
     let remDebit := GenerativeViability.witnessRemDebit (StageI k) (StageJ k) (stageWitnessSector k) (0 : Fin 2) (1 : Fin 2) d
     GenerativeViability.subalgebraHeadroom (StageAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin d ∧
     GenerativeViability.subalgebraHeadroom (stageWidenedAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin 0) :=
  let hW := tower_stage_commutant_blindness_and_widening k scale d hScale
  ⟨stageWidened_strict_gt k, hW.1, hW.2.1, hW.2.2⟩

/-- **Strict Headroom Reduction under Explicit `0 < d` (`l3_commutant_blind_concern_healed_strict`):**
Companion to `l3_commutant_blind_concern_healed` requiring `hd : 0 < d` explicitly to conclude
strict `GenerativeViability.ExtLt` headroom drop `.fin 0 < .fin d`. -/
theorem l3_commutant_blind_concern_healed_strict (k scale d : ℕ)
    (hScale : 1 ≤ scale) (hd : 0 < d) :
    let rhoP := drainWitnessState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
    let rhoM := GenerativeViability.drainMinusState (StageI k) (StageJ k) (stageWitnessSector k) Fin.zero_ne_one
    let remDebit := GenerativeViability.witnessRemDebit (StageI k) (StageJ k) (stageWitnessSector k) (0 : Fin 2) (1 : Fin 2) d
    GenerativeViability.subalgebraHeadroom (StageAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin d ∧
    GenerativeViability.subalgebraHeadroom (stageWidenedAlg k : Set _) [rhoP, rhoM] [false, true] remDebit = .fin 0 ∧
    GenerativeViability.ExtLt
      (GenerativeViability.subalgebraHeadroom (stageWidenedAlg k : Set _) [rhoP, rhoM] [false, true] remDebit)
      (GenerativeViability.subalgebraHeadroom (StageAlg k : Set _) [rhoP, rhoM] [false, true] remDebit) := by
  intro rhoP rhoM remDebit
  have hHead := (l3_commutant_blind_concern_healed k scale d hScale).2.2.2
  refine ⟨hHead.1, hHead.2, ?_⟩
  rw [hHead.2, hHead.1]
  exact (GenerativeViability.extLt_fin_iff 0 d).mpr hd

/-! ## Section 3: Classical Non-Disturbing Widening vs. Non-Commuting Care Disturbance Wall -/

/-- **Classical `L2` Concern Widening Is Disturbance-Free (`l2_classical_concern_widening_nondisturbing`):**
Extending any classical concern observable `q₁ : V → O₁` with ANY second observable `q₂ : V → O₂`
commutes identically, admits exact joint Born distribution, leaves `diagDensity μ` undisturbed
under both Lüders channels, incurs zero `maxDisturbDraw`, and permits universal broadcasting. -/
theorem l2_classical_concern_widening_nondisturbing
    {V O₁ O₂ : Type} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
    [Fintype O₂] [DecidableEq O₂]
    (q₁ : V → O₁) (q₂ : V → O₂) (μ : FinDist V)
    (compat : List (DensityState V)) (scale : ℕ) :
    (∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
      classicalProj q₂ o₂ * classicalProj q₁ o₁) ∧
    commutingJointDist
      (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
      (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)
      (classicalProj_comm q₁ q₂) (diagDensity μ) =
      pushforward (fun v => (q₁ v, q₂ v)) μ ∧
    (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
      (diagDensity μ).mat = (diagDensity μ).mat ∧
    (ludersChannel (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)).apply
      (diagDensity μ).mat = (diagDensity μ).mat ∧
    (∀ o₂, GenerativeViability.maxDisturbDraw
      (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
      (classicalProj q₂ o₂) compat scale = 0) ∧
    Broadcasts (classicalBipartiteComposite V V) (fun _ => True) (classicalBroadcastChannel V) :=
  l2_classical_extension_nondisturbing q₁ q₂ μ compat scale

/-- **Non-Commuting Care Disturbance Wall (`l3_noncommuting_care_disturbance_wall`):**
1. *(Tower-native at EVERY stage `k : ℕ`):* Inside `StageAlg k` (lifted compatibly by
   `towerEmbedStep k`), `towerLocalPauliZProj k` and `towerLocalPauliX k` fail to commute, disturb
   `towerPlusState k` from `1 → 0`, inject `0 < scale ≤ maxDisturbDraw` vs `0` for commuting
   `towerLocalPauliZ k`, AND strictly raise `GenerativeViability.projMeasTotalBurden` (`ExtLt`) for
   every response schedule `(Rem, resp, states, remDebit)`.
2. *(Qubit extension wall + commuting-care contrast):* Joins
   `l3_noncommutative_ontology_extension_wall` (joint POVM failure, `¬ ProjectiveNonDisturbing`,
   `ifaceDraw_L3` jump, `projMeasTotalBurden` `ExtLt`, Robertson floor `1`, no cloning) and
   `GenerativeViability.operational_widening_qubit_witness`.
3. *(Exact commutation characterization):* `luders_nondisturb_iff_commute`. -/
theorem l3_noncommuting_care_disturbance_wall
    (k scale : ℕ) (hScale : 1 ≤ scale)
    (A : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (compat : List (DensityState (Fin 2))) (hPlus : plusState ∈ compat) :
    -- 1. Tower-native StageAlg k disturbance wall + strict ExtLt on projMeasTotalBurden
    ((∀ b : Bool, towerLocalPauliZProj k b ∈ StageAlg k) ∧
     towerLocalPauliX k ∈ StageAlg k ∧
     towerLocalPauliZ k ∈ StageAlg k ∧
     (towerEmbedStep k ⟨towerLocalPauliX k, towerLocalPauliX_mem_stageAlg k⟩).1 =
       towerLocalPauliX (k + 1) ∧
     comm (towerLocalPauliX k) (towerLocalPauliZ k) ≠ 0 ∧
     (towerLocalPauliX k * (towerPlusState k).mat).trace = 1 ∧
     (towerLocalPauliX k *
       (ludersChannel (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)).apply
         (towerPlusState k).mat).trace = 0 ∧
     GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
       (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliZ k) [towerPlusState k] scale = 0 ∧
     scale ≤ GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
       (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale ∧
     0 < GenerativeViability.maxDisturbDraw (towerLocalPauliZProj k)
       (towerLocalPauliZProj_isOrthoProjFamily k) (towerLocalPauliX k) [towerPlusState k] scale ∧
     (∀ (Rem : Type) (resp : Bool → Rem) (states : List (DensityState (StageIdx k)))
         (remDebit : DensityState (StageIdx k) → Rem → ℕ),
       GenerativeViability.ExtLt
         (GenerativeViability.projMeasTotalBurden (StageAlg k)
           (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)
           resp states remDebit (towerLocalPauliZ k) [towerPlusState k] scale)
         (GenerativeViability.projMeasTotalBurden (StageAlg k)
           (towerLocalPauliZProj k) (towerLocalPauliZProj_isOrthoProjFamily k)
           resp states remDebit (towerLocalPauliX k) [towerPlusState k] scale))) ∧
    -- 2. Qubit non-commutative ontology extension wall
    (comm pauliX pauliZ ≠ 0 ∧
     ¬ JointPOVMCompatiblePair projZ0 projZ1 projXPlus projXMinus ∧
     ¬ ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily ∧
     (pauliX * plusState.mat).trace = 1 ∧
     (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0 ∧
     GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliZ compat scale = 0 ∧
     scale ≤ GenerativeViability.maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
     Module.finrank ℂ A + scale ≤
       GenerativeViability.ifaceDraw_L3 A pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scale ∧
     (∀ (Rem : Type) (resp : Bool → Rem) (states : List (DensityState (Fin 2)))
         (remDebit : DensityState (Fin 2) → Rem → ℕ),
       GenerativeViability.ExtLt
         (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
           resp states remDebit pauliZ compat scale)
         (GenerativeViability.projMeasTotalBurden A pauliZProj pauliZProj_isOrthoProjFamily
           resp states remDebit pauliX compat scale)) ∧
     obsVar ket0State pauliX * obsVar ket0State pauliY = 1 ∧
     (∀ {ι : Type} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)),
       ¬ (Φ.applyDensity ket0State = DensityState.kronecker ket0State ket0State ∧
          Φ.applyDensity plusState = prodDensity plusState plusState))) ∧
    -- 3. Commuting boundary-respecting care contrast (operational_widening_qubit_witness)
    (let I : Unit → Type := fun _ => Unit
     let J : Unit → Type := fun _ => Bool
     let A₀ := localSubalgebra I J
     let B := drainWitnessOp I J () false true
     let A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
     let rhoP := drainWitnessState I J () (Bool.noConfusion : false ≠ true)
     let rhoM := GenerativeViability.drainMinusState I J () (Bool.noConfusion : false ≠ true)
     let stQ := [rhoP, rhoM]
     let remQ := GenerativeViability.witnessRemDebit I J () false true 4
     let P₀ := centralProj I J
     let hP₀ := centralProj_isOrthoProjFamily I J
     let P₁ := GenerativeViability.witnessProjFamily I J () false true
     let hP₁ := GenerativeViability.witnessProjFamily_isOrthoProjFamily I J () (Bool.noConfusion : false ≠ true)
     GenerativeViability.subalgebraHeadroom (A₀ : Set _) stQ [false, true] remQ = .fin 4 ∧
     GenerativeViability.subalgebraHeadroom (A₁ : Set _) stQ [false, true] remQ = .fin 0 ∧
     GenerativeViability.ExtLt
       (GenerativeViability.projMeasTotalBurden A₁ P₁ hP₁ (fun b => !b) stQ remQ B stQ 1)
       (GenerativeViability.projMeasTotalBurden A₀ P₀ hP₀ (fun _ => false) stQ remQ B stQ 1)) ∧
    -- 4. Exact Lüders non-disturbance iff commutation
    (∀ {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
        (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
        (B : Matrix n n ℂ), IsHermitian B →
      ((∀ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace) ↔
        (∀ j, P j * B = B * P j))) := by
  have hTower := tower_stage_noncommuting_disturbance_wall k scale hScale
  have hQubit := l3_noncommutative_ontology_extension_wall A compat hPlus scale
  have hPos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hScale
  have hWid := GenerativeViability.operational_widening_qubit_witness
  refine ⟨⟨hTower.1, hTower.2.1, hTower.2.2.1, hTower.2.2.2.1, hTower.2.2.2.2.1,
      hTower.2.2.2.2.2.1, hTower.2.2.2.2.2.2.1, hTower.2.2.2.2.2.2.2.1,
      hTower.2.2.2.2.2.2.2.2.1, hTower.2.2.2.2.2.2.2.2.2, ?_⟩,
    ⟨hQubit.1, hQubit.2.1, hQubit.2.2.1, hQubit.2.2.2.1, hQubit.2.2.2.2.1,
      hQubit.2.2.2.2.2.1, hQubit.2.2.2.2.2.2.1, hQubit.2.2.2.2.2.2.2.1,
      hQubit.2.2.2.2.2.2.2.2.1 hPos, hQubit.2.2.2.2.2.2.2.2.2.1,
      hQubit.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hWid.1, hWid.2.1, hWid.2.2.1⟩,
    fun P hP B hB => luders_nondisturb_iff_commute P hP B hB⟩
  intro Rem resp states remDebit
  have hZ0 := hTower.2.2.2.2.2.2.2.1
  have hXPos := hTower.2.2.2.2.2.2.2.2.2
  unfold GenerativeViability.projMeasTotalBurden GenerativeViability.ifaceDraw_L3
  rw [hZ0, add_zero]
  exact (GenerativeViability.extLt_fin_iff _ _).mpr (by omega)

/-! ## Section 4: Entangled Relational Concern Wall -/

/-- **Entangled Relational Concern Wall (`l3_entangled_relational_concern_wall`):**
On two qubits (`Fin 2 × Fin 2`), `bellPhiPlus` and `bellPhiMinus` defeat every additive /
subsystem-local concern summary while remaining maximally distinct relationally:
1. Identical `localAndBasisSummary`, identical reduced marginals `(1/2) • 1` (`traceDist = 0`),
   identical additive subsystem concern sums `fA(ρ_A) + fB(ρ_B)` for EVERY `(fA, fB)`, and
   identical additive local operator traces `Tr((O_A ⊗ I + I ⊗ O_B) ρ)` for EVERY `(O_A, O_B)`;
2. No `< 1` `ApproxSummary` through `localAndBasisSummary`, and for any dynamics `dynStep` that
   preserves equality of the accessible marginal `partialTraceB` (i.e., `partialTraceB ρ₁.mat =
   partialTraceB ρ₂.mat → partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat`),
   no local-marginal coupled value policy can split action choices between `bellPhiPlus` and
   `bellPhiMinus` at any step `t`;
3. Yet globally orthogonal (`traceDist = 1`), maximally CHSH-violating (`2√2 > 2`, `¬ IsSeparable`,
   `¬ UniversalBellLocality`, contrasted against diagonal/classical states obeying `|CHSH| ≤ 2`),
   and maximally separated (`tvDist = 1`) by the global entangled stabilizer `bellXXProj`. -/
theorem l3_entangled_relational_concern_wall :
    ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiPlus =
      ScaleIrreducibility.OperatorBoundary.localAndBasisSummary bellPhiMinus ∧
    (∀ fA fB : DensityState (Fin 2) → ℝ,
      fA (partialTraceB_density bellPhiPlus) + fB (partialTraceA_density bellPhiPlus) =
        fA (partialTraceB_density bellPhiMinus) + fB (partialTraceA_density bellPhiMinus)) ∧
    (∀ O_A O_B : Matrix (Fin 2) (Fin 2) ℂ,
      (((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B)) * bellPhiPlus.mat).trace =
        (((O_A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ O_B)) * bellPhiMinus.mat).trace) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → ε < 1 →
      ¬ ScaleIrreducibility.ContinuousMargin.ApproxSummary
          (fun (_ : Unit) ρ => ScaleIrreducibility.OperatorBoundary.qMargin
            (fun _ : Unit => bellXXOp) () ρ)
          ScaleIrreducibility.OperatorBoundary.localAndBasisSummary ε) ∧
    (∀ {V : Type} (v₀ : V)
        (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Bool)
        (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
        (dynStep : DensityState (Fin 2 × Fin 2) → Bool → DensityState (Fin 2 × Fin 2)),
      (∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
        partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) →
      ∀ t : Nat,
        ¬ (((quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = true ∧
            (quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = false) ∨
          ((quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = false ∧
            (quantumLocalMarginalSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = true))) ∧
    traceDist (partialTraceA_density bellPhiPlus) (partialTraceA_density bellPhiMinus) = 0 ∧
    traceDist (partialTraceB_density bellPhiPlus) (partialTraceB_density bellPhiMinus) = 0 ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ¬ IsSeparable bellPhiPlus ∧
    ¬ IsSeparable bellPhiMinus ∧
    ¬ (∀ ρ : DensityState (Fin 2 × Fin 2), True → |(ρ.mat * bellChshOp).trace.re| ≤ 2) ∧
    (∀ (p : FinDist (Fin 2 × Fin 2)) (ρ : DensityState (Fin 2 × Fin 2)),
      IsSeparable (diagState p) ∧
      |((diagState p).mat * bellChshOp).trace.re| ≤ 2 ∧
      IsSeparable (compBasisDiagState ρ) ∧
      |((compBasisDiagState ρ).mat * bellChshOp).trace.re| ≤ 2) ∧
    tvDist
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiPlus)
      (orthoProjDist bellXXProj bellXXProj_isOrthoProjFamily bellPhiMinus) = 1 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ bellPauliZ) = 0 ∧
    comm bellXXOp (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
  have hObs := l3_entangled_cross_stage_obstruction
  have hBell := bell_local_marginals_blind_and_global_orthogonal
  have hTrA : partialTraceA_density bellPhiPlus = partialTraceA_density bellPhiMinus :=
    DensityState.ext (partialTraceA_bellPhiPlus.trans partialTraceA_bellPhiMinus.symm)
  have hTrB : partialTraceB_density bellPhiPlus = partialTraceB_density bellPhiMinus :=
    DensityState.ext (partialTraceB_bellPhiPlus.trans partialTraceB_bellPhiMinus.symm)
  refine ⟨hObs.1, ?_, ?_, hObs.2.2.1,
    fun v₀ pol upd dynStep hStep t =>
      quantum_local_marginal_cannot_split_bell_action v₀ pol upd dynStep hStep t,
    hBell.2.2.2.2.1, hBell.2.2.2.2.2.1,
    hObs.2.1, hObs.2.2.2.1, hObs.2.2.2.2.1,
    hObs.2.2.2.2.2.2.1, hObs.2.2.2.2.2.2.2.1, hObs.2.2.2.2.2.1,
    ?_,
    hObs.2.2.2.2.2.2.2.2.1, hObs.2.2.2.2.2.2.2.2.2.1, hObs.2.2.2.2.2.2.2.2.2.2⟩
  · intro fA fB
    rw [hTrA, hTrB]
  · intro O_A O_B
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      hBell.2.2.2.2.2.2.1 O_A, hBell.2.2.2.2.2.2.2.1 O_B]
  · intro p ρ
    have hd := diagonal_state_obeys_chsh_two p ρ
    exact ⟨hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩

/-! ## Section 5: Commutative Classical Recovery -/

/-- **Exact `L3 → L2` Commutative Concern Recovery (`l3_concern_commutative_recovers_classical`):**
Joins `OpenOntology.OperatorTower.tower_commutative_recovers_classical` and
`ScaleIrreducibility.OperatorBoundary.l3_commutative_recovers_l2`:
specializing `I = J = Unit` collapses `A = A' = Z(A)` and `condExpChannel` to classical `edgeLaw`,
recovers `traceDist (diagState p) (diagState q) = tvDist p q`, restores separability and
`|CHSH| ≤ 2` on all diagonal and separable states, and recovers classical `L2` behavior across
arbitrary finite sector sets `Λ`. -/
theorem l3_concern_commutative_recovers_classical (k : ℕ)
    (ρ : DensityState (SectorIdx (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit))) :
    localSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) =
      commutantSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ∧
    centerAlgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) =
      localSubalgebra (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ∧
    (condExpChannel (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit)).apply ρ.mat =
      Matrix.diagonal (fun p =>
        ((edgeLaw (Λ := StageSector k) (fun _ => Unit) (fun _ => Unit) ρ).w p.1 : ℂ)) ∧
    (∀ {U : Type} [Fintype U] [DecidableEq U] (p q : FinDist U),
      traceDist (diagState p) (diagState q) = tvDist p q) ∧
    (∀ (p : FinDist (Fin 2 × Fin 2)) (σ : DensityState (Fin 2 × Fin 2)),
      IsSeparable (diagState p) ∧ |((diagState p).mat * bellChshOp).trace.re| ≤ 2 ∧
      IsSeparable (compBasisDiagState σ) ∧ |((compBasisDiagState σ).mat * bellChshOp).trace.re| ≤ 2) ∧
    (∀ ρ : DensityState (Fin 2 × Fin 2), IsSeparable ρ → |(ρ.mat * bellChshOp).trace.re| ≤ 2) ∧
    (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
        (σ : DensityState (SectorIdx (fun _ : Λ => Unit) (fun _ : Λ => Unit))),
      localSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) =
        commutantSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) ∧
      (condExpChannel (fun _ : Λ => Unit) (fun _ : Λ => Unit)).apply σ.mat =
        Matrix.diagonal (fun p => ((edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) σ).w p.1 : ℂ))) := by
  have hTow := tower_commutative_recovers_classical k ρ
  have hRec := ScaleIrreducibility.OperatorBoundary.l3_commutative_recovers_l2
  exact ⟨hTow.1, hTow.2.1, hTow.2.2.1, hRec.1, hRec.2.1, hTow.2.2.2.2, hRec.2.2⟩

end OpenConcern.OperatorConcern
