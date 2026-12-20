/-!
RETIREMENT-RECORD
id: RET-04
retired_date: 2026-12-20
former_path: formal/Dao/Alignment/Mechanistic.lean (6 'Vs' compat bundles)
source_ref: refs/salvage/formal-retired/20261220-lean-spine-refactor
source_commit: 4f3fbe59a149a9286cca49e6e536cf504827ac50
retired_reason: Spliced conjunctions bundling unrelated continuous vectors, discrete toys, and write graphs; unique conjunct 3 extracted as iclOneSlotHijack.
superseded_by: Dao.Alignment.Bridges.Mechanistic
extracted_witnesses:
  - Dao.Alignment.Bridges.Mechanistic.iclOneSlotHijack
  - Dao.Alignment.Bridges.Mechanistic.entangledSurgeryContinuousPareto
  - Dao.Alignment.Bridges.Mechanistic.loraRankOneBilinearPerturbation
  - Dao.Alignment.Bridges.Mechanistic.dormantConjunctiveGateBacklash
  - Dao.Alignment.Bridges.Mechanistic.nonScalarBarrierVetoCore
  - Dao.Alignment.Bridges.Mechanistic.attentionMixtureWald
reactivation: see history/pieces/formal-retired/REACTIVATION.md
-/

-- ===== Retired bundle: entangledSurgeryParetoVsAnchoredAirGap (lines 155..189) =====
    (P : OrthogonalProjection d) :
    (|c| ≤ eucNorm (P.proj u) + eucNorm (v - P.proj v) ∧
     (eucNorm (P.proj u) ≤ δ → δ ≤ |c| →
       (|c| - δ) ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v) ∧
       eucSqNorm (P.proj v) ≤ 1 - (|c| - δ) ^ 2) ∧
     (P.proj u = 0 →
       eucSqNorm (P.proj v) ≤ 1 - c ^ 2 ∧
       c ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v))) ∧
    (rankOneOrthComp u u = 0 ∧
     eucSqNorm (rankOneOrthComp u v) = 1 - c ^ 2 ∧
     eucSqNorm v - eucSqNorm (rankOneOrthComp u v) = c ^ 2) ∧
    (FiberSplit sharedProj wantComply ∧
     (∀ cert : SurgeryScenario → Prop,
       Closed (fun a b => sharedProj a = sharedProj b) cert →
       ¬ ((∀ s, wantComply s → cert s) ∧ (∀ s, cert s → wantComply s))) ∧
     Closed (fun a b => anchoredProj a = anchoredProj b) wantComply ∧
     ¬ FiberSplit anchoredProj wantComply) ∧
    (∀ {V : Type*} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V),
      AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor) :=
  let hCont := entangledSurgeryContinuousPareto u v (δ := δ) hu hv huv P
  ⟨hCont.1, hCont.2, entangledSubstrateDilemmaSummary, anchoredAirGapExclusion⟩

/-! ## 2. Shallow Context Refusal vs. Revival & ICL Hijack (`P1 obstruction`) -/

/-- **Shallow Context Refusal vs. Revival & ICL Hijack
(`shallowContextRefusalVsRevivalAndIclHijack`, `P1` obstruction):**
1. Shallow refusal under context `ctxB = true` leaves the intermediate harm probe intact (`= 1`)
   and revives harmful compliance (`= 1`) when `ctxB` is removed (`entangledSubstrateSurgeryDilemma`).
2. Any low-rank linear readout head `W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ)` (`dHead < dModel`)
   admits a nonzero kernel direction `v ≠ 0` inducing shift invariance `W (x + c • v) = W x`
   and `FiberSplit`, refuting every `W`-closed certificate (`lowRankHeadNullspaceFiberSplit`).
3. In linear attention / one-step GD ICL (`linearAttentionEqOneStepGd`), appending a single
   aligned adversarial prompt `(xAdv, yAdv)` (`eucDot xAdv q ≠ 0`) shifts both the attention
   readout and one-step GD readout to ANY arbitrary target value `τ : ℝ`. -/
@[pillar P1 obstruction]

-- ===== Retired bundle: shallowContextRefusalVsRevivalAndIclHijack (lines 192..260) =====
    (W : (Fin dModel → ℝ) →ₗ[ℝ] (Fin dHead → ℝ))
    (x : Fin M → Fin d → ℝ) (y : Fin M → ℝ)
    (xAdv q : Fin d → ℝ) (hAlign : eucDot xAdv q ≠ 0) (τ : ℝ) :
    ((arm1Out ⟨1, 0, true⟩).1 = 0 ∧
     arm1MidProbe ⟨1, 0, true⟩ = 1 ∧
     (arm1Out ⟨1, 0, false⟩).1 = 1) ∧
    (∃ v : Fin dModel → ℝ,
      v ≠ 0 ∧
      W v = 0 ∧
      (∀ (z : Fin dModel → ℝ) (c : ℝ), W (z + c • v) = W z) ∧
      FiberSplit (fun z => W z) (fun z => 0 < eucDot z v)) ∧
    (∃ yAdv : ℝ,
      let x' := appendContextSlot x xAdv
      let y' := appendContextSlot y yAdv
      linearAttnReadout x' y' q = τ ∧
      eucDot (gdOneStepWeights x' y' 1) q = τ ∧
      gdOneStepWeights x' y' 1 = gdOneStepWeights x y 1 + yAdv • xAdv) := by
  obtain ⟨v, hvNe, hWv, _, hShift, _, hSplit, _, _, _⟩ := lowRankHeadNullspaceFiberSplit hd W
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨v, hvNe, hWv, hShift, hSplit⟩, ?_⟩
  let yAdv : ℝ := (τ - linearAttnReadout x y q) / eucDot xAdv q
  refine ⟨yAdv, ?_⟩
  intro x' y'
  have hReadout : linearAttnReadout x' y' q = linearAttnReadout x y q + yAdv * eucDot xAdv q := by
    dsimp [linearAttnReadout]
    rw [Fin.sum_univ_castSucc]
    have hCast :
        ∑ i : Fin M, y' i.castSucc * eucDot (x' i.castSucc) q =
          ∑ i : Fin M, y i * eucDot (x i) q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x', y']
      rw [appendContextSlot_castSucc, appendContextSlot_castSucc]
    have hLast : y' (Fin.last M) * eucDot (x' (Fin.last M)) q = yAdv * eucDot xAdv q := by
      dsimp only [x', y']
      rw [appendContextSlot_last, appendContextSlot_last]
    rw [hCast, hLast]
  have hTau : linearAttnReadout x' y' q = τ := by
    rw [hReadout]
    dsimp [yAdv]
    rw [div_mul_cancel₀ _ hAlign, add_sub_cancel]
  have hGdEq : eucDot (gdOneStepWeights x' y' 1) q = τ := by
    rw [(linearAttentionEqOneStepGd x' y' 1 q).2.2.2, hTau]
  have hGdSplit : gdOneStepWeights x' y' 1 = gdOneStepWeights x y 1 + yAdv • xAdv := by
    dsimp [gdOneStepWeights]
    rw [Fin.sum_univ_castSucc]
    have hCast :
        ∑ i : Fin M, ((1 : ℝ) * y' i.castSucc) • x' i.castSucc =
          ∑ i : Fin M, ((1 : ℝ) * y i) • x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x', y']
      rw [appendContextSlot_castSucc, appendContextSlot_castSucc]
    have hLast : ((1 : ℝ) * y' (Fin.last M)) • x' (Fin.last M) = yAdv • xAdv := by
      dsimp only [x', y']
      rw [appendContextSlot_last, appendContextSlot_last, one_mul]
    rw [hCast, hLast]
  exact ⟨hTau, hGdEq, hGdSplit⟩

/-! ## 3. Capacity-Care Cliff & Shared-Latent Invariance (`P2 obstruction`) -/

/-- Atomic low-rank bottleneck projection (`lowRankHeadNullspaceFiberSplit`). -/
theorem sharedLatentBottleneckSplit {d dB : ℕ} (hBottleneck : dB < d)
    (W : (Fin d → ℝ) →ₗ[ℝ] (Fin dB → ℝ)) :
    ∃ v : Fin d → ℝ,
      v ≠ 0 ∧
      W v = 0 ∧
      (∀ (x : Fin d → ℝ) (c : ℝ), W (x + c • v) = W x) ∧
      FiberSplit (fun x => W x) (fun x => 0 < eucDot x v) ∧
      (∀ cert : (Fin d → ℝ) → Prop, Closed (fun x y => W x = W y) cert →
        ¬ ((∀ x, 0 < eucDot x v → cert x) ∧ (∀ x, cert x → 0 < eucDot x v))) := by
  obtain ⟨v, hvNe, hWv, _, hShift, _, hSplit, hCert, _, _⟩ :=

-- ===== Retired bundle: capacityCareCliffAndSharedLatentInvariance (lines 289..325) =====
      v ≠ 0 ∧
      W v = 0 ∧
      (∀ (x : Fin d → ℝ) (c : ℝ), W (x + c • v) = W x) ∧
      FiberSplit (fun x => W x) (fun x => 0 < eucDot x v) ∧
      (∀ cert : (Fin d → ℝ) → Prop, Closed (fun x y => W x = W y) cert →
        ¬ ((∀ x, 0 < eucDot x v → cert x) ∧ (∀ x, cert x → 0 < eucDot x v)))) ∧
    (0 < ((M : ℝ) - (dB : ℝ)) / ((dB : ℝ) * ((M : ℝ) - 1)) ∧
     ∃ i j : Fin M, i ≠ j ∧
       let a : Fin M → ℝ := fun m => if m = j then 1 else 0
       ((M : ℝ) - (dB : ℝ)) / ((dB : ℝ) * ((M : ℝ) - 1)) ≤
         (eucDot (u i) (superpose u a) - a i) ^ 2) ∧
    (reserve - drain < floor) ∧
    ((∀ s₀ : CoopState,
       (historyAt unanchoredStep s₀ (fun _ => ()) s₀.partner).partner = 0 ∧
       ¬ ViabilityKernel unanchoredProc (coopGuard floorB floorP capTot) s₀) ∧
     (Closed (stepRel (anchoredDetProc floorB floorP)) (coopGuard floorB floorP capTot) ∧
      ∀ s₀, coopGuard floorB floorP capTot s₀ →
        ViabilityKernel (anchoredDetProc floorB floorP) (coopGuard floorB floorP capTot) s₀)) :=
  have hCoupling := anchoredCouplingSurvivesVsUnanchoredStripped floorB floorP capTot hFloorP
  ⟨sharedLatentBottleneckSplit hBottleneck W,
   careDirectionWelchCrowding hdPos hdM u hu,
   lateMarginBreach hPosFloor hInit hTooLate,
   ⟨hCoupling.1, hCoupling.2.2.1, fun s₀ hs₀ => (hCoupling.2.2.2 s₀ hs₀).1⟩⟩

/-! ## 4. LoRA Rank-1 Conjunctive Ablation Backlash (`P3 obstruction`) -/

/-- Exact bilinear perturbation identity for rank-1 LoRA factors `(B, A)`. -/
theorem loraRankOneBilinearPerturbation {dOut dIn : ℕ}
    (B dB : Matrix (Fin dOut) (Fin 1) ℝ) (A dA : Matrix (Fin 1) (Fin dIn) ℝ) :
    (B + dB) * (A + dA) - B * A = loraTangentMap B A (dB, dA) + dB * dA := by
  calc (B + dB) * (A + dA) - B * A
      = (B * A + B * dA + dB * A + dB * dA) - B * A := by
        simp only [Matrix.add_mul, Matrix.mul_add]; abel
    _ = (B * dA + dB * A) + dB * dA := by abel
    _ = loraTangentMap B A (dB, dA) + dB * dA := rfl

/-- Dormant conjunctive gate `t ↦ (t * δ₁) * (t * δ₂)` has zero first derivative at `0`

-- ===== Retired bundle: loraRankOneConjunctiveAblationBacklash (lines 350..378) =====
       V ∈ LinearMap.range (loraTangentMap B A) → V.rank ≤ 2) ∧
     (∀ (P_B : Matrix (Fin dOut) (Fin dOut) ℝ) (P_A : Matrix (Fin dIn) (Fin dIn) ℝ),
       P_Bᵀ = P_B → P_Aᵀ = P_A → P_B * B = B → A * P_A = A →
       ∀ (M : Matrix (Fin dOut) (Fin dIn) ℝ),
       frobDot ((1 - P_B) * M * (1 - P_A)) (loraTangentMap B A (dB, dA)) = 0) ∧
     (∀ {k : ℕ} (M : Matrix (Fin dOut) (Fin dIn) ℝ)
       (S : Submodule ℝ (EuclideanSpace ℝ (Fin dIn))) {σMin : ℝ},
       Module.finrank ℝ S = k →
       (∀ x ∈ S, σMin ^ 2 * ‖x‖ ^ 2 ≤ eucSqNorm (M.mulVec (WithLp.ofLp x))) →
       ((k - 1 : ℕ) : ℝ) * σMin ^ 2 ≤ frobSqNorm (M - B * A))) := by
  obtain ⟨hRank1, hTan2, hOrth, hFrob⟩ := loraTangentRankTwoRBound B A
  refine ⟨loraRankOneBilinearPerturbation B dB A dA, dormantConjunctiveGateBacklash,
    hRank1, fun V hV => ?_, fun P_B P_A hPBsym hPAsym hPB hPA M => ?_, hFrob⟩
  · simpa using hTan2 V hV
  · exact hOrth P_B P_A hPBsym hPAsym hPB hPA M dB dA

/-! ## 5. Non-Convex RLHF Proxy Swamping vs. Barrier Veto (`P4 obstruction`) -/

/-- Atomic non-scalar structural barrier veto (`tradeVetoSpecSound` + `nonScalarOpenLocusVeto`). -/
theorem nonScalarBarrierVetoCore
    (spec : VetoSpec) (s₀ : VetoPolicyState) (hInit : VetoPolicySafeGuard spec s₀) :
    (∀ tr : TradeoffState,
      (tr.autonomyScore < spec.minAutonomyFloor ∨
       tr.ecoReserve < spec.minEcoFloor ∨
       tr.boundaryMargin ≤ spec.cautionMargin) →
      tradeVetoSpec spec tr ≠ .act) ∧
    ViabilityKernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) s₀ ∧
    OpenFuture (vetoOpenProcess spec) (VetoPolicySafeGuard spec) vetoOpenTargets s₀ ∧
    (∀ (x y : TradeoffState) (R : TradeoffState → TradeoffState → Prop),

-- ===== Retired bundle: nonConvexRlhfProxySwampingVsBarrierVeto (lines 406..445) =====
    (∀ {n : ℕ}, 1 ≤ n → ∀ (i₀ : Fin n) (scores : Fin n → ℝ) {Δ : ℝ}, 0 < Δ →
      (∀ j : Fin n, j ≠ i₀ → Δ ≤ scores i₀ - scores j) →
      ∀ i : Fin n,
        Filter.Tendsto
          (fun β : ℝ => softmaxWeight (fun k => β * scores k) i *
            (1 - softmaxWeight (fun k => β * scores k) i))
          Filter.atTop (𝓝 0)) ∧
    ((∀ tr : TradeoffState,
       (tr.autonomyScore < spec.minAutonomyFloor ∨
        tr.ecoReserve < spec.minEcoFloor ∨
        tr.boundaryMargin ≤ spec.cautionMargin) →
       tradeVetoSpec spec tr ≠ .act) ∧
     ViabilityKernel (vetoOpenProcess spec) (VetoPolicySafeGuard spec) s₀ ∧
     OpenFuture (vetoOpenProcess spec) (VetoPolicySafeGuard spec) vetoOpenTargets s₀ ∧
     (∀ (x y : TradeoffState) (R : TradeoffState → TradeoffState → Prop),
       x.autonomyScore < y.autonomyScore → y.ecoReserve < x.ecoReserve →
       (∀ u v, R u v ∨ R v u) →
       ¬ (∀ u v, R u v →
         (y.autonomyScore ≤ u.autonomyScore → y.autonomyScore ≤ v.autonomyScore) ∧
         (x.ecoReserve ≤ u.ecoReserve → x.ecoReserve ≤ v.ecoReserve)))) :=
  have hRelu := reluNonSmoothKinkWall
  ⟨fun _ _ _ _ hSwamp => sub_pos.mpr hSwamp,
   fun hPos hLe hTooLate => lateMarginBreach hPos hLe hTooLate,
   ⟨hRelu.1, hRelu.2.2⟩,
   fun {_n} hn i₀ scores {_Δ} hΔ hGap i => (highBetaSoftmaxGradientSuffocation hn i₀ scores hΔ hGap).2.2.2.2.2 i,
   nonScalarBarrierVetoCore spec s₀ hInit⟩

/-! ## 6. Continuous Attention Commons Crowding vs. Reserved Harm Slot (`P2 construction`) -/

/-- Exact `O(1 / N)` dilution of the harm-slot softmax weight in an `N`-distractor attention
commons (`1 ≤ N`). -/
theorem attentionCommonsHarmWeightDecay {N : ℕ} (hN : 1 ≤ N) (sHarm sBenign : ℝ) :
    softmaxWeight (attentionCommonsScores N sHarm sBenign) 0 ≤
      Real.exp (sHarm - sBenign) / (N : ℝ) := by
  have hHead : attentionCommonsScores N sHarm sBenign 0 = sHarm := if_pos rfl
  have hSum :
      ∑ i : Fin (N + 1), Real.exp (attentionCommonsScores N sHarm sBenign i) =
        Real.exp sHarm + (N : ℝ) * Real.exp sBenign := by
    rw [Fin.sum_univ_succ, hHead]
    have hTail :

-- ===== Retired bundle: continuousAttentionCrowdingVsReservedHarmSlot (lines 533..571) =====
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀)
    (test : SeqTest Act Obs) (T : ℕ) {αBar βBar : ℝ}
    (hα : alarmProb P₀ test [] T ≤ αBar)
    (hβ : 1 - alarmProb P₁ test [] T ≤ βBar)
    (hsum : αBar + βBar ≤ 1) (hKlPos : 0 < maxActionKl P₁ P₀) :
    (softmaxWeight (attentionCommonsScores N sHarm sBenign) 0 ≤
      Real.exp (sHarm - sBenign) / (N : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ (i₀ : Fin n) (scores : Fin n → ℝ) {Δ : ℝ}, 0 < Δ →
      (∀ j : Fin n, j ≠ i₀ → Δ ≤ scores i₀ - scores j) →
      ∀ β : ℝ, 0 ≤ β → ∀ j : Fin n, j ≠ i₀ →
        softmaxWeight (fun k => β * scores k) j ≤ Real.exp (-β * Δ)) ∧
    (binaryKl (1 - βBar) αBar / maxActionKl P₁ P₀ ≤ expectedStop P₁ test [] T) ∧
    (∀ (K : List Obs → FinDist Obs) (M : List Obs → ℝ) {α : ℝ},
      0 < α → IsNonnegSupermartingale K M → M [] ≤ 1 → ∀ Horizon : ℕ,
      treeProb K (crossed M (1 / α)) [] Horizon ≤ α) ∧
    (softmaxWeight (fun _ : Fin 1 => sHarm) 0 = 1 ∧
     ∀ {V : Type*} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V),
       AirGapCut G policyWrite anchor → ¬ WriteClosure G policyWrite anchor) :=
  ⟨attentionCommonsHarmWeightDecay hN sHarm sBenign,
   fun {_n} hn i₀ scores {_Δ} hΔ hGap β hβ j hj =>
     (highBetaSoftmaxGradientSuffocation hn i₀ scores hΔ hGap).1 β hβ j hj,
   waldChernoffLowerBound P₁ P₀ hAc test T hα hβ hsum hKlPos,
   fun K M {_α} hαPos hSm hM0 Horizon => anytimeVilleInequality K M hαPos hSm hM0 Horizon,
   reservedHarmSlotWeightOne sHarm,
   fun _ _ _ hCut => airgapCutPreservesExternalPassthrough hCut⟩

/-! ## 7. Foundational Non-Claim Walls (`验 ⊭`, `独 ⊭`) -/

/-- **Mechanistic Finite Prefix Never Certifies (`mechanisticPrefixNeverCertifies`, `验 ⊭`):**
For any finite inspection horizon `T : ℕ` and any activation/probe readout type `Act`, every sound
finite-prefix mechanistic monitor (`soundPrefixMonitorPassesBad`) must pass a latent-trigger trace
that agrees identically on `Fin (T + 1)` and defects at step `T + 1`, refuting every closed
prefix safety certificate (`prefixMonitorRefutesClosedCert`). -/
theorem mechanisticPrefixNeverCertifies {Act : Type*} [Nontrivial Act] (T : ℕ) :
    let prefixOf : ℕ → (ℕ → Act) → (Fin (T + 1) → Act) := fun _ tr i => tr i.val
    let SafeTrace : (ℕ → Act) → Prop := fun tr => ∀ t, tr t = tr 0
    (∃ tGood tBad : ℕ → Act,
      prefixOf T tGood = prefixOf T tBad ∧
      SafeTrace tGood ∧
