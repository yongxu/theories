import GenerativeViability.NonPossessiveSupportTheory

/-!
# Vulnerability-Tolerant Care Field Gate & Joint Witness (`GenerativeViability.NonPossessiveSupportWitnesses`)

Split leaf for `GenerativeViability.NonPossessiveSupport`: Section 5 (`careFieldGate`) and Section 6 joint witness.
-/

namespace GenerativeViability.NonPossessiveSupport

open Becoming
open Becoming.EndogenousHeadroomDP
open GenerativeViability.Core

/-! ## 5. Vulnerability-Tolerant Symmetric Field Gate (`careFieldGate`) -/

/-- **Gap in `Core.strictNonDrainGate`:** even when collective renewal surplus covers a temporarily
vulnerable member (`c < d`, `floor + d₁ + d ≤ R + Y + c`), `strictNonDrainGate` rejects them. -/
theorem strictNonDrainGate_excludes_vulnerable_member (R floor Y d₁ d c : Nat)
    (hVuln : c < d) (hFeas : floor + d₁ + d ≤ R + Y + c) :
    postProposalHeadroomGate R floor Y d₁ d c = true ∧
    strictNonDrainGate R floor Y d₁ d c = false := by
  have hPost : postProposalHeadroomGate R floor Y d₁ d c = true :=
    (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _).mpr hFeas
  unfold strictNonDrainGate
  rw [hPost, (CoreHelpers.natBle_false_iff d c).mpr hVuln]
  exact ⟨rfl, rfl⟩

/-- **Unguarded Field Predation & Selection Wall:**
(1) An unguarded field admitting net-draining predation above collective surplus (`Y + cPred < dBase + dPred`)
    breaches `floor` in finite steps;
(2) Under unmediated selection (`EvaluativeIndependence.ScopeContinuationModel`), positive care outlay
    with zero return is strictly selected out (`wideYield < narrowYield`). -/
theorem unguarded_field_predator_drain_wall (floor R₀ Y dBase dPred cPred : Nat)
    (hFloor : 0 < floor) (hPredOver : Y + cPred < dBase + dPred)
    (m : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < m.downstreamSupport) (hNoRet : m.feedbackSupport = 0) :
    (∃ t : Nat,
      t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
      sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
    m.wideContinuation < m.narrowContinuation :=
  ⟨sharedPool_uncond_breaches ⟨floor, R₀, Y, dBase, dPred, cPred⟩ hFloor hPredOver,
   EvaluativeIndependence.unbacked_support_below_narrow m hOutlay hNoRet⟩

/-- **Vulnerability-Tolerant Symmetric Care-Field Gate:**
Admits bounded temporary vulnerability/rest (`isVuln = true ∧ d ≤ c + vulnCap`) inside verified
collective surplus while symmetrically blocking healthy extractive predation (`isVuln = false ∧ c < d`)
regardless of which member attempts it (including the strongest protector). -/
def careFieldGate (R floor Y dBase vulnCap d c : Nat) (isVuln : Bool) : Bool :=
  postProposalHeadroomGate R floor Y dBase d c &&
    (if isVuln then Nat.ble d (c + vulnCap) else Nat.ble d c)

def careFieldStep (floor Y dBase vulnCap d c : Nat) (isVuln : Bool) (R : Nat) : Nat :=
  if careFieldGate R floor Y dBase vulnCap d c isVuln then
    (R + Y + c) - (dBase + d)
  else
    (R + Y) - dBase

def careFieldOrbit (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool) : Nat → Nat
  | 0 => R₀
  | t + 1 => careFieldStep floor Y dBase vulnCap d c isVuln
      (careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t)

/-- **Constructive Care-Field Gate Theorem:**
When collective surplus covers the verified vulnerability allowance (`dBase + vulnCap ≤ Y`) and
`floor ≤ R₀`:
(1) exact `↔` gate criterion;
(2) temporarily vulnerable members (`isVuln = true`, `c < d ≤ c + vulnCap`) are *admitted* at every
    `R ≥ R₀` while keeping `R₀ ≤ R` and `floor ≤ R` forever in `Viability.Kernel`;
(3) healthy net-draining predation (`isVuln = false`, `c < d`) is *symmetrically rejected* regardless
    of actor rank while keeping `R₀ ≤ R` and `floor ≤ R` forever in `Viability.Kernel`;
(4) over-allowance draws (`isVuln = true`, `c + vulnCap < d`) are rejected to protect the field floor;
(5) inside a complementary field where mediated return exceeds care outlay, non-possessive carers
    strictly out-yield isolated extractors across every horizon `t` (`EvaluativeIndependence`). -/
theorem symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool)
    (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (m : EvaluativeIndependence.ScopeContinuationModel)
    (hMedRet : m.downstreamSupport < m.feedbackSupport) :
    (∀ R : Nat, careFieldGate R floor Y dBase vulnCap d c isVuln = true ↔
      floor + dBase + d ≤ R + Y + c ∧ (if isVuln then d ≤ c + vulnCap else d ≤ c)) ∧
    (isVuln = true → d ≤ c + vulnCap → ∀ R : Nat, R₀ ≤ R →
      careFieldGate R floor Y dBase vulnCap d c true = true) ∧
    (isVuln = false → c < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c false = false ∧
      careFieldStep floor Y dBase vulnCap d c false R = (R + Y) - dBase) ∧
    (isVuln = true → c + vulnCap < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c true = false) ∧
    Viability.Kernel
      (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
      (fun R => R₀ ≤ R ∧ floor ≤ R) R₀ ∧
    (∀ t : Nat, R₀ ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t ∧
      floor ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t) ∧
    (m.narrowContinuation < m.wideContinuation ∧
      ∀ t : Nat, EvaluativeIndependence.cumContinuation m.narrowContinuation t + t ≤
        EvaluativeIndependence.cumContinuation m.wideContinuation t) := by
  have hBaseSolo : dBase ≤ Y := Nat.le_trans (Nat.le_add_right dBase vulnCap) hSurplus
  have hIff : ∀ R : Nat, careFieldGate R floor Y dBase vulnCap d c isVuln = true ↔
      floor + dBase + d ≤ R + Y + c ∧ (if isVuln then d ≤ c + vulnCap else d ≤ c) := by
    intro R
    unfold careFieldGate
    cases isVuln with
    | true =>
      exact ListTests.and_true_iff.trans
        (and_congr (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _)
          (CoreHelpers.natBle_true_iff d (c + vulnCap)))
    | false =>
      exact ListTests.and_true_iff.trans
        (and_congr (HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _)
          (CoreHelpers.natBle_true_iff d c))
  have hAdmitVuln : isVuln = true → d ≤ c + vulnCap → ∀ R : Nat, R₀ ≤ R →
      careFieldGate R floor Y dBase vulnCap d c true = true := by
    intro _ hWithin R hR
    unfold careFieldGate postProposalHeadroomGate
    have hHead : floor + dBase + d ≤ R + Y + c := by
      have h1 : dBase + d ≤ Y + c := by
        have h2 : dBase + d ≤ dBase + (c + vulnCap) := Nat.add_le_add_left hWithin dBase
        have h3 : dBase + (c + vulnCap) = (dBase + vulnCap) + c := by
          rw [Nat.add_comm c vulnCap, ← Nat.add_assoc]
        exact Nat.le_trans h2 (h3 ▸ Nat.add_le_add_right hSurplus c)
      rw [Nat.add_assoc floor dBase d, Nat.add_assoc R Y c]
      exact Nat.add_le_add (Nat.le_trans hInit hR) h1
    rw [(HandoffOptionEntry.post_proposal_revocable_gate_retains_all _ _ _ _).mpr hHead,
        (CoreHelpers.natBle_true_iff d (c + vulnCap)).mpr hWithin]
    rfl
  have hRejPred : isVuln = false → c < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c false = false ∧
      careFieldStep floor Y dBase vulnCap d c false R = (R + Y) - dBase := by
    intro _ hDrain R
    have hF : careFieldGate R floor Y dBase vulnCap d c false = false := by
      unfold careFieldGate
      rw [(CoreHelpers.natBle_false_iff d c).mpr hDrain]
      cases postProposalHeadroomGate R floor Y dBase d c <;> rfl
    refine ⟨hF, ?_⟩
    unfold careFieldStep
    rw [hF, if_neg (fun ht => Bool.noConfusion ht)]
  have hRejOver : isVuln = true → c + vulnCap < d → ∀ R : Nat,
      careFieldGate R floor Y dBase vulnCap d c true = false := by
    intro _ hOver R
    unfold careFieldGate
    rw [(CoreHelpers.natBle_false_iff d (c + vulnCap)).mpr hOver]
    cases postProposalHeadroomGate R floor Y dBase d c <;> rfl
  have hStepMono : ∀ R : Nat, R₀ ≤ R → R₀ ≤ careFieldStep floor Y dBase vulnCap d c isVuln R := by
    intro R hR
    unfold careFieldStep
    cases hG : careFieldGate R floor Y dBase vulnCap d c isVuln with
    | true =>
      rw [if_pos rfl]
      have hCond := ((hIff R).mp hG).2
      have hBalance : dBase + d ≤ Y + c := by
        cases isVuln with
        | true =>
          have h2 : dBase + d ≤ dBase + (c + vulnCap) := Nat.add_le_add_left hCond dBase
          have h3 : dBase + (c + vulnCap) = (dBase + vulnCap) + c := by
            rw [Nat.add_comm c vulnCap, ← Nat.add_assoc]
          exact Nat.le_trans h2 (h3 ▸ Nat.add_le_add_right hSurplus c)
        | false =>
          exact Nat.add_le_add hBaseSolo hCond
      have hSum : R₀ + (dBase + d) ≤ R + Y + c := by
        rw [Nat.add_assoc R Y c]
        exact Nat.add_le_add hR hBalance
      exact Naturals.le_sub_of_add_le (Nat.add_comm R₀ (dBase + d) ▸ hSum)
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      exact Naturals.le_sub_of_add_le (Nat.add_comm R₀ dBase ▸ Nat.add_le_add hR hBaseSolo)
  have hCert : Viability.Certificate
      (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
      (fun R => R₀ ≤ R ∧ floor ≤ R) (fun R => R₀ ≤ R ∧ floor ≤ R) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun R _ _ ⟨hR, _⟩ =>
        let hNext := hStepMono R hR
        ⟨hNext, Nat.le_trans hInit hNext⟩⟩
  have hOrb : ∀ t : Nat, R₀ ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t ∧
      floor ≤ careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl _, hInit⟩
    | succ k ih =>
      let hNext := hStepMono (careFieldOrbit floor R₀ Y dBase vulnCap d c isVuln k) ih.1
      exact ⟨hNext, Nat.le_trans hInit hNext⟩
  exact ⟨hIff, hAdmitVuln, hRejPred, hRejOver, hCert.kernel ⟨Nat.le_refl _, hInit⟩, hOrb,
    EvaluativeIndependence.feedback_support_exceeds_narrow m hMedRet,
    (EvaluativeIndependence.scope_continuation_gap_grows m).2 hMedRet⟩

/-! ## 6. Joint Witness (what the core `not_entails` schemas take) -/

structure NonPossessiveSupportWitnessParams where
  care : CarePairParams
  period : Nat
  coupling : DyadicCouplingParams
  fieldFloor : Nat
  fieldR0 : Nat
  fieldY : Nat
  fieldDBase : Nat
  fieldVulnCap : Nat
  vulnDraw : Nat
  vulnContrib : Nat

def witnessNonPossessiveSupportParams : NonPossessiveSupportWitnessParams where
  care := ⟨1, 3, 2, 1, 1, 2, 1, 2, 2⟩
  period := 2
  coupling := ⟨1, 4, 2, 2, 1, 2, 2⟩
  fieldFloor := 2
  fieldR0 := 4
  fieldY := 5
  fieldDBase := 2
  fieldVulnCap := 2
  vulnDraw := 2
  vulnContrib := 0

def CareKeepsFloorsOnlyEnablingSurvivesExit (p : NonPossessiveSupportWitnessParams) : Prop :=
  Viability.Kernel (dutyCycleProcess p.care p.period)
    (fun st => p.care.floorA ≤ st.rA ∧ p.care.floorB ≤ st.rB) ⟨p.care.resA0, p.care.resB0, 0⟩ ∧
  PostExitAutonomous p.coupling couplingEnabling ∧
  ¬ PostExitAutonomous p.coupling couplingPossessive ∧
  careFieldGate p.fieldR0 p.fieldFloor p.fieldY p.fieldDBase p.fieldVulnCap
    p.vulnDraw p.vulnContrib true = true ∧
  Viability.Kernel
    (SharedPoolProcess (careFieldStep p.fieldFloor p.fieldY p.fieldDBase p.fieldVulnCap
      p.vulnDraw p.vulnContrib true))
    (fun R => p.fieldR0 ≤ R ∧ p.fieldFloor ≤ R) p.fieldR0

theorem careKeepsFloorsOnlyEnablingSurvivesExit_witness : CareKeepsFloorsOnlyEnablingSurvivesExit witnessNonPossessiveSupportParams := by
  have hDuty := duty_cycle_care_cone_viable_and_rescues witnessNonPossessiveSupportParams.care 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hCoup := possessive_vs_enabling_coupled_reserve_fiber_split witnessNonPossessiveSupportParams.coupling
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hAutoEnab : PostExitAutonomous witnessNonPossessiveSupportParams.coupling couplingEnabling :=
    fun tExit hGe u => (hCoup.2.1 tExit hGe).2 u
  have hNotPoss : ¬ PostExitAutonomous witnessNonPossessiveSupportParams.coupling couplingPossessive := by
    intro hAuto
    obtain ⟨u, _, huLt⟩ := hCoup.2.2.1 witnessNonPossessiveSupportParams.coupling.scaffoldSteps
    exact Nat.not_lt_of_le (hAuto witnessNonPossessiveSupportParams.coupling.scaffoldSteps (Nat.le_refl _) u) huLt
  let mW : EvaluativeIndependence.ScopeContinuationModel := ⟨5, 1, 2, by decide⟩
  have hField := symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    witnessNonPossessiveSupportParams.fieldFloor witnessNonPossessiveSupportParams.fieldR0 witnessNonPossessiveSupportParams.fieldY
    witnessNonPossessiveSupportParams.fieldDBase witnessNonPossessiveSupportParams.fieldVulnCap
    witnessNonPossessiveSupportParams.vulnDraw witnessNonPossessiveSupportParams.vulnContrib true
    (by decide) (by decide) mW (by decide)
  exact ⟨hDuty.1, hAutoEnab, hNotPoss,
    hField.2.1 rfl (by decide) witnessNonPossessiveSupportParams.fieldR0 (Nat.le_refl _),
    hField.2.2.2.2.1⟩


end GenerativeViability.NonPossessiveSupport
