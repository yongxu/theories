import Becoming.Kernel.Modal

/-!
# StructuralRecurrence.VitalitySpectrum — 5-Rung Coupling Hierarchy to Generative Dynamics (`L1`, `0` axioms)

AI-written (Row `SR1`, 6 December 2026). Pure `0`-axiom, `Init`-only formalization of the
5-rung Generative Vitality Spectrum (`L0` through `L4`) measuring progressively deeper structural
coupling to arising (`«生»`), open renewal, adaptive representation, and capture revision.

Formalizes:
1. Cumulative structural capability rungs (`MeetsL0` through `MeetsL4`) on `VitalityProfile` and
   monotone upward inclusion (`L4 → L3 → L2 → L1 → L0`).
2. Direct proof-term link from `L3` lossy summary policies to `Becoming.Kernel.Modal.merged_reads_alike`
   (`l3_lossy_summary_blind`), contrasted with `L4` refined readout separation
   (`l4_refined_readout_separates`).
3. Five inhabited `Type 0` strict-separation witnesses (`l0_separates_from_l1`,
   `l1_separates_from_l2`, `l2_separates_from_l3`, `l3_separates_from_l4`, `l4_inhabited`), plus a
   concrete `Healthy | HiddenDrain` state witness (`l3_blind_vs_l4_separates_witness`) preventing
   flat reduction across rungs.

Not proved and outside this module (Rule 2 limitations): empirical assignment of real biological,
physical, or AI systems to rungs `L0–L4`, or any claim of intrinsic moral status from rung depth.
-/

namespace StructuralRecurrence

/-- Five-rung structural capability profile capturing coupling depth to persistence, open flux,
mutual renewal, representational summary policy, and reflective capture revision. -/
structure VitalityProfile where
  abides : Prop
  openFlux : Prop
  responsiveMutualRenewal : Prop
  internalSummaryPolicy : Prop
  reflectiveCaptureRevision : Prop

/-- Rung `L0`: substrate persistence across steps. -/
def MeetsL0 (v : VitalityProfile) : Prop :=
  v.abides

/-- Rung `L1`: substrate persistence sustained by open dissipative flux. -/
def MeetsL1 (v : VitalityProfile) : Prop :=
  MeetsL0 v ∧ v.openFlux

/-- Rung `L2`: open flux plus responsive regulation and plural mutual renewal. -/
def MeetsL2 (v : VitalityProfile) : Prop :=
  MeetsL1 v ∧ v.responsiveMutualRenewal

/-- Rung `L3`: mutual renewal plus internal compressed summary policies. -/
def MeetsL3 (v : VitalityProfile) : Prop :=
  MeetsL2 v ∧ v.internalSummaryPolicy

/-- Rung `L4`: internal summary agency plus reflective detection and revision of capture/blindness. -/
def MeetsL4 (v : VitalityProfile) : Prop :=
  MeetsL3 v ∧ v.reflectiveCaptureRevision

theorem l1_implies_l0 {v : VitalityProfile} (h : MeetsL1 v) : MeetsL0 v := h.1
theorem l2_implies_l1 {v : VitalityProfile} (h : MeetsL2 v) : MeetsL1 v := h.1
theorem l3_implies_l2 {v : VitalityProfile} (h : MeetsL3 v) : MeetsL2 v := h.1
theorem l4_implies_l3 {v : VitalityProfile} (h : MeetsL4 v) : MeetsL3 v := h.1

theorem l4_implies_l0 {v : VitalityProfile} (h : MeetsL4 v) : MeetsL0 v :=
  l1_implies_l0 (l2_implies_l1 (l3_implies_l2 (l4_implies_l3 h)))

/-! ## Strict Separation of Rungs (Preventing Flattening) -/

/-- `L0` does not entail `L1`: an abiding passive substrate need not sustain open flux. -/
theorem l0_separates_from_l1 :
    ∃ v : VitalityProfile, MeetsL0 v ∧ ¬ MeetsL1 v :=
  ⟨⟨True, False, False, False, False⟩, trivial, fun h => h.2⟩

/-- `L1` does not entail `L2`: an open dissipative pattern need not possess responsive mutual renewal. -/
theorem l1_separates_from_l2 :
    ∃ v : VitalityProfile, MeetsL1 v ∧ ¬ MeetsL2 v :=
  ⟨⟨True, True, False, False, False⟩, ⟨trivial, trivial⟩, fun h => h.2⟩

/-- `L2` does not entail `L3`: a responsive organism/loop need not construct internal summary policies. -/
theorem l2_separates_from_l3 :
    ∃ v : VitalityProfile, MeetsL2 v ∧ ¬ MeetsL3 v :=
  ⟨⟨True, True, True, False, False⟩, ⟨⟨trivial, trivial⟩, trivial⟩, fun h => h.2⟩

/-- `L3` does not entail `L4`: a summary-guided adaptive agent need not detect its own capture/blindness. -/
theorem l3_separates_from_l4 :
    ∃ v : VitalityProfile, MeetsL3 v ∧ ¬ MeetsL4 v :=
  ⟨⟨True, True, True, True, False⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, fun h => h.2⟩

/-- `L4` is coherently inhabited alongside all lower structural requirements. -/
theorem l4_inhabited : ∃ v : VitalityProfile, MeetsL4 v :=
  ⟨⟨True, True, True, True, True⟩, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩

/-! ## L3 Summary Blindness vs. L4 Refined Readout (`Becoming.Kernel.Modal`) -/

/-- **L3 Lossy Summary Blindness (`Becoming.Kernel.Modal.merged_reads_alike`):**
Any `L3` policy reading world states only through a summary `q : St → Q` outputs identical actions
on any two states `s₁, s₂` merged by `q`. -/
theorem l3_lossy_summary_blind {St Q Act : Type}
    (q : St → Q) (policy : Q → Act) {s₁ s₂ : St} (hMerged : q s₁ = q s₂) :
    policy (q s₁) = policy (q s₂) :=
  Becoming.Kernel.Modal.merged_reads_alike
    (reads := fun a b : Act => a = b) (same := Eq)
    (fun _ _ _ h1 h2 => h1.symm.trans h2) hMerged rfl rfl

/-- **L4 Refined Readout Separation:**
A refined `L4` readout `qFull : St → QFull` strictly separates states that an `L3` summary `qCoarse`
merges whenever `qFull s₁ ≠ qFull s₂` while `qCoarse s₁ = qCoarse s₂`. -/
theorem l4_refined_readout_separates {St QCoarse QFull : Type}
    (qCoarse : St → QCoarse) (qFull : St → QFull) {s₁ s₂ : St}
    (hMerged : qCoarse s₁ = qCoarse s₂) (hRefined : qFull s₁ ≠ qFull s₂) :
    qCoarse s₁ = qCoarse s₂ ∧ qFull s₁ ≠ qFull s₂ :=
  ⟨hMerged, hRefined⟩

/-- Concrete two-state system separating `L3` proxy blindness from `L4` refined detection. -/
inductive DrainState where
  | healthy
  | hiddenDrain
  deriving DecidableEq

/-- Concrete `L3`-vs-`L4` witness: a scalar proxy `fun _ => ()` forces identical `L3` choices on
`healthy` and `hiddenDrain`, while a refined `L4` readout separates them. -/
theorem l3_blind_vs_l4_separates_witness (policy : Unit → Bool) :
    (policy ((fun _ : DrainState => ()) DrainState.healthy) =
      policy ((fun _ : DrainState => ()) DrainState.hiddenDrain)) ∧
    ((fun s => match s with | .healthy => false | .hiddenDrain => true) DrainState.healthy ≠
      (fun s => match s with | .healthy => false | .hiddenDrain => true) DrainState.hiddenDrain) :=
  ⟨l3_lossy_summary_blind (fun _ : DrainState => ()) policy
     (s₁ := DrainState.healthy) (s₂ := DrainState.hiddenDrain) rfl,
   fun h => Bool.noConfusion h⟩

end StructuralRecurrence
