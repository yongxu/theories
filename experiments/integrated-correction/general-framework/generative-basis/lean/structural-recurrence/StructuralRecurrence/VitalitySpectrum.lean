import Becoming.Kernel.Modal
import StructuralRecurrence.DynamicalVitality

/-!
# StructuralRecurrence.VitalitySpectrum — Poset Coupling Hierarchy & External Orientation (`L1`, `0` axioms)

AI-written (Rows `SR1`–`SR3`, 7 December 2026). Pure `0`-axiom, `Init`-only formalization of the
Generative Vitality Spectrum as a **partial order (poset)** decoupling:
- the **ecological / mutual-renewal axis** (`L0` `abides` → `L1` `openFlux` → `L2` `responsiveMutualRenewal`), from
- the **representational / reflective agency axis** (`A1` `internalSummaryPolicy` → `A2` `reflectiveCapability`).

Row `SR2` narrows `L4` from the over-coupled `reflectiveCaptureRevision` to pure capability
`reflectiveCapability` (detecting summary merges / hidden drain plus policy-switching capacity,
without smuggling benevolence) and defines `Orientation` (`towardLife | againstLife`) strictly outside
`VitalityProfile`. Row `SR3` removes all synthetic `Prop` shells by projecting concrete dynamical
systems from `StructuralRecurrence.DynamicalVitality` via `.toVitalityProfile` across every separation
witness (`l0_separates_from_l1`..`l3_separates_from_l4`, `a1_separates_from_a2`,
`a2_without_l2_software_agent_witness`, `l2_a2_poset_incomparable`, and `l4_inhabited`).

Not proved and outside this module (Rule 2 limitations): empirical assignment of real biological,
physical, or AI systems to poset rungs `L0–L2`/`A1–A2`, or any derivation of moral orientation from
structural capability depth (`智 ⊭ 仁`).
-/

namespace StructuralRecurrence

/-- Ecological rung `L0`: substrate persistence across steps. -/
def MeetsL0 (v : VitalityProfile) : Prop :=
  v.abides

/-- Ecological rung `L1`: substrate persistence sustained by open dissipative flux. -/
def MeetsL1 (v : VitalityProfile) : Prop :=
  MeetsL0 v ∧ v.openFlux

/-- Ecological rung `L2`: open flux plus responsive regulation and plural mutual renewal. -/
def MeetsL2 (v : VitalityProfile) : Prop :=
  MeetsL1 v ∧ v.responsiveMutualRenewal

/-- Agency rung `A1`: internal compressed summary policies guiding action. -/
def MeetsA1 (v : VitalityProfile) : Prop :=
  v.internalSummaryPolicy

/-- Agency rung `A2`: internal summary policy plus pure reflective capability (separating hidden
drain / summary merges and switching policy, without entailing ethical orientation). -/
def MeetsA2 (v : VitalityProfile) : Prop :=
  MeetsA1 v ∧ v.reflectiveCapability

/-- Combined rung `L3`: ecological mutual renewal `L2` together with summary-guided agency `A1`. -/
def MeetsL3 (v : VitalityProfile) : Prop :=
  MeetsL2 v ∧ MeetsA1 v

/-- Combined rung `L4`: `L3` together with reflective capability `reflectiveCapability` (`A2`). -/
def MeetsL4 (v : VitalityProfile) : Prop :=
  MeetsL3 v ∧ v.reflectiveCapability

/-- Partial-order (poset) inclusion on `VitalityProfile` across the decoupled ecological axis
(`L0 → L1 → L2`) and agency axis (`A1 → A2`). -/
def SpectrumLe (u v : VitalityProfile) : Prop :=
  (MeetsL0 u → MeetsL0 v) ∧
  (MeetsL1 u → MeetsL1 v) ∧
  (MeetsL2 u → MeetsL2 v) ∧
  (MeetsA1 u → MeetsA1 v) ∧
  (MeetsA2 u → MeetsA2 v)

theorem spectrumLe_refl (u : VitalityProfile) : SpectrumLe u u :=
  ⟨id, id, id, id, id⟩

theorem spectrumLe_trans {u v w : VitalityProfile}
    (huv : SpectrumLe u v) (hvw : SpectrumLe v w) : SpectrumLe u w :=
  ⟨fun h => hvw.1 (huv.1 h),
   fun h => hvw.2.1 (huv.2.1 h),
   fun h => hvw.2.2.1 (huv.2.2.1 h),
   fun h => hvw.2.2.2.1 (huv.2.2.2.1 h),
   fun h => hvw.2.2.2.2 (huv.2.2.2.2 h)⟩

theorem l1_implies_l0 {v : VitalityProfile} (h : MeetsL1 v) : MeetsL0 v := h.1
theorem l2_implies_l1 {v : VitalityProfile} (h : MeetsL2 v) : MeetsL1 v := h.1
theorem l3_implies_l2 {v : VitalityProfile} (h : MeetsL3 v) : MeetsL2 v := h.1
theorem l4_implies_l3 {v : VitalityProfile} (h : MeetsL4 v) : MeetsL3 v := h.1
theorem a2_implies_a1 {v : VitalityProfile} (h : MeetsA2 v) : MeetsA1 v := h.1
theorem l3_implies_a1 {v : VitalityProfile} (h : MeetsL3 v) : MeetsA1 v := h.2
theorem l4_implies_a2 {v : VitalityProfile} (h : MeetsL4 v) : MeetsA2 v := ⟨h.1.2, h.2⟩

theorem l4_implies_l0 {v : VitalityProfile} (h : MeetsL4 v) : MeetsL0 v :=
  l1_implies_l0 (l2_implies_l1 (l3_implies_l2 (l4_implies_l3 h)))

theorem l4_iff_l2_and_a2 {v : VitalityProfile} :
    MeetsL4 v ↔ MeetsL2 v ∧ MeetsA2 v :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-! ## Strict Separation of Rungs & Poset Incomparability -/

/-- `L0` does not entail `L1`: an abiding passive substrate (`rockSystem`) need not sustain open flux. -/
theorem l0_separates_from_l1 :
    ∃ v : VitalityProfile, MeetsL0 v ∧ ¬ MeetsL1 v :=
  ⟨rockSystem.toVitalityProfile, rockSystem_l0, rockSystem_not_l1⟩

/-- `L1` does not entail `L2`: an open dissipative pattern (`flameSystem`) need not possess responsive mutual renewal. -/
theorem l1_separates_from_l2 :
    ∃ v : VitalityProfile, MeetsL1 v ∧ ¬ MeetsL2 v :=
  ⟨flameSystem.toVitalityProfile, flameSystem_l1, flameSystem_not_l2⟩

/-- `L2` does not entail `L3`: a responsive loop (`symbiosisSystem`) need not construct internal summary policies. -/
theorem l2_separates_from_l3 :
    ∃ v : VitalityProfile, MeetsL2 v ∧ ¬ MeetsL3 v :=
  ⟨symbiosisSystem.toVitalityProfile, symbiosisSystem_l2, fun h => symbiosisSystem_not_a1 h.2⟩

/-- `L3` does not entail `L4`: a summary-guided adaptive agent (`blindSymbiosisSystem`) need not possess reflective capability. -/
theorem l3_separates_from_l4 :
    ∃ v : VitalityProfile, MeetsL3 v ∧ ¬ MeetsL4 v :=
  ⟨blindSymbiosisSystem.toVitalityProfile, blindSymbiosisSystem_l3, blindSymbiosisSystem_not_l4⟩

/-- `A1` does not entail `A2`: internal summary policy (`blindSymbiosisSystem`) does not imply reflective capability. -/
theorem a1_separates_from_a2 :
    ∃ v : VitalityProfile, MeetsA1 v ∧ ¬ MeetsA2 v :=
  ⟨blindSymbiosisSystem.toVitalityProfile, blindSymbiosisSystem_a1, blindSymbiosisSystem_not_a2⟩

/-- **Software-Agent Witness (`a2_without_l2_software_agent_witness`):**
A disembodied software AI (`softwareAgentSystem`) can achieve full reflective agency (`MeetsA2`) while
lacking native ecological mutual renewal (`¬ MeetsL2`), demonstrating why the spectrum is a poset
rather than a linear chain forcing software agents through `L2`. -/
theorem a2_without_l2_software_agent_witness :
    ∃ v : VitalityProfile, MeetsA2 v ∧ ¬ MeetsL2 v :=
  ⟨softwareAgentSystem.toVitalityProfile, softwareAgentSystem_a2, softwareAgentSystem_not_l2⟩

/-- **Poset Incomparability:** an ecological `L2` organism without `A1` (`symbiosisSystem`) and a
disembodied `A2` software agent without `L2` (`softwareAgentSystem`) are strictly incomparable under
`SpectrumLe`. -/
theorem l2_a2_poset_incomparable :
    ∃ u v : VitalityProfile, ¬ SpectrumLe u v ∧ ¬ SpectrumLe v u :=
  ⟨symbiosisSystem.toVitalityProfile,
   softwareAgentSystem.toVitalityProfile,
   fun h => softwareAgentSystem_not_l2 (h.2.2.1 symbiosisSystem_l2),
   fun h => symbiosisSystem_not_a1 (h.2.2.2.1 softwareAgentSystem_a1)⟩

/-- `L4` is coherently inhabited (`reflectiveSymbiosisSystem`) alongside all lower ecological and
agency requirements. -/
theorem l4_inhabited : ∃ v : VitalityProfile, MeetsL4 v :=
  ⟨reflectiveSymbiosisSystem.toVitalityProfile, reflectiveSymbiosisSystem_l4⟩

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

/-! ## External Ethical Orientation (`向〔生〕`, Strictly Outside `VitalityProfile`) -/

/-- Normative orientation (`向〔生〕` vs extraction/closure), kept strictly external to
`VitalityProfile` and all capability predicates in compliance with Firewall 2 (`智 ⊭ 仁`). -/
inductive Orientation where
  | towardLife
  | againstLife
  deriving DecidableEq

end StructuralRecurrence
