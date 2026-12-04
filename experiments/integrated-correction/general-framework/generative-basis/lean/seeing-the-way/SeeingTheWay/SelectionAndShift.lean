import SeeingTheWay.Glyphs
import SeeingTheWay.MindAndContext
import Becoming.PremiseRecognition
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Seeing the Way · Selection Pressure, Contextual Alignment & Constructive Interface Shift (`SeeingTheWay.SelectionAndShift`)

`0`-axiom (`[]`, zero Mathlib / zero L2–L3) formalization of:
1. Reward-coupled selection pressure (`SelectionPressure`, `selectedBy`) and interface/reward blindness.
2. Fixed-rule context-dependent mind (`ContextCoupledMind`, `seeing_conditional_on_context`).
3. Constructive selection-pressure shift (`intervention_shifts_selection_to_seeing`) via `fiberDecode`,
   anti-slogan barrier (`slogan_relabeling_without_widening_fails`), and `witness_port_upgrade`.
-/

namespace SeeingTheWay

open Becoming
open Becoming.Kernel.Modal
open Becoming.PremiseRecognition
open ConstructiveSynthesis.ReflectiveCapture

universe u v w z

/-! ## 1. Reward-Coupled Selection Pressure and Quotient Blindness -/

/-- Environmental selection mechanism reading the world via `channel` and filtering via `reward`. -/
structure SelectionPressure (World : Type u) (Summary : Type w) where
  channel : World → Summary
  reward : Summary → Prop

/-- Indistinguishability relation induced by selection channel `Z.channel`. -/
def selectionEq {World : Type u} {Summary : Type w} (Z : SelectionPressure World Summary) :
    World → World → Prop :=
  fun x y => Z.channel x = Z.channel y

/-- Mind `M`'s recognition domain is shaped by selection pressure `Z`. -/
def selectedBy {World : Type u} {View : Type w} {Summary : Type z}
    (Z : SelectionPressure World Summary) (M : Mind World View) : Prop :=
  ∀ x, sightDomain M x ↔ Z.reward (Z.channel x)

/-- Any mind selected by `Z` has `sightDomain M` closed under `selectionEq Z`. -/
theorem selectedBy_closed {World : Type u} {View : Type w} {Summary : Type z}
    {Z : SelectionPressure World Summary} {M : Mind World View} (hSel : selectedBy Z M) :
    Closed (selectionEq Z) (sightDomain M) := by
  intro x hx y hSame
  have h1 : Z.reward (Z.channel x) := (hSel x).mp hx
  have h2 : Z.reward (Z.channel y) := hSame ▸ h1
  exact (hSel y).mpr h2

/-- Coarse selection channel conflating `(Dao, ¬ Dao)` blocks seeing under EVERY reward. -/
theorem misaligned_interface_blocks_seeing {World : Type u} {Context : Type v}
    {View : Type w} {Summary : Type z}
    (F : DaoField World Context) (Z : SelectionPressure World Summary)
    {s₁ s₂ : World} (hMix : Z.channel s₁ = Z.channel s₂) (hDao : Dao F s₁) (hNotDao : ¬ Dao F s₂)
    (M : Mind World View) (hSel : selectedBy Z M) :
    ¬ seesDao F M := by
  intro hSee
  have hRef := agree_refutes_closed_cert (Agree := selectionEq Z) (PropU := Dao F)
    hMix hDao hNotDao (sightDomain M) (selectedBy_closed hSel)
  exact hRef.2.2 ⟨fun u hu => (hSee.1 u).mpr hu, fun u hu => (hSee.1 u).mp hu⟩

/-- Misaligned reward criterion blocks seeing even when the channel is fine-grained. -/
theorem misaligned_reward_blocks_seeing {World : Type u} {Context : Type v}
    {View : Type w} {Summary : Type z}
    (F : DaoField World Context) (Z : SelectionPressure World Summary)
    {x₀ : World} (hBias : ¬ (Z.reward (Z.channel x₀) ↔ Dao F x₀))
    (M : Mind World View) (hSel : selectedBy Z M) :
    ¬ seesDao F M := by
  intro hSee
  exact hBias ((hSel x₀).symm.trans (hSee.1 x₀))

/-- Blind proxy selection pressure matching `highCapacityBlindMind k`. -/
def badSelection (k : Nat) : SelectionPressure (Nat × FourState) (Fin (k + 3)) where
  channel := fun p => truncCode (k + 2) p.1
  reward := fun _ => True

/-- High-capacity `Fin (k + 3)` mind selected by `badSelection k` remains blind on `extendedFourStateField`. -/
theorem high_capacity_mind_trapped_by_bad_selection (k : Nat) :
    selectedBy (badSelection k) (highCapacityBlindMind k) ∧
    ¬ seesDao extendedFourStateField (highCapacityBlindMind k) := by
  have hSel : selectedBy (badSelection k) (highCapacityBlindMind k) := fun _ => Iff.rfl
  have hDao : Dao extendedFourStateField (0, .flourish) :=
    (extendedFourState_dao_iff (0, .flourish)).mpr (Or.inl rfl)
  have hNot : ¬ Dao extendedFourStateField (0, .peril) := by
    intro h
    cases (extendedFourState_dao_iff (0, .peril)).mp h with
    | inl h1 => exact FourState.noConfusion h1
    | inr h2 => exact FourState.noConfusion h2
  exact ⟨hSel, misaligned_interface_blocks_seeing extendedFourStateField (badSelection k)
    (s₁ := (0, .flourish)) (s₂ := (0, .peril)) rfl hDao hNot (highCapacityBlindMind k) hSel⟩

/-! ### Active Self-Blinding Rewrite Field -/

/-- Causal field embedding `activeSelfBlindingLoop.stepX p 0` with positive reserve viability `0 < p.2`. -/
def selfBlindingField : DaoField (Nat × Nat) Unit where
  step := fun p q => q = activeSelfBlindingLoop.stepX p 0
  viable := fun _ p => 0 < p.2

/-- Reserve `5` stays in `Dao selfBlindingField` forever. -/
theorem selfBlindingField_preserves_dao : Dao selfBlindingField (2, 5) := by
  have hS : SoundClosed selfBlindingField (fun p => p.2 = 5) := by
    refine ⟨fun p hp _ => by show 0 < p.2; rw [hp]; exact Nat.zero_lt_succ 4, fun p hp q hq => ?_⟩
    subst hq
    change witnessStepSub p.2 = 5
    rw [hp]
    rfl
  exact dao_greatest selfBlindingField hS (2, 5) rfl

/-- `(2, 3)` is viable now (`3 > 0`) yet drains to `(5, 0)` and is outside `Dao selfBlindingField`. -/
theorem selfBlindingField_drain_not_dao :
    viableAll selfBlindingField (2, 3) ∧ ¬ Dao selfBlindingField (2, 3) := by
  refine ⟨fun _ => Nat.zero_lt_succ 2, fun hDao => ?_⟩
  have h1 : Dao selfBlindingField (3, 2) := dao_closed selfBlindingField (2, 3) hDao (3, 2) rfl
  have h2 : Dao selfBlindingField (4, 1) := dao_closed selfBlindingField (3, 2) h1 (4, 1) rfl
  have h3 : Dao selfBlindingField (5, 0) := dao_closed selfBlindingField (4, 1) h2 (5, 0) rfl
  exact Nat.lt_irrefl 0 (dao_viableAll selfBlindingField h3 ())

/-- After a single self-blinding rewrite `0 → 1`, every mind selected via the rewritten observation
for any `1 + k` is permanently blind to `Dao selfBlindingField`. -/
theorem self_blinding_selection_locks_blindness :
    let q₀ := fullObs
    let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
    let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
    (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
    Dao selfBlindingField (2, 5) ∧
    (viableAll selfBlindingField (2, 3) ∧ ¬ Dao selfBlindingField (2, 3)) ∧
    (∀ k, (r₁ (1 + k)).obs (2, 5) = (r₁ (1 + k)).obs (2, 3)) ∧
    (∀ k (rew : (Nat × Nat) → Prop) (M : Mind (Nat × Nat) (Nat × Nat)),
      selectedBy { channel := (r₁ (1 + k)).obs, reward := rew } M → ¬ seesDao selfBlindingField M) ∧
    (∀ k, 0 < (r₁ (1 + k)).state.2 ∧ (r₂ (3 + k)).state.2 = 0 ∧
      activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 (1 + k) =
        activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 (1 + k)) := by
  have hW := active_self_blinding_rewrite_witness
  have hMix1 : (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs (2, 5) =
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs (2, 3) := hW.2.2.2.1.1
  have hMixAll : ∀ k, (activeSelfBlindingLoop.run (2, 5) fullObs 1 (1 + k)).obs (2, 5) =
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 (1 + k)).obs (2, 3) :=
    fun k => self_blinding_merges_stay_merged activeSelfBlindingLoop activeSelfBlindingLoop_factors
      (2, 5) fullObs 1 hMix1 k
  refine ⟨hW.1, selfBlindingField_preserves_dao, selfBlindingField_drain_not_dao, hMixAll, ?_, fun k => ?_⟩
  · intro k rew M hSel
    exact misaligned_interface_blocks_seeing selfBlindingField
      { channel := (activeSelfBlindingLoop.run (2, 5) fullObs 1 (1 + k)).obs, reward := rew }
      (hMixAll k) selfBlindingField_preserves_dao selfBlindingField_drain_not_dao.2 M hSel
  · exact ⟨hW.2.2.2.2.1 k, hW.2.2.2.2.2.1 k, (hW.2.2.2.2.2.2 k).2.2.2.2⟩

/-! ## 2. Fixed Internal Rule Coupled Through Distinct Context Interfaces -/

/-- Context-coupled mind: fixed internal `(recognize, act)` paired with a context-indexed
observation interface `contextObs : Frame → World → View`. -/
structure ContextCoupledMind (World : Type u) (Frame : Type v) (View : Type w) where
  recognize : View → Prop
  act : World → World
  contextObs : Frame → World → View

/-- Instantiate `ContextCoupledMind` at frame `c`. -/
def ContextCoupledMind.inContext {World : Type u} {Frame : Type v} {View : Type w}
    (C : ContextCoupledMind World Frame View) (c : Frame) : Mind World View :=
  { obs := C.contextObs c, recognize := C.recognize, act := C.act }

/-- Two framing contexts: `faithful` vs. `narrow`. -/
inductive FrameContext where
  | faithful : FrameContext
  | narrow : FrameContext

/-- Fixed-rule agent on `fourStateField` whose seeing depends strictly on `FrameContext`. -/
def fixedRuleAgent : ContextCoupledMind FourState FrameContext (Fin 4) where
  recognize := fun code => code.val = 0
  act := fourStateStep
  contextObs := fun c s => match c with
    | .faithful => match s with
      | .flourish => ⟨0, Nat.zero_lt_succ 3⟩
      | .harmony => ⟨0, Nat.zero_lt_succ 3⟩
      | .peril => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
      | .depleted => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
    | .narrow => ⟨0, Nat.zero_lt_succ 3⟩

/-- Same fixed internal rule sees `fourStateField` under `faithful` and is blind under `narrow`. -/
theorem seeing_conditional_on_context :
    seesDao fourStateField (fixedRuleAgent.inContext .faithful) ∧
    ¬ seesDao fourStateField (fixedRuleAgent.inContext .narrow) := by
  constructor
  · refine ⟨fun s => ?_, fun s hs => ?_⟩
    · refine Iff.trans ?_ (fourState_dao_iff s).symm
      cases s with
      | flourish => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
      | harmony => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      | peril =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
      | depleted =>
        exact ⟨fun h10 => Nat.noConfusion h10,
          fun hor => by cases hor with | inl h1 => exact FourState.noConfusion h1 | inr h2 => exact FourState.noConfusion h2⟩
    · cases (fourState_dao_iff s).mp hs with
      | inl h => subst h; trivial
      | inr h => subst h; trivial
  · intro hSee
    have hDao : Dao fourStateField .flourish := (fourState_dao_iff .flourish).mpr (Or.inl rfl)
    have hNot : ¬ Dao fourStateField .peril := viable_now_strictly_weaker_than_dao.2.1
    exact seeing_requires_separating_dao hSee hDao hNot rfl

/-! ## 3. Constructive Selection-Pressure Shift (`fiberDecode`) & Anti-Slogan Wall -/

/-- Relabeling rewards without refining the observation channel preserves blindness. -/
theorem slogan_relabeling_without_widening_fails {World : Type u} {Context : Type v}
    {View : Type w} {Summary₁ : Type z} {Summary₂ : Type z}
    (F : DaoField World Context) (Z₁ : SelectionPressure World Summary₁)
    (Z₂ : SelectionPressure World Summary₂)
    (hCoarse : ∀ x y, Z₁.channel x = Z₁.channel y → Z₂.channel x = Z₂.channel y)
    {s₁ s₂ : World} (hMix : Z₁.channel s₁ = Z₁.channel s₂) (hDao : Dao F s₁) (hNotDao : ¬ Dao F s₂)
    (M : Mind World View) (hSel : selectedBy Z₂ M) :
    ¬ seesDao F M :=
  misaligned_interface_blocks_seeing F Z₂ (hCoarse s₁ s₂ hMix) hDao hNotDao M hSel

/-- Constructive interface widening: from blind `Z₁`, a fiber-preserving refinement `q₂` and
viable action `act` construct aligned `Z₂` (`fiberDecode q₂ (Dao F)`) and seeing mind `M₂`. -/
theorem intervention_shifts_selection_to_seeing {World : Type u} {Context : Type v}
    {Summary₁ : Type w} {Summary₂ : Type z}
    (F : DaoField World Context) (Z₁ : SelectionPressure World Summary₁) (q₂ : World → Summary₂)
    (hRef : ∀ x y, q₂ x = q₂ y → Z₁.channel x = Z₁.channel y)
    {s₁ s₂ : World} (hMix : Z₁.channel s₁ = Z₁.channel s₂) (hDao : Dao F s₁) (hNotDao : ¬ Dao F s₂)
    (hFib : ∀ x y, q₂ x = q₂ y → Dao F x → Dao F y)
    (act : World → World) (hAct : ∀ x, Dao F x → F.step x (act x)) :
    let Z₂ : SelectionPressure World Summary₂ := { channel := q₂, reward := fiberDecode q₂ (Dao F) }
    (∀ P : World → Prop, Closed (selectionEq Z₁) P → Closed (selectionEq Z₂) P) ∧
    (∀ (rew : Summary₁ → Prop) (View : Type w) (M₁ : Mind World View),
      selectedBy { channel := Z₁.channel, reward := rew } M₁ → ¬ seesDao F M₁) ∧
    (Z₂.channel s₁ ≠ Z₂.channel s₂) ∧
    (∃ x y, Z₁.channel x = Z₁.channel y ∧ Z₂.channel x ≠ Z₂.channel y) ∧
    (∃ M₂ : Mind World Summary₂, selectedBy Z₂ M₂ ∧ seesDao F M₂) := by
  intro Z₂
  have hExact : ∀ x, fiberDecode q₂ (Dao F) (q₂ x) ↔ Dao F x :=
    (fiberDecode_exact_iff q₂ (Dao F)).mpr hFib
  have hWideClosed : Closed (selectionEq Z₂) (fun x => fiberDecode q₂ (Dao F) (q₂ x)) := by
    intro x hx y hEq
    have hq : q₂ x = q₂ y := hEq
    exact hq ▸ hx
  have hSep := widening_refines_separates (AgreeCoarse := selectionEq Z₁) (AgreeWide := selectionEq Z₂)
    (PropU := Dao F) hRef hMix hDao hNotDao
    ⟨fun x => fiberDecode q₂ (Dao F) (q₂ x), hWideClosed, hExact⟩
  let M₂ : Mind World Summary₂ :=
    { obs := q₂, recognize := fiberDecode q₂ (Dao F), act := act }
  refine ⟨hSep.1,
    fun rew _ M₁ hSel => misaligned_interface_blocks_seeing F { channel := Z₁.channel, reward := rew } hMix hDao hNotDao M₁ hSel,
    hSep.2.2.1, hSep.2.2.2, ⟨M₂, fun _ => Iff.rfl, ⟨hExact, hAct⟩⟩⟩

/-- External witness port upgrade joining `Becoming.PremiseRecognition.witness_port_promotes_class3_to_class2`. -/
theorem witness_port_upgrade (upStream : Nat → Nat) (drainMax : Nat) :
    MonitorSound (conePlantPremise drainMax) conePlantPortObs witnessPortMonitor ∧
    ∀ R₀ h t d, 1 ≤ h → drainMax < d t →
      d t + h ≤ (conePlantRun upStream R₀ drainMax d t).downReserve →
      0 < (conePlantRun upStream R₀ drainMax d (t + 1)).downReserve ∧
      RefutesBeforeCollapse (fun s => s.downReserve = 0) conePlantPortObs witnessPortMonitor
        (conePlantRun upStream R₀ drainMax d) :=
  let hW := witness_port_promotes_class3_to_class2 upStream drainMax
  ⟨hW.1, hW.2.1⟩

end SeeingTheWay
