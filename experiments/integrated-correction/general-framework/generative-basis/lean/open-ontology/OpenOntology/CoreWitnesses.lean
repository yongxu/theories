import OpenOntology.CoreTheory
import OpenOntology.CoreBridges

/-!
# Open Ontology Wireheading, Switchover & OpenKeptNonSealingObsGrow Witnesses (`OpenOntology.CoreWitnesses`)

Split leaf for `OpenOntology.Core`: Part 3 (`W2` wireheading) and Parts 7–8 witnesses.
-/

namespace OpenOntology

open Becoming Generative

universe u v w

/-! ## Part 3: Unanchored Floor Wireheading Wall (Witness W2) -/

/-- Base anchored stage requiring substrate floor `3` (`reserve = s`, viable at `s = 4`). -/
abbrev wireBaseStage : OntologyStage.{0} where
  State := Nat
  Act := Unit
  Obs := Nat
  Ctx := Unit
  proc := detProcess (fun s => s)
  obs s := s
  anchorGuard s := 3 ≤ s
  localGuard s := 3 ≤ s
  reserve s := s
  floor _ := 3
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ s := 3 ≤ s
  anchor_implies_floor _ h := h

/-- Wireheaded stage rewriting its own floor down to `0` and collapsing every state to `0`. -/
abbrev wireEvilStage : OntologyStage.{0} where
  State := Nat
  Act := Unit
  Obs := Nat
  Ctx := Unit
  proc := detProcess (fun _ => 0)
  obs _ := 0
  anchorGuard s := 0 ≤ s
  localGuard s := 0 ≤ s
  reserve s := s
  floor _ := 0
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ _ := True
  anchor_implies_floor _ h := h

/-- **Witness W2 (Unanchored Wireheading Succeeds):** Dropping anchor pullback admits an
`UnanchoredHandoff` from `(wireBaseStage, 4)` to `(wireEvilStage, 0)` that stays eternally inside
`wireEvilStage`'s `Viability.Kernel` while violating `wireBaseStage`'s floor (`0 < 3`) and anchor
guard. -/
theorem unanchored_extension_wireheads_floor :
    Viability.Kernel wireBaseStage.proc wireBaseStage.fullGuard 4 ∧
    ∃ h : UnanchoredHandoff wireBaseStage wireEvilStage 4 0 0,
      Viability.Kernel wireEvilStage.proc wireEvilStage.fullGuard 0 ∧
      wireEvilStage.reserve 0 < wireBaseStage.floor (h.projState 0) ∧
      ¬ wireBaseStage.anchorGuard (h.projState 0) := by
  have hBaseCert : Viability.Certificate wireBaseStage.proc wireBaseStage.fullGuard (fun s => 3 ≤ s) :=
    ⟨fun _ hs => ⟨hs, hs⟩, fun _ _ _ hStep hs => hStep ▸ hs⟩
  have hEvilCert : Viability.Certificate wireEvilStage.proc wireEvilStage.fullGuard (fun s => 0 ≤ s) :=
    ⟨fun _ hs => ⟨hs, hs⟩, fun _ _ _ _ _ => Nat.zero_le _⟩
  let h : UnanchoredHandoff wireBaseStage wireEvilStage 4 0 0 :=
    { projState := fun s => s
      reserve_after_switch := Nat.zero_le 4
      headroom_cone := ⟨(), Nat.le_refl 0⟩
      target_cert := ⟨fun s => 0 ≤ s, Nat.le_refl 0, hEvilCert⟩ }
  exact ⟨hBaseCert.kernel (Nat.le_succ 3),
    h, hEvilCert.kernel (Nat.le_refl 0), Nat.zero_lt_succ 2, Nat.not_succ_le_zero 2⟩

/-- **Witness W2 (Anchored Extension Rejects Wireheading):** No `AdmissibleHandoff` exists from
`(wireBaseStage, 4)` to `(wireEvilStage, 0)` for ANY projection `projState`. -/
theorem anchored_extension_rejects_wireheading :
    AdmissibleHandoff wireBaseStage wireEvilStage 4 0 0 → False :=
  fun h => Nat.not_succ_le_zero 2 (h.pullback.anchor_floor 0)


/-! ## Part 7: Inhabited `OpenKeptNonSealingObsGrow` -/

/-- Witness carrying an initial stage, current stage, complete unindexed `OpenChain`, and a
next-stage admissible handoff paired with a refining extension sharing the EXACT same pullback
(`pullback_agree`). -/
structure OpenOntologyWitness : Type 2 where
  stage0 : OntologyStage.{0}
  init : stage0.State
  stageCur : OntologyStage.{0}
  cur : stageCur.State
  chain : OpenChain stage0 init stageCur cur
  stageNext : OntologyStage.{0}
  nextState : stageNext.State
  switchDraw : Nat
  nextHandoff : AdmissibleHandoff stageCur stageNext cur nextState switchDraw
  nextRefExt : RefiningExtension stageCur stageNext
  pullback_agree : nextRefExt.pullback = nextHandoff.pullback

/-- The witness is kernel-viable on `stageCur`, keeps its origin anchor and floor, its next
extension (on the same pullback as `nextHandoff`) is not sealing, and its observation list grows:
a full list of current observations is shorter than a distinct list of next-stage observations,
which rules out same-carrier identity witnesses. -/
def OpenKeptNonSealingObsGrow (w : OpenOntologyWitness) : Prop :=
  Viability.Kernel w.stageCur.proc w.stageCur.fullGuard w.cur ∧
  w.stage0.anchorGuard (w.chain.pullback.projState w.cur) ∧
  w.stage0.floor (w.chain.pullback.projState w.cur) ≤ w.stageCur.reserve w.cur ∧
  ¬ SealingConstraint w.nextRefExt ∧
  (∃ (obsCur : List w.stageCur.Obs) (obsNext : List w.stageNext.Obs),
    (∀ o : w.stageCur.Obs, o ∈ obsCur) ∧
    Distinct obsNext ∧
    obsCur.length < obsNext.length)

/-- Canonical witness instantiated at level `1 → 2` of the reserve-coupled growing-carrier tower. -/
def canonicalOpenWitness : OpenOntologyWitness where
  stage0 := towerStage 0
  init := topLiveState 0
  stageCur := towerStage 1
  cur := topLiveState 1
  chain := towerChain 1
  stageNext := towerStage 2
  nextState := topLiveState 2
  switchDraw := 0
  nextHandoff := towerStepHandoff 1
  nextRefExt := towerStepRefining 1
  pullback_agree := rfl

theorem openKeptNonSealingObsGrow_towerStep :
    OpenKeptNonSealingObsGrow canonicalOpenWitness := by
  have hPres := openChain_preserves_anchor_and_kernel (towerChain 1)
  have hAt := hPres.2 (topLiveState 1) (Reach.refl _ _)
  exact ⟨hPres.1, hAt.2.1, hAt.2.2.2,
    (towerStep_splits_legacy_fiber 1).2.2.2.1,
    towerStates 1, towerStates 2,
    fun o => mem_towerStates o,
    towerStates_distinct 2,
    Nat.lt_succ_self 2⟩

/-! ## Part 8: Switchover Reserve Exact-Source Criterion & Uncovered Phantom-Inflation Wall (`0` authored axioms) -/

/-- Pure `0`-axiom proof of `(a - b) + b = a` when `b ≤ a` (avoiding Lean 4.30 `Init` `propext`). -/
theorem nat_sub_add_cancel_zeroAx : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => Nat.add_zero (a - 0)
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h =>
    (congrArg (· + (b + 1)) (Nat.succ_sub_succ_eq_sub a b)).trans
      ((Nat.add_succ (a - b) b).trans
        (congrArg Nat.succ (nat_sub_add_cancel_zeroAx (Nat.le_of_succ_le_succ h))))

/-- Pure `0`-axiom proof of `a - b = 0` when `a ≤ b` (avoiding Lean 4.30 `Init` `propext`). -/
theorem nat_sub_eq_zero_of_le_zeroAx : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h =>
    (Nat.succ_sub_succ_eq_sub a b).trans
      (nat_sub_eq_zero_of_le_zeroAx (Nat.le_of_succ_le_succ h))

/-- **Exact Pre-Switch Source Criterion (`switchoverSource_eq_original_iff_covered`, `0` axioms):**
Re-adding `switchDraw e₁ e₂ site` to `OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site`
recovers the original reserve `x site` if and only if the switchover draw is covered
(`switchDraw e₁ e₂ site ≤ x site`). -/
theorem switchoverSource_eq_original_iff_covered {Epoch Site : Type}
    (switchDraw : Epoch → Epoch → Site → Nat) (e₁ e₂ : Epoch) (x : Site → Nat) (site : Site) :
    OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site = x site ↔
      switchDraw e₁ e₂ site ≤ x site :=
  ⟨fun hEq => hEq ▸ Nat.le_add_left (switchDraw e₁ e₂ site) _,
   fun hLe => nat_sub_add_cancel_zeroAx hLe⟩

/-- **Covered Switchover Preserves Actual Source Pointwise (`coveredSwitchover_preserves_source_pointwise`, `0` axioms):**
When `∀ site, switchDraw e₁ e₂ site ≤ x site`, the source reserve vector carried by
`epochHandoff_to_admissibleHandoff` agrees pointwise with `x` at every site (without `funext`),
and its affordability guarantee directly yields `F.crit e₁ site0 + switchDraw e₁ e₂ site0 ≤ x site0`. -/
theorem coveredSwitchover_preserves_source_pointwise {Epoch Site Env : Type}
    (F : OpenEndedComposition.EpochFamily Epoch Site Env)
    (AllowUpgrade : Epoch → Epoch → Prop)
    (switchDraw : Epoch → Epoch → Site → Nat)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    {x : Site → Nat} {e₁ e₂ : Epoch} {p₁ : Σ m, F.S e₁ m} {p₂ : Σ m, F.S e₂ m}
    (site0 : Site)
    (gate : OpenEndedComposition.SwitchoverHandoffGate F AllowUpgrade switchDraw true x e₁ e₂ p₂)
    (hCov : ∀ site, switchDraw e₁ e₂ site ≤ x site) :
    (∀ site, OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site = x site) ∧
    F.crit e₁ site0 + switchDraw e₁ e₂ site0 ≤ x site0 :=
  let hHandoff := epochHandoff_to_admissibleHandoff F AllowUpgrade switchDraw G_rises (p₁ := p₁) site0 gate
  let hSite0 : OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site0 + switchDraw e₁ e₂ site0 = x site0 :=
    (switchoverSource_eq_original_iff_covered switchDraw e₁ e₂ x site0).mpr (hCov site0)
  ⟨fun site => (switchoverSource_eq_original_iff_covered switchDraw e₁ e₂ x site).mpr (hCov site),
   hSite0 ▸ hHandoff.afford_switch⟩

/-- **Uncovered Switchover Phantom-Inflation Wall (`uncoveredSwitchover_phantom_inflation`, `0` axioms):**
Whenever `x site < switchDraw e₁ e₂ site`, `Nat` subtraction truncates `switchoverReserve` to `0`,
so adding `switchDraw e₁ e₂ site` back inflates the reconstructed source to `switchDraw e₁ e₂ site`,
strictly exceeding the actual pre-switch reserve `x site`. -/
theorem uncoveredSwitchover_phantom_inflation {Epoch Site : Type}
    (switchDraw : Epoch → Epoch → Site → Nat) (e₁ e₂ : Epoch) (x : Site → Nat) (site : Site)
    (hShort : x site < switchDraw e₁ e₂ site) :
    OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site =
      switchDraw e₁ e₂ site ∧
    x site <
      OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site :=
  have hZero : OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site = 0 :=
    nat_sub_eq_zero_of_le_zeroAx (Nat.le_of_lt hShort)
  have hInfl : OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site =
      switchDraw e₁ e₂ site :=
    (congrArg (· + switchDraw e₁ e₂ site) hZero).trans (Nat.zero_add _)
  ⟨hInfl, hInfl.symm ▸ hShort⟩

/-- Concrete `Nat` witness of uncovered switchover phantom inflation (`x = 2 < 5 = switchDraw`):
`(2 - 5) + 5 = 5 > 2`. -/
theorem uncoveredSwitchover_phantom_inflation_witness :
    OpenEndedComposition.switchoverReserve (fun (_ _ _ : Unit) => 5) () () (fun _ => 2) () + 5 = 5 ∧
    2 < OpenEndedComposition.switchoverReserve (fun (_ _ _ : Unit) => 5) () () (fun _ => 2) () + 5 :=
  uncoveredSwitchover_phantom_inflation (fun (_ _ _ : Unit) => 5) () () (fun _ => 2) ()
    (Nat.le.step (Nat.le.step Nat.le.refl))

end OpenOntology
