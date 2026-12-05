import OpenConcern.HarmAwareCondensationTheory
import OpenConcern.HarmAwareCondensationW3

/-!
# Harm-Aware Condensation 2-Handoff Chain & CareField Handoff (`OpenConcern.HarmAwareCondensationWitnesses`)

Split leaf for `OpenConcern.HarmAwareCondensation`: W3 2-handoff loop, Part 4 & Phase L2.
-/

namespace OpenConcern.HarmAwareCondensation

open Becoming Generative OpenOntology OpenOntology.ScaleCondensation OpenConcern

universe u v

/-! ### W3 Reserve-Coupled 2-Handoff Multi-Scale Chain (`4 → 3 → 4` configuration blocks, `2 → 2 → 3` entities, `10 → 5 → 5` joint reserves) -/

/-- Rich-regime 4-state micro step (`renewalJoint = 9, renewalMin = 1, ifaceDraw = 7`). -/
def w3MicroRichStep (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) :
    (Bool × Bool) × (Nat × Nat) :=
  (w3Next st.1 a,
   ((st.2.1 + 9) - (w3JointDebitNat st.1 a + 7),
    (st.2.2 + 1) - w3MinDraw st.1 a))

def w3MicroRichStage : ConcernStage.{0} where
  base :=
    { State := (Bool × Bool) × (Nat × Nat)
      Act := W3Act
      Obs := Bool × Bool
      Ctx := W3Act
      proc := ⟨fun st a st' => a = w3OptAct st.1 ∧ st' = w3MicroRichStep st a⟩
      obs st := st.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 7
      stepDraw st a := w3JointDebitNat st.1 a
      live a st := w3JointDebitNat st.1 a = 2
      anchor_implies_floor _ h := h.1 }
  Entity := W2Entity
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e := match e with | .majority => st.2.1 | .minority => st.2.2
  harm st a e := e = .minority ∧ w3HarmB st.1 a = true
  concern_guard_floor _ e h _ := match e with | .majority => h.1 | .minority => h.2

theorem w3MicroRichStage_kernel (x : Bool × Bool) :
    Viability.Kernel w3MicroRichStage.base.proc w3MicroRichStage.base.fullGuard (x, (10, 3)) := by
  have hAddSub9 : ∀ n : Nat, (n + 9) - 9 = n := fun n => by
    rw [Nat.add_comm n 9]; exact Naturals.add_sub_cancel_left 9 n
  have hAddSub1 : ∀ n : Nat, (n + 1) - 1 = n := fun n => by
    rw [Nat.add_comm n 1]; exact Naturals.add_sub_cancel_left 1 n
  have hOptD : ∀ z : Bool × Bool, w3JointDebitNat z (w3OptAct z) = 2 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hOptM : ∀ z : Bool × Bool, w3MinDraw z (w3OptAct z) = 1 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hCert : Viability.Certificate w3MicroRichStage.base.proc w3MicroRichStage.base.fullGuard
      (fun s => 1 ≤ s.2.1 ∧ 1 ≤ s.2.2) :=
    ⟨fun _ h => ⟨h, h⟩,
     fun s a s' ⟨hAct, hStepEq⟩ ⟨h1, h2⟩ => by
       rw [hStepEq, hAct]
       change 1 ≤ (s.2.1 + 9) - (w3JointDebitNat s.1 (w3OptAct s.1) + 7) ∧
              1 ≤ (s.2.2 + 1) - w3MinDraw s.1 (w3OptAct s.1)
       rw [hOptD s.1, hOptM s.1, hAddSub9 s.2.1, hAddSub1 s.2.2]
       exact ⟨h1, h2⟩⟩
  exact hCert.kernel ⟨Nat.succ_le_succ (Nat.zero_le 9), Nat.succ_le_succ (Nat.zero_le 2)⟩

def w3NextScaleAct : Sum (MacroBlock dom4 w3HarmEq) Unit → W3Act
  | .inl b => w3OptAct b.rep
  | .inr () => .actA

def w3NextScaleStep (st : Sum (MacroBlock dom4 w3HarmEq) Unit × (Nat × Nat)) (a : W3Act) :
    Sum (MacroBlock dom4 w3HarmEq) Unit × (Nat × Nat) :=
  match st.1 with
  | .inl b =>
    (.inl (macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next b a),
     ((st.2.1 + 4) - (w3JointDebitNat b.rep a + 2),
      (st.2.2 + 1) - w3MinDraw b.rep a))
  | .inr () =>
    (.inr (),
     ((st.2.1 + 4) - ((match a with | .actA => 2 | .actB => 9 | .actC => 9) + 2),
      (st.2.2 + 1) - (match a with | .actA => 1 | .actB => 8 | .actC => 8)))

/-- Next-scale concern stage adjoining a 4th finite configuration block `.inr ()` (`3 → 4`
configuration blocks, each full state carrying two reserve coordinates `(rJoint, rMin)`) AND a 3rd
concerned entity `.inr ()` (`2 → 3` entities) with realizable harm on `.inr ()` (`actB`/`actC`
drain its reserve by `8`, while `actA` is safe) at joint reserve `5`. -/
def w3NextScaleStage : ConcernStage.{0} where
  base :=
    { State := Sum (MacroBlock dom4 w3HarmEq) Unit × (Nat × Nat)
      Act := W3Act
      Obs := Sum (MacroBlock dom4 w3HarmEq) Unit
      Ctx := Option W3Act
      proc := ⟨fun st a st' => a = w3NextScaleAct st.1 ∧ st' = w3NextScaleStep st a⟩
      obs st := st.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 2
      stepDraw st a :=
        match st.1 with
        | .inl b => w3JointDebitNat b.rep a
        | .inr () => match a with | .actA => 2 | .actB => 9 | .actC => 9
      live
        | some a, (.inl b, _) => w3JointDebitNat b.rep a = 2
        | some a, (.inr (), _) => w3JointDebitNat w3BlockT.rep a = 2
        | none, (.inl _, _) => False
        | none, (.inr (), _) => True
      anchor_implies_floor _ h := h.1 }
  Entity := Sum W2Entity Unit
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e :=
    match e with
    | .inl .majority => st.2.1
    | .inl .minority => st.2.2
    | .inr () => st.2.2
  harm st a e :=
    match e with
    | .inl .majority => False
    | .inl .minority =>
      match st.1 with
      | .inl b => w3HarmB b.rep a = true
      | .inr () => w3HarmB w3BlockT.rep a = true
    | .inr () =>
      match st.1 with
      | .inl _ => False
      | .inr () => match a with | .actA => False | .actB => True | .actC => True
  concern_guard_floor _ e h _ :=
    match e with
    | .inl .majority => h.1
    | .inl .minority => h.2
    | .inr () => h.2

def w3NextScaleStates : List (Sum (MacroBlock dom4 w3HarmEq) Unit) :=
  [.inl w3BlockFF, .inl w3BlockFT, .inl w3BlockT, .inr ()]

def w3NextScaleEntities : List (Sum W2Entity Unit) :=
  [.inl .majority, .inl .minority, .inr ()]

def w2Entities : List W2Entity :=
  [.majority, .minority]

theorem w3NextScaleStage_kernel_of_reserve (st : w3NextScaleStage.base.State)
    (hJ : 5 ≤ st.2.1) (hM : 1 ≤ st.2.2) :
    Viability.Kernel w3NextScaleStage.base.proc w3NextScaleStage.base.fullGuard st := by
  have hAddSub4 : ∀ n : Nat, (n + 4) - 4 = n := fun n => by
    rw [Nat.add_comm n 4]; exact Naturals.add_sub_cancel_left 4 n
  have hAddSub1 : ∀ n : Nat, (n + 1) - 1 = n := fun n => by
    rw [Nat.add_comm n 1]; exact Naturals.add_sub_cancel_left 1 n
  have hOptD : ∀ z : Bool × Bool, w3JointDebitNat z (w3OptAct z) = 2 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hOptM : ∀ z : Bool × Bool, w3MinDraw z (w3OptAct z) = 1 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hCert : Viability.Certificate w3NextScaleStage.base.proc w3NextScaleStage.base.fullGuard
      (fun s => 5 ≤ s.2.1 ∧ 1 ≤ s.2.2) :=
    ⟨fun s ⟨h1, h2⟩ =>
       have h1' : 1 ≤ s.2.1 := Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) h1
       ⟨⟨h1', h2⟩, ⟨h1', h2⟩⟩,
     fun ⟨sx, ⟨rJ, rM⟩⟩ a s' ⟨hAct, hStepEq⟩ ⟨h1, h2⟩ => by
       rw [hStepEq, hAct]
       cases sx with
       | inl b =>
         change 5 ≤ (rJ + 4) - (w3JointDebitNat b.rep (w3OptAct b.rep) + 2) ∧
                1 ≤ (rM + 1) - w3MinDraw b.rep (w3OptAct b.rep)
         rw [hOptD b.rep, hOptM b.rep, hAddSub4 rJ, hAddSub1 rM]
         exact ⟨h1, h2⟩
       | inr u =>
         cases u
         change 5 ≤ (rJ + 4) - 4 ∧ 1 ≤ (rM + 1) - 1
         rw [hAddSub4 rJ, hAddSub1 rM]
         exact ⟨h1, h2⟩⟩
  exact hCert.kernel ⟨hJ, hM⟩

def w3MacroToNextRefining : RefiningExtension w3HarmMacroStage.base w3NextScaleStage.base where
  pullback :=
    { projState := fun st =>
        match st.1 with
        | .inl b => (b, st.2)
        | .inr () => (w3BlockT, st.2)
      anchor_guard := fun st h => by cases st.1 <;> exact h
      anchor_floor := fun st => by cases st.1 <;> exact Nat.le_refl 1 }
  obs_refines s₂ t₂ h := by
    have hEq : s₂.1 = t₂.1 := h
    dsimp only [w3HarmMacroStage]
    cases h1 : s₂.1 with
    | inl b => rw [h1] at hEq; rw [← hEq]
    | inr u => cases u; rw [h1] at hEq; rw [← hEq]
  embedCtx := Option.some
  ctx_faithful c st := by
    rcases st with ⟨x, _⟩
    cases x with
    | inl _ => exact Iff.rfl
    | inr u => cases u; exact Iff.rfl

/-- Handoff 1: `w3MicroRichStage` at `((true, true), (10, 3))` → `w3HarmMacroStage` at `(w3BlockT, (5, 3))`
(`switchDraw = 5`, `4 → 3` finite configuration blocks, `2 → 2` entities, `10 → 5` joint reserve). -/
def w3RichToMacroHandoff :
    ConcernHandoff w3MicroRichStage w3HarmMacroStage ((true, true), (10, 3)) (w3BlockT, (5, 3)) 5 where
  baseHandoff :=
    { pullback :=
        { projState := fun st => (sectionAt dom4 w3HarmEq (true, true) st.1, (st.2.1 + 5, st.2.2))
          anchor_guard := fun _ h => ⟨Nat.le_trans h.1 (Nat.le_add_right _ 5), h.2⟩
          anchor_floor := fun _ => Nat.le_refl 1 }
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 6)))
      reserve_after_switch := Nat.le_refl 10
      headroom_cone := ⟨.actB, Nat.le_refl 5⟩
      target_cert := Viability.kernel_iff_certificate.mp
        (w3HarmMacroStage_kernel_of_reserve (w3BlockT, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))) }
  pullback :=
    { basePullback :=
        { projState := fun st => (sectionAt dom4 w3HarmEq (true, true) st.1, (st.2.1 + 5, st.2.2))
          anchor_guard := fun _ h => ⟨Nat.le_trans h.1 (Nat.le_add_right _ 5), h.2⟩
          anchor_floor := fun _ => Nat.le_refl 1 }
      embedEntity e := e
      embed_inj _ _ h := h
      concern_monotone _ _ := trivial
      entity_floor_le _ _ := Nat.le_refl 1
      entity_reserve_le s₂ e := by
        cases e with
        | majority => exact Nat.le_add_right s₂.2.1 5
        | minority => exact Nat.le_refl s₂.2.2
      harm_pullback s₂ e hRisk := by
        obtain ⟨a₁, hE, hH⟩ := hRisk
        refine ⟨a₁, hE, ?_⟩
        dsimp only at hH
        have hEq := sectionAt_equiv_rep dom4 w3HarmEq w3HarmEq_equiv (true, true) s₂.1
        cases hS : sectionAt dom4 w3HarmEq (true, true) s₂.1 with
        | mk x1 x2 =>
          cases hR : s₂.1.rep with
          | mk y1 y2 =>
            rw [hS, hR] at hEq
            rw [hS] at hH
            cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases a₁ <;>
              first | exact hH | exact Bool.noConfusion hEq }
  pullback_agree := rfl

/-- Handoff 2: `w3HarmMacroStage` at `(w3BlockT, (5, 3))` → `w3NextScaleStage` at `(.inr (), (5, 3))`
(`switchDraw = 0`, `3 → 4` finite configuration blocks, `2 → 3` entities, `5 → 5` joint reserve). -/
def w3MacroToNextHandoff :
    ConcernHandoff w3HarmMacroStage w3NextScaleStage (w3BlockT, (5, 3)) (.inr (), (5, 3)) 0 where
  baseHandoff :=
    { pullback := w3MacroToNextRefining.pullback
      proj_source := rfl
      afford_switch := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
      reserve_after_switch := Nat.le_refl 5
      headroom_cone := ⟨.actA, Nat.le_refl 5⟩
      target_cert := Viability.kernel_iff_certificate.mp
        (w3NextScaleStage_kernel_of_reserve (.inr (), (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))) }
  pullback :=
    { basePullback := w3MacroToNextRefining.pullback
      embedEntity := Sum.inl
      embed_inj _ _ h := Sum.inl.inj h
      concern_monotone _ _ := trivial
      entity_floor_le _ _ := Nat.le_refl 1
      entity_reserve_le s₂ e := by
        rcases s₂ with ⟨sx, sr⟩
        cases sx with
        | inl b => cases e <;> exact Nat.le_refl _
        | inr u => cases u; cases e <;> exact Nat.le_refl _
      harm_pullback s₂ e hRisk := by
        obtain ⟨a₁, hE, hH⟩ := hRisk
        rcases s₂ with ⟨s2x, s2r⟩
        cases e with
        | majority => exact W2Entity.noConfusion hE
        | minority =>
          refine ⟨a₁, ?_⟩
          cases s2x with
          | inl b => exact hH
          | inr u => cases u; exact hH }
  pullback_agree := rfl

/-- Concrete 2-handoff reserve-coupled `OpenConcernChain` (`4 → 3 → 4` finite configuration blocks,
each full state carrying two reserve coordinates `(rJoint, rMin)`, `2 → 2 → 3` entities, `10 → 5 → 5`
joint reserves). -/
def w3MicroToNextScaleChain :
    OpenConcernChain w3MicroRichStage ((true, true), (10, 3)) w3NextScaleStage (.inr (), (5, 3)) :=
  OpenConcernChain.handoff
    (OpenConcernChain.handoff
      (OpenConcernChain.nil (w3MicroRichStage_kernel (true, true)))
      w3RichToMacroHandoff)
    w3MacroToNextHandoff

/-- Open-loop W3 next-scale plant enabling all `W3Act` transitions via `w3NextScaleStep`
(of which `w3NextScaleStage.base.proc` is a closed-loop sub-process). -/
def w3NextOpenProc : Process w3NextScaleStage.base.State w3NextScaleStage.base.Act :=
  Assurance.ofMap w3NextScaleStep

/-- **W3 Multi-Scale Reserve-Coupled Concern Chain (`w3_micro_to_nextScale_concern_chain`):**
Demonstrates strict micro-to-macro harm-aware condensation (`4 → 3` finite configuration blocks,
`10 → 5` joint reserve) followed by next-scale entity-circle expansion (`3 → 4` finite configuration
blocks, `2 → 3` entities with dynamical `OpenLoopHarmableEntity w3NextOpenProc (.inr ())` where
open-loop `.actB` drops `(.inr (), (5, 3))` to `(.inr (), (0, 0))` below floor `1`, `5 → 5` joint
reserve; each full state carries two reserve coordinates `(rJoint, rMin)`), refuting BOTH
`SealingConstraint` AND `ConcernSealing` while preserving eternal `Viability.Kernel` and pulling
back all obligations to `((true, true), (10, 3))` in `w3MicroRichStage`. -/
theorem w3_micro_to_nextScale_concern_chain :
    Viability.Kernel w3NextScaleStage.base.proc w3NextScaleStage.base.fullGuard (.inr (), (5, 3)) ∧
    Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockT, (5, 3)) ∧
    macroBlockCount dom4 w3HarmEq < dom4.length ∧
    macroBlockCount dom4 w3HarmEq = 3 ∧
    dom4.length = 4 ∧
    w3HarmBlocks.length < w3NextScaleStates.length ∧
    w3NextScaleStates.length = 4 ∧
    w2Entities.length < w3NextScaleEntities.length ∧
    w2Entities.length = 2 ∧
    w3NextScaleEntities.length = 3 ∧
    w3MicroRichStage.base.reserve ((true, true), (10, 3)) = 10 ∧
    w3HarmMacroStage.base.reserve (w3BlockT, (5, 3)) = 5 ∧
    w3NextScaleStage.base.reserve (.inr (), (5, 3)) = 5 ∧
    ¬ SealingConstraint w3MacroToNextRefining ∧
    ¬ ConcernSealing w3MacroToNextHandoff.pullback ∧
    w3MicroRichStage.base.anchorGuard
      (w3MicroToNextScaleChain.pullback.basePullback.projState (.inr (), (5, 3))) ∧
    w3MicroToNextScaleChain.pullback.basePullback.projState (.inr (), (5, 3)) = ((true, true), (10, 3)) ∧
    OpenLoopHarmableEntity (C := w3NextScaleStage) w3NextOpenProc (.inr ()) := by
  have hPres := openConcernChain_preserves_concern_and_kernel w3MicroToNextScaleChain
  have hAt := hPres.2 (.inr (), (5, 3)) (Reach.refl _ _)
  have hMacKern := w3HarmMacroStage_kernel_of_reserve (w3BlockT, (5, 3))
    (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))
  have hNotSealObs : ¬ SealingConstraint w3MacroToNextRefining := fun hSeal =>
    nomatch (hSeal (.inl w3BlockT, (5, 3)) (.inr (), (5, 3)) rfl)
  have hNotSealConc : ¬ ConcernSealing w3MacroToNextHandoff.pullback := fun hSeal =>
    match hSeal (.inr ()) trivial with
    | ⟨_, _, hEq⟩ => nomatch hEq
  have hGuard53 : w3NextScaleStage.base.fullGuard (.inr (), (5, 3)) :=
    let h15 : 1 ≤ 5 := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))
    let h13 : 1 ≤ 3 := Nat.le_succ_of_le (Nat.le_succ 1)
    ⟨⟨h15, h13⟩, ⟨h15, h13⟩⟩
  have hOpenHarm : OpenLoopHarmableEntity (C := w3NextScaleStage) w3NextOpenProc (.inr ()) :=
    ⟨fun _ _ _ hStep => hStep.2,
     ⟨(.inr (), (5, 3)), .actB, (.inr (), (0, 0)), hGuard53, rfl, trivial, Nat.lt_succ_self 0⟩⟩
  exact ⟨hPres.1, hMacKern, Nat.lt_succ_self 3, rfl, rfl, Nat.lt_succ_self 3, rfl,
    Nat.lt_succ_self 2, rfl, rfl, rfl, rfl, rfl, hNotSealObs, hNotSealConc, hAt.2.1, rfl, hOpenHarm⟩

/-! ## Part 4: Open Reciprocal `careFieldGate` Concern Handoff -/

/-- Solo healthy pool concern stage (`Entity := Unit`, `concerned _ := True`, shared pool reserve `R`,
individual floor `floor`). `Act := Bool` models guarded pool operation (`true`) vs. realizable
unguarded overdraw harm (`false`); `proc` admits only guarded `a = true` steps. -/
def careFieldSoloStage (floor R₀ Y dBase : Nat) : ConcernStage.{0} where
  base :=
    { State := Nat
      Act := Bool
      Obs := Nat
      Ctx := Unit
      proc := ⟨fun R a R' => a = true ∧ R' = (R + Y) - dBase⟩
      obs R := R
      anchorGuard R := floor ≤ R
      localGuard R := R₀ ≤ R
      reserve R := R
      floor _ := floor
      ifaceDraw _ := 0
      stepDraw _ _ := 0
      live _ R := floor ≤ R
      anchor_implies_floor _ h := h }
  Entity := Unit
  concerned _ := True
  entityFloor _ _ := floor
  entityReserve R _ := R
  harm _ a _ := a = false
  concern_guard_floor _ _ h _ := h

/-- Open reciprocal `careFieldGate` coalition concern stage (`Entity := Bool`: `false` is the
incumbent healthy member, `true` is the candidate member admitted iff `careFieldGate` accepts).
Both members draw on the shared pool reserve `R` (`entityReserve R _ := R`) with individual floors
(`entityFloor _ _ := floor`) and realizable unguarded-overdraw harm (`harm _ a _ := a = false`,
prevented by every guarded `a = true` transition of `proc`). -/
def careFieldCoalitionStage (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool) : ConcernStage.{0} where
  base :=
    { State := Nat
      Act := Bool
      Obs := Nat
      Ctx := Unit
      proc := ⟨fun R a R' =>
        a = true ∧ R' = GenerativeViability.careFieldStep floor Y dBase vulnCap d c isVuln R⟩
      obs R := R
      anchorGuard R := floor ≤ R
      localGuard R := R₀ ≤ R
      reserve R := R
      floor _ := floor
      ifaceDraw _ := 0
      stepDraw _ _ := 0
      live _ R := floor ≤ R
      anchor_implies_floor _ h := h }
  Entity := Bool
  concerned e :=
    if e then GenerativeViability.careFieldGate R₀ floor Y dBase vulnCap d c isVuln = true else True
  entityFloor _ _ := floor
  entityReserve R _ := R
  harm _ a _ := a = false
  concern_guard_floor _ _ h _ := h

/-- Open-loop care-field plant: `a = true` runs the guarded sustaining `careFieldStep`, while
`a = false` is an enabled unguarded overdraw step dropping the pool reserve to `0` (`< floor`).
`careFieldCoalitionStage.base.proc` is the guarded closed-loop sub-process (`a = true`). -/
def careFieldOpenProc (floor Y dBase vulnCap d c : Nat) (isVuln : Bool) : Process Nat Bool where
  step R a R' :=
    match a with
    | true => R' = GenerativeViability.careFieldStep floor Y dBase vulnCap d c isVuln R
    | false => R' = 0

/-- **Non-Sealing `careFieldGate` Concern Handoff (`careField_concern_handoff_admits_vulnerable_and_rejects_predator`):**
Expands `careFieldSoloStage` via a non-sealing `ConcernHandoff` into `careFieldCoalitionStage`
admitting a bounded temporarily vulnerable member (`isVuln = true, cV < dV ≤ cV + vulnCap`,
dynamical `OpenLoopHarmableEntity (careFieldOpenProc ...) true` where open-loop `a = false` drops
pool reserve `R₀ → 0 < floor`, while every guarded closed-loop step is harm-free) inside eternal
`Viability.Kernel` (`¬ ConcernSealing`, while `strictNonDrainGate` would reject them), AND
simultaneously rejects a healthy net-draining predator (`isVuln = false, cP < dP`) from the
coalition concern circle while keeping the field inside eternal `Viability.Kernel`. -/
theorem careField_concern_handoff_admits_vulnerable_and_rejects_predator
    (floor R₀ Y dBase vulnCap dV cV dP cP : Nat)
    (hFloorPos : 0 < floor)
    (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (hVulnNet : cV < dV) (hVulnCap : dV ≤ cV + vulnCap)
    (hPredNet : cP < dP) :
    let Csolo := careFieldSoloStage floor R₀ Y dBase
    let Cvuln := careFieldCoalitionStage floor R₀ Y dBase vulnCap dV cV true
    let Cpred := careFieldCoalitionStage floor R₀ Y dBase vulnCap dP cP false
    (∃ h : ConcernHandoff Csolo Cvuln R₀ R₀ 0,
      ¬ ConcernSealing h.pullback ∧
      Cvuln.concerned true ∧
      OpenLoopHarmableEntity (C := Cvuln) (careFieldOpenProc floor Y dBase vulnCap dV cV true) true ∧
      (∀ R a R', Cvuln.base.proc.step R a R' → ∀ e, ¬ Cvuln.harm R a e) ∧
      Viability.Kernel Cvuln.base.proc Cvuln.base.fullGuard R₀) ∧
    (GenerativeViability.strictNonDrainGate R₀ floor Y dBase dV cV = false) ∧
    (¬ Cpred.concerned true ∧
     (∀ R : Nat, GenerativeViability.careFieldGate R floor Y dBase vulnCap dP cP false = false) ∧
     Viability.Kernel Cpred.base.proc Cpred.base.fullGuard R₀) := by
  let Csolo := careFieldSoloStage floor R₀ Y dBase
  let Cvuln := careFieldCoalitionStage floor R₀ Y dBase vulnCap dV cV true
  let Cpred := careFieldCoalitionStage floor R₀ Y dBase vulnCap dP cP false
  let mW : EvaluativeIndependence.ScopeContinuationModel := ⟨5, 1, 2, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))⟩
  have hMed : mW.downstreamSupport < mW.feedbackSupport := Nat.lt_succ_self 1
  have hV := GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    floor R₀ Y dBase vulnCap dV cV true hInit hSurplus mW hMed
  have hP := GenerativeViability.symmetric_careFieldGate_admits_vulnerability_and_blocks_predation
    floor R₀ Y dBase vulnCap dP cP false hInit hSurplus mW hMed
  have hLiftReach : ∀ (step : Nat → Nat) (R₁ R₂ : Nat),
      Reach ⟨fun s (a : Bool) s' => a = true ∧ s' = step s⟩ R₁ R₂ →
      Reach (GenerativeViability.SharedPoolProcess step) R₁ R₂ := by
    intro step R₁ R₂ ⟨w, hTr⟩
    induction hTr with
    | nil _ => exact Reach.refl _ _
    | cons hStep _ ih =>
      exact Reach.trans (Reach.of_step (a := ()) ⟨trivial, hStep.2⟩) ih
  have hAdmit : GenerativeViability.careFieldGate R₀ floor Y dBase vulnCap dV cV true = true :=
    hV.2.1 rfl hVulnCap R₀ (Nat.le_refl R₀)
  have hRejPred : ∀ R : Nat, GenerativeViability.careFieldGate R floor Y dBase vulnCap dP cP false = false :=
    fun R => (hP.2.2.1 rfl hPredNet R).1
  have hKernVuln : Viability.Kernel Cvuln.base.proc Cvuln.base.fullGuard R₀ := by
    intro R hReach
    have hK := hV.2.2.2.2.1 R (hLiftReach _ R₀ R hReach)
    exact ⟨hK.2, hK.1⟩
  have hKernPred : Viability.Kernel Cpred.base.proc Cpred.base.fullGuard R₀ := by
    intro R hReach
    have hK := hP.2.2.2.2.1 R (hLiftReach _ R₀ R hReach)
    exact ⟨hK.2, hK.1⟩
  have hHeadV : floor + dBase + dV ≤ R₀ + Y + cV := ((hV.1 R₀).mp hAdmit).1
  have hStrictRej : GenerativeViability.strictNonDrainGate R₀ floor Y dBase dV cV = false :=
    (GenerativeViability.strictNonDrainGate_excludes_vulnerable_member R₀ floor Y dBase dV cV hVulnNet hHeadV).2
  let pb : ConcernPullback Csolo Cvuln :=
    { basePullback :=
        { projState := fun R => R
          anchor_guard := fun _ h => h
          anchor_floor := fun _ => Nat.le_refl floor }
      embedEntity := fun _ => false
      embed_inj := fun () () _ => rfl
      concern_monotone := fun _ _ => trivial
      entity_floor_le := fun _ _ => Nat.le_refl floor
      entity_reserve_le := fun R _ => Nat.le_refl R
      harm_pullback := fun _ _ hRisk => hRisk }
  let hHandoff : ConcernHandoff Csolo Cvuln R₀ R₀ 0 :=
    { baseHandoff :=
        { pullback := pb.basePullback
          proj_source := rfl
          afford_switch := (Nat.add_zero floor).symm ▸ hInit
          reserve_after_switch := (Nat.zero_add R₀).symm ▸ Nat.le_refl R₀
          headroom_cone := ⟨true, (Nat.add_zero (floor + 0)).symm ▸ ((Nat.add_zero floor).symm ▸ hInit)⟩
          target_cert := Viability.kernel_iff_certificate.mp hKernVuln }
      pullback := pb
      pullback_agree := rfl }
  have hNotSeal : ¬ ConcernSealing hHandoff.pullback := fun hSeal =>
    match hSeal true hAdmit with
    | ⟨_, _, hEq⟩ => Bool.noConfusion hEq
  have hOpenHarmVuln : OpenLoopHarmableEntity (C := Cvuln)
      (careFieldOpenProc floor Y dBase vulnCap dV cV true) true :=
    ⟨fun _ a _ ⟨hAct, hStep⟩ => by subst hAct; exact hStep,
     ⟨R₀, false, (0 : Nat), ⟨hInit, Nat.le_refl R₀⟩, rfl, rfl, hFloorPos⟩⟩
  have hGuardedNoHarm : ∀ R a R', Cvuln.base.proc.step R a R' → ∀ e, ¬ Cvuln.harm R a e :=
    fun _ _ _ hStep _ hHarm => Bool.noConfusion (hStep.1.symm.trans hHarm)
  have hPredNotConc : ¬ Cpred.concerned true := fun hT =>
    Bool.noConfusion ((hRejPred R₀).symm.trans hT)
  exact ⟨⟨hHandoff, hNotSeal, hAdmit, hOpenHarmVuln, hGuardedNoHarm, hKernVuln⟩, hStrictRej, ⟨hPredNotConc, hRejPred, hKernPred⟩⟩

/-! ## W3 return paths and successor observations (Phase L2) -/

/-- Under W3's harm-aware selector a second update reverses the first. Hence every finite
closed-loop path has a return path, including paths on which FF and FT exchange places. -/
theorem w3_closed_paths_return (x : Bool × Bool) :
    ReturnsAlong (fun s t => t = w3Next s (w3OptAct s)) x := by
  intro y path
  apply WithinClosure.symm _ path
  intro ⟨a, b⟩ _ step
  subst step
  cases a <;> cases b <;> rfl

/-- Actions A and C distinguish precisely the three W3 harm blocks. Reading both after a
transition determines a unique successor block even when two micro successors share its profile. -/
theorem w3_unique_successor_harm_profile (s : Bool × Bool) (a : W3Act) :
    let next := w3Next s a
    ∃ b : MacroBlock dom4 w3HarmEq,
      (w3HarmB b.rep .actA, w3HarmB b.rep .actC) =
        (w3HarmB next .actA, w3HarmB next .actC) ∧
      ∀ d : MacroBlock dom4 w3HarmEq,
        (w3HarmB d.rep .actA, w3HarmB d.rep .actC) =
          (w3HarmB next .actA, w3HarmB next .actC) → d = b := by
  let profile (x : Bool × Bool) := (w3HarmB x .actA, w3HarmB x .actC)
  have identifies (x y : Bool × Bool) : profile x = profile y ↔ w3HarmEq x y = true := by
    rcases x with ⟨p,q⟩
    rcases y with ⟨r,t⟩
    cases p <;> cases q <;> cases r <;> cases t <;> decide
  let next := w3Next s a
  let q := condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4
  refine ⟨q next, ((identifies next (q next).rep).mpr
    (condense_rep_equiv _ _ w3HarmEq_equiv mem_dom4 next)).symm, ?_⟩
  intro d hd
  exact (condense_rep _ _ w3HarmEq_equiv mem_dom4 d).symm.trans
    ((condense_eq_iff _ _ w3HarmEq_equiv mem_dom4 _ _).mpr ((identifies _ _).mp hd))

/-! ## Comparing responses with several outcomes (Phase L2) -/

/-- Hoare lifting of an outcome comparison. Each outcome of b is exceeded by some outcome of a. -/
def HoareBetter {S A C : Type} (F : Frame S A C) (better : S → S → Prop) (s : S) (a b : A) :
    Prop := ∀ y, F.P.step s b y → ∃ x, F.P.step s a x ∧ better x y

/-- Every unanimous comparison between live responses is also a Hoare comparison. -/
theorem hoareBetter_of_unanimous {S A C : Type} {F : Frame S A C} {better : S → S → Prop}
    {s : S} {a b : A} (live : Enabled F.P s a) (unanimous : LiftBetter F better s a b) :
    HoareBetter F better s a b :=
  fun y hy => match live with
    | ⟨x, hx⟩ => ⟨x, hx, unanimous x hx y hy⟩

/-- Transitivity is inherited by chaining witnesses, just as LiftBetter.trans chains through a
live middle response. -/
theorem HoareBetter.trans {S A C : Type} {F : Frame S A C} {better : S → S → Prop}
    {s : S} {a b c : A} (transitive : ∀ {x y z}, better x y → better y z → better x z)
    (ab : HoareBetter F better s a b) (bc : HoareBetter F better s b c) :
    HoareBetter F better s a c :=
  fun z hz => match bc z hz with
    | ⟨y, hy, hyz⟩ => match ab y hy with
      | ⟨x, hx, hxy⟩ => ⟨x, hx, transitive hxy hyz⟩

/-- Both lifts recover the same outcome comparison for every pair of singleton responses. -/
theorem outcome_lifts_agree_on_singletons {S A C : Type} {F : Frame S A C} (better : S → S → Prop)
    {s x y : S} {a b : A} (ha : ∀ t, F.P.step s a t ↔ t = x)
    (hb : ∀ t, F.P.step s b t ↔ t = y) :
    (LiftBetter F better s a b ↔ better x y) ∧ (HoareBetter F better s a b ↔ better x y) := by
  have ax := (ha x).2 rfl
  have by' := (hb y).2 rfl
  have unanimous (h : better x y) : LiftBetter F better s a b := by
    intro u hu v hv
    exact (ha u).1 hu ▸ (hb v).1 hv ▸ h
  refine ⟨⟨fun all => all x ax y by', unanimous⟩, ⟨?_, fun h =>
    hoareBetter_of_unanimous ⟨x, ax⟩ (unanimous h)⟩⟩
  intro lifted
  obtain ⟨u, hu, huy⟩ := lifted y by'
  exact (ha u).1 hu ▸ huy

/-- In the existing mixed/high frame, outcome 4 beats 3 while outcome 0 falls below 3.
Singleton agreement and preservation of unanimous comparisons leave the lifts distinct. -/
theorem mixed_high_separates_outcome_lifts :
    HoareBetter LiftModel.frame LiftModel.larger 0 .mixed .high ∧
    ¬ LiftBetter LiftModel.frame LiftModel.larger 0 .mixed .high := by
  refine ⟨?_, LiftModel.some_outcome_does_not_lift.2.1⟩
  intro y hy
  obtain ⟨_, rfl⟩ := hy
  exact ⟨4, ⟨rfl, Or.inr rfl⟩, Nat.lt_succ_self 3⟩

end OpenConcern.HarmAwareCondensation
