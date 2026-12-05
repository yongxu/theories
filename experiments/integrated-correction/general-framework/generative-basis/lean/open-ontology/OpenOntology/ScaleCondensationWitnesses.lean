import OpenOntology.ScaleCondensationTheory

/-!
# Reserve-Coupled W1 Multi-Scale Loop (`OpenOntology.ScaleCondensationWitnesses`)

Split leaf for `OpenOntology.ScaleCondensation`: concrete `4 → 2 → 3` and `6 → 3 → 3` W1 loop.
-/

namespace OpenOntology.ScaleCondensation

open Becoming Generative OpenOntology

universe u v

/-! ### Concrete Reserve-Coupled W1 System & 2-Handoff Multi-Scale Loop (`4 → 2 → 3`, `6 → 3 → 3`) -/

/-- Four microscopic states `(relevantBit, nuisanceBit)`. -/
def dom4 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem mem_dom4 : ∀ x : Bool × Bool, x ∈ dom4
  | (false, false) => .head _
  | (false, true) => .tail _ (.head _)
  | (true, false) => .tail _ (.tail _ (.head _))
  | (true, true) => .tail _ (.tail _ (.tail _ (.head _)))

theorem dom4_distinct : Distinct dom4 :=
  ⟨fun h => by
      rcases ListTests.mem_cons_iff.mp h with h1 | h1
      · exact Bool.noConfusion (congrArg Prod.snd h1)
      · rcases ListTests.mem_cons_iff.mp h1 with h2 | h2
        · exact Bool.noConfusion (congrArg Prod.fst h2)
        · exact Bool.noConfusion (congrArg Prod.fst (ListTests.mem_singleton_iff.mp h2)),
   ⟨fun h => by
      rcases ListTests.mem_cons_iff.mp h with h1 | h1
      · exact Bool.noConfusion (congrArg Prod.fst h1)
      · exact Bool.noConfusion (congrArg Prod.fst (ListTests.mem_singleton_iff.mp h1)),
    ⟨fun h => Bool.noConfusion (congrArg Prod.snd (ListTests.mem_singleton_iff.mp h)),
     ⟨fun h => ListTests.not_mem_nil h, trivial⟩⟩⟩⟩

/-- Micro equivalence merging the nuisance second coordinate while preserving the relevant bit. -/
def eqLeft (x y : Bool × Bool) : Bool :=
  CoreHelpers.boolEq x.1 y.1

theorem eqLeft_equiv : BoolEquiv eqLeft where
  refl x := CoreHelpers.boolEq_refl x.1
  symm h := (CoreHelpers.boolEq_true_iff _ _).mpr ((CoreHelpers.boolEq_true_iff _ _).mp h).symm
  trans h1 h2 := (CoreHelpers.boolEq_true_iff _ _).mpr
    (((CoreHelpers.boolEq_true_iff _ _).mp h1).trans ((CoreHelpers.boolEq_true_iff _ _).mp h2))

/-- Micro dynamics: relevant bit toggles by `Bool.xor s a`, nuisance bit flips every step. -/
def coneNext (x : Bool × Bool) (a : Bool) : Bool × Bool :=
  (Bool.xor x.1 a, !x.2)

def coneActs : List Bool := [false, true]

def coneDebitNat (x : Bool × Bool) (a : Bool) : Nat :=
  if Bool.xor x.1 a then 6 else 1

def coneGuardB (_ : Bool × Bool) : Bool := true

theorem coneNext_congruent : MicroCongruent coneNext eqLeft := by
  intro x y hEq a
  have h1 : x.1 = y.1 := (CoreHelpers.boolEq_true_iff _ _).mp hEq
  unfold coneNext eqLeft
  rw [h1]
  exact CoreHelpers.boolEq_refl _

theorem coneNext_constant : MicroConstant (Assurance.ofMap coneNext) eqLeft := by
  intro s s' hEq a t hStep
  refine ⟨coneNext s' a, rfl, ?_⟩
  rw [hStep]
  exact coneNext_congruent s s' hEq a

/-- **Endogenous W1 Derivation (`w1_endogenous_derives_eqLeft`):**
Iterative behavioral congruence refinement (`behavRefineEq`) computes `eqLeft` AUTOMATICALLY at
`k = 0` and stabilizes at `k = 1` directly from `coneDebitNat` and `coneNext` (no hand-supplied
equivalence needed!). -/
theorem w1_endogenous_derives_eqLeft :
    (∀ x y : Bool × Bool, behavRefineEq coneActs coneGuardB coneDebitNat coneNext 0 x y = eqLeft x y) ∧
    (∀ x y : Bool × Bool, behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = eqLeft x y) ∧
    MicroCongruent coneNext (behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1) := by
  have h0 : ∀ x y : Bool × Bool,
      behavRefineEq coneActs coneGuardB coneDebitNat coneNext 0 x y = eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have h1 : ∀ x y : Bool × Bool,
      behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl
  have hCong : MicroCongruent coneNext (behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1) := by
    intro s t hEq a
    rw [h1] at hEq ⊢
    exact coneNext_congruent s t hEq a
  exact ⟨h0, h1, hCong⟩

/-- **Grammar Core Matches `MacroBlock` (`contextEq_core_matches_macroBlock`):**
On W1 under the fixed single-action step relation `w1StepRel x y := y = coneNext x false`
(matching the `Becoming.Grammar` bisimulation kernel `Becoming.«核»`'s single-relation signature;
multi-action congruence over all `coneActs = [false, true]` is verified in
`w1_endogenous_derives_eqLeft`), the carrier-unrestricted grammar bisimulation kernel
`Becoming.«核»` (from `contextEq_core_is_coarsest_lumpable_class`), the endogenously synthesized
`behavRefineEq ... 1`, `relOfBool eqLeft`, and `MacroBlock` equality `condense x = condense y`
coincide pointwise! -/
theorem contextEq_core_matches_macroBlock :
    let w1Live : Bool → (Bool × Bool) → Prop := fun a x => Bool.xor x.1 a = false
    let w1StepRel : (Bool × Bool) → (Bool × Bool) → Prop := fun x y => y = coneNext x false
    ∀ x y : Bool × Bool,
      (Becoming.«核» w1StepRel (ContextEq w1Live) x y ↔ relOfBool eqLeft x y) ∧
      (Becoming.«核» w1StepRel (ContextEq w1Live) x y ↔
        behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = true) ∧
      (Becoming.«核» w1StepRel (ContextEq w1Live) x y ↔
        condense dom4 eqLeft eqLeft_equiv mem_dom4 x =
          condense dom4 eqLeft eqLeft_equiv mem_dom4 y) := by
  dsimp only
  let w1Live : Bool → (Bool × Bool) → Prop := fun a x => Bool.xor x.1 a = false
  let w1StepRel : (Bool × Bool) → (Bool × Bool) → Prop := fun x y => y = coneNext x false
  have hFixed : «定后» w1StepRel := «定后之逐点».mpr fun _ _ _ h1 h2 => h1.trans h2.symm
  have hTotal : ∀ x, ∃ y, w1StepRel x y := fun x => ⟨coneNext x false, rfl⟩
  have hCore := contextEq_core_is_coarsest_lumpable_class w1Live w1StepRel hFixed hTotal
  have hCtxIff : ∀ x y : Bool × Bool, ContextEq w1Live x y ↔ relOfBool eqLeft x y := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    refine ⟨fun hC => ?_, fun hEq a => ?_⟩
    · have h0 := hC false
      cases x1 <;> cases y1
      · rfl
      · exact Bool.noConfusion (h0.mp rfl)
      · exact Bool.noConfusion (h0.mpr rfl)
      · rfl
    · have hFst : x1 = y1 := (CoreHelpers.boolEq_true_iff x1 y1).mp hEq
      change Bool.xor x1 a = false ↔ Bool.xor y1 a = false
      rw [hFst]
  have hAlike : «同行» w1StepRel (relOfBool eqLeft) :=
    «同行之逐点».mpr fun x x' hEq y y' hy hy' => by
      have h1 : y = coneNext x false := hy
      have h2 : y' = coneNext x' false := hy'
      rw [h1, h2]
      exact coneNext_congruent x x' hEq false
  have hLe : «则» (relOfBool eqLeft) («核» w1StepRel (ContextEq w1Live)) :=
    hCore.2 (relOfBool eqLeft) (boolEquiv_is_grammar_class eqLeft_equiv)
      (fun x y h => (hCtxIff x y).mpr h) hAlike
  intro x y
  have hCoreEq : «核» w1StepRel (ContextEq w1Live) x y ↔ relOfBool eqLeft x y :=
    ⟨fun hk => (hCtxIff x y).mp (hCore.1.2.1 x y hk), fun hr => hLe x y hr⟩
  have hBehav : relOfBool eqLeft x y ↔
      behavRefineEq coneActs coneGuardB coneDebitNat coneNext 1 x y = true := by
    rw [w1_endogenous_derives_eqLeft.2.1 x y]
    exact Iff.rfl
  exact ⟨hCoreEq,
    hCoreEq.trans hBehav,
    hCoreEq.trans (condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 x y).symm⟩

/-- The two emergent macro blocks of `MacroBlock dom4 eqLeft`. -/
def macroBlockFalse : MacroBlock dom4 eqLeft :=
  condense dom4 eqLeft eqLeft_equiv mem_dom4 (false, false)

def macroBlockTrue : MacroBlock dom4 eqLeft :=
  condense dom4 eqLeft eqLeft_equiv mem_dom4 (true, false)

theorem macroBlockFalse_ne_true : macroBlockFalse ≠ macroBlockTrue :=
  fun h => Bool.noConfusion (congrArg (fun b => b.rep.1) h)

/-- Exhaustive list of emergent macro blocks (`length = 2`). -/
def macroConeBlocks : List (MacroBlock dom4 eqLeft) :=
  [macroBlockFalse, macroBlockTrue]

/-- Reserve-updating step function for the scarce W1 regime (`renewal = 2`) with parameterized
interface draw `iDraw`. -/
def coneReserveStep (iDraw : Nat) (st : (Bool × Bool) × Nat) (a : Bool) : (Bool × Bool) × Nat :=
  (coneNext st.1 a, (st.2 + 2) - (coneDebitNat st.1 a + iDraw))

/-- Uncondensed 4-state micro stage under scarce W1 renewal `2` and full micro interface draw `4`:
`anchorGuard st := 1 ≤ st.2`, `localGuard st := 1 ≤ st.2`. Even on optimal action (`stepDraw = 1`),
`stepDraw + ifaceDraw = 5 > 2`, draining `(3 + 2) - 5 = 0 < 1` in 1 step! -/
def microConeStage : OntologyStage.{0} where
  State := (Bool × Bool) × Nat
  Act := Bool
  Obs := Bool × Bool
  Ctx := Bool
  proc := Assurance.ofMap (coneReserveStep 4)
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 4
  stepDraw st a := coneDebitNat st.1 a
  live a st := Bool.xor st.1.1 a = false
  anchor_implies_floor _ h := h

/-- **Uncondensed Micro Exhaustion (`microConeStage_exhausts_at_reserve_3`):**
Under `microConeStage` (`renewal = 2`, `ifaceDraw = 4`), EVERY micro state at reserve `3` crashes
to reserve `0 < 1` in 1 step under EVERY action `a : Bool` and EVERY policy `pol`, refuting
`Viability.Kernel`! -/
theorem microConeStage_exhausts_at_reserve_3 :
    (∀ x : Bool × Bool, ∀ a : Bool,
      (coneReserveStep 4 (x, 3) a).2 = 0 ∧
      ¬ microConeStage.anchorGuard (coneReserveStep 4 (x, 3) a)) ∧
    (∀ x : Bool × Bool,
      ¬ Viability.Kernel microConeStage.proc microConeStage.fullGuard (x, 3)) ∧
    (∀ (pol : (Bool × Bool) × Nat → Bool) (x : Bool × Bool),
      ¬ Viability.Kernel (detProcess (fun st => coneReserveStep 4 st (pol st)))
        microConeStage.fullGuard (x, 3)) := by
  have hDrop : ∀ x : Bool × Bool, ∀ a : Bool,
      (coneReserveStep 4 (x, 3) a).2 = 0 ∧
      ¬ microConeStage.anchorGuard (coneReserveStep 4 (x, 3) a) := by
    intro ⟨x1, x2⟩ a
    unfold coneReserveStep coneDebitNat microConeStage
    cases x1 <;> cases a <;> exact ⟨rfl, Nat.not_succ_le_zero 0⟩
  refine ⟨hDrop, fun x hK => ?_, fun pol x hK => ?_⟩
  · have hReach : Reach microConeStage.proc (x, 3) (coneReserveStep 4 (x, 3) false) :=
      Reach.of_step (a := false) rfl
    exact (hDrop x false).2 (hK _ hReach).1
  · have hReach : Reach (detProcess (fun st => coneReserveStep 4 st (pol st)))
        (x, 3) (coneReserveStep 4 (x, 3) (pol (x, 3))) :=
      Reach.of_step (a := ()) rfl
    exact (hDrop x (pol (x, 3))).2 (hK _ hReach).1

/-- Over-coarse 1-class blind stage under scarce W1 renewal `2` and `ifaceDraw = 0`:
`obs _ := ()` merges all 4 micro states, so EVERY obs-respecting (constant) policy crashes
some micro state at reserve `3` to `(3 + 2) - 6 = 0 < 1` in 1 step! -/
def overCoarseStage : OntologyStage.{0} where
  State := (Bool × Bool) × Nat
  Act := Bool
  Obs := Unit
  Ctx := Bool
  proc := Assurance.ofMap (coneReserveStep 0)
  obs _ := ()
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 0
  stepDraw st a := coneDebitNat st.1 a
  live a st := Bool.xor st.1.1 a = false
  anchor_implies_floor _ h := h

/-- **Over-Coarse Blindness Failure (`overCoarseStage_blind_policy_fails`):**
For EVERY obs-respecting policy `pol` on `overCoarseStage`, there exists `x ∈ dom4` whose
1-step successor drops from reserve `3` to `0 < 1`, failing `anchorGuard` and `Viability.Kernel`. -/
theorem overCoarseStage_blind_policy_fails
    (pol : overCoarseStage.State → Bool)
    (hResp : PolicyRespects (fun s t => overCoarseStage.obs s = overCoarseStage.obs t) pol) :
    ∃ x : Bool × Bool, x ∈ dom4 ∧
      (coneReserveStep 0 (x, 3) (pol (x, 3))).2 = 0 ∧
      ¬ overCoarseStage.anchorGuard (coneReserveStep 0 (x, 3) (pol (x, 3))) ∧
      ¬ Viability.Kernel (detProcess (fun st => coneReserveStep 0 st (pol st)))
        overCoarseStage.fullGuard (x, 3) := by
  let a0 := pol ((false, false), 3)
  cases ha : a0 with
  | false =>
    have hPol : pol ((true, false), 3) = false :=
      (hResp ((false, false), 3) ((true, false), 3) rfl).symm.trans ha
    refine ⟨(true, false), mem_dom4 (true, false), ?_, ?_, ?_⟩
    · rw [hPol]; rfl
    · rw [hPol]; exact Nat.not_succ_le_zero 0
    · intro hK
      have hReach : Reach (detProcess (fun st => coneReserveStep 0 st (pol st)))
          ((true, false), 3) (coneReserveStep 0 ((true, false), 3) (pol ((true, false), 3))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hReach).1
      rw [hPol] at hG
      exact Nat.not_succ_le_zero 0 hG
  | true =>
    have hPol : pol ((false, false), 3) = true := ha
    refine ⟨(false, false), mem_dom4 (false, false), ?_, ?_, ?_⟩
    · rw [hPol]; rfl
    · rw [hPol]; exact Nat.not_succ_le_zero 0
    · intro hK
      have hReach : Reach (detProcess (fun st => coneReserveStep 0 st (pol st)))
          ((false, false), 3) (coneReserveStep 0 ((false, false), 3) (pol ((false, false), 3))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hReach).1
      rw [hPol] at hG
      exact Nat.not_succ_le_zero 0 hG

/-- Reserve-updating macro step on `MacroBlock dom4 eqLeft × Nat` (`renewal = 2`, `ifaceDraw = 1`):
matching action `a = b.rep.1` incurs `stepDraw = 1, ifaceDraw = 1` so `res ↦ (res + 2) - 2 = res`;
mismatched action incurs `6 + 1 = 7`, crashing `(3 + 2) - 7 = 0 < 1`! -/
def macroConeStep (st : MacroBlock dom4 eqLeft × Nat) (a : Bool) : MacroBlock dom4 eqLeft × Nat :=
  (macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext st.1 a,
   (st.2 + 2) - (coneDebitNat st.1.rep a + 1))

/-- Emergent 2-block condensed macro stage under scarce W1 renewal `2` and `ifaceDraw = 1`,
with genuine reserve-coupled state `MacroBlock dom4 eqLeft × Nat`, non-trivial guards
`anchorGuard st := 1 ≤ st.2` and `localGuard st := 1 ≤ st.2`, and closed-loop `obs`-matching
controller (`a = st.1.rep.1`, reading `obs st = st.1`). -/
def macroConeStage : OntologyStage.{0} where
  State := MacroBlock dom4 eqLeft × Nat
  Act := Bool
  Obs := MacroBlock dom4 eqLeft
  Ctx := Bool
  proc := ⟨fun st a st' => a = st.1.rep.1 ∧ st' = macroConeStep st a⟩
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 1
  stepDraw st a := coneDebitNat st.1.rep a
  live a st := Bool.xor st.1.rep.1 a = false
  anchor_implies_floor _ h := h

/-- Constructive eternal viability kernel of `macroConeStage` derived via
`headroom_renewal_derives_certificate` at ANY reserve `3 ≤ st.2` (sharp tightness `1 + 1 + 1 = 3`)! -/
theorem macroConeStage_kernel_of_reserve (st : macroConeStage.State) (hRes : 3 ≤ st.2) :
    Viability.Kernel macroConeStage.proc macroConeStage.fullGuard st := by
  have hXorSelf : ∀ b : Bool, Bool.xor b b = false := fun b => by cases b <;> rfl
  have hDer := headroom_renewal_derives_certificate macroConeStage (fun _ _ => 2)
    (fun _ hFl => ⟨hFl, hFl⟩)
    (fun s a s' ⟨hAct, hStepEq⟩ => by
      have hDr1 : macroConeStage.stepDraw s a = 1 := by
        change (if Bool.xor s.1.rep.1 a then 6 else 1) = 1
        rw [hAct, hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, s'.1.rep.1, ?_, fun a₀ => ?_⟩
      · change macroConeStage.stepDraw s a + 1 ≤ 2
        rw [hDr1]
        exact Nat.le_refl 2
      · change s'.2 = (s.2 + 2) - (macroConeStage.stepDraw s a + 1)
        rw [hStepEq]
        rfl
      · change (if Bool.xor s'.1.rep.1 s'.1.rep.1 then 6 else 1) ≤ macroConeStage.stepDraw s a
        rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht), hDr1]
        exact Nat.le_refl 1
      · rw [hDr1]
        change 1 ≤ if Bool.xor s.1.rep.1 a₀ then 6 else 1
        cases Bool.xor s.1.rep.1 a₀ with
        | false => exact Nat.le_refl 1
        | true => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) )
  refine hDer.2 st ⟨st.1.rep.1, ?_⟩
  change 1 + (if Bool.xor st.1.rep.1 st.1.rep.1 then 6 else 1) + 1 ≤ st.2
  rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
  exact hRes

/-- Reserve-preserving condensation projection from W1's micro state `(x, r)` to the emergent
macro state `(condense x, r)` on `macroConeStage`. -/
def condensePair (st : (Bool × Bool) × Nat) : MacroBlock dom4 eqLeft × Nat :=
  (condense dom4 eqLeft eqLeft_equiv mem_dom4 st.1, st.2)

/-- W1 micro closed-loop process operating at condensed interface draw (`ifaceDraw = 1`,
`renewal = 2`) under the condensed `obs`-respecting action rule `a = st.1.1`. -/
def microConeCondensedProc : Process ((Bool × Bool) × Nat) Bool where
  step st a st' := a = st.1.1 ∧ st' = coneReserveStep 1 st a

/-- **Concrete Reserve-Coupled Micro-to-Macro Commutation (`w1_micro_closedLoop_commutes_with_macroConeStage`):**
`condensePair` commutes step-for-step between W1's reserve-coupled closed-loop micro dynamics
`microConeCondensedProc` (`ifaceDraw = 1`, `renewal = 2`) and `macroConeStage.proc`, with exact
forward projection and backward step lifting. -/
theorem w1_micro_closedLoop_commutes_with_macroConeStage :
    (∀ (st : (Bool × Bool) × Nat) (a : Bool),
      condensePair (coneReserveStep 1 st a) = macroConeStep (condensePair st) a) ∧
    (∀ (st : (Bool × Bool) × Nat) (a : Bool) (st' : (Bool × Bool) × Nat),
      microConeCondensedProc.step st a st' →
      macroConeStage.proc.step (condensePair st) a (condensePair st')) ∧
    (∀ (st : (Bool × Bool) × Nat) (a : Bool) (b' : macroConeStage.State),
      macroConeStage.proc.step (condensePair st) a b' →
      ∃ st' : (Bool × Bool) × Nat,
        microConeCondensedProc.step st a st' ∧ condensePair st' = b') := by
  have hRepFst : ∀ x : Bool × Bool,
      (condense dom4 eqLeft eqLeft_equiv mem_dom4 x).rep.1 = x.1 := fun x =>
    ((CoreHelpers.boolEq_true_iff _ _).mp (condense_rep_equiv dom4 eqLeft eqLeft_equiv mem_dom4 x)).symm
  have hDebitEq : ∀ (x : Bool × Bool) (a : Bool),
      coneDebitNat (condense dom4 eqLeft eqLeft_equiv mem_dom4 x).rep a = coneDebitNat x a := by
    intro x a
    unfold coneDebitNat
    rw [hRepFst x]
  have hCommNext : ∀ (x : Bool × Bool) (a : Bool),
      condense dom4 eqLeft eqLeft_equiv mem_dom4 (coneNext x a) =
        macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext
          (condense dom4 eqLeft eqLeft_equiv mem_dom4 x) a :=
    (condense_commutes_macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext coneNext_congruent).1
  have hMapComm : ∀ (st : (Bool × Bool) × Nat) (a : Bool),
      condensePair (coneReserveStep 1 st a) = macroConeStep (condensePair st) a := by
    intro ⟨x, r⟩ a
    unfold condensePair coneReserveStep macroConeStep
    dsimp only
    rw [hCommNext x a, hDebitEq x a]
  refine ⟨hMapComm, ?_, ?_⟩
  · intro st a st' ⟨hAct, hStepEq⟩
    refine ⟨hAct.trans (hRepFst st.1).symm, ?_⟩
    rw [hStepEq, hMapComm st a]
  · intro st a b' ⟨hAct, hStepEq⟩
    refine ⟨coneReserveStep 1 st a, ⟨hAct.trans (hRepFst st.1), rfl⟩, ?_⟩
    rw [hMapComm st a, hStepEq]

/-- **Concrete Reserve-Coupled Condensation Kernel Lift (`w1_macro_kernel_lifts_to_micro_closedLoop`):**
Applies the condensation-kernel equivalence concretely to W1's reserve-coupled micro dynamics:
1. For EVERY `(x, r)`, `macroConeStage`'s eternal `Viability.Kernel` at `(condense x, r)` holds
   iff `microConeCondensedProc`'s eternal `Viability.Kernel` holds at `(x, r)`,
2. For EVERY `x ∈ dom4` and `3 ≤ r`, eternal micro `Viability.Kernel` lifts directly from
   `macroConeStage_kernel_of_reserve` (in particular at the sharp boundary `r = 3`). -/
theorem w1_macro_kernel_lifts_to_micro_closedLoop :
    (∀ (x : Bool × Bool) (r : Nat),
      Viability.Kernel macroConeStage.proc macroConeStage.fullGuard
        (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, r) ↔
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, r)) ∧
    (∀ (x : Bool × Bool) (r : Nat), x ∈ dom4 → 3 ≤ r →
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, r)) ∧
    (∀ (x : Bool × Bool), x ∈ dom4 →
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, 3)) := by
  have hTraceFwd : ∀ {st st' : (Bool × Bool) × Nat} {w : List Bool},
      Trace microConeCondensedProc st w st' →
      Trace macroConeStage.proc (condensePair st) w (condensePair st') := by
    intro st st' w hTr
    induction hTr with
    | nil _ => exact .nil _
    | cons hStep _ ih =>
      exact .cons (w1_micro_closedLoop_commutes_with_macroConeStage.2.1 _ _ _ hStep) ih
  have hTraceLift : ∀ {b b' : macroConeStage.State} {w : List Bool},
      Trace macroConeStage.proc b w b' →
      ∀ st : (Bool × Bool) × Nat, condensePair st = b →
      ∃ st' : (Bool × Bool) × Nat,
        Trace microConeCondensedProc st w st' ∧ condensePair st' = b' := by
    intro b b' w hTr
    induction hTr with
    | nil _ =>
      intro st hEq
      exact ⟨st, .nil _, hEq⟩
    | cons hStep _ ih =>
      intro st hEq
      have hStep' : macroConeStage.proc.step (condensePair st) _ _ := hEq.symm ▸ hStep
      obtain ⟨stMid, hMicroStep, hMidEq⟩ :=
        w1_micro_closedLoop_commutes_with_macroConeStage.2.2 st _ _ hStep'
      obtain ⟨st', hRest, hEndEq⟩ := ih stMid hMidEq
      exact ⟨st', .cons hMicroStep hRest, hEndEq⟩
  have hIff : ∀ (x : Bool × Bool) (r : Nat),
      Viability.Kernel macroConeStage.proc macroConeStage.fullGuard
        (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, r) ↔
      Viability.Kernel microConeCondensedProc (fun st => 1 ≤ st.2 ∧ 1 ≤ st.2) (x, r) := by
    intro x r
    constructor
    · intro hMac st' ⟨w, hTr⟩
      exact hMac (condensePair st') ⟨w, hTraceFwd hTr⟩
    · intro hMic b' ⟨w, hTr⟩
      obtain ⟨st', hTr', hEq⟩ := hTraceLift hTr (x, r) rfl
      have hG : 1 ≤ st'.2 ∧ 1 ≤ st'.2 := hMic st' ⟨w, hTr'⟩
      have hResEq : b'.2 = st'.2 := (congrArg Prod.snd hEq).symm
      change 1 ≤ b'.2 ∧ 1 ≤ b'.2
      rw [hResEq]
      exact hG
  refine ⟨hIff, ?_, ?_⟩
  · intro x r _ hRes
    exact (hIff x r).mp (macroConeStage_kernel_of_reserve
      (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, r) hRes)
  · intro x _
    exact (hIff x 3).mp (macroConeStage_kernel_of_reserve
      (condense dom4 eqLeft eqLeft_equiv mem_dom4 x, 3) (Nat.le_refl 3))

/-- Initial rich-regime 4-state micro stage (`renewal = 5`, `ifaceDraw = 4`, reserve-coupled
`State := (Bool × Bool) × Nat`, `anchorGuard st := 1 ≤ st.2`) serving as the certified viable
origin of the 2-handoff multi-scale loop `6 → 3 → 3` (`4 → 2 → 3` states) before switching into
the scarce `renewal = 2` regime via condensation (`switchDraw = 3`). -/
def microRichStep (st : (Bool × Bool) × Nat) (a : Bool) : (Bool × Bool) × Nat :=
  (coneNext st.1 a, (st.2 + 5) - (coneDebitNat st.1 a + 4))

def microRichStage : OntologyStage.{0} where
  State := (Bool × Bool) × Nat
  Act := Bool
  Obs := Bool × Bool
  Ctx := Bool
  proc := ⟨fun st a st' => a = st.1.1 ∧ st' = microRichStep st a⟩
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 4
  stepDraw st a := coneDebitNat st.1 a
  live a st := Bool.xor st.1.1 a = false
  anchor_implies_floor _ h := h

theorem microRichStage_kernel (x : Bool × Bool) :
    Viability.Kernel microRichStage.proc microRichStage.fullGuard (x, 6) := by
  have hXorSelf : ∀ b : Bool, Bool.xor b b = false := fun b => by cases b <;> rfl
  have hDer := headroom_renewal_derives_certificate microRichStage (fun _ _ => 5)
    (fun _ hFl => ⟨hFl, hFl⟩)
    (fun s a s' ⟨hAct, hStepEq⟩ => by
      have hDr1 : microRichStage.stepDraw s a = 1 := by
        change (if Bool.xor s.1.1 a then 6 else 1) = 1
        rw [hAct, hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
      refine ⟨Nat.le_refl 1, Nat.le_refl 4, ?_, ?_, s'.1.1, ?_, fun a₀ => ?_⟩
      · change microRichStage.stepDraw s a + 4 ≤ 5
        rw [hDr1]
        exact Nat.le_refl 5
      · change s'.2 = (s.2 + 5) - (microRichStage.stepDraw s a + 4)
        rw [hStepEq]
        rfl
      · change (if Bool.xor s'.1.1 s'.1.1 then 6 else 1) ≤ microRichStage.stepDraw s a
        rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht), hDr1]
        exact Nat.le_refl 1
      · rw [hDr1]
        change 1 ≤ if Bool.xor s.1.1 a₀ then 6 else 1
        cases Bool.xor s.1.1 a₀ with
        | false => exact Nat.le_refl 1
        | true => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) )
  refine hDer.2 (x, 6) ⟨x.1, ?_⟩
  change 1 + (if Bool.xor x.1 x.1 then 6 else 1) + 4 ≤ 6
  rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
  exact Nat.le_refl 6

/-- Matching action selector on the 3-state next-scale macro stage. -/
def nextScaleAct : Sum (MacroBlock dom4 eqLeft) Unit → Bool
  | .inl b => b.rep.1
  | .inr () => true

/-- Reserve-updating step function for `nextScaleMacroStage` (`renewal = 2`, `ifaceDraw = 1`). -/
def nextScaleStep (st : Sum (MacroBlock dom4 eqLeft) Unit × Nat) (a : Bool) :
    Sum (MacroBlock dom4 eqLeft) Unit × Nat :=
  match st.1 with
  | .inl b =>
    (.inl (macroNext dom4 eqLeft eqLeft_equiv mem_dom4 coneNext b a),
     (st.2 + 2) - (coneDebitNat b.rep a + 1))
  | .inr () =>
    (.inr (), (st.2 + 2) - ((if a then 1 else 6) + 1))

/-- Next-scale encounter stage adjoining a genuinely new third state `.inr ()` onto the emergent
`MacroBlock dom4 eqLeft` carrier (`2 → 3`) with genuine reserve-coupled state and non-trivial
`anchorGuard st := 1 ≤ st.2` / `localGuard st := 1 ≤ st.2`. -/
def nextScaleMacroStage : OntologyStage.{0} where
  State := Sum (MacroBlock dom4 eqLeft) Unit × Nat
  Act := Bool
  Obs := Sum (MacroBlock dom4 eqLeft) Unit
  Ctx := Option Bool
  proc := ⟨fun st a st' => a = nextScaleAct st.1 ∧ st' = nextScaleStep st a⟩
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 1
  stepDraw st a :=
    match st.1 with
    | .inl b => coneDebitNat b.rep a
    | .inr () => if a then 1 else 6
  live
    | some c, (.inl b, _) => Bool.xor b.rep.1 c = false
    | some c, (.inr (), _) => Bool.xor macroBlockFalse.rep.1 c = false
    | none, (.inl _, _) => False
    | none, (.inr (), _) => True
  anchor_implies_floor _ h := h

/-- Exhaustive list of next-scale configurations (`length = 3`). -/
def nextScaleStates : List (Sum (MacroBlock dom4 eqLeft) Unit) :=
  [.inl macroBlockFalse, .inl macroBlockTrue, .inr ()]

theorem nextScaleMacroStage_kernel_of_reserve (st : nextScaleMacroStage.State) (hRes : 3 ≤ st.2) :
    Viability.Kernel nextScaleMacroStage.proc nextScaleMacroStage.fullGuard st := by
  have hXorSelf : ∀ b : Bool, Bool.xor b b = false := fun b => by cases b <;> rfl
  have hActDraw : ∀ x : Sum (MacroBlock dom4 eqLeft) Unit, ∀ r : Nat,
      nextScaleMacroStage.stepDraw (x, r) (nextScaleAct x) = 1 := by
    intro x r
    cases x with
    | inl b =>
      change (if Bool.xor b.rep.1 b.rep.1 then 6 else 1) = 1
      rw [hXorSelf, if_neg (fun ht => Bool.noConfusion ht)]
    | inr u =>
      cases u
      rfl
  have hMinDraw : ∀ x : Sum (MacroBlock dom4 eqLeft) Unit, ∀ r : Nat, ∀ a : Bool,
      1 ≤ nextScaleMacroStage.stepDraw (x, r) a := by
    intro x r a
    cases x with
    | inl b =>
      change 1 ≤ if Bool.xor b.rep.1 a then 6 else 1
      cases Bool.xor b.rep.1 a with
      | false => exact Nat.le_refl 1
      | true => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))))
    | inr u =>
      cases u
      cases a with
      | true => exact Nat.le_refl 1
      | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))))
  have hDer := headroom_renewal_derives_certificate nextScaleMacroStage (fun _ _ => 2)
    (fun _ hFl => ⟨hFl, hFl⟩)
    (fun ⟨sx, sr⟩ a ⟨s'x, s'r⟩ ⟨hAct, hStepEq⟩ => by
      have hDr1 : nextScaleMacroStage.stepDraw (sx, sr) a = 1 := by
        rw [hAct]
        exact hActDraw sx sr
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, nextScaleAct s'x, ?_, fun a₀ => ?_⟩
      · change nextScaleMacroStage.stepDraw (sx, sr) a + 1 ≤ 2
        rw [hDr1]
        exact Nat.le_refl 2
      · change s'r = (sr + 2) - (nextScaleMacroStage.stepDraw (sx, sr) a + 1)
        have hSnd : s'r = (nextScaleStep (sx, sr) a).2 := congrArg Prod.snd hStepEq
        rw [hSnd]
        cases sx with
        | inl b => rfl
        | inr u => cases u; rfl
      · rw [hActDraw s'x s'r, hDr1]
        exact Nat.le_refl 1
      · rw [hDr1]
        exact hMinDraw sx sr a₀)
  rcases st with ⟨stx, str⟩
  refine hDer.2 (stx, str) ⟨nextScaleAct stx, ?_⟩
  change 1 + nextScaleMacroStage.stepDraw (stx, str) (nextScaleAct stx) + 1 ≤ str
  rw [hActDraw stx str]
  exact hRes

/-- Refining extension from the 2-state condensed macro stage to the 3-state next-scale stage. -/
def macroToNextRefining : RefiningExtension macroConeStage nextScaleMacroStage where
  pullback :=
    { projState := fun st =>
        match st.1 with
        | .inl b => (b, st.2)
        | .inr () => (macroBlockFalse, st.2)
      anchor_guard := fun st h => by cases st.1 <;> exact h
      anchor_floor := fun st => by cases st.1 <;> exact Nat.le_refl 1 }
  obs_refines s₂ t₂ h := by
    have hEq : s₂.1 = t₂.1 := h
    dsimp only [macroConeStage]
    cases h1 : s₂.1 with
    | inl b =>
      rw [h1] at hEq
      rw [← hEq]
    | inr u =>
      cases u
      rw [h1] at hEq
      rw [← hEq]
  embedCtx := Option.some
  ctx_faithful c st := by
    rcases st with ⟨x, _⟩
    cases x with
    | inl _ => exact Iff.rfl
    | inr u => cases u; exact Iff.rfl

/-- Admissible condensation handoff from `microRichStage` at `((false, true), 6)` into
`macroConeStage` at `(macroBlockFalse, 3)` incurring `switchDraw = 3`, with exact `proj_source`
and constructive headroom-derived kernel. -/
def richToMacroHandoff :
    AdmissibleHandoff microRichStage macroConeStage ((false, true), 6) (macroBlockFalse, 3) 3 where
  pullback :=
    { projState := fun st => (sectionAt dom4 eqLeft (false, true) st.1, st.2 + 3)
      anchor_guard := fun _ h => Nat.le_trans h (Nat.le_add_right _ 3)
      anchor_floor := fun _ => Nat.le_refl 1 }
  proj_source := rfl
  afford_switch := Nat.le_succ_of_le (Nat.le_succ 4)
  reserve_after_switch := Nat.le_refl 6
  headroom_cone := ⟨false, Nat.le_refl 3⟩
  target_cert := Viability.kernel_iff_certificate.mp
    (macroConeStage_kernel_of_reserve (macroBlockFalse, 3) (Nat.le_refl 3))

/-- Admissible next-scale handoff from `macroConeStage` at `(macroBlockFalse, 3)` into
`nextScaleMacroStage` at `(.inr (), 3)` (`switchDraw = 0`, exact `proj_source`). -/
def macroToNextHandoff :
    AdmissibleHandoff macroConeStage nextScaleMacroStage (macroBlockFalse, 3) (.inr (), 3) 0 where
  pullback := macroToNextRefining.pullback
  proj_source := rfl
  afford_switch := Nat.le_succ_of_le (Nat.le_succ 1)
  reserve_after_switch := Nat.le_refl 3
  headroom_cone := ⟨true, Nat.le_refl 3⟩
  target_cert := Viability.kernel_iff_certificate.mp
    (nextScaleMacroStage_kernel_of_reserve (.inr (), 3) (Nat.le_refl 3))

/-- Concrete 2-handoff reserve-coupled open chain (`6 → 3 → 3`, `4 → 2 → 3`):
`microRichStage` at `((false, true), 6)` → `macroConeStage` at `(macroBlockFalse, 3)` →
`nextScaleMacroStage` at `(.inr (), 3)`. -/
def microToNextScaleChain :
    OpenChain microRichStage ((false, true), 6) nextScaleMacroStage (.inr (), 3) :=
  OpenChain.handoff
    (OpenChain.handoff (OpenChain.nil (microRichStage_kernel (false, true))) richToMacroHandoff)
    macroToNextHandoff

/-- **Concrete Reserve-Coupled Multi-Scale Loop (`micro_condensation_then_macro_extension_chain`):**
Demonstrates strict micro-to-macro compression (`2 < 4`), real reserve switchover (`6 → 3 → 3`)
with non-trivial floor guards (`1 ≤ reserve`), eternal `Viability.Kernel` on both `macroConeStage`
and `nextScaleMacroStage`, strict next-scale expansion (`2 < 3`), non-sealing extension, and
composed anchor pullback all the way back to `microRichStage.anchorGuard` at `((false, true), 6)`. -/
theorem micro_condensation_then_macro_extension_chain :
    Viability.Kernel nextScaleMacroStage.proc nextScaleMacroStage.fullGuard (.inr (), 3) ∧
    Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockFalse, 3) ∧
    macroBlockCount dom4 eqLeft < dom4.length ∧
    macroBlockCount dom4 eqLeft = 2 ∧
    dom4.length = 4 ∧
    macroConeBlocks.length < nextScaleStates.length ∧
    macroConeBlocks.length = 2 ∧
    nextScaleStates.length = 3 ∧
    ¬ SealingConstraint macroToNextRefining ∧
    microRichStage.anchorGuard (microToNextScaleChain.pullback.projState (.inr (), 3)) ∧
    microRichStage.floor (microToNextScaleChain.pullback.projState (.inr (), 3)) ≤
      nextScaleMacroStage.reserve (.inr (), 3) ∧
    microToNextScaleChain.pullback.projState (.inr (), 3) = ((false, true), 6) := by
  have hPres := openChain_preserves_anchor_and_kernel microToNextScaleChain
  have hAt := hPres.2 (.inr (), 3) (Reach.refl _ _)
  have hMacKern : Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockFalse, 3) :=
    macroConeStage_kernel_of_reserve (macroBlockFalse, 3) (Nat.le_refl 3)
  have hComp : macroBlockCount dom4 eqLeft < dom4.length :=
    macroBlockCount_lt_of_merged eqLeft_equiv dom4_distinct
      (mem_dom4 (false, false)) (mem_dom4 (false, true))
      (fun h => Bool.noConfusion (congrArg Prod.snd h)) rfl
  have hNotSeal : ¬ SealingConstraint macroToNextRefining := fun hSeal =>
    nomatch (hSeal (.inl macroBlockFalse, 3) (.inr (), 3) rfl)
  exact ⟨hPres.1, hMacKern, hComp, rfl, rfl, Nat.lt_succ_self 2, rfl, rfl,
    hNotSeal, hAt.2.1, hAt.2.2.2, rfl⟩


end OpenOntology.ScaleCondensation
