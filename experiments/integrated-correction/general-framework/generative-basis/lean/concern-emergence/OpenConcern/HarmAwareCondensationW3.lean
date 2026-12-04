import OpenConcern.HarmAwareCondensationTheory

/-!
# Harm-Aware Condensation W3 All-15-Partition Cone (`OpenConcern.HarmAwareCondensationW3`)

Split leaf for `OpenConcern.HarmAwareCondensation`: Part 3 W3 uniqueness.
-/

namespace OpenConcern.HarmAwareCondensation

open Becoming Generative OpenOntology OpenOntology.ScaleCondensation OpenConcern

universe u v

/-! ## Part 3: Witness W3 Reserve-Coupled Multi-Scale Concern Cone & All-15-Partition Uniqueness -/

def w3JointDebit (x : Bool × Bool) (a : W3Act) : Becoming.EndogenousHeadroomDP.ExtNat :=
  .fin (w3JointDebitNat x a)

/-- Explicit monotone care-interface upkeep schedule scaling with partition cardinality:
`0` for `1` class, `1` for `2` classes, `2` for `3` classes, `7` for `≥ 4` classes. -/
def w3CareIface (O : GenerativeViability.Partition (Bool × Bool)) : Nat :=
  let k := GenerativeViability.classCount dom4 O
  if Nat.ble k 1 then 0 else if Nat.ble k 2 then 1 else if Nat.ble k 3 then 2 else 7

theorem w3CareIface_mono :
    ∀ O₁ O₂ : GenerativeViability.Partition (Bool × Bool),
      GenerativeViability.classCount dom4 O₁ ≤ GenerativeViability.classCount dom4 O₂ →
      w3CareIface O₁ ≤ w3CareIface O₂ := by
  intro O₁ O₂ hLe
  unfold w3CareIface
  dsimp only
  cases h1a : Nat.ble (GenerativeViability.classCount dom4 O₁) 1 with
  | true => exact Nat.zero_le _
  | false =>
    cases h1b : Nat.ble (GenerativeViability.classCount dom4 O₂) 1 with
    | true =>
      exact absurd (Nat.le_trans hLe ((CoreHelpers.natBle_true_iff _ _).mp h1b))
        (Nat.not_le_of_lt ((CoreHelpers.natBle_false_iff _ _).mp h1a))
    | false =>
      cases h2a : Nat.ble (GenerativeViability.classCount dom4 O₁) 2 with
      | true =>
        cases Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true => exact Nat.le_refl 1
        | false =>
          cases Nat.ble (GenerativeViability.classCount dom4 O₂) 3 with
          | true => exact Nat.le_succ 1
          | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))))
      | false =>
        cases h2b : Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true =>
          exact absurd (Nat.le_trans hLe ((CoreHelpers.natBle_true_iff _ _).mp h2b))
            (Nat.not_le_of_lt ((CoreHelpers.natBle_false_iff _ _).mp h2a))
        | false =>
          cases h3a : Nat.ble (GenerativeViability.classCount dom4 O₁) 3 with
          | true =>
            cases Nat.ble (GenerativeViability.classCount dom4 O₂) 3 with
            | true => exact Nat.le_refl 2
            | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2))))
          | false =>
            cases h3b : Nat.ble (GenerativeViability.classCount dom4 O₂) 3 with
            | true =>
              exact absurd (Nat.le_trans hLe ((CoreHelpers.natBle_true_iff _ _).mp h3b))
                (Nat.not_le_of_lt ((CoreHelpers.natBle_false_iff _ _).mp h3a))
            | false => exact Nat.le_refl 7

def w3OOver : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun _ => 0, 1⟩

def w3ODynOnly : GenerativeViability.Partition (Bool × Bool) :=
  endogenousPartition dom4 eqLeft

def w3OHarmCond : GenerativeViability.Partition (Bool × Bool) :=
  endogenousPartition dom4 w3HarmEq

def w3OMicro : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun x => (if x.1 then 2 else 0) + (if x.2 then 1 else 0), 4⟩

/-- **All-15-Partition Uniqueness for Harm-Aware Condensation (`concern_unique_viable_partition_of_dom4`):**
Under the stated monotone care-interface upkeep schedule `w3CareIface` (`0 / 1 / 2 / 7`), quantifying
over ALL partitions `O : GenerativeViability.Partition (Bool × Bool)` (all 15 set partitions of
`dom4`), `O` fits inside the sharp `floor = 1, R_max = 5` concern cone ONLY IF `classCount dom4 O = 3`
AND `O.obs` induces the EXACT 3-block harm-aware equivalence `w3HarmEq`
(`{(F,F)}, {(F,T)}, {(T,F),(T,T)}`). -/
theorem concern_unique_viable_partition_of_dom4
    (O : GenerativeViability.Partition (Bool × Bool))
    (hViab : ∀ x, x ∈ dom4 →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)))
        (.fin 5)) :
    GenerativeViability.classCount dom4 O = 3 ∧
    (∀ x y, x ∈ dom4 → y ∈ dom4 → (O.obs x = O.obs y ↔ w3HarmEq x y = true)) := by
  have hRefutePair : ∀ x y : Bool × Bool, O.obs x = O.obs y →
      (∀ a : W3Act, w3JointDebit x a = .fin 9 ∨ w3JointDebit y a = .fin 9) → False := by
    intro x y hObs hHit9
    have hBnd := hViab x (mem_dom4 x)
    have hMemX : x ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
      GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 x, rfl⟩
    have hMemY : y ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
      GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 y, hObs.symm⟩
    have hActGe : ∀ a : W3Act, Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber dom4 O (O.obs x))
          (fun z => w3JointDebit z a)) := by
      intro a
      cases hHit9 a with
      | inl hx9 =>
        exact hx9 ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
          (f := fun z => w3JointDebit z a) hMemX
      | inr hy9 =>
        exact hy9 ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
          (f := fun z => w3JointDebit z a) hMemY
    have hHead9 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (GenerativeViability.fiberHeadroom dom4 w3Acts w3JointDebit O (O.obs x)) := by
      rw [GenerativeViability.fiberHeadroom_eq_foldExtMin]
      change Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (Becoming.EndogenousHeadroomDP.extMin
          (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => w3JointDebit z .actA))
          (Becoming.EndogenousHeadroomDP.extMin
            (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => w3JointDebit z .actB))
            (Becoming.EndogenousHeadroomDP.extMin
              (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => w3JointDebit z .actC)) .inf)))
      exact extLe_extMin_of_both (hActGe .actA)
        (extLe_extMin_of_both (hActGe .actB) (extLe_extMin_of_both (hActGe .actC) rfl))
    have hTot9 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 9)
        (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs x)) :=
      Becoming.EndogenousHeadroomDP.extLe_trans hHead9 (GenerativeViability.extLe_add_right _ _)
    have hTen : Becoming.EndogenousHeadroomDP.ExtLe (.fin 10) (.fin 5) :=
      Becoming.EndogenousHeadroomDP.extLe_trans
        (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hTot9)
        hBnd
    exact Bool.noConfusion hTen
  have hOnlyHarm : ∀ x y : Bool × Bool, O.obs x = O.obs y → w3HarmEq x y = true := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ hObs
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2
    · rfl
    · exfalso; exact hRefutePair (false, false) (false, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, false) (true, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, false) (true, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, true) (false, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · rfl
    · exfalso; exact hRefutePair (false, true) (true, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (false, true) (true, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (true, false) (false, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (true, false) (false, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · rfl
    · rfl
    · exfalso; exact hRefutePair (true, true) (false, false) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · exfalso; exact hRefutePair (true, true) (false, true) hObs (fun a => by cases a <;> first | exact .inl rfl | exact .inr rfl)
    · rfl
    · rfl
  have hCountLe3 : GenerativeViability.classCount dom4 O ≤ 3 := by
    cases hBle3 : Nat.ble (GenerativeViability.classCount dom4 O) 3 with
    | true => exact (CoreHelpers.natBle_true_iff _ _).mp hBle3
    | false =>
      exfalso
      have hGt3 : 3 < GenerativeViability.classCount dom4 O :=
        (CoreHelpers.natBle_false_iff _ _).mp hBle3
      have hBle2 : Nat.ble (GenerativeViability.classCount dom4 O) 2 = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self 2) hGt3)
      have hBle1 : Nat.ble (GenerativeViability.classCount dom4 O) 1 = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr
          (Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_succ 1)) hGt3)
      have hIf7 : w3CareIface O = 7 := by
        unfold w3CareIface
        dsimp only
        rw [hBle1, if_neg (fun ht => Bool.noConfusion ht),
            hBle2, if_neg (fun ht => Bool.noConfusion ht),
            hBle3, if_neg (fun ht => Bool.noConfusion ht)]
      have hBnd := hViab (false, false) (mem_dom4 (false, false))
      have hGe7 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 7)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface O (O.obs (false, false))) := by
        unfold GenerativeViability.totalBurden
        rw [hIf7]
        have h0 := GenerativeViability.extLe_fin_zero
          (GenerativeViability.fiberHeadroom dom4 w3Acts w3JointDebit O (O.obs (false, false)))
        exact GenerativeViability.extAdd_mono h0 (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 7))
      have hEight : Becoming.EndogenousHeadroomDP.ExtLe (.fin 8) (.fin 5) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hGe7)
          hBnd
      exact Bool.noConfusion hEight
  let c00 := O.obs (false, false)
  let c01 := O.obs (false, true)
  let c10 := O.obs (true, false)
  let c11 := O.obs (true, true)
  have hNe0001 : Nat.beq c00 c01 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, false) (false, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0010 : Nat.beq c00 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, false) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0011 : Nat.beq c00 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, false) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0110 : Nat.beq c01 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, true) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0111 : Nat.beq c01 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hOnlyHarm (false, true) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hMem00 : GenerativeViability.memNat c00 [c01, c10, c11] = false := by
    change (Nat.beq c00 c01 || (Nat.beq c00 c10 || (Nat.beq c00 c11 || false))) = false
    rw [hNe0001, hNe0010, hNe0011]; rfl
  have hMem01 : GenerativeViability.memNat c01 [c10, c11] = false := by
    change (Nat.beq c01 c10 || (Nat.beq c01 c11 || false)) = false
    rw [hNe0110, hNe0111]; rfl
  have hMem10 : GenerativeViability.memNat c10 [c11] = Nat.beq c10 c11 := by
    change (Nat.beq c10 c11 || false) = Nat.beq c10 c11
    cases Nat.beq c10 c11 <;> rfl
  have hCountEq : GenerativeViability.classCount dom4 O =
      3 + (if Nat.beq c10 c11 then 0 else 1) := by
    change (if GenerativeViability.memNat c00 [c01, c10, c11] then
        GenerativeViability.dedupNat [c01, c10, c11]
      else c00 :: GenerativeViability.dedupNat [c01, c10, c11]).length = _
    rw [hMem00]
    change (c00 :: (if GenerativeViability.memNat c01 [c10, c11] then
        GenerativeViability.dedupNat [c10, c11]
      else c01 :: GenerativeViability.dedupNat [c10, c11])).length = _
    rw [hMem01]
    change (c00 :: c01 :: (if GenerativeViability.memNat c10 [c11] then [c11] else c10 :: [c11])).length = _
    rw [hMem10]
    cases Nat.beq c10 c11 <;> rfl
  cases h1011 : Nat.beq c10 c11 with
  | false =>
    exfalso
    rw [h1011] at hCountEq
    rw [hCountEq] at hCountLe3
    exact Nat.not_succ_le_self 3 hCountLe3
  | true =>
    have hEq1 : c10 = c11 := CoreHelpers.natBeq_true_iff.mp h1011
    rw [h1011] at hCountEq
    refine ⟨hCountEq, fun x y _ _ => ⟨hOnlyHarm x y, fun hHEq => ?_⟩⟩
    cases x with
    | mk x1 x2 =>
      cases y with
      | mk y1 y2 =>
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2
        · rfl
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · rfl
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · rfl
        · exact hEq1
        · exact Bool.noConfusion hHEq
        · exact Bool.noConfusion hHEq
        · exact hEq1.symm
        · rfl

/-- The three emergent harm-aware macro blocks of `MacroBlock dom4 w3HarmEq`. -/
def w3BlockFF : MacroBlock dom4 w3HarmEq :=
  condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (false, false)

def w3BlockFT : MacroBlock dom4 w3HarmEq :=
  condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (false, true)

def w3BlockT : MacroBlock dom4 w3HarmEq :=
  condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (true, false)

def w3HarmBlocks : List (MacroBlock dom4 w3HarmEq) :=
  [w3BlockFF, w3BlockFT, w3BlockT]

/-- Optimal `w3HarmEq`-respecting action selector (`(F,F) ↦ .actA`, `(F,T) ↦ .actC`, `(T,*) ↦ .actB`). -/
def w3OptAct (x : Bool × Bool) : W3Act := w2HarmPol x

/-- Reserve-updating coupled step on `(x, (rJoint, rMin))` (`renewalJoint = 4`, `renewalMin = 1`)
parameterized by care-interface draw `iDraw`. -/
def w3PairStep (iDraw : Nat) (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) :
    (Bool × Bool) × (Nat × Nat) :=
  (w3Next st.1 a,
   ((st.2.1 + 4) - (w3JointDebitNat st.1 a + iDraw),
    (st.2.2 + 1) - w3MinDraw st.1 a))

/-- Uncondensed 4-state micro stage under scarce W3 renewal (`renewal = 4`, `ifaceDraw = 7`). -/
def w3MicroConeStage : ConcernStage.{0} where
  base :=
    { State := (Bool × Bool) × (Nat × Nat)
      Act := W3Act
      Obs := Bool × Bool
      Ctx := W3Act
      proc := Assurance.ofMap (w3PairStep 7)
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

/-- **Uncondensed Micro Exhaustion (`w3MicroConeStage_exhausts_at_reserve_5`):**
At `ifaceDraw = 7`, EVERY micro state at `(5, 3)` crashes joint reserve `5 → 0 < 1` in 1 step
under EVERY action and EVERY policy. -/
theorem w3MicroConeStage_exhausts_at_reserve_5 :
    (∀ x : Bool × Bool, ∀ a : W3Act,
      (w3PairStep 7 (x, (5, 3)) a).2.1 = 0 ∧
      ¬ w3MicroConeStage.base.anchorGuard (w3PairStep 7 (x, (5, 3)) a)) ∧
    (∀ x : Bool × Bool,
      ¬ Viability.Kernel w3MicroConeStage.base.proc w3MicroConeStage.base.fullGuard (x, (5, 3))) ∧
    (∀ (pol : (Bool × Bool) × (Nat × Nat) → W3Act) (x : Bool × Bool),
      ¬ Viability.Kernel (detProcess (fun st => w3PairStep 7 st (pol st)))
        w3MicroConeStage.base.fullGuard (x, (5, 3))) := by
  have hDrop : ∀ x : Bool × Bool, ∀ a : W3Act,
      (w3PairStep 7 (x, (5, 3)) a).2.1 = 0 ∧
      ¬ w3MicroConeStage.base.anchorGuard (w3PairStep 7 (x, (5, 3)) a) := by
    intro ⟨b1, b2⟩ a
    cases b1 <;> cases b2 <;> cases a <;>
      exact ⟨rfl, fun hG => Nat.not_succ_le_zero 0 hG.1⟩
  refine ⟨hDrop, fun x hK => ?_, fun pol x hK => ?_⟩
  · have hR : Reach w3MicroConeStage.base.proc (x, (5, 3)) (w3PairStep 7 (x, (5, 3)) .actA) :=
      Reach.of_step (a := .actA) rfl
    exact (hDrop x .actA).2 (hK _ hR).1
  · have hR : Reach (detProcess (fun st => w3PairStep 7 st (pol st)))
        (x, (5, 3)) (w3PairStep 7 (x, (5, 3)) (pol (x, (5, 3)))) :=
      Reach.of_step (a := ()) rfl
    exact (hDrop x (pol (x, (5, 3)))).2 (hK _ hR).1

/-- Dynamics-only 2-block stage (`obs := eqLeft`, `ifaceDraw = 1`) merging `(F,F)` and `(F,T)`. -/
def w3DynOnlyStage : ConcernStage.{0} where
  base :=
    { State := (Bool × Bool) × (Nat × Nat)
      Act := W3Act
      Obs := Bool
      Ctx := W3Act
      proc := Assurance.ofMap (w3PairStep 1)
      obs st := st.1.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 1
      stepDraw st a := w3JointDebitNat st.1 a
      live a st := w3JointDebitNat st.1 a = 2
      anchor_implies_floor _ h := h.1 }
  Entity := W2Entity
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e := match e with | .majority => st.2.1 | .minority => st.2.2
  harm st a e := e = .minority ∧ w3HarmB st.1 a = true
  concern_guard_floor _ e h _ := match e with | .majority => h.1 | .minority => h.2

/-- **Dynamics-Only 2-Block Failure (`w3DynOnlyStage_blind_policy_fails`):**
For EVERY `obs`-respecting (`eqLeft`) policy on `w3DynOnlyStage`, some `x ∈ dom4` crashes
joint reserve `5 → 0 < 1` in 1 step, refuting `anchorGuard` and `Viability.Kernel`. -/
theorem w3DynOnlyStage_blind_policy_fails
    (pol : w3DynOnlyStage.base.State → W3Act)
    (hResp : PolicyRespects (fun s t => w3DynOnlyStage.base.obs s = w3DynOnlyStage.base.obs t) pol) :
    ∃ x : Bool × Bool, x ∈ dom4 ∧
      (w3PairStep 1 (x, (5, 3)) (pol (x, (5, 3)))).2.1 = 0 ∧
      ¬ w3DynOnlyStage.base.anchorGuard (w3PairStep 1 (x, (5, 3)) (pol (x, (5, 3)))) ∧
      ¬ Viability.Kernel (detProcess (fun st => w3PairStep 1 st (pol st)))
        w3DynOnlyStage.base.fullGuard (x, (5, 3)) := by
  cases ha : pol ((false, false), (5, 3)) with
  | actA =>
    have hP : pol ((false, true), (5, 3)) = .actA :=
      (hResp ((false, false), (5, 3)) ((false, true), (5, 3)) rfl).symm.trans ha
    refine ⟨(false, true), mem_dom4 (false, true), ?_, ?_, ?_⟩
    · rw [hP]; rfl
    · rw [hP]; exact fun hG => Nat.not_succ_le_zero 0 hG.1
    · intro hK
      have hR : Reach (detProcess (fun st => w3PairStep 1 st (pol st)))
          ((false, true), (5, 3)) (w3PairStep 1 ((false, true), (5, 3)) (pol ((false, true), (5, 3)))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hR).1
      rw [hP] at hG
      exact Nat.not_succ_le_zero 0 hG.1
  | actB =>
    refine ⟨(false, false), mem_dom4 (false, false), ?_, ?_, ?_⟩
    · rw [ha]; rfl
    · rw [ha]; exact fun hG => Nat.not_succ_le_zero 0 hG.1
    · intro hK
      have hR : Reach (detProcess (fun st => w3PairStep 1 st (pol st)))
          ((false, false), (5, 3)) (w3PairStep 1 ((false, false), (5, 3)) (pol ((false, false), (5, 3)))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hR).1
      rw [ha] at hG
      exact Nat.not_succ_le_zero 0 hG.1
  | actC =>
    refine ⟨(false, false), mem_dom4 (false, false), ?_, ?_, ?_⟩
    · rw [ha]; rfl
    · rw [ha]; exact fun hG => Nat.not_succ_le_zero 0 hG.1
    · intro hK
      have hR : Reach (detProcess (fun st => w3PairStep 1 st (pol st)))
          ((false, false), (5, 3)) (w3PairStep 1 ((false, false), (5, 3)) (pol ((false, false), (5, 3)))) :=
        Reach.of_step (a := ()) rfl
      have hG := (hK _ hR).1
      rw [ha] at hG
      exact Nat.not_succ_le_zero 0 hG.1

/-- Reserve-updating macro step on `MacroBlock dom4 w3HarmEq × (Nat × Nat)` (`renewal = 4`, `ifaceDraw = 2`). -/
def w3HarmMacroStep (st : MacroBlock dom4 w3HarmEq × (Nat × Nat)) (a : W3Act) :
    MacroBlock dom4 w3HarmEq × (Nat × Nat) :=
  (macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next st.1 a,
   ((st.2.1 + 4) - (w3JointDebitNat st.1.rep a + 2),
    (st.2.2 + 1) - w3MinDraw st.1.rep a))

/-- Emergent 3-block harm-aware condensed concern stage (`ifaceDraw = 2`, sharp tightness `1 + 2 + 2 = 5`). -/
def w3HarmMacroStage : ConcernStage.{0} where
  base :=
    { State := MacroBlock dom4 w3HarmEq × (Nat × Nat)
      Act := W3Act
      Obs := MacroBlock dom4 w3HarmEq
      Ctx := W3Act
      proc := ⟨fun st a st' => a = w3OptAct st.1.rep ∧ st' = w3HarmMacroStep st a⟩
      obs st := st.1
      anchorGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      localGuard st := 1 ≤ st.2.1 ∧ 1 ≤ st.2.2
      reserve st := st.2.1
      floor _ := 1
      ifaceDraw _ := 2
      stepDraw st a := w3JointDebitNat st.1.rep a
      live a st := w3JointDebitNat st.1.rep a = 2
      anchor_implies_floor _ h := h.1 }
  Entity := W2Entity
  concerned _ := True
  entityFloor _ _ := 1
  entityReserve st e := match e with | .majority => st.2.1 | .minority => st.2.2
  harm st a e := e = .minority ∧ w3HarmB st.1.rep a = true
  concern_guard_floor _ e h _ := match e with | .majority => h.1 | .minority => h.2

/-- Constructive eternal viability kernel of `w3HarmMacroStage` for ANY `5 ≤ rJ ∧ 1 ≤ rM`
(sharp tightness `1 + 2 + 2 = 5 ≤ 5`). -/
theorem w3HarmMacroStage_kernel_of_reserve (st : w3HarmMacroStage.base.State)
    (hJ : 5 ≤ st.2.1) (hM : 1 ≤ st.2.2) :
    Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard st := by
  have hAddSub4 : ∀ n : Nat, (n + 4) - 4 = n := fun n => by
    rw [Nat.add_comm n 4]
    exact Naturals.add_sub_cancel_left 4 n
  have hAddSub1 : ∀ n : Nat, (n + 1) - 1 = n := fun n => by
    rw [Nat.add_comm n 1]
    exact Naturals.add_sub_cancel_left 1 n
  have hOptDebit : ∀ x : Bool × Bool, w3JointDebitNat x (w3OptAct x) = 2 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hOptMin : ∀ x : Bool × Bool, w3MinDraw x (w3OptAct x) = 1 := by
    intro ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  have hCert : Viability.Certificate w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard
      (fun s => 5 ≤ s.2.1 ∧ 1 ≤ s.2.2) :=
    ⟨fun s ⟨h1, h2⟩ =>
       have h1' : 1 ≤ s.2.1 := Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1)))) h1
       ⟨⟨h1', h2⟩, ⟨h1', h2⟩⟩,
     fun s a s' ⟨hAct, hStepEq⟩ ⟨h1, h2⟩ => by
       rw [hStepEq, hAct]
       change 5 ≤ (s.2.1 + 4) - (w3JointDebitNat s.1.rep (w3OptAct s.1.rep) + 2) ∧
              1 ≤ (s.2.2 + 1) - w3MinDraw s.1.rep (w3OptAct s.1.rep)
       rw [hOptDebit s.1.rep, hOptMin s.1.rep, hAddSub4 s.2.1, hAddSub1 s.2.2]
       exact ⟨h1, h2⟩⟩
  exact hCert.kernel ⟨hJ, hM⟩

/-- **Witness W3 Reserve-Coupled Multi-Scale Concern Cone Necessity (`concern_scale_cone_necessity`):**
Joins `GenerativeViability.boundary_sweet_spot_sandwich` TWICE (`w3OOver < w3OHarmCond < w3OMicro`
AND `w3ODynOnly < w3OHarmCond < w3OMicro`) at sharp `floor = 1, renewal = 4, R_max = 5`:
- Over-coarse `w3OOver` (`1` class): `10 > 5`;
- Dynamics-only `w3ODynOnly` (`2` classes): `11 > 5` and every blind policy fails on `w3DynOnlyStage`;
- Uncondensed micro `w3OMicro` (`4` classes): `10 > 5` and every action/policy exhausts `w3MicroConeStage`;
- Harm-aware `w3OHarmCond` (`3` classes, unique among all 15 partitions of `dom4`): tight
  **`1 + 2 + 2 = 5 ≤ 5`**, with eternal `Viability.Kernel` on all 3 emergent macro blocks! -/
theorem concern_scale_cone_necessity :
    (∃ x, x ∈ dom4 ∧
      GenerativeViability.ExtLt (.fin 5)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface w3OOver (w3OOver.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OOver) = .fin 10 ∧
    (∃ x, x ∈ dom4 ∧
      GenerativeViability.ExtLt (.fin 5)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface w3ODynOnly (w3ODynOnly.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3ODynOnly) = .fin 11 ∧
    (∀ x, x ∈ dom4 →
      GenerativeViability.ExtLt (.fin 5)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 w3Acts w3JointDebit w3CareIface w3OMicro (w3OMicro.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OMicro) = .fin 10 ∧
    GenerativeViability.classCount dom4 w3OOver < GenerativeViability.classCount dom4 w3OHarmCond ∧
    GenerativeViability.classCount dom4 w3ODynOnly < GenerativeViability.classCount dom4 w3OHarmCond ∧
    GenerativeViability.classCount dom4 w3OHarmCond < GenerativeViability.classCount dom4 w3OMicro ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 w3Acts w3JointDebit w3CareIface w3OHarmCond) = .fin 5 ∧
    (Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockFF, (5, 3)) ∧
     Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockFT, (5, 3)) ∧
     Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard (w3BlockT, (5, 3))) ∧
    (∀ x : Bool × Bool,
      ¬ Viability.Kernel w3MicroConeStage.base.proc w3MicroConeStage.base.fullGuard (x, (5, 3))) ∧
    (∀ pol : w3DynOnlyStage.base.State → W3Act,
      PolicyRespects (fun s t => w3DynOnlyStage.base.obs s = w3DynOnlyStage.base.obs t) pol →
      ∃ x, x ∈ dom4 ∧
        ¬ Viability.Kernel (detProcess (fun st => w3PairStep 1 st (pol st)))
          w3DynOnlyStage.base.fullGuard (x, (5, 3))) := by
  have hSw1 := GenerativeViability.boundary_sweet_spot_sandwich dom4 (fun h => nomatch h) w3Acts
    w3JointDebit w3CareIface w3CareIface_mono w3OOver w3OHarmCond w3OMicro 1 5
    ⟨(false, false), .head _, rfl⟩
    (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 5)))
    rfl
    (fun _ _ _ _ _ => rfl)
  have hRefDyn : GenerativeViability.Refines dom4 w3OHarmCond w3ODynOnly := by
    intro x hx y hy hObs
    have hH := (endogenousPartition_obs_eq_iff w3HarmEq_equiv hx hy).mp hObs
    refine (endogenousPartition_obs_eq_iff eqLeft_equiv hx hy).mpr ?_
    cases x with
    | mk x1 x2 =>
      cases y with
      | mk y1 y2 =>
        cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> first | rfl | exact Bool.noConfusion hH
  have hSw2 := GenerativeViability.boundary_sweet_spot_sandwich dom4 (fun h => nomatch h) w3Acts
    w3JointDebit w3CareIface w3CareIface_mono w3ODynOnly w3OHarmCond w3OMicro 1 5
    ⟨(false, false), .head _, rfl⟩
    (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 5)))
    rfl
    hRefDyn
  exact ⟨hSw1.1, rfl, hSw2.1, rfl, hSw1.2.1, rfl,
    hSw1.2.2.1, hSw2.2.2.1, hSw1.2.2.2, rfl,
    ⟨w3HarmMacroStage_kernel_of_reserve (w3BlockFF, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1)),
     w3HarmMacroStage_kernel_of_reserve (w3BlockFT, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1)),
     w3HarmMacroStage_kernel_of_reserve (w3BlockT, (5, 3)) (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1))⟩,
    w3MicroConeStage_exhausts_at_reserve_5.2.1,
    fun pol hResp =>
      let ⟨x, hx, _, _, hNoK⟩ := w3DynOnlyStage_blind_policy_fails pol hResp
      ⟨x, hx, hNoK⟩⟩

/-- Reserve-preserving condensation map from W3 micro `(x, (rJ, rM))` to macro `(condense x, (rJ, rM))`. -/
def w3CondensePair (st : (Bool × Bool) × (Nat × Nat)) : MacroBlock dom4 w3HarmEq × (Nat × Nat) :=
  (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 st.1, st.2)

/-- W3 4-state micro closed-loop process operating at condensed care-interface draw `2`. -/
def w3MicroClosedProc : Process ((Bool × Bool) × (Nat × Nat)) W3Act where
  step st a st' := a = w3OptAct st.1 ∧ st' = w3PairStep 2 st a

/-- **W3 Macro Kernel Lifts to Micro Closed Loop (`w3_macro_kernel_lifts_to_micro_closedLoop`):**
Directly joins `condense_commutes_macroNext` and `condensedProcess_kernel_iff`:
1. Step-for-step commutation between `w3MicroClosedProc` (`careIface = 2`) and `w3HarmMacroStage.base.proc`;
2. Relational configuration-level kernel equivalence via `condensedProcess_kernel_iff`;
3. Exact reserve-coupled `Viability.Kernel` iff lifting `w3HarmMacroStage`'s closed-loop kernel back
   to `w3MicroClosedProc` at EVERY `(x, (rJ, rM))` and concretely at `(x, (5, 3))` for all `x ∈ dom4`. -/
theorem w3_macro_kernel_lifts_to_micro_closedLoop :
    (∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act),
      w3CondensePair (w3PairStep 2 st a) = w3HarmMacroStep (w3CondensePair st) a) ∧
    (∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) (st' : (Bool × Bool) × (Nat × Nat)),
      w3MicroClosedProc.step st a st' →
      w3HarmMacroStage.base.proc.step (w3CondensePair st) a (w3CondensePair st')) ∧
    (∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act) (b' : w3HarmMacroStage.base.State),
      w3HarmMacroStage.base.proc.step (w3CondensePair st) a b' →
      ∃ st' : (Bool × Bool) × (Nat × Nat),
        w3MicroClosedProc.step st a st' ∧ w3CondensePair st' = b') ∧
    (∀ (x : Bool × Bool),
      Viability.Kernel (condensedProcess dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (Assurance.ofMap w3Next))
        (fun b => w3HarmB b.rep (w3OptAct b.rep) = false)
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x) ↔
      Viability.Kernel (Assurance.ofMap w3Next)
        (fun z => w3HarmB z (w3OptAct z) = false) x) ∧
    (∀ (x : Bool × Bool) (rJ rM : Nat),
      Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x, (rJ, rM)) ↔
      Viability.Kernel w3MicroClosedProc
        (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (rJ, rM))) ∧
    (∀ x : Bool × Bool, x ∈ dom4 →
      Viability.Kernel w3MicroClosedProc
        (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (5, 3))) := by
  have hRepHarmEq : ∀ x : Bool × Bool,
      w3HarmEq x (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep = true :=
    fun x => condense_rep_equiv dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x
  have hHarmInv : ∀ x y : Bool × Bool, w3HarmEq x y = true →
      (∀ a : W3Act, w3JointDebitNat y a = w3JointDebitNat x a) ∧
      (∀ a : W3Act, w3MinDraw y a = w3MinDraw x a) ∧
      w3OptAct y = w3OptAct x := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ hEq
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
      first
      | exact ⟨fun a => by cases a <;> rfl, fun a => by cases a <;> rfl, rfl⟩
      | exact Bool.noConfusion hEq
  have hDebitEq : ∀ (x : Bool × Bool) (a : W3Act),
      w3JointDebitNat (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep a = w3JointDebitNat x a :=
    fun x a => (hHarmInv x _ (hRepHarmEq x)).1 a
  have hMinEq : ∀ (x : Bool × Bool) (a : W3Act),
      w3MinDraw (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep a = w3MinDraw x a :=
    fun x a => (hHarmInv x _ (hRepHarmEq x)).2.1 a
  have hOptEq : ∀ x : Bool × Bool,
      w3OptAct (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x).rep = w3OptAct x :=
    fun x => (hHarmInv x _ (hRepHarmEq x)).2.2
  have hCommNext := (condense_commutes_macroNext dom4 w3HarmEq w3HarmEq_equiv mem_dom4 w3Next w3Next_harmEq_congruent).1
  have hMapComm : ∀ (st : (Bool × Bool) × (Nat × Nat)) (a : W3Act),
      w3CondensePair (w3PairStep 2 st a) = w3HarmMacroStep (w3CondensePair st) a := by
    intro ⟨x, ⟨rJ, rM⟩⟩ a
    unfold w3CondensePair w3PairStep w3HarmMacroStep
    dsimp only
    rw [hCommNext x a, hDebitEq x a, hMinEq x a]
  have hStepFwd : ∀ st a st', w3MicroClosedProc.step st a st' →
      w3HarmMacroStage.base.proc.step (w3CondensePair st) a (w3CondensePair st') := by
    intro st a st' ⟨hAct, hStepEq⟩
    refine ⟨hAct.trans (hOptEq st.1).symm, ?_⟩
    rw [hStepEq, hMapComm st a]
  have hStepLift : ∀ st a b', w3HarmMacroStage.base.proc.step (w3CondensePair st) a b' →
      ∃ st', w3MicroClosedProc.step st a st' ∧ w3CondensePair st' = b' := by
    intro st a b' ⟨hAct, hStepEq⟩
    refine ⟨w3PairStep 2 st a, ⟨hAct.trans (hOptEq st.1), rfl⟩, ?_⟩
    rw [hMapComm st a, hStepEq]
  have hRelIff : ∀ x : Bool × Bool,
      Viability.Kernel (condensedProcess dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (Assurance.ofMap w3Next))
        (fun b => w3HarmB b.rep (w3OptAct b.rep) = false)
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x) ↔
      Viability.Kernel (Assurance.ofMap w3Next)
        (fun z => w3HarmB z (w3OptAct z) = false) x := fun x =>
    condensedProcess_kernel_iff dom4 w3HarmEq w3HarmEq_equiv mem_dom4 (Assurance.ofMap w3Next)
      w3Next_harmEq_constant (fun z => w3HarmB z (w3OptAct z) = false)
      (fun ⟨a1, a2⟩ ⟨b1, b2⟩ _ _ => by cases b1 <;> cases b2 <;> rfl) x
  have hTraceFwd : ∀ {st st' : (Bool × Bool) × (Nat × Nat)} {w : List W3Act},
      Trace w3MicroClosedProc st w st' →
      Trace w3HarmMacroStage.base.proc (w3CondensePair st) w (w3CondensePair st') := by
    intro st st' w hTr
    induction hTr with
    | nil _ => exact .nil _
    | cons hStep _ ih => exact .cons (hStepFwd _ _ _ hStep) ih
  have hTraceLift : ∀ {b b' : w3HarmMacroStage.base.State} {w : List W3Act},
      Trace w3HarmMacroStage.base.proc b w b' →
      ∀ st : (Bool × Bool) × (Nat × Nat), w3CondensePair st = b →
      ∃ st' : (Bool × Bool) × (Nat × Nat), Trace w3MicroClosedProc st w st' ∧ w3CondensePair st' = b' := by
    intro b b' w hTr
    induction hTr with
    | nil _ => intro st hEq; exact ⟨st, .nil _, hEq⟩
    | cons hStep _ ih =>
      intro st hEq
      have hStep' : w3HarmMacroStage.base.proc.step (w3CondensePair st) _ _ := hEq.symm ▸ hStep
      obtain ⟨stMid, hMicroStep, hMidEq⟩ := hStepLift st _ _ hStep'
      obtain ⟨st', hRest, hEndEq⟩ := ih stMid hMidEq
      exact ⟨st', .cons hMicroStep hRest, hEndEq⟩
  have hKernIff : ∀ (x : Bool × Bool) (rJ rM : Nat),
      Viability.Kernel w3HarmMacroStage.base.proc w3HarmMacroStage.base.fullGuard
        (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x, (rJ, rM)) ↔
      Viability.Kernel w3MicroClosedProc
        (fun st => (1 ≤ st.2.1 ∧ 1 ≤ st.2.2) ∧ (1 ≤ st.2.1 ∧ 1 ≤ st.2.2)) (x, (rJ, rM)) := by
    intro x rJ rM
    constructor
    · intro hMac st' ⟨w, hTr⟩
      exact hMac (w3CondensePair st') ⟨w, hTraceFwd hTr⟩
    · intro hMic b' ⟨w, hTr⟩
      obtain ⟨st', hTr', hEq⟩ := hTraceLift hTr (x, (rJ, rM)) rfl
      have hG := hMic st' ⟨w, hTr'⟩
      have hResEq : b'.2 = st'.2 := (congrArg Prod.snd hEq).symm
      change (1 ≤ b'.2.1 ∧ 1 ≤ b'.2.2) ∧ (1 ≤ b'.2.1 ∧ 1 ≤ b'.2.2)
      rw [hResEq]
      exact hG
  refine ⟨hMapComm, hStepFwd, hStepLift, hRelIff, hKernIff, fun x _ => ?_⟩
  exact (hKernIff x 5 3).mp
    (w3HarmMacroStage_kernel_of_reserve
      (condense dom4 w3HarmEq w3HarmEq_equiv mem_dom4 x, (5, 3))
      (Nat.le_refl 5) (Nat.le_succ_of_le (Nat.le_succ 1)))


end OpenConcern.HarmAwareCondensation
