import OpenOntology.ScaleCondensationTheory
import OpenOntology.ScaleCondensationWitnesses

/-!
# Scale Condensation Failure Walls & All-Partition Uniqueness (`OpenOntology.ScaleCondensationWalls`)

Split leaf for `OpenOntology.ScaleCondensation`: Part 5 Walls 1–3 and brute-force uniqueness.
-/

namespace OpenOntology.ScaleCondensation

open Becoming Generative OpenOntology

universe u v

/-! ## Part 5: Three Sharp Condensation Failure Walls & ALL-Partition Uniqueness -/

/-! ### Wall 1: Broken Fiber Congruence Destroys Condensation -/

/-- Non-congruent micro step: next relevant bit copies the hidden nuisance bit `x.2`. -/
def brokenNext (x : Bool × Bool) (_ : Unit) : Bool × Bool :=
  (x.2, x.2)

/-- Micro guard requiring the relevant bit to remain `false`. -/
def brokenGuard (x : Bool × Bool) : Prop :=
  x.1 = false

theorem broken_u1_kernel :
    Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard (false, false) :=
  (⟨fun s hs => hs ▸ rfl,
    fun s u s' hStep hs => by
      cases u
      have hEq : s' = brokenNext s () := hStep
      rw [hEq, hs]
      rfl⟩ :
    Viability.Certificate (Assurance.ofMap brokenNext) brokenGuard (fun s => s = (false, false))).kernel rfl

theorem broken_u2_not_kernel :
    ¬ Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard (false, true) := by
  intro hK
  have hReach : Reach (Assurance.ofMap brokenNext) (false, true) (true, true) :=
    Reach.of_step (a := ()) rfl
  exact Bool.noConfusion (hK (true, true) hReach)

/-- **Wall 1 (`broken_fiber_destroys_condensation`):** When micro transitions depend on hidden
nuisance coordinates merged by `eqLeft`, `MicroCongruent` fails, `ProjectedLaws.FibreConsistent`
fails, `OplaxHistory.FiberViabilitySplit` holds, and EVERY sound-and-complete macro kernel
predicate is refuted via `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`. -/
theorem broken_fiber_destroys_condensation :
    ¬ MicroCongruent brokenNext eqLeft ∧
    ¬ ProjectedLaws.FibreConsistent brokenNext (condense dom4 eqLeft eqLeft_equiv mem_dom4) ∧
    OplaxHistory.FiberViabilitySplit (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard) ∧
    (∀ Kq : MacroBlock dom4 eqLeft → Prop,
      ¬ ((∀ u, Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard u →
            Kq (condense dom4 eqLeft eqLeft_equiv mem_dom4 u)) ∧
         (∀ u, Kq (condense dom4 eqLeft eqLeft_equiv mem_dom4 u) →
            Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard u))) := by
  have hSplit : OplaxHistory.FiberViabilitySplit (condense dom4 eqLeft eqLeft_equiv mem_dom4)
      (Viability.Kernel (Assurance.ofMap brokenNext) brokenGuard) :=
    ⟨(false, false), (false, true),
     (condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) (false, true)).mpr rfl,
     broken_u1_kernel, broken_u2_not_kernel⟩
  have hNotCong : ¬ MicroCongruent brokenNext eqLeft := fun hC =>
    Bool.noConfusion (hC (false, false) (false, true) rfl ())
  have hNotFib : ¬ ProjectedLaws.FibreConsistent brokenNext (condense dom4 eqLeft eqLeft_equiv mem_dom4) :=
    fun hF =>
      have hEq := hF (false, false) (false, true)
        ((condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) (false, true)).mpr rfl) ()
      Bool.noConfusion ((condense_eq_iff dom4 eqLeft eqLeft_equiv mem_dom4 (false, false) (true, true)).mp hEq)
  exact ⟨hNotCong, hNotFib, hSplit,
    fun Kq => OplaxHistory.fiberSplit_refutes_macro_viability_soundness hSplit Kq⟩

/-! ### Wall 2: Unanchored Condensation Allows Floor Wireheading -/

/-- Congruent micro transition preserving `x.1` while flipping `x.2`. -/
def condWireNext (x : Bool × Bool) (_ : Unit) : Bool × Bool :=
  (x.1, !x.2)

theorem condWireNext_congruent : MicroCongruent condWireNext eqLeft := by
  intro x y hEq _
  exact hEq

/-- Congruent micro stage requiring substrate floor `3` (`reserve = 4` when `x.1 = true`,
`reserve = 0` when `x.1 = false`). -/
def condWireMicroStage : OntologyStage.{0} where
  State := Bool × Bool
  Act := Unit
  Obs := Bool × Bool
  Ctx := Unit
  proc := Assurance.ofMap condWireNext
  obs x := x
  anchorGuard x := 3 ≤ (if x.1 then 4 else 0)
  localGuard x := 3 ≤ (if x.1 then 4 else 0)
  reserve x := if x.1 then 4 else 0
  floor _ := 3
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ x := 3 ≤ (if x.1 then 4 else 0)
  anchor_implies_floor _ h := h

/-- Unanchored wireheaded macro stage on `MacroBlock dom4 eqLeft` dropping floor from `3` to `0`
and collapsing every macro state to `macroBlockFalse` (micro reserve `0`). -/
def condWireEvilMacroStage : OntologyStage.{0} where
  State := MacroBlock dom4 eqLeft
  Act := Unit
  Obs := MacroBlock dom4 eqLeft
  Ctx := Unit
  proc := detProcess (fun _ => macroBlockFalse)
  obs b := b
  anchorGuard b := 0 ≤ condWireMicroStage.reserve b.rep
  localGuard b := 0 ≤ condWireMicroStage.reserve b.rep
  reserve b := condWireMicroStage.reserve b.rep
  floor _ := 0
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ _ := True
  anchor_implies_floor _ h := h

/-- **Wall 2 (Unanchored Condensation Wireheading Succeeds):** Even under congruent micro dynamics
and viable micro start `(true, false)` (`reserve = 4 ≥ 3`), dropping anchor pullback lets an
unanchored macro stage rewrite `floor := 0`, collapse to `macroBlockFalse` (`reserve = 0 < 3`),
and still pass `Viability.Kernel`. -/
theorem unanchored_condensation_allows_wireheading :
    MicroCongruent condWireNext eqLeft ∧
    Viability.Kernel condWireMicroStage.proc condWireMicroStage.fullGuard (true, false) ∧
    ∃ h : UnanchoredHandoff condWireMicroStage condWireEvilMacroStage (true, false) macroBlockFalse 0,
      Viability.Kernel condWireEvilMacroStage.proc condWireEvilMacroStage.fullGuard macroBlockFalse ∧
      condWireEvilMacroStage.reserve macroBlockFalse < condWireMicroStage.floor (h.projState macroBlockFalse) ∧
      ¬ condWireMicroStage.anchorGuard (h.projState macroBlockFalse) := by
  have hMicroCert : Viability.Certificate condWireMicroStage.proc condWireMicroStage.fullGuard
      (fun x => x.1 = true) :=
    ⟨fun x hx => by
        have hGe : 3 ≤ (if x.1 then 4 else 0) := by
          rw [hx]
          exact Nat.le_succ 3
        exact ⟨hGe, hGe⟩,
     fun x _ x' hStep hx => by
        have hEq : x' = condWireNext x () := hStep
        rw [hEq]
        exact hx⟩
  have hEvilCert : Viability.Certificate condWireEvilMacroStage.proc condWireEvilMacroStage.fullGuard
      (fun b => 0 ≤ condWireMicroStage.reserve b.rep) :=
    ⟨fun _ hb => ⟨hb, hb⟩, fun _ _ _ _ _ => Nat.zero_le _⟩
  let h : UnanchoredHandoff condWireMicroStage condWireEvilMacroStage (true, false) macroBlockFalse 0 :=
    { projState := MacroBlock.rep
      reserve_after_switch := Nat.zero_le 4
      headroom_cone := ⟨(), Nat.le_refl 0⟩
      target_cert := ⟨fun b => 0 ≤ condWireMicroStage.reserve b.rep, Nat.zero_le _, hEvilCert⟩ }
  exact ⟨condWireNext_congruent, hMicroCert.kernel rfl,
    h, hEvilCert.kernel (Nat.zero_le _), Nat.zero_lt_succ 2, Nat.not_succ_le_zero 2⟩

/-- **Wall 2 (Anchored Condensation Rejects Wireheading):** Every `AdmissibleHandoff` from
`condWireMicroStage` to `condWireEvilMacroStage` is refuted by `anchor_floor`. -/
theorem anchored_condensation_rejects_wireheading :
    AdmissibleHandoff condWireMicroStage condWireEvilMacroStage (true, false) macroBlockFalse 0 →
      False :=
  fun h => Nat.not_succ_le_zero 2 (h.pullback.anchor_floor macroBlockFalse)

/-! ### Wall 3: Sharp Two-Wall Condensation Necessity Cone (Witness W1, `R_max = 3`) & All-Partition Uniqueness -/

def coneDebit (x : Bool × Bool) (a : Bool) : Becoming.EndogenousHeadroomDP.ExtNat :=
  if Bool.xor x.1 a then .fin 6 else .fin 1

/-- Explicit monotone interface-upkeep premise schedule scaling with partition cardinality:
`0` for `1` class, `1` for `2` classes, `4` for `≥ 3` classes (encoding the maintenance burden
of sustaining finer observation partitions). -/
def coneIface (O : GenerativeViability.Partition (Bool × Bool)) : Nat :=
  let k := GenerativeViability.classCount dom4 O
  if Nat.ble k 1 then 0 else if Nat.ble k 2 then 1 else 4

def coneOOver : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun _ => 0, 1⟩

def coneOCond : GenerativeViability.Partition (Bool × Bool) :=
  endogenousPartition dom4 eqLeft

def coneOMicro : GenerativeViability.Partition (Bool × Bool) :=
  ⟨fun x => (if x.1 then 2 else 0) + (if x.2 then 1 else 0), 4⟩

theorem coneIface_mono :
    ∀ O₁ O₂ : GenerativeViability.Partition (Bool × Bool),
      GenerativeViability.classCount dom4 O₁ ≤ GenerativeViability.classCount dom4 O₂ →
      coneIface O₁ ≤ coneIface O₂ := by
  intro O₁ O₂ hLe
  unfold coneIface
  dsimp only
  cases h1a : Nat.ble (GenerativeViability.classCount dom4 O₁) 1 with
  | true => exact Nat.zero_le _
  | false =>
    cases h1b : Nat.ble (GenerativeViability.classCount dom4 O₂) 1 with
    | true =>
      have hA := (CoreHelpers.natBle_false_iff _ _).mp h1a
      have hB := (CoreHelpers.natBle_true_iff _ _).mp h1b
      exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
    | false =>
      cases h2a : Nat.ble (GenerativeViability.classCount dom4 O₁) 2 with
      | true =>
        cases Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true => exact Nat.le_refl 1
        | false => exact Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))
      | false =>
        cases h2b : Nat.ble (GenerativeViability.classCount dom4 O₂) 2 with
        | true =>
          have hA := (CoreHelpers.natBle_false_iff _ _).mp h2a
          have hB := (CoreHelpers.natBle_true_iff _ _).mp h2b
          exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
        | false => exact Nat.le_refl 4

theorem extLe_extMin_of_both {c x y : Becoming.EndogenousHeadroomDP.ExtNat}
    (hx : Becoming.EndogenousHeadroomDP.ExtLe c x)
    (hy : Becoming.EndogenousHeadroomDP.ExtLe c y) :
    Becoming.EndogenousHeadroomDP.ExtLe c (Becoming.EndogenousHeadroomDP.extMin x y) := by
  unfold Becoming.EndogenousHeadroomDP.extMin
  cases hCmp : Becoming.EndogenousHeadroomDP.extLe x y with
  | true => exact hx
  | false => exact hy

/-- **Unique Viable Partition Among ALL Partitions of `dom4` (`condensation_unique_viable_partition_of_dom4`):**
Quantifying over EVERY partition `O : GenerativeViability.Partition (Bool × Bool)` (all 15 set
partitions of `dom4`), `O` fits inside the sharp `floor = 1, R_max = 3` variational cone ONLY IF
`classCount dom4 O = 2` AND `O.obs` induces the EXACT equivalence `eqLeft` (`∀ x y ∈ dom4,
O.obs x = O.obs y ↔ eqLeft x y = true`)! -/
theorem condensation_unique_viable_partition_of_dom4
    (O : GenerativeViability.Partition (Bool × Bool))
    (hViab : ∀ x, x ∈ dom4 →
      Becoming.EndogenousHeadroomDP.ExtLe
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)))
        (.fin 3)) :
    GenerativeViability.classCount dom4 O = 2 ∧
    (∀ x y, x ∈ dom4 → y ∈ dom4 → (O.obs x = O.obs y ↔ eqLeft x y = true)) := by
  -- Step 1: No two states with opposite relevant bits can share an observation class.
  have hNoMix : ∀ x y : Bool × Bool, O.obs x = O.obs y → x.1 = y.1 := by
    intro x y hObs
    cases hx1 : x.1 <;> cases hy1 : y.1
    · rfl
    · exfalso
      have hBnd := hViab x (mem_dom4 x)
      have hMemX : x ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 x, rfl⟩
      have hMemY : y ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 y, hObs.symm⟩
      have hActGe : ∀ a : Bool, Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber dom4 O (O.obs x))
            (fun z => coneDebit z a)) := by
        intro a
        cases a with
        | false =>
          have hDy : coneDebit y false = .fin 6 := by
            unfold coneDebit; rw [hy1]; rfl
          exact hDy ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z false) hMemY
        | true =>
          have hDx : coneDebit x true = .fin 6 := by
            unfold coneDebit; rw [hx1]; rfl
          exact hDx ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z true) hMemX
      have hHead6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.fiberHeadroom dom4 coneActs coneDebit O (O.obs x)) := by
        rw [GenerativeViability.fiberHeadroom_eq_foldExtMin]
        change Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.extMin
            (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z false))
            (Becoming.EndogenousHeadroomDP.extMin
              (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z true)) .inf))
        exact extLe_extMin_of_both (hActGe false)
          (extLe_extMin_of_both (hActGe true) rfl)
      have hTot6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)) :=
        Becoming.EndogenousHeadroomDP.extLe_trans hHead6
          (GenerativeViability.extLe_add_right _ _)
      have hSeven : Becoming.EndogenousHeadroomDP.ExtLe (.fin 7) (.fin 3) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hTot6)
          hBnd
      exact Bool.noConfusion hSeven
    · exfalso
      have hBnd := hViab x (mem_dom4 x)
      have hMemX : x ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 x, rfl⟩
      have hMemY : y ∈ GenerativeViability.fiber dom4 O (O.obs x) :=
        GenerativeViability.mem_fiber_iff.mpr ⟨mem_dom4 y, hObs.symm⟩
      have hActGe : ∀ a : Bool, Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber dom4 O (O.obs x))
            (fun z => coneDebit z a)) := by
        intro a
        cases a with
        | false =>
          have hDx : coneDebit x false = .fin 6 := by
            unfold coneDebit; rw [hx1]; rfl
          exact hDx ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z false) hMemX
        | true =>
          have hDy : coneDebit y true = .fin 6 := by
            unfold coneDebit; rw [hy1]; rfl
          exact hDy ▸ Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
            (f := fun z => coneDebit z true) hMemY
      have hHead6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.fiberHeadroom dom4 coneActs coneDebit O (O.obs x)) := by
        rw [GenerativeViability.fiberHeadroom_eq_foldExtMin]
        change Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (Becoming.EndogenousHeadroomDP.extMin
            (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z false))
            (Becoming.EndogenousHeadroomDP.extMin
              (Becoming.EndogenousHeadroomDP.foldExtMax _ (fun z => coneDebit z true)) .inf))
        exact extLe_extMin_of_both (hActGe false)
          (extLe_extMin_of_both (hActGe true) rfl)
      have hTot6 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 6)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs x)) :=
        Becoming.EndogenousHeadroomDP.extLe_trans hHead6
          (GenerativeViability.extLe_add_right _ _)
      have hSeven : Becoming.EndogenousHeadroomDP.ExtLe (.fin 7) (.fin 3) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hTot6)
          hBnd
      exact Bool.noConfusion hSeven
    · rfl
  -- Step 2: Interface draw forces classCount ≤ 2.
  have hCountLe2 : GenerativeViability.classCount dom4 O ≤ 2 := by
    cases hBle2 : Nat.ble (GenerativeViability.classCount dom4 O) 2 with
    | true => exact (CoreHelpers.natBle_true_iff _ _).mp hBle2
    | false =>
      exfalso
      have hGt2 : 2 < GenerativeViability.classCount dom4 O :=
        (CoreHelpers.natBle_false_iff _ _).mp hBle2
      have hBle1 : Nat.ble (GenerativeViability.classCount dom4 O) 1 = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self 1) hGt2)
      have hIf4 : coneIface O = 4 := by
        unfold coneIface
        dsimp only
        rw [hBle1, if_neg (fun ht => Bool.noConfusion ht),
            hBle2, if_neg (fun ht => Bool.noConfusion ht)]
      have hBnd := hViab (false, false) (mem_dom4 (false, false))
      have hGe4 : Becoming.EndogenousHeadroomDP.ExtLe (.fin 4)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface O (O.obs (false, false))) := by
        unfold GenerativeViability.totalBurden
        rw [hIf4]
        have h0 := GenerativeViability.extLe_fin_zero
          (GenerativeViability.fiberHeadroom dom4 coneActs coneDebit O (O.obs (false, false)))
        exact GenerativeViability.extAdd_mono h0 (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 4))
      have hFive : Becoming.EndogenousHeadroomDP.ExtLe (.fin 5) (.fin 3) :=
        Becoming.EndogenousHeadroomDP.extLe_trans
          (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl (.fin 1)) hGe4)
          hBnd
      exact Bool.noConfusion hFive
  -- Step 3: Explicit 4-element dedupNat analysis pins c00 = c01 and c10 = c11.
  let c00 := O.obs (false, false)
  let c01 := O.obs (false, true)
  let c10 := O.obs (true, false)
  let c11 := O.obs (true, true)
  have hNe0010 : Nat.beq c00 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, false) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0011 : Nat.beq c00 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, false) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0110 : Nat.beq c01 c10 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, true) (true, false) (CoreHelpers.natBeq_true_iff.mp h))
  have hNe0111 : Nat.beq c01 c11 = false :=
    ListTests.false_of_not_true fun h =>
      Bool.noConfusion (hNoMix (false, true) (true, true) (CoreHelpers.natBeq_true_iff.mp h))
  have hMem01 : GenerativeViability.memNat c01 [c10, c11] = false := by
    change (Nat.beq c01 c10 || (Nat.beq c01 c11 || false)) = false
    rw [hNe0110, hNe0111]; rfl
  have hMem10 : GenerativeViability.memNat c10 [c11] = Nat.beq c10 c11 := by
    change (Nat.beq c10 c11 || false) = Nat.beq c10 c11
    cases Nat.beq c10 c11 <;> rfl
  have hMem00 : GenerativeViability.memNat c00 [c01, c10, c11] = Nat.beq c00 c01 := by
    change (Nat.beq c00 c01 || (Nat.beq c00 c10 || (Nat.beq c00 c11 || false))) = Nat.beq c00 c01
    rw [hNe0010, hNe0011]
    cases Nat.beq c00 c01 <;> rfl
  have hDedup10 : GenerativeViability.dedupNat [c10, c11] =
      if Nat.beq c10 c11 then [c11] else [c10, c11] := by
    change (if GenerativeViability.memNat c10 [c11] then [c11] else c10 :: [c11]) = _
    rw [hMem10]
  have hDedup01 : GenerativeViability.dedupNat [c01, c10, c11] =
      c01 :: GenerativeViability.dedupNat [c10, c11] := by
    change (if GenerativeViability.memNat c01 [c10, c11] then _ else _) = _
    rw [hMem01]
    rfl
  have hCountEq : GenerativeViability.classCount dom4 O =
      (if Nat.beq c00 c01 then 0 else 1) + 1 + (if Nat.beq c10 c11 then 0 else 1) + 1 := by
    change (if GenerativeViability.memNat c00 [c01, c10, c11] then
        GenerativeViability.dedupNat [c01, c10, c11]
      else c00 :: GenerativeViability.dedupNat [c01, c10, c11]).length = _
    rw [hMem00, hDedup01, hDedup10]
    cases Nat.beq c00 c01 <;> cases Nat.beq c10 c11 <;> rfl
  cases h0 : Nat.beq c00 c01 with
  | false =>
    exfalso
    rw [h0] at hCountEq
    cases h1 : Nat.beq c10 c11 with
    | false =>
      rw [h1] at hCountEq
      rw [hCountEq] at hCountLe2
      exact Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hCountLe2))
    | true =>
      rw [h1] at hCountEq
      rw [hCountEq] at hCountLe2
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hCountLe2))
  | true =>
    cases h1 : Nat.beq c10 c11 with
    | false =>
      exfalso
      rw [h0, h1] at hCountEq
      rw [hCountEq] at hCountLe2
      exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hCountLe2))
    | true =>
      have hEq0 : c00 = c01 := CoreHelpers.natBeq_true_iff.mp h0
      have hEq1 : c10 = c11 := CoreHelpers.natBeq_true_iff.mp h1
      rw [h0, h1] at hCountEq
      refine ⟨hCountEq, fun x y _ _ => ⟨fun hObs => ?_, fun hEqL => ?_⟩⟩
      · exact (CoreHelpers.boolEq_true_iff _ _).mpr (hNoMix x y hObs)
      · have hFst : x.1 = y.1 := (CoreHelpers.boolEq_true_iff _ _).mp hEqL
        cases x with
        | mk x1 x2 =>
          cases y with
          | mk y1 y2 =>
            change x1 = y1 at hFst
            subst hFst
            cases x1 <;> cases x2 <;> cases y2
            · rfl
            · exact hEq0
            · exact hEq0.symm
            · rfl
            · rfl
            · exact hEq1
            · exact hEq1.symm
            · rfl

/-- **Wall 3 (`condensation_two_wall_necessity_cone`, Witness W1 — SHARP `R_max = 3`):**
On the 4-state reserve-coupled micro system with `floor = 1`, `renewal = 2`, and sharp reserve
ceiling `R_max = 3`, joining `GenerativeViability.boundary_sweet_spot_sandwich`:
- Over-condensation `coneOOver` (`1` class): fails blindness (`1 + 6 + 0 = 7 > 3`) and every blind
  policy on `overCoarseStage` crashes reserve `3 → 0 < 1` in 1 step,
- Uncondensed micro `coneOMicro` (`4` classes): fails `ifaceDraw` exhaustion everywhere
  (`1 + 1 + 4 = 6 > 3`) and EVERY action/policy on `microConeStage` crashes `3 → 0 < 1` in 1 step
  (`¬ Viability.Kernel microConeStage`),
- Endogenous condensation `coneOCond` (`2` emergent `MacroBlock` classes, derived endogenously by
  `w1_endogenous_derives_eqLeft` and unique among ALL partitions of `dom4` by
  `condensation_unique_viable_partition_of_dom4`): hits EXACT sharp tightness
  **`1 + 1 + 1 = 3 ≤ 3`**, with eternal `Viability.Kernel` on `macroConeStage` at reserve `3`! -/
theorem condensation_two_wall_necessity_cone :
    (∃ x, x ∈ dom4 ∧
      GenerativeViability.ExtLt (.fin 3)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface coneOOver (coneOOver.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOOver) = .fin 7 ∧
    (∀ x, x ∈ dom4 →
      GenerativeViability.ExtLt (.fin 3)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
          (GenerativeViability.totalBurden dom4 coneActs coneDebit coneIface coneOMicro (coneOMicro.obs x)))) ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOMicro) = .fin 6 ∧
    GenerativeViability.classCount dom4 coneOOver < GenerativeViability.classCount dom4 coneOCond ∧
    GenerativeViability.classCount dom4 coneOCond < GenerativeViability.classCount dom4 coneOMicro ∧
    GenerativeViability.classCount dom4 coneOCond = macroBlockCount dom4 eqLeft ∧
    Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
      (GenerativeViability.worstTotalBurden dom4 coneActs coneDebit coneIface coneOCond) = .fin 3 ∧
    (Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockFalse, 3) ∧
     Viability.Kernel macroConeStage.proc macroConeStage.fullGuard (macroBlockTrue, 3)) ∧
    (∀ x : Bool × Bool, ¬ Viability.Kernel microConeStage.proc microConeStage.fullGuard (x, 3)) ∧
    (macroConeStage.floor (macroBlockFalse, 3) + macroConeStage.stepDraw (macroBlockFalse, 3) false +
      macroConeStage.ifaceDraw (macroBlockFalse, 3) = 3 ∧
     macroConeStage.floor (macroBlockTrue, 3) + macroConeStage.stepDraw (macroBlockTrue, 3) true +
      macroConeStage.ifaceDraw (macroBlockTrue, 3) = 3) := by
  have hSw := GenerativeViability.boundary_sweet_spot_sandwich dom4 (fun h => nomatch h) coneActs
    coneDebit coneIface coneIface_mono coneOOver coneOCond coneOMicro 1 3
    ⟨(false, false), .head _, rfl⟩
    (Nat.lt_succ_of_le (Nat.le_succ 3))
    rfl
    (fun _ _ _ _ _ => rfl)
  have hMacFalse := macroConeStage_kernel_of_reserve (macroBlockFalse, 3) (Nat.le_refl 3)
  have hMacTrue := macroConeStage_kernel_of_reserve (macroBlockTrue, 3) (Nat.le_refl 3)
  exact ⟨hSw.1, rfl, hSw.2.1, rfl, hSw.2.2.1, hSw.2.2.2, rfl, rfl,
    ⟨hMacFalse, hMacTrue⟩, microConeStage_exhausts_at_reserve_3.2.1, ⟨rfl, rfl⟩⟩


end OpenOntology.ScaleCondensation
