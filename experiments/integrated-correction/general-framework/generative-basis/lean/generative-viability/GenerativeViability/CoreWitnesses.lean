import GenerativeViability.CoreTheory
import GenerativeViability.CoreComposition

/-!
# Generative Viability Core Witnesses & Falsifiers (`GenerativeViability.CoreWitnesses`)

Split leaf for `GenerativeViability.Core`: `XorWitness`, `PhaseSysWitness` (`not_entails`),
and concrete falsifiers `C1–C3`.
-/

namespace GenerativeViability.Core

open Becoming
open Becoming.EndogenousHeadroomDP

/-! ### XOR Greedy Single-Probe Stall & `k = 2` Multi-Probe DP Resolution -/

section XorWitness

def xsXor : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def actsXor : List Bool := [false, true]

def xorDebit (w : Bool × Bool) (a : Bool) : ExtNat :=
  if Bool.xor (Bool.xor w.1 w.2) a then .fin 4 else .fin 0

def pXor1 : Probe (Bool × Bool) := ⟨fun w => if w.1 then 1 else 0, 1⟩
def pXor2 : Probe (Bool × Bool) := ⟨fun w => if w.2 then 1 else 0, 1⟩
def oConstXor : Partition (Bool × Bool) := ⟨fun _ => 0, 0⟩
def ifaceZeroXor : Partition (Bool × Bool) → Nat := fun _ => 0

def eqW4 (a b : Bool × Bool) : Bool :=
  CoreHelpers.boolEq a.1 b.1 && CoreHelpers.boolEq a.2 b.2

def eqBool2 : Bool → Bool → Bool := CoreHelpers.boolEq

def xorTrans (pDraw : Nat) : List (TransEntry (Bool × Bool) Bool Bool) :=
  [ ((false, false), false, false, pDraw, (false, false)),
    ((false, true),  false, false, pDraw, (false, true)),
    ((true, false),  false, true,  pDraw, (true, false)),
    ((true, true),   false, true,  pDraw, (true, true)),
    ((false, false), true,  false, pDraw, (false, false)),
    ((false, true),  true,  true,  pDraw, (false, true)),
    ((true, false),  true,  false, pDraw, (true, false)),
    ((true, true),   true,  true,  pDraw, (true, true)) ]

def xorBRem (a : Bool) (w : Bool × Bool) : ExtNat := xorDebit w a

def dInitXor : Bool × Bool → Option Nat := fun _ => some 0

theorem xor_greedy_single_probe_stalls :
    worstTotalBurden xsXor actsXor xorDebit ifaceZeroXor oConstXor = .fin 4 ∧
    worstTotalBurden xsXor actsXor xorDebit ifaceZeroXor (splitBy oConstXor pXor1) = .fin 4 ∧
    worstTotalBurden xsXor actsXor xorDebit ifaceZeroXor (splitBy oConstXor pXor2) = .fin 4 ∧
    selectProbe xsXor actsXor xorDebit ifaceZeroXor 1 oConstXor [pXor1, pXor2] [⟨0, 10, none⟩] = none ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 1 dInitXor = .fin 4 ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 0 ∧
    (∃ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ ∧
      ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 0)) ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 1 dInitXor = .fin 4 ∧
    V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 2 ∧
    (∃ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ ∧
      ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 2)) ∧
    (∀ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ →
      ¬ ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 1)) := by
  have h0 : V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 0 := rfl
  have h1 : V actsXor [false, true] actsXor xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 2 dInitXor = .fin 2 := rfl
  have hEx0 := (minHeadroom_le_iff_exists_strategy actsXor [false, true] actsXor xsXor
    xorBRem (xorTrans 0) eqW4 eqBool2 eqBool2 false false (by decide) (by decide) 2 dInitXor 0).mp
    (by rw [h0]; rfl)
  have hEx2 := (minHeadroom_le_iff_exists_strategy actsXor [false, true] actsXor xsXor
    xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 false false (by decide) (by decide) 2 dInitXor 2).mp
    (by rw [h1]; rfl)
  have hNo1 : ∀ σ : Strategy Bool Bool Bool 2, StrategyValid actsXor actsXor σ →
      ¬ ExtLe (stratDraw [false, true] xsXor xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 σ dInitXor) (.fin 1) := by
    intro σ hVal hLe
    have hLeV := (minHeadroom_le_iff_exists_strategy actsXor [false, true] actsXor xsXor
      xorBRem (xorTrans 1) eqW4 eqBool2 eqBool2 false false (by decide) (by decide) 2 dInitXor 1).mpr
      ⟨σ, hVal, hLe⟩
    rw [h1] at hLeV
    exact Bool.noConfusion hLeV
  exact ⟨rfl, rfl, rfl, rfl, rfl, h0, hEx0, rfl, h1, hEx2, hNo1⟩

end XorWitness


theorem redundant_witness_worsens_burden {X Act : Type}
    (xs : List X) (acts : List Act) (stepDebit : X → Act → ExtNat)
    (ifaceDraw : Partition X → Nat) (coordDraw : Nat)
    (O₁ O₂ : Partition X) (hRedundant : Refines xs O₁ O₂) (x : X) (hx : x ∈ xs) :
    fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) =
      fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) ∧
    ExtLe (totalBurden xs acts stepDebit ifaceDraw O₁ (O₁.obs x))
          (totalBurden xs acts stepDebit (fun _ => ifaceDraw O₁ + coordDraw)
            (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x)) ∧
    (∀ v₁ : Nat, fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) = .fin v₁ →
      0 < coordDraw →
      ExtLt (totalBurden xs acts stepDebit ifaceDraw O₁ (O₁.obs x))
            (totalBurden xs acts stepDebit (fun _ => ifaceDraw O₁ + coordDraw)
              (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x))) := by
  have hSub : ∀ y, y ∈ fiber xs O₁ (O₁.obs x) →
      y ∈ fiber xs (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) := by
    intro y hy
    obtain ⟨hyXs, hy1⟩ := mem_fiber_iff.mp hy
    have hy2 : O₂.obs y = O₂.obs x := hRedundant y hyXs x hx hy1
    exact mem_fiber_iff.mpr ⟨hyXs, (congrArg (fun a => pairCode a (O₂.obs y)) hy1).trans
      (congrArg (pairCode (O₁.obs x)) hy2)⟩
  have hSame : fiberHeadroom xs acts stepDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs x) =
      fiberHeadroom xs acts stepDebit O₁ (O₁.obs x) :=
    extLe_antisymm
      (fiberHeadroom_mono_of_refines xs acts stepDebit O₁ (prodOnt O₁ O₂)
        (prodOnt_refines_left xs O₁ O₂) x hx)
      (fiberHeadroom_mono_of_subset xs acts stepDebit hSub)
  refine ⟨hSame, ?_, ?_⟩
  · unfold totalBurden
    rw [hSame]
    exact extAdd_mono (extLe_refl _) ((CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_add_right _ _))
  · intro v₁ hv₁ hPos
    unfold totalBurden
    rw [hSame, hv₁]
    exact extAdd_fin_lt_right v₁ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hPos) (Nat.le_refl _))

theorem complementary_xor_strict_gain_witness :
    let O₁ : Partition (Bool × Bool) := ⟨fun w => if w.1 then 1 else 0, 1⟩
    let O₂ : Partition (Bool × Bool) := ⟨fun w => if w.2 then 1 else 0, 1⟩
    fiberHeadroom xsXor actsXor xorDebit O₁ (O₁.obs (false, false)) = .fin 4 ∧
    fiberHeadroom xsXor actsXor xorDebit O₂ (O₂.obs (false, false)) = .fin 4 ∧
    fiberHeadroom xsXor actsXor xorDebit (prodOnt O₁ O₂) ((prodOnt O₁ O₂).obs (false, false)) = .fin 0 ∧
    (∀ v₁₂ v₁ iface₁ coordDraw : Nat, v₁₂ ≤ v₁ →
      (v₁₂ + (iface₁ + coordDraw) < v₁ + iface₁ ↔ coordDraw < v₁ - v₁₂)) := by
  refine ⟨rfl, rfl, rfl, fun v₁₂ v₁ iface₁ coordDraw hLe => ?_⟩
  obtain ⟨g, hg⟩ := le_dest hLe
  subst hg
  have hSub : v₁₂ + g - v₁₂ = g := Naturals.add_sub_cancel_left v₁₂ g
  rw [hSub]
  have hEqL : v₁₂ + (iface₁ + coordDraw) = (v₁₂ + iface₁) + coordDraw :=
    (Nat.add_assoc v₁₂ iface₁ coordDraw).symm
  have hEqR : v₁₂ + g + iface₁ = (v₁₂ + iface₁) + g := by
    rw [Nat.add_assoc v₁₂ g iface₁, Nat.add_comm g iface₁, ← Nat.add_assoc]
  rw [hEqL, hEqR]
  exact Naturals.add_lt_add_left_iff


/-! ## 6. An Inhabited Statement for the Core `not_entails` Schemas -/


structure GenViabilitySystem (X Act : Type) where
  P : Plant X Act
  xs : List X
  acts : List Act
  ifaceDraw : Partition X → Nat
  probes : List (Probe X)
  fallback : Act
  O₀ : Partition X
  x₀ : X
  res₀ : Nat

def ClosedLoopKeepsFloorAndSplits {X Act : Type} (sys : GenViabilitySystem X Act) : Prop :=
  sys.xs ≠ [] ∧
  sys.acts ≠ [] ∧
  sys.fallback ∈ sys.acts ∧
  sys.x₀ ∈ sys.xs ∧
  (∀ x, x ∈ sys.xs → ∀ a, a ∈ sys.acts → sys.P.next x a ∈ sys.xs) ∧
  (∃ Inv : ClosedState X → Prop,
    InductiveRenewSafe sys.P sys.xs sys.acts sys.ifaceDraw sys.probes sys.fallback Inv ∧
    Inv (initClosedState sys.O₀ sys.x₀ sys.res₀)) ∧
  Viability.Kernel
    (closedLoopProcess sys.P sys.xs sys.acts sys.ifaceDraw sys.probes sys.fallback)
    (fun st => sys.P.floor ≤ st.res)
    (initClosedState sys.O₀ sys.x₀ sys.res₀) ∧
  (∃ t : Nat,
    1 ≤ (closedLoopTrace sys.P sys.xs sys.acts sys.ifaceDraw sys.probes sys.fallback sys.O₀ sys.x₀ sys.res₀ t).splitsTaken)

section PhaseSysWitness

def f3_0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def f3_1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def f3_2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

def xs3 : List (Fin 3) := [f3_0, f3_1, f3_2]
def acts2 : List Bool := [false, true]

def phasePlant : Plant (Fin 3) Bool where
  next x _ := match x.val with | 0 => f3_2 | 1 => f3_1 | _ => f3_2
  stepDraw x a := match x.val, a with
    | 0, _ => 0
    | 1, false => 0
    | 1, true => 5
    | _, false => 5
    | _, true => 0
  renewal x a := match x.val, a with
    | 0, false => 3
    | 0, true => 0
    | 1, false => 4
    | 1, true => 0
    | _, false => 0
    | _, true => 4
  infeasible x a := match x.val with
    | 0 => a
    | _ => false
  floor := 1

def phaseIface (O : Partition (Fin 3)) : Nat :=
  if Nat.ble (classCount xs3 O) 2 then 0 else 4

def phaseO₀ : Partition (Fin 3) :=
  ⟨fun x => match x.val with | 0 => 0 | 1 => 1 | _ => 1, 2⟩

def phaseProbe : Probe (Fin 3) :=
  ⟨fun x => match x.val with | 2 => 1 | _ => 0, 1⟩

def phaseOFine : Partition (Fin 3) := splitBy phaseO₀ phaseProbe

def phaseInv (st : ClosedState (Fin 3)) : Prop :=
  (st.x = f3_0 ∧ st.O = phaseO₀ ∧ 4 ≤ st.res ∧
    st.hist = [⟨0, st.res, none⟩]) ∨
  ((st.x = f3_1 ∨ st.x = f3_2) ∧ st.O = phaseO₀ ∧ 7 ≤ st.res ∧
    ∃ tail, st.hist = ⟨1, st.res, none⟩ :: tail) ∨
  ((st.x = f3_1 ∨ st.x = f3_2) ∧ st.O = phaseOFine ∧ 6 ≤ st.res ∧
    ∃ tail, st.hist = ⟨phaseOFine.obs st.x, st.res, none⟩ :: tail)

def phaseSys : GenViabilitySystem (Fin 3) Bool where
  P := phasePlant
  xs := xs3
  acts := acts2
  ifaceDraw := phaseIface
  probes := [phaseProbe]
  fallback := false
  O₀ := phaseO₀
  x₀ := f3_0
  res₀ := 4

theorem phase_probe_none_at_0 (r : Nat) :
    selectProbe xs3 acts2 phasePlant.stepDebit phaseIface 1 phaseO₀ [phaseProbe] [⟨0, r, none⟩] = none :=
  rfl

theorem phase_probe_some_at_1 (r : Nat) (hr : 6 ≤ r) (tail : ReceiptHistory) :
    selectProbe xs3 acts2 phasePlant.stepDebit phaseIface 1 phaseO₀ [phaseProbe] (⟨1, r, none⟩ :: tail) =
      some (0, phaseProbe) := by
  have hBle : Nat.ble 6 r = true := (CoreHelpers.natBle_true_iff 6 r).mpr hr
  show (if true && true && Nat.ble (1 + 1 + (0 + 4)) r then some (0, phaseProbe) else none) =
    some (0, phaseProbe)
  change (if true && true && Nat.ble 6 r then some (0, phaseProbe) else none) = some (0, phaseProbe)
  rw [hBle]
  rfl

theorem phase_probe_none_at_fine (x : Fin 3) (hx : x = f3_1 ∨ x = f3_2) (r : Nat) (tail : ReceiptHistory) :
    selectProbe xs3 acts2 phasePlant.stepDebit phaseIface 1 phaseOFine [phaseProbe]
      (⟨phaseOFine.obs x, r, none⟩ :: tail) = none := by
  rcases hx with rfl | rfl <;> rfl

theorem phaseInv_inductive :
    InductiveRenewSafe phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseInv := by
  have hIface0 : phaseIface phaseO₀ = 0 := rfl
  have hIfaceFine : phaseIface phaseOFine = 4 := rfl
  have hAct0 : selectAction xs3 acts2 phasePlant.stepDebit phaseO₀ 0 false = false := rfl
  have hAct1 : selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (phaseOFine.obs f3_1) false = false := rfl
  have hAct2 : selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (phaseOFine.obs f3_2) false = true := rfl
  have hSplit : splitBy phaseO₀ phaseProbe = phaseOFine := rfl
  have hCode1 : pairCode 1 (phaseProbe.read f3_1) = phaseOFine.obs f3_1 := rfl
  have hCode2 : pairCode 1 (phaseProbe.read f3_2) = phaseOFine.obs f3_2 := rfl
  refine ⟨fun st hInv => ?_, fun st hInv => ?_, fun st hInv => ?_⟩
  · rcases hInv with ⟨hx, hO, hRes, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩
    · unfold SafeConfigSet
      rw [hx, hO, hH]
      exact ⟨.head _, rfl, rfl, (CoreHelpers.natBle_true_iff 1 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      rcases hx with hx1 | hx2
      · rw [hx1]; exact ⟨.tail _ (.head _), rfl, rfl, (CoreHelpers.natBle_true_iff 6 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
      · rw [hx2]; exact ⟨.tail _ (.tail _ (.head _)), rfl, rfl, (CoreHelpers.natBle_true_iff 6 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      rcases hx with hx1 | hx2
      · rw [hx1]; exact ⟨.tail _ (.head _), rfl, rfl, (CoreHelpers.natBle_true_iff 5 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
      · rw [hx2]; exact ⟨.tail _ (.tail _ (.head _)), rfl, rfl, (CoreHelpers.natBle_true_iff 5 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
  · rcases hInv with ⟨hx, hO, hRes, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_0 st.res
      dsimp only
      rw [hSel, hx, hO, hH]
      dsimp only [latestObsClass, probeDebitOf]
      rw [hAct0, hIface0]
      exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
    · have h6 : 6 ≤ st.res := Nat.le_trans (by decide) hRes
      have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist =
          some (0, phaseProbe) := by
        rw [hO, hH]; exact phase_probe_some_at_1 st.res h6 tail
      dsimp only
      rw [hSel, hO, hH]
      dsimp only [latestObsClass, probeDebitOf]
      change phasePlant.infeasible st.x (selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (pairCode 1 (phaseProbe.read st.x)) false) = false ∧
        phasePlant.floor + phasePlant.stepDraw st.x (selectAction xs3 acts2 phasePlant.stepDebit phaseOFine (pairCode 1 (phaseProbe.read st.x)) false) +
          phaseIface phaseOFine + phaseProbe.probeDraw ≤ st.res
      rcases hx with hx1 | hx2
      · rw [hx1, hCode1, hAct1, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
      · rw [hx2, hCode2, hAct2, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_fine st.x hx st.res tail
      dsimp only
      rw [hSel, hO, hH]
      dsimp only [latestObsClass, probeDebitOf]
      rcases hx with hx1 | hx2
      · rw [hx1, hAct1, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
      · rw [hx2, hAct2, hIfaceFine]; exact ⟨rfl, Nat.le_trans (by decide) hRes⟩
  · rcases hInv with ⟨hx, hO, hRes, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩ | ⟨hx, hO, hRes, tail, hH⟩
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_0 st.res
      unfold closedLoopStep
      rw [hSel, hx, hO, hH]
      dsimp only [latestObsClass]
      rw [hAct0, hIface0]
      refine .inr (.inl ⟨.inr rfl, rfl, ?_, _, rfl⟩)
      change 7 ≤ (st.res - (0 + 0)) + 3
      exact Nat.add_le_add_right hRes 3
    · have h6 : 6 ≤ st.res := Nat.le_trans (by decide) hRes
      have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist =
          some (0, phaseProbe) := by
        rw [hO, hH]; exact phase_probe_some_at_1 st.res h6 tail
      unfold closedLoopStep
      rw [hSel, hO, hH]
      dsimp only [latestObsClass]
      rcases hx with hx1 | hx2
      · rw [hx1, hSplit, hCode1, hAct1, hIfaceFine]
        refine .inr (.inr ⟨.inl rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (1 + 0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4
      · rw [hx2, hSplit, hCode2, hAct2, hIfaceFine]
        refine .inr (.inr ⟨.inr rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (1 + 0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4
    · have hSel : selectProbe xs3 acts2 phasePlant.stepDebit phaseIface phasePlant.floor st.O [phaseProbe] st.hist = none := by
        rw [hO, hH]; exact phase_probe_none_at_fine st.x hx st.res tail
      unfold closedLoopStep
      rw [hSel, hO, hH]
      dsimp only [latestObsClass]
      rcases hx with hx1 | hx2
      · rw [hx1, hAct1, hIfaceFine]
        refine .inr (.inr ⟨.inl rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4
      · rw [hx2, hAct2, hIfaceFine]
        refine .inr (.inr ⟨.inr rfl, rfl, ?_, _, rfl⟩)
        change 6 ≤ (st.res - (0 + 4)) + 4
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 4

theorem closedLoopKeepsFloorAndSplits_phaseSys :
    ClosedLoopKeepsFloorAndSplits phaseSys ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [] false phaseO₀ f3_0 4 3).res < phasePlant.floor := by
  have hInit : phaseInv (initClosedState phaseO₀ f3_0 4) := .inl ⟨rfl, rfl, Nat.le_refl 4, rfl⟩
  have hClosed : ∀ x, x ∈ xs3 → ∀ a, a ∈ acts2 → phasePlant.next x a ∈ xs3 := by
    intro x _ a _
    dsimp only [phasePlant]
    cases hx : x.val with
    | zero => exact .tail _ (.tail _ (.head _))
    | succ k => cases k with
      | zero => exact .tail _ (.head _)
      | succ _ => exact .tail _ (.tail _ (.head _))
  have hRes := headroom_gated_refinement_bound_and_kernel phasePlant xs3
    acts2 phaseIface [phaseProbe] phaseO₀ f3_0 4 false
    phaseInv phaseInv_inductive hInit
  have hLaw : ClosedLoopKeepsFloorAndSplits phaseSys :=
    ⟨by decide, by decide, .head _, .head _, hClosed, ⟨phaseInv, phaseInv_inductive, hInit⟩,
     hRes.2.2, ⟨2, by decide⟩⟩
  exact ⟨hLaw, by decide⟩

end PhaseSysWitness

/-! ## 7. Concrete Falsifier Witnesses (`C1–C3`) -/

section ConcreteFalsifiers

def f2_0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def f2_1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
def xs2 : List (Fin 2) := [f2_0, f2_1]

def c1Debit (x : Fin 3) (a : Bool) : ExtNat :=
  match x.val, a with
  | 0, false => .fin 1 | 0, true => .fin 5
  | 1, false => .fin 1 | 1, true => .fin 5
  | _, false => .fin 5 | _, true => .fin 1

def c1Iface (O : Partition (Fin 3)) : Nat :=
  let k := classCount xs3 O
  if Nat.ble k 1 then 0 else if Nat.ble k 2 then 1 else 4

def c1OCoarse : Partition (Fin 3) := ⟨fun _ => 0, 1⟩
def c1OStar : Partition (Fin 3) := ⟨fun x => match x.val with | 0 => 0 | 1 => 0 | _ => 1, 2⟩
def c1OFine : Partition (Fin 3) := ⟨fun x => match x.val with | 0 => 0 | 1 => 1 | _ => 2, 3⟩

theorem c1_coarse_viable_fine_sandwich :
    (∃ x, x ∈ xs3 ∧ ExtLt (.fin 4) (extAdd (.fin 1) (totalBurden xs3 acts2 c1Debit c1Iface c1OCoarse (c1OCoarse.obs x)))) ∧
    (∀ x, x ∈ xs3 → ExtLt (.fin 4) (extAdd (.fin 1) (totalBurden xs3 acts2 c1Debit c1Iface c1OFine (c1OFine.obs x)))) ∧
    classCount xs3 c1OCoarse < classCount xs3 c1OStar ∧
    classCount xs3 c1OStar < classCount xs3 c1OFine ∧
    extAdd (.fin 1) (worstTotalBurden xs3 acts2 c1Debit c1Iface c1OStar) = .fin 3 := by
  have hMono : ∀ O₁ O₂, classCount xs3 O₁ ≤ classCount xs3 O₂ → c1Iface O₁ ≤ c1Iface O₂ := by
    intro O₁ O₂ hLe
    unfold c1Iface
    dsimp only
    cases h1a : Nat.ble (classCount xs3 O₁) 1 with
    | true => exact Nat.zero_le _
    | false =>
      cases h1b : Nat.ble (classCount xs3 O₂) 1 with
      | true =>
        have hA := (CoreHelpers.natBle_false_iff _ _).mp h1a
        have hB := (CoreHelpers.natBle_true_iff _ _).mp h1b
        exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
      | false =>
        cases h2a : Nat.ble (classCount xs3 O₁) 2 with
        | true =>
          cases Nat.ble (classCount xs3 O₂) 2 with
          | true => exact Nat.le_refl 1
          | false => exact Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_refl 4)
        | false =>
          cases h2b : Nat.ble (classCount xs3 O₂) 2 with
          | true =>
            have hA := (CoreHelpers.natBle_false_iff _ _).mp h2a
            have hB := (CoreHelpers.natBle_true_iff _ _).mp h2b
            exact absurd (Nat.le_trans hLe hB) (Nat.not_le_of_lt hA)
          | false => exact Nat.le_refl 4
  have hSw := boundary_sweet_spot_sandwich xs3 (by decide) acts2 c1Debit c1Iface hMono
    c1OCoarse c1OStar c1OFine 1 4
    ⟨f3_0, .head _, rfl⟩ (Nat.lt_succ_self 4) rfl
    (fun x hx y hy h => by
      rcases ListTests.mem_cons_iff.mp hx with rfl | hx1
      · rcases ListTests.mem_cons_iff.mp hy with rfl | hy1
        · rfl
        · rcases ListTests.mem_cons_iff.mp hy1 with rfl | hy2
          · rfl
          · rw [ListTests.mem_singleton_iff.mp hy2] at h; exact absurd h (by decide)
      · rcases ListTests.mem_cons_iff.mp hx1 with rfl | hx2
        · rcases ListTests.mem_cons_iff.mp hy with rfl | hy1
          · rfl
          · rcases ListTests.mem_cons_iff.mp hy1 with rfl | hy2
            · rfl
            · rw [ListTests.mem_singleton_iff.mp hy2] at h; exact absurd h (by decide)
        · rw [ListTests.mem_singleton_iff.mp hx2] at h ⊢
          rcases ListTests.mem_cons_iff.mp hy with rfl | hy1
          · exact absurd h (by decide)
          · rcases ListTests.mem_cons_iff.mp hy1 with rfl | hy2
            · exact absurd h (by decide)
            · rw [ListTests.mem_singleton_iff.mp hy2])
  exact ⟨hSw.1, hSw.2.1, hSw.2.2.1, hSw.2.2.2, rfl⟩

def c2Probe : Probe (Fin 2) := ⟨fun x => match x.val with | 0 => 0 | _ => 1, 2⟩
def c2O₀ : Partition (Fin 2) := ⟨fun _ => 0, 1⟩
def c2Debit (x : Fin 2) (a : Bool) : ExtNat :=
  match x.val, a with
  | 0, false => .fin 1 | 0, true => .fin 5
  | _, false => .fin 5 | _, true => .fin 1
def c2Iface (O : Partition (Fin 2)) : Nat := if Nat.ble (classCount xs2 O) 1 then 0 else 2

theorem c2_floor_aware_gate_separates_reserves :
    selectProbe xs2 acts2 c2Debit c2Iface 1 c2O₀ [c2Probe] [⟨0, 6, none⟩] = some (0, c2Probe) ∧
    selectProbe xs2 acts2 c2Debit c2Iface 1 c2O₀ [c2Probe] [⟨0, 5, none⟩] = none ∧
    selectProbe xs2 acts2 c2Debit c2Iface 1 c2O₀ [c2Probe] [⟨0, 4, none⟩] = none :=
  ⟨rfl, rfl, rfl⟩

def c3Pool : SharedPoolParams := ⟨2, 5, 3, 2, 2, 0⟩

theorem c3_duplicate_vs_complementary_and_shared_pool_gates :
    let O₁ : Partition (Fin 2) := ⟨fun x => match x.val with | 0 => 0 | _ => 1, 1⟩
    let O_dup : Partition (Fin 2) := ⟨fun x => match x.val with | 0 => 10 | _ => 20, 1⟩
    let dupDebit : Fin 2 → Unit → ExtNat := fun _ _ => .fin 1
    (totalBurden xs2 [()] dupDebit (fun _ => 1) O₁ 0 = .fin 2 ∧
     totalBurden xs2 [()] dupDebit (fun _ => 1 + 1) (prodOnt O₁ O_dup) ((prodOnt O₁ O_dup).obs f2_0) = .fin 3) ∧
    (sharedOrbitUncond c3Pool 0 = 5 ∧ sharedOrbitUncond c3Pool 1 = 4 ∧
     sharedOrbitUncond c3Pool 2 = 3 ∧ sharedOrbitUncond c3Pool 3 = 2 ∧
     sharedOrbitUncond c3Pool 4 = 1 ∧ sharedOrbitUncond c3Pool 4 < c3Pool.floor) ∧
    (postProposalOrbit c3Pool 0 = 5 ∧ postProposalOrbit c3Pool 3 = 2 ∧
     postProposalOrbit c3Pool 4 = 3 ∧ postProposalOrbit c3Pool 5 = 2 ∧
     ∀ t, c3Pool.floor ≤ postProposalOrbit c3Pool t) ∧
    (strictNonDrainOrbit c3Pool 0 = 5 ∧ strictNonDrainOrbit c3Pool 1 = 6 ∧
     ∀ t, c3Pool.R₀ ≤ strictNonDrainOrbit c3Pool t) := by
  have hPost := (postProposalHeadroomGate_preserves_floor c3Pool (by decide) (by decide)).2.2
  have hStrict := (strictNonDrainGate_rejects_net_drain c3Pool (by decide) (by decide)).2.2.2
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩,
    ⟨rfl, rfl, rfl, rfl, hPost⟩, ⟨rfl, rfl, fun t => (hStrict t).1⟩⟩

end ConcreteFalsifiers


end GenerativeViability.Core
