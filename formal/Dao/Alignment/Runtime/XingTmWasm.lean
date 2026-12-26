import Dao.Alignment.Runtime.XingLevelApiWasm
import Dao.Core.WenSemantics.XingDesc

/-!
# Verified `Xing` Term DAG Representation and Validator in WASM

**Main theorem.** `execValidateTmDagBodyOk`: Running `fnValidateTmDag` on any encoded
`TmNode` DAG refines `tmDagWf` bit-for-bit without modifying memory.

Defines the 32-byte `TmNode` linear-memory layout for all 11 `XingDesc.DTm` constructors,
topological decoding `decodeTm`, `tmMinBound` / `isClosedAtIffMinBound`, `tmHasFix`,
`tmConstsLt`, and the compiled DAG validator `fnValidateTmDag` (`fnIdx 24`).
-/

namespace Dao.Alignment.Runtime.XingTmWasm

set_option autoImplicit false
set_option genInjectivity false

open Dao.Core.Kernel.Arithmetic
open Dao.Core.WenSemantics.XingUnifiedMeta (XingLevel WallMask wallMaskToBits wallJoin wallLe)
open Dao.Core.WenSemantics.XingDesc (DTm DSig isClosedAt wallOfTm)
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.WasmAst
open Dao.Alignment.Runtime.WasmSemantics
open Dao.Alignment.Runtime.VerdictWasmScalars
open Dao.Alignment.Runtime.XingWasmCore
open Dao.Alignment.Runtime.XingLevelWasm
open Dao.Alignment.Runtime.XingLevelDecWasm
open Dao.Alignment.Runtime.XingLevelApiWasm

local infixl:65 (priority := high) " ++ " =>
  @HAppend.hAppend (List _) (List _) (List _) (@instHAppendOfAppend (List _) List.instAppend)

private theorem congr2T {α β γ : Type} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

/-! ## 1. Flat Topological `DTm` DAG Model & Pure Semantic Theorems -/

def tmNodeSize : Nat := 32
def maxTmNodes : Nat := 128
def maxSigItems : Nat := 128

/-- Flat 32-byte `DTm` node (`tag ∈ 0..10`, `a`, `b`, `c : u64`). -/
structure TmNode where
  tag : Nat
  a : Nat
  b : Nat
  c : Nat

/-- Topological well-formedness of node `i` against `numLvl` universe-level nodes. -/
def tmNodeWf (numLvl i : Nat) (n : TmNode) : Bool :=
  match n.tag with
  | 0 => true                                                  -- var a
  | 1 => Nat.blt n.a numLvl                                    -- sort (lvlIdx := a)
  | 2 => true                                                  -- const (id := a)
  | 3 => true                                                  -- ind (tag := a)
  | 4 => Nat.blt n.a i && Nat.blt n.b i                        -- pi a b
  | 5 => Nat.blt n.a i && Nat.blt n.b i                        -- lam a b
  | 6 => Nat.blt n.a i && Nat.blt n.b i                        -- app a b
  | 7 => Nat.blt n.a i && Nat.blt n.b i && Nat.blt n.c i       -- letBind a b c
  | 8 => Nat.blt n.a i && Nat.blt n.b i                        -- fix a b
  | 9 => true                                                  -- ctor a b
  | 10 => true                                                 -- recTm a
  | _ => false

def tmDagWfFrom (numLvl : Nat) : Nat → List TmNode → Bool
  | _, [] => true
  | i, n :: rest => tmNodeWf numLvl i n && tmDagWfFrom numLvl (i + 1) rest

def tmDagWf (numLvl : Nat) (tms : List TmNode) : Bool :=
  Nat.ble tms.length maxTmNodes && Nat.ble numLvl maxLevelNodes && tmDagWfFrom numLvl 0 tms

theorem tmDagWfLen {numLvl : Nat} {tms : List TmNode} (hWf : tmDagWf numLvl tms = true) :
    tms.length ≤ maxTmNodes ∧ numLvl ≤ maxLevelNodes := by
  have ⟨h12, _⟩ := andTrueIff.mp hWf
  have ⟨h1, h2⟩ := andTrueIff.mp h12
  exact ⟨(natBleTrueIff _ _).mp h1, (natBleTrueIff _ _).mp h2⟩

theorem tmDagWfGet (numLvl : Nat) :
    ∀ (tms : List TmNode) (start i : Nat) (n : TmNode),
      tmDagWfFrom numLvl start tms = true → listGetOpt tms i = some n →
      tmNodeWf numLvl (start + i) n = true
  | [], _, _, _, _, h => by cases h
  | m :: rest, start, 0, n, hWf, hGet => by
    injection hGet with hEq; rw [← hEq, Nat.add_zero]
    exact (andTrueIff.mp hWf).1
  | _ :: rest, start, i + 1, n, hWf, hGet => by
    have hRec := tmDagWfGet numLvl rest (start + 1) i n (andTrueIff.mp hWf).2 hGet
    rw [Nat.add_assoc start 1 i, Nat.add_comm 1 i, ← Nat.add_assoc start i 1] at hRec
    exact hRec

theorem tmDagWfNode {numLvl : Nat} {tms : List TmNode} {i : Nat} {n : TmNode}
    (hWf : tmDagWf numLvl tms = true) (hGet : listGetOpt tms i = some n) :
    tmNodeWf numLvl i n = true := by
  have h := tmDagWfGet numLvl tms 0 i n (andTrueIff.mp hWf).2 hGet
  rw [Nat.zero_add] at h; exact h

/-- Decode node `idx` of a topological `TmNode` DAG into `XingDesc.DTm`. -/
def decodeTmAux (lvls : List LevelNode) (tms : List TmNode) : Nat → Nat → DTm
  | 0, _ => .sort .zero
  | fuel + 1, idx =>
    match listGetOpt tms idx with
    | none => .sort .zero
    | some n =>
      match n.tag with
      | 0 => .var n.a
      | 1 => .sort (decodeLevel lvls n.a)
      | 2 => .const n.a []
      | 3 => .ind n.a []
      | 4 => .pi (decodeTmAux lvls tms fuel n.a) (decodeTmAux lvls tms fuel n.b)
      | 5 => .lam (decodeTmAux lvls tms fuel n.a) (decodeTmAux lvls tms fuel n.b)
      | 6 => .app (decodeTmAux lvls tms fuel n.a) (decodeTmAux lvls tms fuel n.b)
      | 7 => .letBind (decodeTmAux lvls tms fuel n.a) (decodeTmAux lvls tms fuel n.b) (decodeTmAux lvls tms fuel n.c)
      | 8 => .fix (decodeTmAux lvls tms fuel n.a) (decodeTmAux lvls tms fuel n.b)
      | 9 => .ctor n.a n.b []
      | 10 => .recTm n.a []
      | _ => .sort .zero

def decodeTm (lvls : List LevelNode) (tms : List TmNode) (idx : Nat) : DTm :=
  decodeTmAux lvls tms (idx + 1) idx

theorem decodeTmAuxFuelIrrel (lvls : List LevelNode) (tms : List TmNode) (numLvl : Nat)
    (hWf : tmDagWf numLvl tms = true) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 →
      decodeTmAux lvls tms f1 idx = decodeTmAux lvls tms f2 idx
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, idx, h1, h2 => by
    have h1' := Nat.le_of_lt_succ h1
    have h2' := Nat.le_of_lt_succ h2
    unfold decodeTmAux
    cases hGet : listGetOpt tms idx with
    | none => rfl
    | some n =>
      have hNWf := tmDagWfNode hWf hGet
      dsimp only
      cases hTag : n.tag with
      | zero => rfl
      | succ t1 =>
        cases t1 with
        | zero => rfl
        | succ t2 =>
          cases t2 with
          | zero => rfl
          | succ t3 =>
            cases t3 with
            | zero => rfl
            | succ t4 =>
              cases t4 with
              | zero =>
                unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                exact congr2T DTm.pi
                  (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.a (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h2'))
                  (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.b (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h2'))
              | succ t5 =>
                cases t5 with
                | zero =>
                  unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                  have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                  exact congr2T DTm.lam
                    (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.a (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h2'))
                    (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.b (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h2'))
                | succ t6 =>
                  cases t6 with
                  | zero =>
                    unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                    have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                    exact congr2T DTm.app
                      (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.a (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h2'))
                      (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.b (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h2'))
                  | succ t7 =>
                    cases t7 with
                    | zero =>
                      unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                      have ⟨hab, hc⟩ := andTrueIff.mp hNWf
                      have ⟨ha, hb⟩ := andTrueIff.mp hab
                      have hA := decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.a (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h2')
                      have hB := decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.b (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h2')
                      have hC := decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.c (Nat.lt_of_lt_of_le (natBltTrueIff.mp hc) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp hc) h2')
                      rw [hA, hB, hC]
                    | succ t8 =>
                      cases t8 with
                      | zero =>
                        unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                        have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                        exact congr2T DTm.fix
                          (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.a (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp ha) h2'))
                          (decodeTmAuxFuelIrrel lvls tms numLvl hWf f1 f2 n.b (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h1') (Nat.lt_of_lt_of_le (natBltTrueIff.mp hb) h2'))
                      | succ t9 =>
                        cases t9 with
                        | zero => rfl
                        | succ t10 =>
                          cases t10 with
                          | zero => rfl
                          | succ _ => rfl

theorem decodeTmUnfold {lvls : List LevelNode} {tms : List TmNode} {numLvl i : Nat} {n : TmNode}
    (hWf : tmDagWf numLvl tms = true) (hGet : listGetOpt tms i = some n) :
    decodeTm lvls tms i =
      match n.tag with
      | 0 => .var n.a
      | 1 => .sort (decodeLevel lvls n.a)
      | 2 => .const n.a []
      | 3 => .ind n.a []
      | 4 => .pi (decodeTm lvls tms n.a) (decodeTm lvls tms n.b)
      | 5 => .lam (decodeTm lvls tms n.a) (decodeTm lvls tms n.b)
      | 6 => .app (decodeTm lvls tms n.a) (decodeTm lvls tms n.b)
      | 7 => .letBind (decodeTm lvls tms n.a) (decodeTm lvls tms n.b) (decodeTm lvls tms n.c)
      | 8 => .fix (decodeTm lvls tms n.a) (decodeTm lvls tms n.b)
      | 9 => .ctor n.a n.b []
      | 10 => .recTm n.a []
      | _ => .sort .zero := by
  have hNWf := tmDagWfNode hWf hGet
  change ((match listGetOpt tms i with
    | none => .sort .zero
    | some n =>
      match n.tag with
      | 0 => .var n.a
      | 1 => .sort (decodeLevel lvls n.a)
      | 2 => .const n.a []
      | 3 => .ind n.a []
      | 4 => .pi (decodeTmAux lvls tms i n.a) (decodeTmAux lvls tms i n.b)
      | 5 => .lam (decodeTmAux lvls tms i n.a) (decodeTmAux lvls tms i n.b)
      | 6 => .app (decodeTmAux lvls tms i n.a) (decodeTmAux lvls tms i n.b)
      | 7 => .letBind (decodeTmAux lvls tms i n.a) (decodeTmAux lvls tms i n.b) (decodeTmAux lvls tms i n.c)
      | 8 => .fix (decodeTmAux lvls tms i n.a) (decodeTmAux lvls tms i n.b)
      | 9 => .ctor n.a n.b []
      | 10 => .recTm n.a []
      | _ => .sort .zero) : DTm) = _
  rw [hGet]; dsimp only
  cases hTag : n.tag with
  | zero => rfl
  | succ t1 =>
    cases t1 with
    | zero => rfl
    | succ t2 =>
      cases t2 with
      | zero => rfl
      | succ t3 =>
        cases t3 with
        | zero => rfl
        | succ t4 =>
          cases t4 with
          | zero =>
            unfold tmNodeWf at hNWf; rw [hTag] at hNWf
            have ⟨ha, hb⟩ := andTrueIff.mp hNWf
            exact congr2T DTm.pi
              (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.a + 1) n.a (natBltTrueIff.mp ha) (Nat.lt_succ_self _))
              (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.b + 1) n.b (natBltTrueIff.mp hb) (Nat.lt_succ_self _))
          | succ t5 =>
            cases t5 with
            | zero =>
              unfold tmNodeWf at hNWf; rw [hTag] at hNWf
              have ⟨ha, hb⟩ := andTrueIff.mp hNWf
              exact congr2T DTm.lam
                (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.a + 1) n.a (natBltTrueIff.mp ha) (Nat.lt_succ_self _))
                (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.b + 1) n.b (natBltTrueIff.mp hb) (Nat.lt_succ_self _))
            | succ t6 =>
              cases t6 with
              | zero =>
                unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                exact congr2T DTm.app
                  (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.a + 1) n.a (natBltTrueIff.mp ha) (Nat.lt_succ_self _))
                  (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.b + 1) n.b (natBltTrueIff.mp hb) (Nat.lt_succ_self _))
              | succ t7 =>
                cases t7 with
                | zero =>
                  unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                  have ⟨hab, hc⟩ := andTrueIff.mp hNWf
                  have ⟨ha, hb⟩ := andTrueIff.mp hab
                  have hA := decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.a + 1) n.a (natBltTrueIff.mp ha) (Nat.lt_succ_self _)
                  have hB := decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.b + 1) n.b (natBltTrueIff.mp hb) (Nat.lt_succ_self _)
                  have hC := decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.c + 1) n.c (natBltTrueIff.mp hc) (Nat.lt_succ_self _)
                  change DTm.letBind (decodeTmAux lvls tms i n.a) (decodeTmAux lvls tms i n.b) (decodeTmAux lvls tms i n.c) =
                    DTm.letBind (decodeTm lvls tms n.a) (decodeTm lvls tms n.b) (decodeTm lvls tms n.c)
                  rw [hA, hB, hC]; rfl
                | succ t8 =>
                  cases t8 with
                  | zero =>
                    unfold tmNodeWf at hNWf; rw [hTag] at hNWf
                    have ⟨ha, hb⟩ := andTrueIff.mp hNWf
                    exact congr2T DTm.fix
                      (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.a + 1) n.a (natBltTrueIff.mp ha) (Nat.lt_succ_self _))
                      (decodeTmAuxFuelIrrel lvls tms numLvl hWf i (n.b + 1) n.b (natBltTrueIff.mp hb) (Nat.lt_succ_self _))
                  | succ t9 =>
                    cases t9 with
                    | zero => rfl
                    | succ t10 =>
                      cases t10 with
                      | zero => rfl
                      | succ _ => rfl

/-- Minimum binder depth `tmMinBound t` required for `isClosedAt bound t = true`. -/
def natPred : Nat → Nat
  | 0 => 0
  | n + 1 => n

def tmMinBound : DTm → Nat
  | .var k => k + 1
  | .sort _ => 0
  | .const _ _ => 0
  | .ind _ _ => 0
  | .pi d c => xMax (tmMinBound d) (natPred (tmMinBound c))
  | .lam d b => xMax (tmMinBound d) (natPred (tmMinBound b))
  | .app f a => xMax (tmMinBound f) (tmMinBound a)
  | .letBind t v b => xMax (xMax (tmMinBound t) (tmMinBound v)) (natPred (tmMinBound b))
  | .fix t b => xMax (tmMinBound t) (natPred (tmMinBound b))
  | .ctor _ _ _ => 0
  | .recTm _ _ => 0

theorem natPredLeIff (a b : Nat) : natPred a ≤ b ↔ a ≤ b + 1 := by
  cases a with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ k => exact ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩

theorem xMaxLeIff (a b c : Nat) : xMax a b ≤ c ↔ (a ≤ c ∧ b ≤ c) :=
  ⟨fun h => ⟨Nat.le_trans (xMaxLeftLeC a b) h, Nat.le_trans (xMaxRightLeC a b) h⟩,
   fun ⟨ha, hb⟩ => xMaxLubC ha hb⟩

theorem xingNatBltIff : ∀ a b : Nat, Dao.Core.WenSemantics.XingUnifiedMeta.natBlt a b = true ↔ a < b := by
  intro a b
  have aux : ∀ x y : Nat, Dao.Core.WenSemantics.XingUnifiedMeta.natBle x y = true ↔ x ≤ y := by
    intro x
    induction x with
    | zero => intro y; exact ⟨fun _ => Nat.zero_le y, fun _ => rfl⟩
    | succ x' ih =>
      intro y
      cases y with
      | zero => exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
      | succ y' =>
        change Dao.Core.WenSemantics.XingUnifiedMeta.natBle x' y' = true ↔ x' + 1 ≤ y' + 1
        exact ⟨fun h => Nat.succ_le_succ ((ih y').mp h), fun h => (ih y').mpr (Nat.le_of_succ_le_succ h)⟩
  exact aux (a + 1) b

/-- Exact characterization of `XingDesc.isClosedAt` via linear-time `tmMinBound`. -/
theorem isClosedAtIffMinBound : ∀ (t : DTm) (bound : Nat),
    isClosedAt bound t = true ↔ tmMinBound t ≤ bound
  | .var k, b => xingNatBltIff k b
  | .sort _, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | .const _ _, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | .ind _ _, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | .ctor _ _ _, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | .recTm _ _, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | .pi d c, b => by
    unfold isClosedAt tmMinBound
    exact ⟨fun h => let ⟨hd, hc⟩ := andTrueIff.mp h;
        (xMaxLeIff _ _ _).mpr ⟨(isClosedAtIffMinBound d b).mp hd, (natPredLeIff _ _).mpr ((isClosedAtIffMinBound c (b + 1)).mp hc)⟩,
      fun h => let ⟨hd, hc⟩ := (xMaxLeIff _ _ _).mp h;
        andTrueIff.mpr ⟨(isClosedAtIffMinBound d b).mpr hd, (isClosedAtIffMinBound c (b + 1)).mpr ((natPredLeIff _ _).mp hc)⟩⟩
  | .lam d c, b => by
    unfold isClosedAt tmMinBound
    exact ⟨fun h => let ⟨hd, hc⟩ := andTrueIff.mp h;
        (xMaxLeIff _ _ _).mpr ⟨(isClosedAtIffMinBound d b).mp hd, (natPredLeIff _ _).mpr ((isClosedAtIffMinBound c (b + 1)).mp hc)⟩,
      fun h => let ⟨hd, hc⟩ := (xMaxLeIff _ _ _).mp h;
        andTrueIff.mpr ⟨(isClosedAtIffMinBound d b).mpr hd, (isClosedAtIffMinBound c (b + 1)).mpr ((natPredLeIff _ _).mp hc)⟩⟩
  | .app f a, b => by
    unfold isClosedAt tmMinBound
    exact ⟨fun h => let ⟨hf, ha⟩ := andTrueIff.mp h;
        (xMaxLeIff _ _ _).mpr ⟨(isClosedAtIffMinBound f b).mp hf, (isClosedAtIffMinBound a b).mp ha⟩,
      fun h => let ⟨hf, ha⟩ := (xMaxLeIff _ _ _).mp h;
        andTrueIff.mpr ⟨(isClosedAtIffMinBound f b).mpr hf, (isClosedAtIffMinBound a b).mpr ha⟩⟩
  | .letBind ty v c, b => by
    unfold isClosedAt tmMinBound
    exact ⟨fun h =>
        let ⟨htv, hc⟩ := andTrueIff.mp h
        let ⟨ht, hv⟩ := andTrueIff.mp htv
        (xMaxLeIff _ _ _).mpr ⟨(xMaxLeIff _ _ _).mpr ⟨(isClosedAtIffMinBound ty b).mp ht, (isClosedAtIffMinBound v b).mp hv⟩,
          (natPredLeIff _ _).mpr ((isClosedAtIffMinBound c (b + 1)).mp hc)⟩,
      fun h =>
        let ⟨htv, hc⟩ := (xMaxLeIff _ _ _).mp h
        let ⟨ht, hv⟩ := (xMaxLeIff _ _ _).mp htv
        andTrueIff.mpr ⟨andTrueIff.mpr ⟨(isClosedAtIffMinBound ty b).mpr ht, (isClosedAtIffMinBound v b).mpr hv⟩,
          (isClosedAtIffMinBound c (b + 1)).mpr ((natPredLeIff _ _).mp hc)⟩⟩
  | .fix ty c, b => by
    unfold isClosedAt tmMinBound
    exact ⟨fun h => let ⟨ht, hc⟩ := andTrueIff.mp h;
        (xMaxLeIff _ _ _).mpr ⟨(isClosedAtIffMinBound ty b).mp ht, (natPredLeIff _ _).mpr ((isClosedAtIffMinBound c (b + 1)).mp hc)⟩,
      fun h => let ⟨ht, hc⟩ := (xMaxLeIff _ _ _).mp h;
        andTrueIff.mpr ⟨(isClosedAtIffMinBound ty b).mpr ht, (isClosedAtIffMinBound c (b + 1)).mpr ((natPredLeIff _ _).mp hc)⟩⟩

/-- Pure predicate: term contains a `.fix` subterm. -/
def tmHasFix : DTm → Bool
  | .var _ | .sort _ | .const _ _ | .ind _ _ | .ctor _ _ _ | .recTm _ _ => false
  | .pi d c | .lam d c | .app d c => tmHasFix d || tmHasFix c
  | .letBind t v b => tmHasFix t || tmHasFix v || tmHasFix b
  | .fix _ _ => true

/-- Pure predicate: every `.const id _` in `t` satisfies `id < numSig`. -/
def tmConstsLt (numSig : Nat) : DTm → Bool
  | .var _ | .sort _ | .ind _ _ | .ctor _ _ _ | .recTm _ _ => true
  | .const id _ => Nat.blt id numSig
  | .pi d c | .lam d c | .app d c | .fix d c => tmConstsLt numSig d && tmConstsLt numSig c
  | .letBind t v b => tmConstsLt numSig t && tmConstsLt numSig v && tmConstsLt numSig b

/-! ## 2. Linear-Memory Predicates for `TmNode` DAGs and Signature Wall Tables -/

def memHasTmDag (mem : WMem) (ptr : Nat) (tms : List TmNode) : Prop :=
  ∀ i n, listGetOpt tms i = some n →
    loadU64LE mem (ptr + i * tmNodeSize + 0) = some n.tag ∧
    loadU64LE mem (ptr + i * tmNodeSize + 8) = some n.a ∧
    loadU64LE mem (ptr + i * tmNodeSize + 16) = some n.b ∧
    loadU64LE mem (ptr + i * tmNodeSize + 24) = some n.c

def memHasSigWalls (mem : WMem) (ptr : Nat) (sig : DSig) (numSig : Nat) : Prop :=
  ∀ id, id < numSig →
    loadU64LE mem (ptr + id * 8) = some (wallMaskToBits (sig.wallOf id))

theorem memHasTmDagPreserved {m1 m2 : WMem} {ptr : Nat} {tms : List TmNode} {lo hi : Nat}
    (hPres : memPreservesRange m1 m2 lo hi)
    (hLo : lo ≤ ptr) (hHi : ptr + tms.length * tmNodeSize ≤ hi)
    (hDag : memHasTmDag m1 ptr tms) :
    memHasTmDag m2 ptr tms := by
  intro i n hGet
  have hiLt := listGetOptLtLen tms i n hGet
  have hStep : (i + 1) * tmNodeSize ≤ tms.length * tmNodeSize := Nat.mul_le_mul_right tmNodeSize hiLt
  rw [Nat.succ_mul] at hStep
  have hEnd : ptr + i * tmNodeSize + 32 ≤ hi :=
    Nat.le_trans (Nat.add_assoc ptr (i * tmNodeSize) 32 ▸ Nat.add_le_add_left hStep ptr) hHi
  have hBaseLo : lo ≤ ptr + i * tmNodeSize := Nat.le_trans hLo (Nat.le_add_right ptr _)
  have ⟨h0, h8, h16, h24⟩ := hDag i n hGet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.add_zero]; rw [hPres _ hBaseLo (Nat.le_trans (Nat.add_le_add_left (natBleTrueIff 8 32 |>.mp rfl) _) hEnd)]; rw [Nat.add_zero] at h0; exact h0
  · rw [hPres _ (Nat.le_trans hBaseLo (Nat.le_add_right _ 8))
        (Nat.le_trans (Nat.add_assoc (ptr + i * tmNodeSize) 8 8 ▸ Nat.add_le_add_left (natBleTrueIff 16 32 |>.mp rfl) _) hEnd)]
    exact h8
  · rw [hPres _ (Nat.le_trans hBaseLo (Nat.le_add_right _ 16))
        (Nat.le_trans (Nat.add_assoc (ptr + i * tmNodeSize) 16 8 ▸ Nat.add_le_add_left (natBleTrueIff 24 32 |>.mp rfl) _) hEnd)]
    exact h16
  · rw [hPres _ (Nat.le_trans hBaseLo (Nat.le_add_right _ 24))
        (Nat.le_trans (Nat.add_assoc (ptr + i * tmNodeSize) 24 8 ▸ Nat.le_refl _) hEnd)]
    exact h24

/-! ## 3. `validate_tm_dag` (`fnIdx 24`) -/

-- `validate_tm_dag(tmPtr : i32, numTm : i32, numLvl : i32) -> i64`
-- Params: 0=tmPtr, 1=numTm, 2=numLvl (i32).
-- Locals: 3=i(i32), 4=addr(i32), 5=tag(i64), 6=a(i64), 7=b(i64), 8=c(i64), 9=i64(i64)
def wasmValidateTmStep : List WInstr :=
  wasmIdxAddr 0 3 tmNodeSize ++
  [ .localTee 4, .i64Load 0, .localTee 5, .i64Const 10, .i64GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 4, .i64Load 8, .localSet 6,
    .localGet 4, .i64Load 16, .localSet 7,
    .localGet 4, .i64Load 24, .localSet 8,
    .localGet 5, .i64Const 1, .i64Eq,
    .ifElse .empty
      [ .localGet 6, .i64Const maxLevelNodes, .i64GeU,
        .localGet 6, .i32WrapI64, .localGet 2, .i32GeU, .i32Or,
        .ifElse .empty [ .i64Const 0, .ret ] [] ]
      [],
    .localGet 5, .i64Const 4, .i64Eq,
    .localGet 5, .i64Const 5, .i64Eq, .i32Or,
    .localGet 5, .i64Const 6, .i64Eq, .i32Or,
    .localGet 5, .i64Const 8, .i64Eq, .i32Or,
    .ifElse .empty
      [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or,
        .ifElse .empty [ .i64Const 0, .ret ] [] ]
      [],
    .localGet 5, .i64Const 7, .i64Eq,
    .ifElse .empty
      [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or,
        .localGet 8, .localGet 9, .i64GeU, .i32Or,
        .ifElse .empty [ .i64Const 0, .ret ] [] ]
      [],
    .localGet 9, .i64Const 1, .i64Add, .localSet 9 ]

def wasmValidateTmBody : List WInstr :=
  [ .localGet 1, .i32Const maxTmNodes, .i32GtU,
    .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 0, .localGet 1, .i32Const tmNodeSize, .i32Mul, .i32Add,
    .i32Const xingCallerEnd, .i32GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .localGet 0, .i32Const xingCallerEnd, .i32GtU,
    .ifElse .empty [ .i64Const 0, .ret ] [],
    .i64Const 0, .localSet 9 ] ++
  wasmForLoop 3 1 wasmValidateTmStep ++
  [ .i64Const 1 ]

def fnValidateTmDag : WFunc :=
  { typeIdx := 5, locals := [.i32, .i32, .i64, .i64, .i64, .i64, .i64], body := wasmValidateTmBody }

theorem execValidateTmDagBodyOk (mod : WModule) (fuel ptr numLvl : Nat) (tms : List TmNode)
    (hLen : tms.length ≤ maxTmNodes)
    (hLvl : numLvl ≤ maxLevelNodes)
    (hEnd : ptr + tms.length * tmNodeSize ≤ xingCallerEnd)
    (hFuel : tms.length + 1 ≤ fuel)
    (mem : WMem) (hDag : memHasTmDag mem ptr tms) :
    ∃ lsOut,
      (tmDagWf numLvl tms = true →
        execInstrs mod fuel
            { stack := [], locals := [.i32 ptr, .i32 tms.length, .i32 numLvl] ++ fnValidateTmDag.locals.map wValDefault, mem := mem }
            wasmValidateTmBody =
          .normal { stack := [.i64 1], locals := lsOut, mem := mem }) ∧
      (tmDagWf numLvl tms = false →
        ∃ lsR,
          execInstrs mod fuel
              { stack := [], locals := [.i32 ptr, .i32 tms.length, .i32 numLvl] ++ fnValidateTmDag.locals.map wValDefault, mem := mem }
              wasmValidateTmBody =
            .ret { stack := [.i64 0], locals := lsR, mem := mem }) := by
  have hLen32 : tms.length < u32Mod := ltU32OfLePage (Nat.le_trans hLen (natBleTrueIff 128 65536 |>.mp rfl))
  have hLvl32 : numLvl < u32Mod := ltU32OfLePage (Nat.le_trans hLvl (natBleTrueIff 128 65536 |>.mp rfl))
  have hPtrLe : ptr ≤ xingCallerEnd := Nat.le_trans (Nat.le_add_right ptr _) hEnd
  have hPtr32 : ptr < u32Mod := ltU32OfLePage (Nat.le_trans hPtrLe (natBleTrueIff 32768 65536 |>.mp rfl))
  have hProd32 : tms.length * tmNodeSize < u32Mod :=
    ltU32OfLePage (Nat.le_trans (Nat.le_add_left _ ptr) (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl)))
  have hEnd32 : ptr + tms.length * tmNodeSize < u32Mod := ltU32OfLePage (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl))
  let ls0 : List WVal := [.i32 ptr, .i32 tms.length, .i32 numLvl] ++ fnValidateTmDag.locals.map wValDefault
  obtain ⟨ls9, hSet9, _⟩ := listSetSomeOfLt ls0 9 (.i64 0) (natBltTrueIff.mp rfl : 9 < 10)
  have hL9 : ls9.length = 10 := (listSetLength _ _ _ _ hSet9).trans rfl
  obtain ⟨lsInit, hSet3, _⟩ := listSetSomeOfLt ls9 3 (.i32 0) (hL9 ▸ (natBltTrueIff.mp rfl : 3 < 10))
  have hLInit := (listSetLength _ _ _ _ hSet3).trans hL9
  have hHeadOk : execInstrs mod fuel { stack := [], locals := ls0, mem := mem }
      [ .localGet 1, .i32Const maxTmNodes, .i32GtU,
        .localGet 2, .i32Const maxLevelNodes, .i32GtU, .i32Or,
        .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 0, .localGet 1, .i32Const tmNodeSize, .i32Mul, .i32Add,
        .i32Const xingCallerEnd, .i32GtU,
        .ifElse .empty [ .i64Const 0, .ret ] [],
        .localGet 0, .i32Const xingCallerEnd, .i32GtU,
        .ifElse .empty [ .i64Const 0, .ret ] [],
        .i64Const 0, .localSet 9 ] =
      .normal { stack := [], locals := ls9, mem := mem } := by
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxTmNodes] _ _ (execI32Const mod fuel maxTmNodes _ (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel tms.length maxTmNodes [] ls0 mem hLen32 (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    rw [show Nat.blt maxTmNodes tms.length = false from natBltFalseOfLe hLen]
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 2] _ _ (execLocalGet mod fuel 2 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const maxLevelNodes] _ _ (execI32Const mod fuel maxLevelNodes _ (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel numLvl maxLevelNodes _ ls0 mem hLvl32 (ltU32OfLePage (natBleTrueIff 128 65536 |>.mp rfl)))) ?_; dsimp only
    rw [show Nat.blt maxLevelNodes numLvl = false from natBltFalseOfLe hLvl]
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Or] _ _ (execI32OrBool mod fuel false false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 1] _ _ (execLocalGet mod fuel 1 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const tmNodeSize] _ _ (execI32Const mod fuel tmNodeSize _ (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Mul] _ _ (execI32Mul mod fuel tms.length tmNodeSize _ ls0 mem hLen32 (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)) hProd32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Add] _ _ (execI32Add mod fuel ptr (tms.length * tmNodeSize) [] ls0 mem hPtr32 hProd32 hEnd32)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const xingCallerEnd] _ _ (execI32Const mod fuel xingCallerEnd _ (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel (ptr + tms.length * tmNodeSize) xingCallerEnd [] ls0 mem hEnd32 (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    rw [show Nat.blt xingCallerEnd (ptr + tms.length * tmNodeSize) = false from natBltFalseOfLe hEnd]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.localGet 0] _ _ (execLocalGet mod fuel 0 _ rfl)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32Const xingCallerEnd] _ _ (execI32Const mod fuel xingCallerEnd _ (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i32GtU] _ _ (execI32GtU mod fuel ptr xingCallerEnd [] ls0 mem hPtr32 (ltU32OfLePage (natBleTrueIff 32768 65536 |>.mp rfl)))) ?_; dsimp only
    rw [show Nat.blt xingCallerEnd ptr = false from natBltFalseOfLe hPtrLe]
    refine Eq.trans (execInstrSeq mod fuel _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod fuel false [] ls0 mem)) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ [.i64Const 0] _ _ (execI64Const mod fuel 0 _ u64ModPos)) ?_; dsimp only
    exact execLocalSet mod fuel 9 _ [] ls0 ls9 mem hSet9
  have hWfPrefix : ∀ k, (∀ j n, j < k → listGetOpt tms j = some n → tmNodeWf numLvl j n = true) →
      (∀ n, listGetOpt tms k = some n → tmNodeWf numLvl k n = false → tmDagWf numLvl tms = false) := fun k _ n hGk hBad => by
    cases hW : tmDagWf numLvl tms with
    | false => rfl
    | true => exact absurd (tmDagWfNode hW hGk) (by rw [hBad]; exact Bool.noConfusion)
  have hWfAll : (∀ j n, j < tms.length → listGetOpt tms j = some n → tmNodeWf numLvl j n = true) →
      tmDagWf numLvl tms = true := by
    intro hAll
    unfold tmDagWf
    rw [natBleTrueOfLe hLen, natBleTrueOfLe hLvl, Bool.true_and, Bool.true_and]
    have aux : ∀ (xs : List TmNode) (st : Nat),
        (∀ j n, listGetOpt xs j = some n → tmNodeWf numLvl (st + j) n = true) →
        tmDagWfFrom numLvl st xs = true := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons x rest ih =>
        intro st hS
        unfold tmDagWfFrom
        have h0 := hS 0 x rfl; rw [Nat.add_zero] at h0
        rw [h0, Bool.true_and]
        exact ih (st + 1) (fun j n hGj => by
          have h1 := hS (j + 1) n hGj
          rw [Nat.add_assoc st 1 j, Nat.add_comm 1 j, ← Nat.add_assoc st j 1]; exact h1)
    exact aux tms 0 (fun j n hGj => by rw [Nat.zero_add]; exact hAll j n (listGetOptLtLen tms j n hGj) hGj)
  let Inv : Nat → List WVal → WMem → Prop := fun i ls m =>
    m = mem ∧ ls.length = 10 ∧
    listGetOpt ls 0 = some (.i32 ptr) ∧
    listGetOpt ls 1 = some (.i32 tms.length) ∧
    listGetOpt ls 2 = some (.i32 numLvl) ∧
    listGetOpt ls 9 = some (.i64 i) ∧
    (∀ j n, j < i → listGetOpt tms j = some n → tmNodeWf numLvl j n = true)
  let Done : WStepResult → Prop := fun r =>
    ∃ lsOut,
      (tmDagWf numLvl tms = true → r = .normal { stack := [], locals := lsOut, mem := mem }) ∧
      (tmDagWf numLvl tms = false → ∃ lsR, r = .ret { stack := [.i64 0], locals := lsR, mem := mem })
  have hInv0 : Inv 0 lsInit mem :=
    ⟨rfl, hLInit,
     (listGetOptSetNe _ _ 3 0 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9 (by decide)).trans rfl),
     (listGetOptSetNe _ _ 3 1 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9 (by decide)).trans rfl),
     (listGetOptSetNe _ _ 3 2 _ hSet3 (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9 (by decide)).trans rfl),
     (listGetOptSetNe _ _ 3 9 _ hSet3 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9),
     (fun _ _ h => absurd h (Nat.not_lt_zero _))⟩
  have hLoop : Done (execInstrs mod fuel { stack := [], locals := ls9, mem := mem } (wasmForLoop 3 1 wasmValidateTmStep)) := by
    apply execWasmForLoopDone mod 3 1 tms.length fuel wasmValidateTmStep Inv Done 0 hLen32
      (by rw [Nat.add_zero]; exact hFuel) ls9 lsInit mem hSet3 hInv0.2.2.2.1 hInv0
    · intro ls m hI
      rw [hI.1]
      have hT := hWfAll hI.2.2.2.2.2.2
      exact ⟨ls, (fun _ => rfl), (fun hF => by rw [hT] at hF; exact Bool.noConfusion hF)⟩
    · intro f i ls m hi _ hI hGetI hGetLim
      rw [hI.1]
      obtain ⟨n, hGn⟩ := listGetOptSomeOfLt tms i hi
      have hILt128 : i < 128 := Nat.lt_of_lt_of_le hi hLen
      have hI32 : i < u32Mod := ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hILt128) (natBleTrueIff 128 65536 |>.mp rfl))
      have hI64 : i < u64Mod := ltU64 i (natBltTrueOfLt (Nat.lt_trans hILt128 (natBltTrueIff.mp rfl : 128 < 1024)))
      have hI1_64 : i + 1 < u64Mod := ltU64 (i + 1) (natBltTrueOfLt (Nat.lt_of_le_of_lt hILt128 (natBltTrueIff.mp rfl : 128 < 1024)))
      have hI32Le : i * 32 + 32 ≤ tms.length * 32 := by
        have h1 : (i + 1) * 32 ≤ tms.length * 32 := Nat.mul_le_mul_right 32 hi; rw [Nat.succ_mul] at h1; exact h1
      have hI32_32 : i * 32 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 32) hI32Le)
          (Nat.le_trans (Nat.le_add_left _ ptr) (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
      have hAddr32 : ptr + i * 32 < u32Mod :=
        ltU32OfLePage (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ 32) ptr)
          (Nat.le_trans (Nat.add_assoc ptr (i * 32) 32 ▸ Nat.add_le_add_left hI32Le ptr) (Nat.le_trans hEnd (natBleTrueIff 32768 65536 |>.mp rfl))))
      have ⟨hLdT, hLdA, hLdB, hLdC⟩ := hDag i n hGn
      have hTLt : n.tag < u64Mod := loadU64LELt hLdT
      have hALt : n.a < u64Mod := loadU64LELt hLdA
      have hBLt : n.b < u64Mod := loadU64LELt hLdB
      have hCLt : n.c < u64Mod := loadU64LELt hLdC
      have hL := hI.2.1
      have hG0 := hI.2.2.1
      have hG1 := hI.2.2.2.1
      have hG2 := hI.2.2.2.2.1
      have hG9 := hI.2.2.2.2.2.1
      obtain ⟨ls4, hSet4, _⟩ := listSetSomeOfLt ls 4 (.i32 (ptr + i * 32)) (hL ▸ (natBltTrueIff.mp rfl : 4 < 10))
      have hL4 := (listSetLength _ _ _ _ hSet4).trans hL
      obtain ⟨ls5, hSet5, _⟩ := listSetSomeOfLt ls4 5 (.i64 n.tag) (hL4 ▸ (natBltTrueIff.mp rfl : 5 < 10))
      have hL5 := (listSetLength _ _ _ _ hSet5).trans hL4
      have hTagPre : execInstrs mod f { stack := [], locals := ls, mem := mem }
          (wasmIdxAddr 0 3 tmNodeSize ++ [.localTee 4, .i64Load 0, .localTee 5, .i64Const 10, .i64GtU]) =
          .normal { stack := [.i32 (cond (Nat.blt 10 n.tag) 1 0)], locals := ls5, mem := mem } := by
        refine Eq.trans (execInstrSeq mod f _ (wasmIdxAddr 0 3 tmNodeSize) _ _
          (execIdxAddr mod f 0 3 tmNodeSize ptr i [] ls mem hG0 hGetI hPtr32 hI32 (ltU32OfLePage (natBleTrueIff 32 65536 |>.mp rfl)) hI32_32 hAddr32)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 4] _ _ (execLocalTee mod f 4 _ [] ls ls4 mem hSet4)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Load 0] _ _ (execI64Load mod f 0 (ptr + i * 32) n.tag [] ls4 mem hAddr32 (by rw [Nat.add_zero]; exact hLdT))) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.localTee 5] _ _ (execLocalTee mod f 5 _ [] ls4 ls5 mem hSet5)) ?_; dsimp only
        refine Eq.trans (execInstrSeq mod f _ [.i64Const 10] _ _ (execI64Const mod f 10 _ (ltU64 10 rfl))) ?_; dsimp only
        exact execI64GtU mod f n.tag 10 [] ls5 mem hTLt (ltU64 10 rfl)
      cases hGt10 : Nat.blt 10 n.tag with
      | true =>
        have hBad : tmNodeWf numLvl i n = false := by
          have h11 : 10 < n.tag := natBltTrueIff.mp hGt10
          unfold tmNodeWf
          match hT : n.tag with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rw [hT] at h11; cases (natBltTrueOfLt h11)
          | _ + 11 => rfl
        have hWfF := hWfPrefix i hI.2.2.2.2.2.2 n hGn hBad
        refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls5, mem := mem }, ?_,
          ⟨ls5, (fun hT => by rw [hWfF] at hT; exact Bool.noConfusion hT), (fun _ => ⟨ls5, rfl⟩)⟩⟩)
        unfold wasmValidateTmStep
        change execInstrs mod f { stack := [], locals := ls, mem := mem }
          (((wasmIdxAddr 0 3 tmNodeSize ++ [.localTee 4, .i64Load 0, .localTee 5, .i64Const 10, .i64GtU]) ++
            [.ifElse .empty [.i64Const 0, .ret] []]) ++ _) = _
        apply execInstrsAppendRet
        refine Eq.trans (execInstrSeq mod f _ _ _ _ hTagPre) ?_; dsimp only
        rw [hGt10]
        exact execGuardRetZero mod f true [] ls5 mem
      | false =>
        obtain ⟨ls6, hSet6, _⟩ := listSetSomeOfLt ls5 6 (.i64 n.a) (hL5 ▸ (natBltTrueIff.mp rfl : 6 < 10))
        have hL6 := (listSetLength _ _ _ _ hSet6).trans hL5
        obtain ⟨ls7, hSet7, _⟩ := listSetSomeOfLt ls6 7 (.i64 n.b) (hL6 ▸ (natBltTrueIff.mp rfl : 7 < 10))
        have hL7 := (listSetLength _ _ _ _ hSet7).trans hL6
        obtain ⟨ls8, hSet8, _⟩ := listSetSomeOfLt ls7 8 (.i64 n.c) (hL7 ▸ (natBltTrueIff.mp rfl : 8 < 10))
        have hL8 := (listSetLength _ _ _ _ hSet8).trans hL7
        have hPre8 : ∀ k, (k < 4 ∨ 8 < k) → listGetOpt ls8 k = listGetOpt ls k := fun k hk => by
          have hNe : ∀ m, 4 ≤ m → m ≤ 8 → k ≠ m := fun m h4 h8 hEq => by
            subst hEq; cases hk with
            | inl h => exact absurd (Nat.lt_of_le_of_lt h4 h) (Nat.lt_irrefl _)
            | inr h => exact absurd (Nat.lt_of_lt_of_le h h8) (Nat.lt_irrefl _)
          exact (listGetOptSetNe _ _ 8 k _ hSet8 (hNe 8 (natBleTrueIff 4 8 |>.mp rfl) (Nat.le_refl 8))).trans
            ((listGetOptSetNe _ _ 7 k _ hSet7 (hNe 7 (natBleTrueIff 4 7 |>.mp rfl) (natBleTrueIff 7 8 |>.mp rfl))).trans
            ((listGetOptSetNe _ _ 6 k _ hSet6 (hNe 6 (natBleTrueIff 4 6 |>.mp rfl) (natBleTrueIff 6 8 |>.mp rfl))).trans
            ((listGetOptSetNe _ _ 5 k _ hSet5 (hNe 5 (natBleTrueIff 4 5 |>.mp rfl) (natBleTrueIff 5 8 |>.mp rfl))).trans
            (listGetOptSetNe _ _ 4 k _ hSet4 (hNe 4 (Nat.le_refl 4) (natBleTrueIff 4 8 |>.mp rfl))))))
        have hG2_8 : listGetOpt ls8 2 = some (.i32 numLvl) := (hPre8 2 (Or.inl (natBltTrueIff.mp rfl))).trans hG2
        have hG5_8 : listGetOpt ls8 5 = some (.i64 n.tag) :=
          (listGetOptSetNe _ _ 8 5 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 5 _ hSet7 (by decide)).trans
          ((listGetOptSetNe _ _ 6 5 _ hSet6 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet5)))
        have hG6_8 : listGetOpt ls8 6 = some (.i64 n.a) :=
          (listGetOptSetNe _ _ 8 6 _ hSet8 (by decide)).trans ((listGetOptSetNe _ _ 7 6 _ hSet7 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet6))
        have hG7_8 : listGetOpt ls8 7 = some (.i64 n.b) :=
          (listGetOptSetNe _ _ 8 7 _ hSet8 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet7)
        have hG8_8 : listGetOpt ls8 8 = some (.i64 n.c) := listGetOptSetSelf _ _ _ _ hSet8
        have hG9_8 : listGetOpt ls8 9 = some (.i64 i) := (hPre8 9 (Or.inr (natBltTrueIff.mp rfl))).trans hG9
        have hLoadAll : execInstrs mod f { stack := [], locals := ls, mem := mem }
            (wasmIdxAddr 0 3 tmNodeSize ++
             [ .localTee 4, .i64Load 0, .localTee 5, .i64Const 10, .i64GtU,
               .ifElse .empty [ .i64Const 0, .ret ] [],
               .localGet 4, .i64Load 8, .localSet 6,
               .localGet 4, .i64Load 16, .localSet 7,
               .localGet 4, .i64Load 24, .localSet 8 ]) =
            .normal { stack := [], locals := ls8, mem := mem } := by
          change execInstrs mod f { stack := [], locals := ls, mem := mem }
            ((wasmIdxAddr 0 3 tmNodeSize ++ [.localTee 4, .i64Load 0, .localTee 5, .i64Const 10, .i64GtU]) ++
             [ .ifElse .empty [ .i64Const 0, .ret ] [],
               .localGet 4, .i64Load 8, .localSet 6,
               .localGet 4, .i64Load 16, .localSet 7,
               .localGet 4, .i64Load 24, .localSet 8 ]) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hTagPre) ?_; dsimp only
          rw [hGt10]
          refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty [.i64Const 0, .ret] []] _ _ (execGuardRetZero mod f false [] ls5 mem)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4)))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 8] _ _ (execI64Load mod f 8 (ptr + i * 32) n.a [] ls5 mem hAddr32 hLdA)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 6] _ _ (execLocalSet mod f 6 _ [] ls5 ls6 mem hSet6)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ ((listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 16] _ _ (execI64Load mod f 16 (ptr + i * 32) n.b [] ls6 mem hAddr32 hLdB)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localSet 7] _ _ (execLocalSet mod f 7 _ [] ls6 ls7 mem hSet7)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 4] _ _ (execLocalGet mod f 4 _ ((listGetOptSetNe _ _ 7 4 _ hSet7 (by decide)).trans ((listGetOptSetNe _ _ 6 4 _ hSet6 (by decide)).trans ((listGetOptSetNe _ _ 5 4 _ hSet5 (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet4)))))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Load 24] _ _ (execI64Load mod f 24 (ptr + i * 32) n.c [] ls7 mem hAddr32 hLdC)) ?_; dsimp only
          exact execLocalSet mod f 8 _ [] ls7 ls8 mem hSet8
        -- Check the three tag-conditional guards
        have hCheck1 : execInstrs mod f { stack := [], locals := ls8, mem := mem }
            [.localGet 5, .i64Const 1, .i64Eq] = .normal { stack := [.i32 (cond (natEq n.tag 1) 1 0)], locals := ls8, mem := mem } := by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5_8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
          exact execI64Eq mod f n.tag 1 [] ls8 mem hTLt (ltU64 1 rfl)
        let isBin : Bool := natEq n.tag 4 || natEq n.tag 5 || natEq n.tag 6 || natEq n.tag 8
        have hCheckBin : execInstrs mod f { stack := [], locals := ls8, mem := mem }
            [.localGet 5, .i64Const 4, .i64Eq,
             .localGet 5, .i64Const 5, .i64Eq, .i32Or,
             .localGet 5, .i64Const 6, .i64Eq, .i32Or,
             .localGet 5, .i64Const 8, .i64Eq, .i32Or] =
            .normal { stack := [.i32 (cond isBin 1 0)], locals := ls8, mem := mem } := by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5_8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 4] _ _ (execI64Const mod f 4 _ (ltU64 4 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 4 [] ls8 mem hTLt (ltU64 4 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5_8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 5] _ _ (execI64Const mod f 5 _ (ltU64 5 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 5 _ ls8 mem hTLt (ltU64 5 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (natEq n.tag 4) (natEq n.tag 5) [] ls8 mem)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5_8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 6] _ _ (execI64Const mod f 6 _ (ltU64 6 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 6 _ ls8 mem hTLt (ltU64 6 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (natEq n.tag 4 || natEq n.tag 5) (natEq n.tag 6) [] ls8 mem)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5_8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 8] _ _ (execI64Const mod f 8 _ (ltU64 8 rfl))) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Eq] _ _ (execI64Eq mod f n.tag 8 _ ls8 mem hTLt (ltU64 8 rfl))) ?_; dsimp only
          exact execI32OrBool mod f (natEq n.tag 4 || natEq n.tag 5 || natEq n.tag 6) (natEq n.tag 8) [] ls8 mem
        have hCheck7 : execInstrs mod f { stack := [], locals := ls8, mem := mem }
            [.localGet 5, .i64Const 7, .i64Eq] = .normal { stack := [.i32 (cond (natEq n.tag 7) 1 0)], locals := ls8, mem := mem } := by
          refine Eq.trans (execInstrSeq mod f _ [.localGet 5] _ _ (execLocalGet mod f 5 _ hG5_8)) ?_; dsimp only
          refine Eq.trans (execInstrSeq mod f _ [.i64Const 7] _ _ (execI64Const mod f 7 _ (ltU64 7 rfl))) ?_; dsimp only
          exact execI64Eq mod f n.tag 7 [] ls8 mem hTLt (ltU64 7 rfl)
        -- Evaluate the three checks in sequence: either all pass (tmNodeWf = true) or one returns 0 (tmNodeWf = false)
        have hGuards :
            (tmNodeWf numLvl i n = true →
              execInstrs mod f { stack := [], locals := ls8, mem := mem }
                [ .localGet 5, .i64Const 1, .i64Eq,
                  .ifElse .empty [ .localGet 6, .i64Const maxLevelNodes, .i64GeU, .localGet 6, .i32WrapI64, .localGet 2, .i32GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                  .localGet 5, .i64Const 4, .i64Eq,
                  .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                  .localGet 5, .i64Const 6, .i64Eq, .i32Or,
                  .localGet 5, .i64Const 8, .i64Eq, .i32Or,
                  .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                  .localGet 5, .i64Const 7, .i64Eq,
                  .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .localGet 8, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [] ] =
                .normal { stack := [], locals := ls8, mem := mem }) ∧
            (tmNodeWf numLvl i n = false →
              execInstrs mod f { stack := [], locals := ls8, mem := mem }
                [ .localGet 5, .i64Const 1, .i64Eq,
                  .ifElse .empty [ .localGet 6, .i64Const maxLevelNodes, .i64GeU, .localGet 6, .i32WrapI64, .localGet 2, .i32GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                  .localGet 5, .i64Const 4, .i64Eq,
                  .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                  .localGet 5, .i64Const 6, .i64Eq, .i32Or,
                  .localGet 5, .i64Const 8, .i64Eq, .i32Or,
                  .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                  .localGet 5, .i64Const 7, .i64Eq,
                  .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .localGet 8, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [] ] =
                .ret { stack := [.i64 0], locals := ls8, mem := mem }) := by
          have hTLe10 : n.tag ≤ 10 := by
            cases Nat.lt_or_ge 10 n.tag with
            | inl h => exact absurd (natBltTrueOfLt h) (by rw [hGt10]; exact Bool.noConfusion)
            | inr h => exact h
          have hRunG1 : ∀ b, Nat.ble numLvl n.a = b →
              execInstrs mod f { stack := [], locals := ls8, mem := mem }
                [ .localGet 6, .i64Const maxLevelNodes, .i64GeU,
                  .localGet 6, .i32WrapI64, .localGet 2, .i32GeU, .i32Or,
                  .ifElse .empty [ .i64Const 0, .ret ] [] ] =
              if b then .ret { stack := [.i64 0], locals := ls8, mem := mem }
              else .normal { stack := [], locals := ls8, mem := mem } := fun b hb => by
            refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const maxLevelNodes] _ _ (execI64Const mod f maxLevelNodes _ (ltU64 128 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64GeU] _ _ (execI64GeU mod f n.a maxLevelNodes [] ls8 mem hALt (ltU64 128 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32WrapI64] _ _ (execI32WrapI64Any mod f n.a _ ls8 mem)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 2] _ _ (execLocalGet mod f 2 _ hG2_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32GeU] _ _ (execI32GeU mod f (n.a % u32Mod) numLvl _ ls8 mem (Nat.mod_lt _ u32ModPos) hLvl32)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (Nat.ble maxLevelNodes n.a) (Nat.ble numLvl (n.a % u32Mod)) [] ls8 mem)) ?_; dsimp only
            have hOrEq : (Nat.ble maxLevelNodes n.a || Nat.ble numLvl (n.a % u32Mod)) = b := by
              cases Nat.lt_or_ge n.a maxLevelNodes with
              | inr hGe =>
                rw [natBleTrueOfLe hGe, Bool.true_or]
                exact (hb.symm.trans (natBleTrueOfLe (Nat.le_trans hLvl hGe))).symm
              | inl hLt =>
                rw [natBleFalseOfGt hLt, Bool.false_or, natModEqOfLt (ltU32OfLePage (Nat.le_trans (Nat.le_of_lt hLt) (natBleTrueIff 128 65536 |>.mp rfl)))]
                exact hb
            rw [hOrEq]; cases b <;> exact execGuardRetZero mod f _ [] ls8 mem
          have hRunGBin : ∀ b, (Nat.ble i n.a || Nat.ble i n.b) = b →
              execInstrs mod f { stack := [], locals := ls8, mem := mem }
                [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] =
              if b then .ret { stack := [.i64 0], locals := ls8, mem := mem }
              else .normal { stack := [], locals := ls8, mem := mem } := fun b hb => by
            refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64GeU] _ _ (execI64GeU mod f n.a i [] ls8 mem hALt hI64)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64GeU] _ _ (execI64GeU mod f n.b i _ ls8 mem hBLt hI64)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (Nat.ble i n.a) (Nat.ble i n.b) [] ls8 mem)) ?_; dsimp only
            rw [hb]; cases b <;> exact execGuardRetZero mod f _ [] ls8 mem
          have hRunG7 : ∀ b, (Nat.ble i n.a || Nat.ble i n.b || Nat.ble i n.c) = b →
              execInstrs mod f { stack := [], locals := ls8, mem := mem }
                [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or,
                  .localGet 8, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] =
              if b then .ret { stack := [.i64 0], locals := ls8, mem := mem }
              else .normal { stack := [], locals := ls8, mem := mem } := fun b hb => by
            refine Eq.trans (execInstrSeq mod f _ [.localGet 6] _ _ (execLocalGet mod f 6 _ hG6_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64GeU] _ _ (execI64GeU mod f n.a i [] ls8 mem hALt hI64)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 7] _ _ (execLocalGet mod f 7 _ hG7_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64GeU] _ _ (execI64GeU mod f n.b i _ ls8 mem hBLt hI64)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (Nat.ble i n.a) (Nat.ble i n.b) [] ls8 mem)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 8] _ _ (execLocalGet mod f 8 _ hG8_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64GeU] _ _ (execI64GeU mod f n.c i _ ls8 mem hCLt hI64)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i32Or] _ _ (execI32OrBool mod f (Nat.ble i n.a || Nat.ble i n.b) (Nat.ble i n.c) [] ls8 mem)) ?_; dsimp only
            rw [hb]; cases b <;> exact execGuardRetZero mod f _ [] ls8 mem
          have hSkipBlock : ∀ (tb1 tb2 tb3 : List WInstr) (b1 b2 b3 : Bool),
              natEq n.tag 1 = b1 → isBin = b2 → natEq n.tag 7 = b3 →
              b1 = false → b2 = false → b3 = false →
              execInstrs mod f { stack := [], locals := ls8, mem := mem }
                [ .localGet 5, .i64Const 1, .i64Eq, .ifElse .empty tb1 [],
                  .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                  .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or, .ifElse .empty tb2 [],
                  .localGet 5, .i64Const 7, .i64Eq, .ifElse .empty tb3 [] ] =
              .normal { stack := [], locals := ls8, mem := mem } := fun tb1 tb2 tb3 b1 b2 b3 h1 h2 h3 hb1 hb2 hb3 => by
            subst hb1; subst hb2; subst hb3
            change execInstrs mod f { stack := [], locals := ls8, mem := mem }
              ([ .localGet 5, .i64Const 1, .i64Eq ] ++ ([.ifElse .empty tb1 []] ++
               ([ .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                  .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or ] ++
                ([.ifElse .empty tb2 []] ++ ([ .localGet 5, .i64Const 7, .i64Eq ] ++ [.ifElse .empty tb3 []]))))) = _
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck1) ?_; dsimp only
            rw [h1]; dsimp only [cond]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty tb1 []] _ _ (by rw [execIfElseFalse mod f 0 [] ls8 mem .empty tb1 [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheckBin) ?_; dsimp only
            rw [h2]; dsimp only [cond]
            refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty tb2 []] _ _ (by rw [execIfElseFalse mod f 0 [] ls8 mem .empty tb2 [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck7) ?_; dsimp only
            rw [h3]; dsimp only [cond]
            rw [execIfElseFalse mod f 0 [] ls8 mem .empty tb3 [] rfl, execInstrsNil]; rfl
          have hTagBinCase : natEq n.tag 1 = false → isBin = true → natEq n.tag 7 = false →
              tmNodeWf numLvl i n = (Nat.blt n.a i && Nat.blt n.b i) →
              (tmNodeWf numLvl i n = true →
                execInstrs mod f { stack := [], locals := ls8, mem := mem }
                  [ .localGet 5, .i64Const 1, .i64Eq, .ifElse .empty [ .localGet 6, .i64Const maxLevelNodes, .i64GeU, .localGet 6, .i32WrapI64, .localGet 2, .i32GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                    .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                    .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or,
                    .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                    .localGet 5, .i64Const 7, .i64Eq,
                    .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .localGet 8, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [] ] =
                .normal { stack := [], locals := ls8, mem := mem }) ∧
              (tmNodeWf numLvl i n = false →
                execInstrs mod f { stack := [], locals := ls8, mem := mem }
                  [ .localGet 5, .i64Const 1, .i64Eq, .ifElse .empty [ .localGet 6, .i64Const maxLevelNodes, .i64GeU, .localGet 6, .i32WrapI64, .localGet 2, .i32GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                    .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                    .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or,
                    .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [],
                    .localGet 5, .i64Const 7, .i64Eq,
                    .ifElse .empty [ .localGet 6, .localGet 9, .i64GeU, .localGet 7, .localGet 9, .i64GeU, .i32Or, .localGet 8, .localGet 9, .i64GeU, .i32Or, .ifElse .empty [ .i64Const 0, .ret ] [] ] [] ] =
                .ret { stack := [.i64 0], locals := ls8, mem := mem }) := fun h1 h2 h3 hWfEq => by
            refine ⟨fun hT => ?_, fun hF => ?_⟩
            · rw [hWfEq] at hT
              have ⟨ha, hb⟩ := andTrueIff.mp hT
              have hOrF : (Nat.ble i n.a || Nat.ble i n.b) = false := by
                rw [natBleFalseOfGt (natBltTrueIff.mp ha), natBleFalseOfGt (natBltTrueIff.mp hb)]; rfl
              change execInstrs mod f { stack := [], locals := ls8, mem := mem }
                ([ .localGet 5, .i64Const 1, .i64Eq ] ++ ([.ifElse .empty _ []] ++
                 ([ .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                    .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or ] ++
                  ([.ifElse .empty _ []] ++ ([ .localGet 5, .i64Const 7, .i64Eq ] ++ [.ifElse .empty _ []]))))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck1) ?_; dsimp only
              rw [h1]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheckBin) ?_; dsimp only
              rw [h2]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by rw [execIfElseTrue mod f 1 [] ls8 mem .empty _ [] (by decide), hRunGBin false hOrF]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck7) ?_; dsimp only
              rw [h3]; dsimp only [cond]
              rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl
            · rw [hWfEq] at hF
              have hOrT : (Nat.ble i n.a || Nat.ble i n.b) = true := by
                cases Nat.lt_or_ge n.a i with
                | inr hGe => rw [natBleTrueOfLe hGe]; rfl
                | inl ha =>
                  cases Nat.lt_or_ge n.b i with
                  | inr hGe => rw [natBleTrueOfLe hGe, Bool.or_true]
                  | inl hb => rw [natBltTrueOfLt ha, natBltTrueOfLt hb] at hF; exact Bool.noConfusion hF
              change execInstrs mod f { stack := [], locals := ls8, mem := mem }
                ([ .localGet 5, .i64Const 1, .i64Eq ] ++ ([.ifElse .empty _ []] ++
                 (([ .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                     .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or ] ++
                   [.ifElse .empty _ []]) ++ _))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck1) ?_; dsimp only
              rw [h1]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              apply execInstrsAppendRet
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheckBin) ?_; dsimp only
              rw [h2]; dsimp only [cond]
              rw [execIfElseTrue mod f 1 [] ls8 mem .empty _ [] (by decide), hRunGBin true hOrT]; rfl
          match hT : n.tag with
          | 0 => exact ⟨fun _ => hSkipBlock _ _ _ false false false (by rw [hT]; rfl) (by change isBin = false; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) rfl rfl rfl,
                  fun hF => by unfold tmNodeWf at hF; rw [hT] at hF; exact Bool.noConfusion hF⟩
          | 2 => exact ⟨fun _ => hSkipBlock _ _ _ false false false (by rw [hT]; rfl) (by change isBin = false; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) rfl rfl rfl,
                  fun hF => by unfold tmNodeWf at hF; rw [hT] at hF; exact Bool.noConfusion hF⟩
          | 3 => exact ⟨fun _ => hSkipBlock _ _ _ false false false (by rw [hT]; rfl) (by change isBin = false; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) rfl rfl rfl,
                  fun hF => by unfold tmNodeWf at hF; rw [hT] at hF; exact Bool.noConfusion hF⟩
          | 9 => exact ⟨fun _ => hSkipBlock _ _ _ false false false (by rw [hT]; rfl) (by change isBin = false; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) rfl rfl rfl,
                  fun hF => by unfold tmNodeWf at hF; rw [hT] at hF; exact Bool.noConfusion hF⟩
          | 10 => exact ⟨fun _ => hSkipBlock _ _ _ false false false (by rw [hT]; rfl) (by change isBin = false; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) rfl rfl rfl,
                  fun hF => by unfold tmNodeWf at hF; rw [hT] at hF; exact Bool.noConfusion hF⟩
          | 4 => exact hTagBinCase (by rw [hT]; rfl) (by change isBin = true; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmNodeWf; rw [hT])
          | 5 => exact hTagBinCase (by rw [hT]; rfl) (by change isBin = true; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmNodeWf; rw [hT])
          | 6 => exact hTagBinCase (by rw [hT]; rfl) (by change isBin = true; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmNodeWf; rw [hT])
          | 8 => exact hTagBinCase (by rw [hT]; rfl) (by change isBin = true; dsimp only [isBin]; rw [hT]; rfl) (by rw [hT]; rfl) (by unfold tmNodeWf; rw [hT])
          | 1 =>
            refine ⟨fun hT1 => ?_, fun hF1 => ?_⟩
            · unfold tmNodeWf at hT1; rw [hT] at hT1
              have hBleF : Nat.ble numLvl n.a = false := natBleFalseOfGt (natBltTrueIff.mp hT1)
              change execInstrs mod f { stack := [], locals := ls8, mem := mem }
                ([ .localGet 5, .i64Const 1, .i64Eq ] ++ ([.ifElse .empty _ []] ++
                 ([ .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                    .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or ] ++
                  ([.ifElse .empty _ []] ++ ([ .localGet 5, .i64Const 7, .i64Eq ] ++ [.ifElse .empty _ []]))))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck1) ?_; dsimp only
              rw [hT]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by change execInstrs mod f { stack := [.i32 1], locals := ls8, mem := mem } _ = _; rw [execIfElseTrue mod f 1 [] ls8 mem .empty _ [] (by decide), hRunG1 false hBleF]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheckBin) ?_; dsimp only
              rw [show isBin = false by dsimp only [isBin]; rw [hT]; rfl]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck7) ?_; dsimp only
              rw [hT]; change execInstrs mod f { stack := [.i32 0], locals := ls8, mem := mem } _ = _
              rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl
            · unfold tmNodeWf at hF1; rw [hT] at hF1
              have hBleT : Nat.ble numLvl n.a = true := by
                cases Nat.lt_or_ge n.a numLvl with
                | inl h => rw [natBltTrueOfLt h] at hF1; exact Bool.noConfusion hF1
                | inr h => exact natBleTrueOfLe h
              change execInstrs mod f { stack := [], locals := ls8, mem := mem }
                (([ .localGet 5, .i64Const 1, .i64Eq ] ++ [.ifElse .empty _ []]) ++ _) = _
              apply execInstrsAppendRet
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck1) ?_; dsimp only
              rw [hT]; change execInstrs mod f { stack := [.i32 1], locals := ls8, mem := mem } _ = _
              rw [execIfElseTrue mod f 1 [] ls8 mem .empty _ [] (by decide), hRunG1 true hBleT]; rfl
          | 7 =>
            refine ⟨fun hT7 => ?_, fun hF7 => ?_⟩
            · unfold tmNodeWf at hT7; rw [hT] at hT7
              have ⟨hab, hc⟩ := andTrueIff.mp hT7
              have ⟨ha, hb⟩ := andTrueIff.mp hab
              have hOrF : (Nat.ble i n.a || Nat.ble i n.b || Nat.ble i n.c) = false := by
                rw [natBleFalseOfGt (natBltTrueIff.mp ha), natBleFalseOfGt (natBltTrueIff.mp hb), natBleFalseOfGt (natBltTrueIff.mp hc)]; rfl
              change execInstrs mod f { stack := [], locals := ls8, mem := mem }
                ([ .localGet 5, .i64Const 1, .i64Eq ] ++ ([.ifElse .empty _ []] ++
                 ([ .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                    .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or ] ++
                  ([.ifElse .empty _ []] ++ ([ .localGet 5, .i64Const 7, .i64Eq ] ++ [.ifElse .empty _ []]))))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck1) ?_; dsimp only
              rw [hT]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by change execInstrs mod f { stack := [.i32 0], locals := ls8, mem := mem } _ = _; rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheckBin) ?_; dsimp only
              rw [show isBin = false by dsimp only [isBin]; rw [hT]; rfl]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck7) ?_; dsimp only
              rw [hT]; change execInstrs mod f { stack := [.i32 1], locals := ls8, mem := mem } _ = _
              rw [execIfElseTrue mod f 1 [] ls8 mem .empty _ [] (by decide), hRunG7 false hOrF]; rfl
            · unfold tmNodeWf at hF7; rw [hT] at hF7
              have hOrT : (Nat.ble i n.a || Nat.ble i n.b || Nat.ble i n.c) = true := by
                cases Nat.lt_or_ge n.a i with
                | inr hGe => rw [natBleTrueOfLe hGe]; rfl
                | inl ha =>
                  cases Nat.lt_or_ge n.b i with
                  | inr hGe => rw [natBleTrueOfLe hGe, Bool.or_true]; rfl
                  | inl hb =>
                    cases Nat.lt_or_ge n.c i with
                    | inr hGe => rw [natBleTrueOfLe hGe, Bool.or_true]
                    | inl hc => rw [natBltTrueOfLt ha, natBltTrueOfLt hb, natBltTrueOfLt hc] at hF7; exact Bool.noConfusion hF7
              change execInstrs mod f { stack := [], locals := ls8, mem := mem }
                ([ .localGet 5, .i64Const 1, .i64Eq ] ++ ([.ifElse .empty _ []] ++
                 ([ .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                    .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or ] ++
                  ([.ifElse .empty _ []] ++ ([ .localGet 5, .i64Const 7, .i64Eq ] ++ [.ifElse .empty _ []]))))) = _
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck1) ?_; dsimp only
              rw [hT]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by change execInstrs mod f { stack := [.i32 0], locals := ls8, mem := mem } _ = _; rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheckBin) ?_; dsimp only
              rw [show isBin = false by dsimp only [isBin]; rw [hT]; rfl]; dsimp only [cond]
              refine Eq.trans (execInstrSeq mod f _ [.ifElse .empty _ []] _ _ (by rw [execIfElseFalse mod f 0 [] ls8 mem .empty _ [] rfl, execInstrsNil]; rfl)) ?_; dsimp only
              refine Eq.trans (execInstrSeq mod f _ _ _ _ hCheck7) ?_; dsimp only
              rw [hT]; change execInstrs mod f { stack := [.i32 1], locals := ls8, mem := mem } _ = _
              rw [execIfElseTrue mod f 1 [] ls8 mem .empty _ [] (by decide), hRunG7 true hOrT]; rfl
          | k + 11 =>
            rw [hT] at hTLe10
            exact absurd (Nat.lt_of_lt_of_le (natBltTrueIff.mp rfl : 10 < 11) (Nat.le_trans (Nat.le_add_left 11 k) hTLe10)) (Nat.lt_irrefl _)
        cases hN : tmNodeWf numLvl i n with
        | false =>
          have hWfF := hWfPrefix i hI.2.2.2.2.2.2 n hGn hN
          refine Or.inr (Or.inr ⟨{ stack := [.i64 0], locals := ls8, mem := mem }, ?_,
            ⟨ls8, (fun hT => by rw [hWfF] at hT; exact Bool.noConfusion hT), (fun _ => ⟨ls8, rfl⟩)⟩⟩)
          unfold wasmValidateTmStep
          change execInstrs mod f { stack := [], locals := ls, mem := mem }
            ((wasmIdxAddr 0 3 tmNodeSize ++
              [ .localTee 4, .i64Load 0, .localTee 5, .i64Const 10, .i64GtU,
                .ifElse .empty [ .i64Const 0, .ret ] [],
                .localGet 4, .i64Load 8, .localSet 6,
                .localGet 4, .i64Load 16, .localSet 7,
                .localGet 4, .i64Load 24, .localSet 8 ]) ++
             ([ .localGet 5, .i64Const 1, .i64Eq, .ifElse .empty _ [],
                .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or, .ifElse .empty _ [],
                .localGet 5, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
              [.localGet 9, .i64Const 1, .i64Add, .localSet 9])) = _
          refine Eq.trans (execInstrSeq mod f _ _ _ _ hLoadAll) ?_; dsimp only
          exact execInstrsAppendRet mod f _ [.localGet 9, .i64Const 1, .i64Add, .localSet 9] _ _ (hGuards.2 hN)
        | true =>
          obtain ⟨ls9', hSet9', _⟩ := listSetSomeOfLt ls8 9 (.i64 (i + 1)) (hL8 ▸ (natBltTrueIff.mp rfl : 9 < 10))
          have hL9' := (listSetLength _ _ _ _ hSet9').trans hL8
          obtain ⟨lsNext, hSetNext, _⟩ := listSetSomeOfLt ls9' 3 (.i32 (i + 1)) (hL9' ▸ (natBltTrueIff.mp rfl : 3 < 10))
          refine Or.inl ⟨ls9', mem, ?_,
            (listGetOptSetNe _ _ 9 3 _ hSet9' (by decide)).trans ((hPre8 3 (Or.inl (natBltTrueIff.mp rfl))).trans hGetI),
            (listGetOptSetNe _ _ 9 1 _ hSet9' (by decide)).trans ((hPre8 1 (Or.inl (natBltTrueIff.mp rfl))).trans hGetLim),
            lsNext, hSetNext, ?_⟩
          · unfold wasmValidateTmStep
            change execInstrs mod f { stack := [], locals := ls, mem := mem }
              ((wasmIdxAddr 0 3 tmNodeSize ++
                [ .localTee 4, .i64Load 0, .localTee 5, .i64Const 10, .i64GtU,
                  .ifElse .empty [ .i64Const 0, .ret ] [],
                  .localGet 4, .i64Load 8, .localSet 6,
                  .localGet 4, .i64Load 16, .localSet 7,
                  .localGet 4, .i64Load 24, .localSet 8 ]) ++
               ([ .localGet 5, .i64Const 1, .i64Eq, .ifElse .empty _ [],
                  .localGet 5, .i64Const 4, .i64Eq, .localGet 5, .i64Const 5, .i64Eq, .i32Or,
                  .localGet 5, .i64Const 6, .i64Eq, .i32Or, .localGet 5, .i64Const 8, .i64Eq, .i32Or, .ifElse .empty _ [],
                  .localGet 5, .i64Const 7, .i64Eq, .ifElse .empty _ [] ] ++
                [.localGet 9, .i64Const 1, .i64Add, .localSet 9])) = _
            refine Eq.trans (execInstrSeq mod f _ _ _ _ hLoadAll) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ _ _ _ (hGuards.1 hN)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.localGet 9] _ _ (execLocalGet mod f 9 _ hG9_8)) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Const 1] _ _ (execI64Const mod f 1 _ (ltU64 1 rfl))) ?_; dsimp only
            refine Eq.trans (execInstrSeq mod f _ [.i64Add] _ _ (execI64Add mod f i 1 [] ls8 mem hI64 (ltU64 1 rfl) hI1_64)) ?_; dsimp only
            exact execLocalSet mod f 9 _ [] ls8 ls9' mem hSet9'
          · refine ⟨rfl, (listSetLength _ _ _ _ hSetNext).trans hL9',
              (listGetOptSetNe _ _ 3 0 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 0 _ hSet9' (by decide)).trans ((hPre8 0 (Or.inl (natBltTrueIff.mp rfl))).trans hG0)),
              (listGetOptSetNe _ _ 3 1 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 1 _ hSet9' (by decide)).trans ((hPre8 1 (Or.inl (natBltTrueIff.mp rfl))).trans hG1)),
              (listGetOptSetNe _ _ 3 2 _ hSetNext (by decide)).trans ((listGetOptSetNe _ _ 9 2 _ hSet9' (by decide)).trans hG2_8),
              (listGetOptSetNe _ _ 3 9 _ hSetNext (by decide)).trans (listGetOptSetSelf _ _ _ _ hSet9'),
              fun j m hj hGj => ?_⟩
            cases Nat.lt_or_ge j i with
            | inl hLt => exact hI.2.2.2.2.2.2 j m hLt hGj
            | inr hGe =>
              have hEq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
              subst hEq; rw [hGn] at hGj; injection hGj with hM; rw [← hM]; exact hN
  obtain ⟨lsOut, hDoneT, hDoneF⟩ := hLoop
  refine ⟨lsOut, fun hT => ?_, fun hF => ?_⟩
  · unfold wasmValidateTmBody
    rw [listAppendAssoc]
    refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hHeadOk) ?_; dsimp only
    refine Eq.trans (execInstrSeq mod fuel _ (wasmForLoop 3 1 wasmValidateTmStep) [.i64Const 1] _ (hDoneT hT)) ?_; dsimp only
    exact execI64Const mod fuel 1 _ (ltU64 1 rfl)
  · obtain ⟨lsR, hR⟩ := hDoneF hF
    refine ⟨lsR, ?_⟩
    unfold wasmValidateTmBody
    rw [listAppendAssoc]
    refine Eq.trans (execInstrSeq mod fuel _ _ _ _ hHeadOk) ?_; dsimp only
    exact execInstrsAppendRet mod fuel _ [.i64Const 1] _ _ hR

end Dao.Alignment.Runtime.XingTmWasm
