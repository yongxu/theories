import WenBridges.General.Common
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Dissipation.StorageEscape

/-!
# General Bridges: `02_dissipation_canon.gwen` ↔ `Dao.Core.Dissipation.*`

Six zero-axiom (`#[]`), bidirectionally transported bridges between the exported pure-`理`
canon laws in `wen/examples/general/canon/02_dissipation_canon.gwen` and their
`Dao.Core.Dissipation.*` counterparts:
1. `截点充要|canon_d_cut_at_iff_lt` ↔ `Dao.Core.Dissipation.Deadlines.CutAt.iffLt`
2. `截点唯一|canon_d_cut_at_unique` ↔ `Dao.Core.Dissipation.Deadlines.CutAt.unique`
3. `逾耗破底律|canon_d_late_margin_breach` ↔ `Dao.Core.Dissipation.Deadlines.lateMarginBreach`
4. `不归点充要|canon_d_no_return_at_recoverable_iff` ↔ `Dao.Core.Dissipation.Deadlines.NoReturnAt.recoverableIff`
5. `并池破底律|canon_d_concurrent_drain_breaches_floor` ↔ `Dao.Core.Dissipation.ReservePool.concurrentDrainBreachesFloor`
6. `定增不永活律|canon_d_det_uniform_increment_not_viable` ↔ `Dao.Core.Dissipation.StorageEscape.detUniformIncrementNotViable`
-/

namespace WenBridges.General.CanonDissipation

open WenBridges.General

universe u v w

/-! ## 1. `截点充要|canon_d_cut_at_iff_lt` ↔ `Deadlines.CutAt.iffLt` -/

namespace CutAtIffLtData

open WenCone.canon_d_cut_at_iff_lt

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem natAddZero : ∀ a, DaoliKernelV2Export.add a .zero = a
  | .zero => Eq.refl _
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddZero a)

theorem natAddSucc : ∀ a b,
    DaoliKernelV2Export.add a (.succ b) = .succ (DaoliKernelV2Export.add a b)
  | .zero, _ => Eq.refl _
  | .succ a, b => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddSucc a b)

theorem addLeToDao (a : DaoliKernelV2Export.Nat) :
    ∀ k, natToDao a ≤ natToDao (DaoliKernelV2Export.add a k)
  | .zero =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddZero a))) Nat.le.refl
  | .succ k =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddSucc a k))) (Nat.le.step (addLeToDao a k))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    natToDao a ≤ natToDao b :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => natToDao a ≤ natToDao b)
    (fun k hk =>
      let hkEq : DaoliKernelV2Export.add a k = b :=
        DaoliKernelV2Export.Eq.rec (motive := fun x _ => DaoliKernelV2Export.add a k = x)
          (Eq.refl _) hk
      eqSubst (p := fun x => natToDao a ≤ x) (eqCongrArg natToDao hkEq) (addLeToDao a k))
    h

theorem leFromDao {a b : Nat} (h : a ≤ b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Nat.le.rec
    (motive := fun x _ =>
      DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
        (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
          (DaoliKernelV2Export.add (natFromDao a) k) (natFromDao x)))
    (DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ .zero
      (eqSubst (p := fun x => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat x (natFromDao a))
        (eqSymm (natAddZero (natFromDao a)))
        (DaoliKernelV2Export.Eq.refl _ (natFromDao a))))
    (fun {m} _ ih =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ =>
          DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
            (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) k) (.succ (natFromDao m))))
        (fun k hk =>
          let hkEq : DaoliKernelV2Export.add (natFromDao a) k = natFromDao m :=
            DaoliKernelV2Export.Eq.rec (motive := fun x _ => DaoliKernelV2Export.add (natFromDao a) k = x)
              (Eq.refl _) hk
          let hStep : DaoliKernelV2Export.add (natFromDao a) (.succ k) = .succ (natFromDao m) :=
            eqTrans (natAddSucc (natFromDao a) k) (eqCongrArg DaoliKernelV2Export.Nat.succ hkEq)
          DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (.succ k)
            (eqSubst (p := fun x => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) (.succ k)) x)
              hStep (DaoliKernelV2Export.Eq.refl _ _)))
        ih)
    h

theorem leIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.DLe a b ↔ natToDao a ≤ natToDao b :=
  ⟨leToDao, fun h =>
    let h1 : DaoliKernelV2Export.DLe (natFromDao (natToDao a)) (natFromDao (natToDao b)) :=
      leFromDao h
    let h2 : DaoliKernelV2Export.DLe a (natFromDao (natToDao b)) :=
      eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao (natToDao b))) (natLeftInv a) h1
    eqSubst (p := fun y => DaoliKernelV2Export.DLe a y) (natLeftInv b) h2⟩

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ natToDao a < natToDao b :=
  leIff (.succ a) b

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.DLe, ``Nat.le, ``leIff),
  (``DaoliKernelV2Export.nat_lt, ``LT.lt, ``ltIff)]

end CutAtIffLtData

namespace CutAtIffLtBridge

open WenBridges.General.CanonDissipation.CutAtIffLtData
open WenCone.canon_d_cut_at_iff_lt

namespace WenEntry

def hAnti (Rec : DaoliKernelV2Export.Nat → Prop) : Prop :=
  DaoliKernelV2Export.canon_d_AntitoneNat Rec

def hCut (Rec : DaoliKernelV2Export.Nat → Prop) (N : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.canon_d_CutAt Rec N

def conclusion (Rec : DaoliKernelV2Export.Nat → Prop) (N n : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.And (Rec n → DaoliKernelV2Export.nat_lt n N)
    (DaoliKernelV2Export.nat_lt n N → Rec n)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (Rec : DaoliKernelV2Export.Nat → Prop)
    (hAnti : WenEntry.hAnti Rec)
    (N : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N)
    (n : DaoliKernelV2Export.Nat),
    WenEntry.conclusion Rec N n

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.canon_d_cut_at_iff_lt

namespace DaoEntry

def hAnti (Rec : Nat → Prop) : Prop :=
  Dao.Core.Dissipation.Deadlines.AntitoneNat Rec

def cut (Rec : Nat → Prop) (N : Nat) : Prop :=
  Dao.Core.Dissipation.Deadlines.CutAt Rec N

def conclusion (Rec : Nat → Prop) (N n : Nat) : Prop :=
  Rec n ↔ n < N

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {Rec : Nat → Prop}
    (hAnti : DaoEntry.hAnti Rec)
    {N : Nat}
    (cut : DaoEntry.cut Rec N)
    {n : Nat},
    DaoEntry.conclusion Rec N n

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.Dissipation.Deadlines.CutAt.iffLt

section Substitutions
set_option linter.unusedVariables false

def sigmaRec (Rec : DaoliKernelV2Export.Nat → Prop) (hAnti : WenEntry.hAnti Rec)
    (N : DaoliKernelV2Export.Nat) (hCut : WenEntry.hCut Rec N) (n : DaoliKernelV2Export.Nat) :
    Nat → Prop :=
  fun k => Rec (natFromDao k)

def sigmaN (Rec : DaoliKernelV2Export.Nat → Prop) (hAnti : WenEntry.hAnti Rec)
    (N : DaoliKernelV2Export.Nat) (hCut : WenEntry.hCut Rec N) (n : DaoliKernelV2Export.Nat) :
    Nat :=
  natToDao N

def sigmaSmallN (Rec : DaoliKernelV2Export.Nat → Prop) (hAnti : WenEntry.hAnti Rec)
    (N : DaoliKernelV2Export.Nat) (hCut : WenEntry.hCut Rec N) (n : DaoliKernelV2Export.Nat) :
    Nat :=
  natToDao n

theorem hAntiGlue (Rec : DaoliKernelV2Export.Nat → Prop) (hAnti : WenEntry.hAnti Rec)
    (N : DaoliKernelV2Export.Nat) (hCut : WenEntry.hCut Rec N) (n : DaoliKernelV2Export.Nat) :
    DaoEntry.hAnti (sigmaRec Rec hAnti N hCut n) :=
  fun m k hLe hRec => hAnti (natFromDao m) (natFromDao k) (leFromDao hLe) hRec

theorem cutGlue (Rec : DaoliKernelV2Export.Nat → Prop) (hAnti : WenEntry.hAnti Rec)
    (N : DaoliKernelV2Export.Nat) (hCut : WenEntry.hCut Rec N) (n : DaoliKernelV2Export.Nat) :
    DaoEntry.cut (sigmaRec Rec hAnti N hCut n) (sigmaN Rec hAnti N hCut n) :=
  let hPair := (andIff _ _).mp hCut
  ⟨fun hRec => falseIff.mp (hPair.1 (eqSubst (p := Rec) (natLeftInv N) hRec)),
   fun k hLt =>
     hPair.2 (natFromDao k)
       (eqSubst (p := fun y => DaoliKernelV2Export.nat_lt (natFromDao k) y) (natLeftInv N) (leFromDao hLt))⟩

theorem conclusionGlue (Rec : DaoliKernelV2Export.Nat → Prop) (hAnti : WenEntry.hAnti Rec)
    (N : DaoliKernelV2Export.Nat) (hCut : WenEntry.hCut Rec N) (n : DaoliKernelV2Export.Nat)
    (hDao : DaoEntry.conclusion (sigmaRec Rec hAnti N hCut n)
      (sigmaN Rec hAnti N hCut n) (sigmaSmallN Rec hAnti N hCut n)) :
    WenEntry.conclusion Rec N n :=
  (andIff _ _).mpr
    ⟨fun hRec => (ltIff n N).mpr (hDao.mp (eqSubst (p := Rec) (eqSymm (natLeftInv n)) hRec)),
     fun hLt => eqSubst (p := Rec) (natLeftInv n) (hDao.mpr ((ltIff n N).mp hLt))⟩

end Substitutions

theorem wenFromDao : WenStatement :=
  fun Rec hAnti N hCut n =>
    conclusionGlue Rec hAnti N hCut n
      (@Dao.Core.Dissipation.Deadlines.CutAt.iffLt
        (sigmaRec Rec hAnti N hCut n)
        (hAntiGlue Rec hAnti N hCut n)
        (sigmaN Rec hAnti N hCut n)
        (cutGlue Rec hAnti N hCut n)
        (sigmaSmallN Rec hAnti N hCut n))

theorem daoFromWen : DaoStatement :=
  fun {Rec} hAnti {N} cut {n} =>
    let wAnti : WenEntry.hAnti (fun k => Rec (natToDao k)) :=
      fun _ _ hLe hRec => hAnti (leToDao hLe) hRec
    let wCut : WenEntry.hCut (fun k => Rec (natToDao k)) (natFromDao N) :=
      (andIff _ _).mpr
        ⟨fun hRec => falseIff.mpr (cut.1 (eqSubst (p := Rec) (natRightInv N) hRec)),
         fun k hLt =>
           cut.2 (natToDao k)
             (eqSubst (p := fun y => natToDao k < y) (natRightInv N) (leToDao hLt))⟩
    let wRes := (andIff _ _).mp
      (DaoliKernelV2Export.canon_d_cut_at_iff_lt
        (fun k => Rec (natToDao k)) wAnti (natFromDao N) wCut (natFromDao n))
    ⟨fun hRec =>
       let h1 : natToDao (natFromDao n) < natToDao (natFromDao N) :=
         leToDao (wRes.1 (eqSubst (p := Rec) (eqSymm (natRightInv n)) hRec))
       let h2 : n < natToDao (natFromDao N) :=
         eqSubst (p := fun x => x < natToDao (natFromDao N)) (natRightInv n) h1
       eqSubst (p := fun y => n < y) (natRightInv N) h2,
     fun hLt =>
       eqSubst (p := Rec) (natRightInv n) (wRes.2 (leFromDao hLt))⟩

def spec : Guard.Spec where
  id := "canon_d_cut_at_iff_lt"
  wenZh := "截点充要"
  wenEn := "canon_d_cut_at_iff_lt"
  wenUnit := "DAO-DISSIPATION-CANON"
  wenFile := "wen/examples/general/canon/02_dissipation_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_d_cut_at_iff_lt
  daoThm := ``Dao.Core.Dissipation.Deadlines.CutAt.iffLt
  daoFile := "formal/Dao/Core/Dissipation/Deadlines.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := CutAtIffLtData.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``CutAtIffLtData.natToDao, ``CutAtIffLtData.natFromDao,
    ``CutAtIffLtData.natLeftInv, ``CutAtIffLtData.natRightInv,
    ``CutAtIffLtData.natAddZero, ``CutAtIffLtData.natAddSucc,
    ``CutAtIffLtData.addLeToDao, ``CutAtIffLtData.leToDao,
    ``CutAtIffLtData.leFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/le/lt bijection and Iff-as-And encoding (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Rec" },
    { sort := "premise", index := 1, name := "hAnti", entry := ``WenEntry.hAnti },
    { sort := "carrier", index := 2, name := "N" },
    { sort := "premise", index := 3, name := "hCut", entry := ``WenEntry.hCut },
    { sort := "carrier", index := 4, name := "n" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Rec", glue := ``sigmaRec },
    { sort := "premise", index := 1, name := "hAnti", entry := ``DaoEntry.hAnti, glue := ``hAntiGlue },
    { sort := "carrier", index := 2, name := "N", glue := ``sigmaN },
    { sort := "premise", index := 3, name := "cut", entry := ``DaoEntry.cut, glue := ``cutGlue },
    { sort := "carrier", index := 4, name := "n", glue := ``sigmaSmallN },
    { sort := "conclusion", index := 5, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonDissipation.CutAtIffLtBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hAntiGlue
#print axioms cutGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end CutAtIffLtBridge

/-! ## 2. `截点唯一|canon_d_cut_at_unique` ↔ `Deadlines.CutAt.unique` -/

namespace CutAtUniqueData

open WenCone.canon_d_cut_at_unique

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem natAddZero : ∀ a, DaoliKernelV2Export.add a .zero = a
  | .zero => Eq.refl _
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddZero a)

theorem natAddSucc : ∀ a b,
    DaoliKernelV2Export.add a (.succ b) = .succ (DaoliKernelV2Export.add a b)
  | .zero, _ => Eq.refl _
  | .succ a, b => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddSucc a b)

theorem addLeToDao (a : DaoliKernelV2Export.Nat) :
    ∀ k, natToDao a ≤ natToDao (DaoliKernelV2Export.add a k)
  | .zero =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddZero a))) Nat.le.refl
  | .succ k =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddSucc a k))) (Nat.le.step (addLeToDao a k))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    natToDao a ≤ natToDao b :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => natToDao a ≤ natToDao b)
    (fun k hk =>
      eqSubst (p := fun x => natToDao a ≤ x)
        (eqCongrArg natToDao ((eqIff _ _).mp hk)) (addLeToDao a k))
    h

theorem leFromDao {a b : Nat} (h : a ≤ b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Nat.le.rec
    (motive := fun x _ =>
      DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
        (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
          (DaoliKernelV2Export.add (natFromDao a) k) (natFromDao x)))
    (DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ .zero
      ((eqIff _ _).mpr (natAddZero (natFromDao a))))
    (fun {m} _ ih =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ =>
          DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
            (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) k) (.succ (natFromDao m))))
        (fun k hk =>
          DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (.succ k)
            ((eqIff _ _).mpr
              (eqTrans (natAddSucc (natFromDao a) k)
                (eqCongrArg DaoliKernelV2Export.Nat.succ ((eqIff _ _).mp hk)))))
        ih)
    h

theorem leIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.DLe a b ↔ natToDao a ≤ natToDao b :=
  ⟨leToDao, fun h =>
    let h1 := leFromDao h
    let h2 := eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao (natToDao b)))
      (natLeftInv a) h1
    eqSubst (p := fun y => DaoliKernelV2Export.DLe a y) (natLeftInv b) h2⟩

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ natToDao a < natToDao b :=
  leIff (.succ a) b

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.DLe, ``Nat.le, ``leIff),
  (``DaoliKernelV2Export.nat_lt, ``LT.lt, ``ltIff)]

end CutAtUniqueData

namespace CutAtUniqueBridge

open WenBridges.General.CanonDissipation.CutAtUniqueData
open WenCone.canon_d_cut_at_unique

namespace WenEntry

def hCut (Rec : DaoliKernelV2Export.Nat → Prop) (N : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.canon_d_CutAt Rec N

def hCut' (Rec : DaoliKernelV2Export.Nat → Prop) (N' : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.canon_d_CutAt Rec N'

def conclusion (N N' : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat N N'

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (Rec : DaoliKernelV2Export.Nat → Prop)
    (N N' : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N)
    (hCut' : WenEntry.hCut' Rec N'),
    WenEntry.conclusion N N'

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.canon_d_cut_at_unique

namespace DaoEntry

def cut (Rec : Nat → Prop) (N : Nat) : Prop :=
  Dao.Core.Dissipation.Deadlines.CutAt Rec N

def cut' (Rec : Nat → Prop) (N' : Nat) : Prop :=
  Dao.Core.Dissipation.Deadlines.CutAt Rec N'

def conclusion (N N' : Nat) : Prop :=
  N = N'

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {Rec : Nat → Prop}
    {N N' : Nat}
    (cut : DaoEntry.cut Rec N)
    (cut' : DaoEntry.cut' Rec N'),
    DaoEntry.conclusion N N'

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.Dissipation.Deadlines.CutAt.unique

section Substitutions
set_option linter.unusedVariables false

def sigmaRec (Rec : DaoliKernelV2Export.Nat → Prop) (N N' : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N) (hCut' : WenEntry.hCut' Rec N') : Nat → Prop :=
  fun k => Rec (natFromDao k)

def sigmaN (Rec : DaoliKernelV2Export.Nat → Prop) (N N' : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N) (hCut' : WenEntry.hCut' Rec N') : Nat :=
  natToDao N

def sigmaN' (Rec : DaoliKernelV2Export.Nat → Prop) (N N' : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N) (hCut' : WenEntry.hCut' Rec N') : Nat :=
  natToDao N'

theorem cutGlue (Rec : DaoliKernelV2Export.Nat → Prop) (N N' : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N) (hCut' : WenEntry.hCut' Rec N') :
    DaoEntry.cut (sigmaRec Rec N N' hCut hCut') (sigmaN Rec N N' hCut hCut') :=
  let hPair := (andIff _ _).mp hCut
  ⟨fun hRec => falseIff.mp (hPair.1 (eqSubst (p := Rec) (natLeftInv N) hRec)),
   fun k hLt =>
     hPair.2 (natFromDao k)
       (eqSubst (p := fun y => DaoliKernelV2Export.nat_lt (natFromDao k) y) (natLeftInv N) (leFromDao hLt))⟩

theorem cut'Glue (Rec : DaoliKernelV2Export.Nat → Prop) (N N' : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N) (hCut' : WenEntry.hCut' Rec N') :
    DaoEntry.cut' (sigmaRec Rec N N' hCut hCut') (sigmaN' Rec N N' hCut hCut') :=
  let hPair := (andIff _ _).mp hCut'
  ⟨fun hRec => falseIff.mp (hPair.1 (eqSubst (p := Rec) (natLeftInv N') hRec)),
   fun k hLt =>
     hPair.2 (natFromDao k)
       (eqSubst (p := fun y => DaoliKernelV2Export.nat_lt (natFromDao k) y) (natLeftInv N') (leFromDao hLt))⟩

theorem conclusionGlue (Rec : DaoliKernelV2Export.Nat → Prop) (N N' : DaoliKernelV2Export.Nat)
    (hCut : WenEntry.hCut Rec N) (hCut' : WenEntry.hCut' Rec N')
    (hDao : DaoEntry.conclusion (sigmaN Rec N N' hCut hCut') (sigmaN' Rec N N' hCut hCut')) :
    WenEntry.conclusion N N' :=
  (eqIff _ _).mpr
    (eqTrans (eqSymm (natLeftInv N)) (eqTrans (eqCongrArg natFromDao hDao) (natLeftInv N')))

end Substitutions

theorem wenFromDao : WenStatement :=
  fun Rec N N' hCut hCut' =>
    conclusionGlue Rec N N' hCut hCut'
      (@Dao.Core.Dissipation.Deadlines.CutAt.unique
        (sigmaRec Rec N N' hCut hCut')
        (sigmaN Rec N N' hCut hCut')
        (sigmaN' Rec N N' hCut hCut')
        (cutGlue Rec N N' hCut hCut')
        (cut'Glue Rec N N' hCut hCut'))

theorem daoFromWen : DaoStatement :=
  fun {Rec} {N N'} cut cut' =>
    let wCut : WenEntry.hCut (fun k => Rec (natToDao k)) (natFromDao N) :=
      (andIff _ _).mpr
        ⟨fun hRec => falseIff.mpr (cut.1 (eqSubst (p := Rec) (natRightInv N) hRec)),
         fun k hLt =>
           cut.2 (natToDao k)
             (eqSubst (p := fun y => natToDao k < y) (natRightInv N) (leToDao hLt))⟩
    let wCut' : WenEntry.hCut' (fun k => Rec (natToDao k)) (natFromDao N') :=
      (andIff _ _).mpr
        ⟨fun hRec => falseIff.mpr (cut'.1 (eqSubst (p := Rec) (natRightInv N') hRec)),
         fun k hLt =>
           cut'.2 (natToDao k)
             (eqSubst (p := fun y => natToDao k < y) (natRightInv N') (leToDao hLt))⟩
    let hWen := (eqIff _ _).mp
      (DaoliKernelV2Export.canon_d_cut_at_unique
        (fun k => Rec (natToDao k)) (natFromDao N) (natFromDao N') wCut wCut')
    eqTrans (eqSymm (natRightInv N)) (eqTrans (eqCongrArg natToDao hWen) (natRightInv N'))

def spec : Guard.Spec where
  id := "canon_d_cut_at_unique"
  wenZh := "截点唯一"
  wenEn := "canon_d_cut_at_unique"
  wenUnit := "DAO-DISSIPATION-CANON"
  wenFile := "wen/examples/general/canon/02_dissipation_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_d_cut_at_unique
  daoThm := ``Dao.Core.Dissipation.Deadlines.CutAt.unique
  daoFile := "formal/Dao/Core/Dissipation/Deadlines.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := CutAtUniqueData.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``CutAtUniqueData.natToDao, ``CutAtUniqueData.natFromDao,
    ``CutAtUniqueData.natLeftInv, ``CutAtUniqueData.natRightInv,
    ``CutAtUniqueData.natAddZero, ``CutAtUniqueData.natAddSucc,
    ``CutAtUniqueData.addLeToDao, ``CutAtUniqueData.leToDao,
    ``CutAtUniqueData.leFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/le/lt bijection (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Rec" },
    { sort := "carrier", index := 1, name := "N" },
    { sort := "carrier", index := 2, name := "N'" },
    { sort := "premise", index := 3, name := "hCut", entry := ``WenEntry.hCut },
    { sort := "premise", index := 4, name := "hCut'", entry := ``WenEntry.hCut' },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Rec", glue := ``sigmaRec },
    { sort := "carrier", index := 1, name := "N", glue := ``sigmaN },
    { sort := "carrier", index := 2, name := "N'", glue := ``sigmaN' },
    { sort := "premise", index := 3, name := "cut", entry := ``DaoEntry.cut, glue := ``cutGlue },
    { sort := "premise", index := 4, name := "cut'", entry := ``DaoEntry.cut', glue := ``cut'Glue },
    { sort := "conclusion", index := 5, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonDissipation.CutAtUniqueBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms cutGlue
#print axioms cut'Glue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end CutAtUniqueBridge

/-! ## 3. `逾耗破底律|canon_d_late_margin_breach` ↔ `Deadlines.lateMarginBreach` -/

namespace LateMarginBreachData

open WenCone.canon_d_late_margin_breach

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem natPredToDao : ∀ n, natToDao (DaoliKernelV2Export.nat_pred n) = Nat.pred (natToDao n)
  | .zero => Eq.refl Nat.zero
  | .succ _ => Eq.refl _

theorem natPredFromDao : ∀ n, natFromDao (Nat.pred n) = DaoliKernelV2Export.nat_pred (natFromDao n)
  | Nat.zero => Eq.refl _
  | Nat.succ _ => Eq.refl _

theorem natSubToDao (a : DaoliKernelV2Export.Nat) : ∀ b,
    natToDao (DaoliKernelV2Export.nat_sub a b) = Nat.sub (natToDao a) (natToDao b)
  | .zero => Eq.refl _
  | .succ b => eqTrans (natPredToDao _) (eqCongrArg Nat.pred (natSubToDao a b))

theorem natSubFromDao (a : Nat) : ∀ b,
    natFromDao (Nat.sub a b) = DaoliKernelV2Export.nat_sub (natFromDao a) (natFromDao b)
  | Nat.zero => Eq.refl _
  | Nat.succ b => eqTrans (natPredFromDao _) (eqCongrArg DaoliKernelV2Export.nat_pred (natSubFromDao a b))

theorem natAddZero : ∀ a, DaoliKernelV2Export.add a .zero = a
  | .zero => Eq.refl _
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddZero a)

theorem natAddSucc : ∀ a b,
    DaoliKernelV2Export.add a (.succ b) = .succ (DaoliKernelV2Export.add a b)
  | .zero, _ => Eq.refl _
  | .succ a, b => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddSucc a b)

theorem addLeToDao (a : DaoliKernelV2Export.Nat) :
    ∀ k, natToDao a ≤ natToDao (DaoliKernelV2Export.add a k)
  | .zero =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddZero a))) Nat.le.refl
  | .succ k =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddSucc a k))) (Nat.le.step (addLeToDao a k))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    natToDao a ≤ natToDao b :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => natToDao a ≤ natToDao b)
    (fun k hk =>
      let hkEq : DaoliKernelV2Export.add a k = b :=
        DaoliKernelV2Export.Eq.rec (motive := fun x _ => DaoliKernelV2Export.add a k = x)
          (Eq.refl _) hk
      eqSubst (p := fun x => natToDao a ≤ x) (eqCongrArg natToDao hkEq) (addLeToDao a k))
    h

theorem leFromDao {a b : Nat} (h : a ≤ b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Nat.le.rec
    (motive := fun x _ =>
      DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
        (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
          (DaoliKernelV2Export.add (natFromDao a) k) (natFromDao x)))
    (DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ .zero
      (eqSubst (p := fun x => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat x (natFromDao a))
        (eqSymm (natAddZero (natFromDao a)))
        (DaoliKernelV2Export.Eq.refl _ (natFromDao a))))
    (fun {m} _ ih =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ =>
          DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
            (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) k) (.succ (natFromDao m))))
        (fun k hk =>
          let hkEq : DaoliKernelV2Export.add (natFromDao a) k = natFromDao m :=
            DaoliKernelV2Export.Eq.rec (motive := fun x _ => DaoliKernelV2Export.add (natFromDao a) k = x)
              (Eq.refl _) hk
          let hStep : DaoliKernelV2Export.add (natFromDao a) (.succ k) = .succ (natFromDao m) :=
            eqTrans (natAddSucc (natFromDao a) k) (eqCongrArg DaoliKernelV2Export.Nat.succ hkEq)
          DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (.succ k)
            (eqSubst (p := fun x => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) (.succ k)) x)
              hStep (DaoliKernelV2Export.Eq.refl _ _)))
        ih)
    h

theorem leIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.DLe a b ↔ natToDao a ≤ natToDao b :=
  ⟨leToDao, fun h =>
    let h1 := leFromDao h
    let h2 := eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao (natToDao b)))
      (natLeftInv a) h1
    eqSubst (p := fun y => DaoliKernelV2Export.DLe a y) (natLeftInv b) h2⟩

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ natToDao a < natToDao b :=
  leIff (.succ a) b

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.nat_sub, ``Nat.sub, ``natSubToDao),
  (``DaoliKernelV2Export.DLe, ``Nat.le, ``leIff),
  (``DaoliKernelV2Export.nat_lt, ``LT.lt, ``ltIff)]

end LateMarginBreachData

namespace LateMarginBreachBridge

open WenBridges.General.CanonDissipation.LateMarginBreachData
open WenCone.canon_d_late_margin_breach

namespace WenEntry

def hPosFloor (floor : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.nat_lt .zero floor

def hInit (floor reserve : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.DLe floor reserve

def hTooLate (floor reserve d : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.nat_lt (DaoliKernelV2Export.nat_sub reserve floor) d

def conclusion (floor reserve d : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.nat_lt (DaoliKernelV2Export.nat_sub reserve d) floor

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor)
    (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d),
    WenEntry.conclusion floor reserve d

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.canon_d_late_margin_breach

namespace DaoEntry

def hPosFloor (floor : Nat) : Prop :=
  0 < floor

def hInit (floor reserve : Nat) : Prop :=
  floor ≤ reserve

def hTooLate (floor reserve d : Nat) : Prop :=
  reserve - floor < d

def conclusion (floor reserve d : Nat) : Prop :=
  reserve - d < floor

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ {floor reserve d : Nat}
    (hPosFloor : DaoEntry.hPosFloor floor)
    (hInit : DaoEntry.hInit floor reserve)
    (hTooLate : DaoEntry.hTooLate floor reserve d),
    DaoEntry.conclusion floor reserve d

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.Dissipation.Deadlines.lateMarginBreach

section Substitutions
set_option linter.unusedVariables false

def sigmaFloor (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor) (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d) : Nat :=
  natToDao floor

def sigmaReserve (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor) (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d) : Nat :=
  natToDao reserve

def sigmaD (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor) (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d) : Nat :=
  natToDao d

theorem hPosFloorGlue (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor) (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d) :
    DaoEntry.hPosFloor (sigmaFloor floor reserve d hPosFloor hInit hTooLate) :=
  leToDao hPosFloor

theorem hInitGlue (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor) (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d) :
    DaoEntry.hInit (sigmaFloor floor reserve d hPosFloor hInit hTooLate)
      (sigmaReserve floor reserve d hPosFloor hInit hTooLate) :=
  leToDao hInit

theorem hTooLateGlue (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor) (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d) :
    DaoEntry.hTooLate (sigmaFloor floor reserve d hPosFloor hInit hTooLate)
      (sigmaReserve floor reserve d hPosFloor hInit hTooLate)
      (sigmaD floor reserve d hPosFloor hInit hTooLate) :=
  eqSubst (p := fun x => x < natToDao d) (natSubToDao reserve floor) (leToDao hTooLate)

theorem conclusionGlue (floor reserve d : DaoliKernelV2Export.Nat)
    (hPosFloor : WenEntry.hPosFloor floor) (hInit : WenEntry.hInit floor reserve)
    (hTooLate : WenEntry.hTooLate floor reserve d)
    (hDao : DaoEntry.conclusion
      (sigmaFloor floor reserve d hPosFloor hInit hTooLate)
      (sigmaReserve floor reserve d hPosFloor hInit hTooLate)
      (sigmaD floor reserve d hPosFloor hInit hTooLate)) :
    WenEntry.conclusion floor reserve d :=
  (ltIff _ _).mpr
    (eqSubst (p := fun x => x < natToDao floor) (eqSymm (natSubToDao reserve d)) hDao)

end Substitutions

theorem wenFromDao : WenStatement :=
  fun floor reserve d hPosFloor hInit hTooLate =>
    conclusionGlue floor reserve d hPosFloor hInit hTooLate
      (@Dao.Core.Dissipation.Deadlines.lateMarginBreach
        (sigmaFloor floor reserve d hPosFloor hInit hTooLate)
        (sigmaReserve floor reserve d hPosFloor hInit hTooLate)
        (sigmaD floor reserve d hPosFloor hInit hTooLate)
        (hPosFloorGlue floor reserve d hPosFloor hInit hTooLate)
        (hInitGlue floor reserve d hPosFloor hInit hTooLate)
        (hTooLateGlue floor reserve d hPosFloor hInit hTooLate))

theorem daoFromWen : DaoStatement :=
  fun {floor reserve d} hPosFloor hInit hTooLate =>
    let wPos : WenEntry.hPosFloor (natFromDao floor) := leFromDao hPosFloor
    let wInit : WenEntry.hInit (natFromDao floor) (natFromDao reserve) := leFromDao hInit
    let wLate : WenEntry.hTooLate (natFromDao floor) (natFromDao reserve) (natFromDao d) :=
      eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x (natFromDao d))
        (natSubFromDao reserve floor) (leFromDao hTooLate)
    let hWen := leToDao
      (DaoliKernelV2Export.canon_d_late_margin_breach
        (natFromDao floor) (natFromDao reserve) (natFromDao d) wPos wInit wLate)
    let h1 : Nat.sub (natToDao (natFromDao reserve)) (natToDao (natFromDao d)) < natToDao (natFromDao floor) :=
      eqSubst (p := fun x => x < natToDao (natFromDao floor)) (natSubToDao (natFromDao reserve) (natFromDao d)) hWen
    let h2 : Nat.sub reserve (natToDao (natFromDao d)) < natToDao (natFromDao floor) :=
      eqSubst (p := fun x => Nat.sub x (natToDao (natFromDao d)) < natToDao (natFromDao floor))
        (natRightInv reserve) h1
    let h3 : Nat.sub reserve d < natToDao (natFromDao floor) :=
      eqSubst (p := fun x => Nat.sub reserve x < natToDao (natFromDao floor))
        (natRightInv d) h2
    eqSubst (p := fun x => Nat.sub reserve d < x) (natRightInv floor) h3

def spec : Guard.Spec where
  id := "canon_d_late_margin_breach"
  wenZh := "逾耗破底律"
  wenEn := "canon_d_late_margin_breach"
  wenUnit := "DAO-DISSIPATION-CANON"
  wenFile := "wen/examples/general/canon/02_dissipation_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_d_late_margin_breach
  daoThm := ``Dao.Core.Dissipation.Deadlines.lateMarginBreach
  daoFile := "formal/Dao/Core/Dissipation/Deadlines.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := LateMarginBreachData.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``LateMarginBreachData.natToDao, ``LateMarginBreachData.natFromDao,
    ``LateMarginBreachData.natLeftInv, ``LateMarginBreachData.natRightInv,
    ``LateMarginBreachData.natPredToDao, ``LateMarginBreachData.natPredFromDao,
    ``LateMarginBreachData.natSubToDao, ``LateMarginBreachData.natSubFromDao,
    ``LateMarginBreachData.natAddZero, ``LateMarginBreachData.natAddSucc,
    ``LateMarginBreachData.addLeToDao, ``LateMarginBreachData.leToDao,
    ``LateMarginBreachData.leFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/sub/le/lt bijection (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "floor" },
    { sort := "carrier", index := 1, name := "reserve" },
    { sort := "carrier", index := 2, name := "d" },
    { sort := "premise", index := 3, name := "hPosFloor", entry := ``WenEntry.hPosFloor },
    { sort := "premise", index := 4, name := "hInit", entry := ``WenEntry.hInit },
    { sort := "premise", index := 5, name := "hTooLate", entry := ``WenEntry.hTooLate },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "floor", glue := ``sigmaFloor },
    { sort := "carrier", index := 1, name := "reserve", glue := ``sigmaReserve },
    { sort := "carrier", index := 2, name := "d", glue := ``sigmaD },
    { sort := "premise", index := 3, name := "hPosFloor",
      entry := ``DaoEntry.hPosFloor, glue := ``hPosFloorGlue },
    { sort := "premise", index := 4, name := "hInit",
      entry := ``DaoEntry.hInit, glue := ``hInitGlue },
    { sort := "premise", index := 5, name := "hTooLate",
      entry := ``DaoEntry.hTooLate, glue := ``hTooLateGlue },
    { sort := "conclusion", index := 6, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonDissipation.LateMarginBreachBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hPosFloorGlue
#print axioms hInitGlue
#print axioms hTooLateGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end LateMarginBreachBridge

/-! ## 4. `不归点充要|canon_d_no_return_at_recoverable_iff` ↔ `Deadlines.NoReturnAt.recoverableIff` -/

namespace NoReturnAtData

open WenCone.canon_d_no_return_at_recoverable_iff

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem natAddZero : ∀ a, DaoliKernelV2Export.add a .zero = a
  | .zero => Eq.refl _
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddZero a)

theorem natAddSucc : ∀ a b,
    DaoliKernelV2Export.add a (.succ b) = .succ (DaoliKernelV2Export.add a b)
  | .zero, _ => Eq.refl _
  | .succ a, b => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddSucc a b)

theorem addLeToDao (a : DaoliKernelV2Export.Nat) :
    ∀ k, natToDao a ≤ natToDao (DaoliKernelV2Export.add a k)
  | .zero =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddZero a))) Nat.le.refl
  | .succ k =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddSucc a k))) (Nat.le.step (addLeToDao a k))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    natToDao a ≤ natToDao b :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => natToDao a ≤ natToDao b)
    (fun k hk =>
      eqSubst (p := fun x => natToDao a ≤ x)
        (eqCongrArg natToDao ((eqIff _ _).mp hk)) (addLeToDao a k))
    h

theorem leFromDao {a b : Nat} (h : a ≤ b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Nat.le.rec
    (motive := fun x _ =>
      DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
        (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
          (DaoliKernelV2Export.add (natFromDao a) k) (natFromDao x)))
    (DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ .zero
      ((eqIff _ _).mpr (natAddZero (natFromDao a))))
    (fun {m} _ ih =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ =>
          DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
            (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) k) (.succ (natFromDao m))))
        (fun k hk =>
          DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (.succ k)
            ((eqIff _ _).mpr
              (eqTrans (natAddSucc (natFromDao a) k)
                (eqCongrArg DaoliKernelV2Export.Nat.succ ((eqIff _ _).mp hk)))))
        ih)
    h

theorem leIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.DLe a b ↔ natToDao a ≤ natToDao b :=
  ⟨leToDao, fun h =>
    let h1 := leFromDao h
    let h2 := eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao (natToDao b)))
      (natLeftInv a) h1
    eqSubst (p := fun y => DaoliKernelV2Export.DLe a y) (natLeftInv b) h2⟩

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ natToDao a < natToDao b :=
  leIff (.succ a) b

def courseToDao {C : Type u} (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) :
    Nat → C → Nat :=
  fun t c => natToDao (l (natFromDao t) c)

def courseFromDao {C : Type u} (l : Nat → C → Nat) :
    DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat :=
  fun t c => natFromDao (l (natToDao t) c)

theorem recToDao {C : Type u}
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (k : DaoliKernelV2Export.Nat)
    (h : DaoliKernelV2Export.canon_d_Recoverable C feasible keeps l k) :
    Dao.Core.Dissipation.Deadlines.Recoverable
      (fun w => ∃ w0, feasible w0 ∧ keeps w0 ∧ ∀ t c, w t c = natToDao (w0 (natFromDao t) c))
      (fun _ => True)
      (courseToDao l) (natToDao k) :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ =>
      Dao.Core.Dissipation.Deadlines.Recoverable
        (fun w => ∃ w0, feasible w0 ∧ keeps w0 ∧ ∀ t c, w t c = natToDao (w0 (natFromDao t) c))
        (fun _ => True)
        (courseToDao l) (natToDao k))
    (fun (w0 : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) hw0 =>
      let h1 : feasible w0 ∧ (DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_d_AgreeUpTo C w0 l k) (keeps w0)) := (andIff _ _).mp hw0
      let h2 : DaoliKernelV2Export.canon_d_AgreeUpTo C w0 l k ∧ keeps w0 := (andIff _ _).mp h1.2
      Exists.intro (courseToDao w0)
        ⟨⟨w0, h1.1, h2.2, fun _ _ => Eq.refl _⟩,
         fun s hs c =>
           let hsW : DaoliKernelV2Export.DLe (natFromDao s) k :=
             eqSubst (p := fun y => DaoliKernelV2Export.DLe (natFromDao s) y) (natLeftInv k) (leFromDao hs)
           eqCongrArg natToDao ((eqIff _ _).mp (h2.1 (natFromDao s) hsW c)),
         True.intro⟩)
    h

theorem recFromDao {C : Type u}
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (k : DaoliKernelV2Export.Nat)
    (h : Dao.Core.Dissipation.Deadlines.Recoverable
      (fun w => ∃ w0, feasible w0 ∧ keeps w0 ∧ ∀ t c, w t c = natToDao (w0 (natFromDao t) c))
      (fun _ => True)
      (courseToDao l) (natToDao k)) :
    DaoliKernelV2Export.canon_d_Recoverable C feasible keeps l k :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.canon_d_Recoverable C feasible keeps l k)
    (fun (w : Nat → C → Nat) hw =>
      Exists.rec
        (motive := fun _ => DaoliKernelV2Export.canon_d_Recoverable C feasible keeps l k)
        (fun (w0 : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) hw0 =>
          DaoliKernelV2Export.Exists.intro _ _ w0
            ((andIff _ _).mpr
              ⟨hw0.1,
               (andIff _ _).mpr
                 ⟨fun s hs c =>
                    let hAg : w (natToDao s) c = courseToDao l (natToDao s) c :=
                      hw.2.1 (natToDao s) (leToDao hs) c
                    let hL : natToDao (w0 s c) = w (natToDao s) c :=
                      eqTrans (eqCongrArg (fun x => natToDao (w0 x c)) (eqSymm (natLeftInv s)))
                        (eqSymm (hw0.2.2 (natToDao s) c))
                    let hR : courseToDao l (natToDao s) c = natToDao (l s c) :=
                      eqCongrArg (fun x => natToDao (l x c)) (natLeftInv s)
                    let hDaoEq : natToDao (w0 s c) = natToDao (l s c) :=
                      eqTrans hL (eqTrans hAg hR)
                    (eqIff _ _).mpr
                      (eqTrans (eqSymm (natLeftInv (w0 s c)))
                        (eqTrans (eqCongrArg natFromDao hDaoEq) (natLeftInv (l s c)))),
                  hw0.2.1⟩⟩))
        hw.1)
    h

theorem recToWenFromDao {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat) (k : Nat)
    (h : Dao.Core.Dissipation.Deadlines.Recoverable feasible keeps l k) :
    DaoliKernelV2Export.canon_d_Recoverable C
      (fun w0 => ∃ w, feasible w ∧ keeps w ∧ ∀ t c, w0 t c = natFromDao (w (natToDao t) c))
      (fun _ => True)
      (courseFromDao l) (natFromDao k) :=
  Exists.rec
    (motive := fun _ =>
      DaoliKernelV2Export.canon_d_Recoverable C
        (fun w0 => ∃ w, feasible w ∧ keeps w ∧ ∀ t c, w0 t c = natFromDao (w (natToDao t) c))
        (fun _ => True)
        (courseFromDao l) (natFromDao k))
    (fun (w : Nat → C → Nat) hw =>
      DaoliKernelV2Export.Exists.intro _ _ (courseFromDao w)
        ((andIff _ _).mpr
          ⟨⟨w, hw.1, hw.2.2, fun _ _ => Eq.refl _⟩,
           (andIff _ _).mpr
             ⟨fun s hs c =>
                let hsD : natToDao s ≤ k :=
                  eqSubst (p := fun y => natToDao s ≤ y) (natRightInv k) (leToDao hs)
                (eqIff _ _).mpr (eqCongrArg natFromDao (hw.2.1 (natToDao s) hsD c)),
              True.intro⟩⟩))
    h

theorem recFromWenFromDao {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat) (k : Nat)
    (h : DaoliKernelV2Export.canon_d_Recoverable C
      (fun w0 => ∃ w, feasible w ∧ keeps w ∧ ∀ t c, w0 t c = natFromDao (w (natToDao t) c))
      (fun _ => True)
      (courseFromDao l) (natFromDao k)) :
    Dao.Core.Dissipation.Deadlines.Recoverable feasible keeps l k :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => Dao.Core.Dissipation.Deadlines.Recoverable feasible keeps l k)
    (fun (w0 : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) hw0 =>
      let h1 : (∃ w, feasible w ∧ keeps w ∧ ∀ t c, w0 t c = natFromDao (w (natToDao t) c)) ∧
        DaoliKernelV2Export.And
          (DaoliKernelV2Export.canon_d_AgreeUpTo C w0 (courseFromDao l) (natFromDao k)) True :=
        (andIff _ _).mp hw0
      let h2 : DaoliKernelV2Export.canon_d_AgreeUpTo C w0 (courseFromDao l) (natFromDao k) ∧ True :=
        (andIff _ _).mp h1.2
      Exists.rec
        (motive := fun _ => Dao.Core.Dissipation.Deadlines.Recoverable feasible keeps l k)
        (fun (w : Nat → C → Nat) hw =>
          Exists.intro w
            ⟨hw.1,
             fun s hs c =>
               let hAg : w0 (natFromDao s) c = courseFromDao l (natFromDao s) c :=
                 (eqIff _ _).mp (h2.1 (natFromDao s) (leFromDao hs) c)
               let hL : natFromDao (w s c) = w0 (natFromDao s) c :=
                 eqTrans (eqCongrArg (fun x => natFromDao (w x c)) (eqSymm (natRightInv s)))
                   (eqSymm (hw.2.2 (natFromDao s) c))
               let hR : courseFromDao l (natFromDao s) c = natFromDao (l s c) :=
                 eqCongrArg (fun x => natFromDao (l x c)) (natRightInv s)
               let hWenEq : natFromDao (w s c) = natFromDao (l s c) :=
                 eqTrans hL (eqTrans hAg hR)
               eqTrans (eqSymm (natRightInv (w s c)))
                 (eqTrans (eqCongrArg natToDao hWenEq) (natRightInv (l s c))),
             hw.2.1⟩)
        h1.1)
    h

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.DLe, ``Nat.le, ``leIff),
  (``DaoliKernelV2Export.nat_lt, ``LT.lt, ``ltIff)]

end NoReturnAtData

namespace NoReturnAtBridge

open WenBridges.General.CanonDissipation.NoReturnAtData
open WenCone.canon_d_no_return_at_recoverable_iff

namespace WenEntry

def hPoint (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.canon_d_NoReturnAt C feasible keeps l N

def conclusion (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N n : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_d_Recoverable C feasible keeps l n →
      DaoliKernelV2Export.nat_lt n N)
    (DaoliKernelV2Export.nat_lt n N →
      DaoliKernelV2Export.canon_d_Recoverable C feasible keeps l n)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1} : Prop :=
  ∀ (C : Type w1)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat)
    (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat),
    WenEntry.conclusion C feasible keeps l N n

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.canon_d_no_return_at_recoverable_iff

namespace DaoEntry

def point {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat) (N : Nat) : Prop :=
  Dao.Core.Dissipation.Deadlines.NoReturnAt feasible keeps l N

def conclusion {C : Type u}
    (feasible keeps : (Nat → C → Nat) → Prop)
    (l : Nat → C → Nat) (N n : Nat) : Prop :=
  Dao.Core.Dissipation.Deadlines.Recoverable feasible keeps l n ↔ n < N

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1} : Prop :=
  ∀ {C : Type w1}
    {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat}
    {N : Nat}
    (point : DaoEntry.point feasible keeps l N)
    {n : Nat},
    DaoEntry.conclusion feasible keeps l N n

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Dissipation.Deadlines.NoReturnAt.recoverableIff

section Substitutions
set_option linter.unusedVariables false

def sigmaC (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat) : Type u := C

def sigmaFeasible (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat) : (Nat → C → Nat) → Prop :=
  fun w => ∃ w0, feasible w0 ∧ keeps w0 ∧ ∀ t c, w t c = natToDao (w0 (natFromDao t) c)

def sigmaKeeps (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat) : (Nat → C → Nat) → Prop :=
  fun _ => True

def sigmaL (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat) : Nat → C → Nat :=
  courseToDao l

def sigmaN (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat) : Nat :=
  natToDao N

def sigmaSmallN (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat) : Nat :=
  natToDao n

theorem pointGlue (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat) :
    DaoEntry.point
      (sigmaFeasible C feasible keeps l N hPoint n)
      (sigmaKeeps C feasible keeps l N hPoint n)
      (sigmaL C feasible keeps l N hPoint n)
      (sigmaN C feasible keeps l N hPoint n) :=
  let hPair := (andIff _ _).mp hPoint
  ⟨fun hRec => falseIff.mp (hPair.1 (recFromDao feasible keeps l N hRec)),
   fun k hLt =>
     let hLtW : DaoliKernelV2Export.nat_lt (natFromDao k) N :=
       eqSubst (p := fun y => DaoliKernelV2Export.nat_lt (natFromDao k) y) (natLeftInv N) (leFromDao hLt)
     eqSubst (p := fun x =>
       Dao.Core.Dissipation.Deadlines.Recoverable
         (sigmaFeasible C feasible keeps l N hPoint n)
         (sigmaKeeps C feasible keeps l N hPoint n)
         (sigmaL C feasible keeps l N hPoint n) x)
       (natRightInv k)
       (recToDao feasible keeps l (natFromDao k) (hPair.2 (natFromDao k) hLtW))⟩

theorem conclusionGlue (C : Type u)
    (feasible keeps : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop)
    (l : DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat)
    (N : DaoliKernelV2Export.Nat) (hPoint : WenEntry.hPoint C feasible keeps l N)
    (n : DaoliKernelV2Export.Nat)
    (hDao : DaoEntry.conclusion
      (sigmaFeasible C feasible keeps l N hPoint n)
      (sigmaKeeps C feasible keeps l N hPoint n)
      (sigmaL C feasible keeps l N hPoint n)
      (sigmaN C feasible keeps l N hPoint n)
      (sigmaSmallN C feasible keeps l N hPoint n)) :
    WenEntry.conclusion C feasible keeps l N n :=
  (andIff _ _).mpr
    ⟨fun hRec => (ltIff n N).mpr (hDao.mp (recToDao feasible keeps l n hRec)),
     fun hLt => recFromDao feasible keeps l n (hDao.mpr ((ltIff n N).mp hLt))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun C feasible keeps l N hPoint n =>
    conclusionGlue C feasible keeps l N hPoint n
      (@Dao.Core.Dissipation.Deadlines.NoReturnAt.recoverableIff
        (sigmaC C feasible keeps l N hPoint n)
        (sigmaFeasible C feasible keeps l N hPoint n)
        (sigmaKeeps C feasible keeps l N hPoint n)
        (sigmaL C feasible keeps l N hPoint n)
        (sigmaN C feasible keeps l N hPoint n)
        (pointGlue C feasible keeps l N hPoint n)
        (sigmaSmallN C feasible keeps l N hPoint n))

theorem daoFromWen : DaoStatement.{u} :=
  fun {C} {feasible keeps} {l} {N} point {n} =>
    let wFeas : (DaoliKernelV2Export.Nat → C → DaoliKernelV2Export.Nat) → Prop :=
      fun w0 => ∃ w, feasible w ∧ keeps w ∧ ∀ t c, w0 t c = natFromDao (w (natToDao t) c)
    let wPoint : WenEntry.hPoint C wFeas (fun _ => True) (courseFromDao l) (natFromDao N) :=
      (andIff _ _).mpr
        ⟨fun hRec => falseIff.mpr (point.1 (recFromWenFromDao feasible keeps l N hRec)),
         fun k hLt =>
           let hLtD : natToDao k < N :=
             eqSubst (p := fun y => natToDao k < y) (natRightInv N) (leToDao hLt)
           eqSubst (p := fun x =>
             DaoliKernelV2Export.canon_d_Recoverable C wFeas (fun _ => True) (courseFromDao l) x)
             (natLeftInv k)
             (recToWenFromDao feasible keeps l (natToDao k) (point.2 (natToDao k) hLtD))⟩
    let wRes := (andIff _ _).mp
      (DaoliKernelV2Export.canon_d_no_return_at_recoverable_iff
        C wFeas (fun _ => True) (courseFromDao l) (natFromDao N) wPoint (natFromDao n))
    ⟨fun hRec =>
       let h1 : natToDao (natFromDao n) < natToDao (natFromDao N) :=
         leToDao (wRes.1 (recToWenFromDao feasible keeps l n hRec))
       let h2 : n < natToDao (natFromDao N) :=
         eqSubst (p := fun x => x < natToDao (natFromDao N)) (natRightInv n) h1
       eqSubst (p := fun y => n < y) (natRightInv N) h2,
     fun hLt =>
       recFromWenFromDao feasible keeps l n (wRes.2 (leFromDao hLt))⟩

def spec : Guard.Spec where
  id := "canon_d_no_return_at_recoverable_iff"
  wenZh := "不归点充要"
  wenEn := "canon_d_no_return_at_recoverable_iff"
  wenUnit := "DAO-DISSIPATION-CANON"
  wenFile := "wen/examples/general/canon/02_dissipation_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_d_no_return_at_recoverable_iff
  daoThm := ``Dao.Core.Dissipation.Deadlines.NoReturnAt.recoverableIff
  daoFile := "formal/Dao/Core/Dissipation/Deadlines.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := NoReturnAtData.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``NoReturnAtData.natToDao, ``NoReturnAtData.natFromDao,
    ``NoReturnAtData.natLeftInv, ``NoReturnAtData.natRightInv,
    ``NoReturnAtData.natAddZero, ``NoReturnAtData.natAddSucc,
    ``NoReturnAtData.addLeToDao, ``NoReturnAtData.leToDao,
    ``NoReturnAtData.leFromDao,
    ``NoReturnAtData.courseToDao, ``NoReturnAtData.courseFromDao,
    ``NoReturnAtData.recToDao, ``NoReturnAtData.recFromDao,
    ``NoReturnAtData.recToWenFromDao, ``NoReturnAtData.recFromWenFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/le/lt bijection; feasible∧keeps transported jointly via pointwise extensionalization (no funext)"
  wenSide := [
    { sort := "carrier", index := 0, name := "C" },
    { sort := "carrier", index := 1, name := "feasible" },
    { sort := "carrier", index := 2, name := "keeps" },
    { sort := "carrier", index := 3, name := "l" },
    { sort := "carrier", index := 4, name := "N" },
    { sort := "premise", index := 5, name := "hPoint", entry := ``WenEntry.hPoint },
    { sort := "carrier", index := 6, name := "n" },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "C", glue := ``sigmaC },
    { sort := "carrier", index := 1, name := "feasible", glue := ``sigmaFeasible },
    { sort := "carrier", index := 2, name := "keeps", glue := ``sigmaKeeps },
    { sort := "carrier", index := 3, name := "l", glue := ``sigmaL },
    { sort := "carrier", index := 4, name := "N", glue := ``sigmaN },
    { sort := "premise", index := 5, name := "point",
      entry := ``DaoEntry.point, glue := ``pointGlue },
    { sort := "carrier", index := 6, name := "n", glue := ``sigmaSmallN },
    { sort := "conclusion", index := 7, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonDissipation.NoReturnAtBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms pointGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end NoReturnAtBridge

/-! ## 5. `并池破底律|canon_d_concurrent_drain_breaches_floor` ↔ `ReservePool.concurrentDrainBreachesFloor` -/

namespace ConcurrentDrainData

open WenCone.canon_d_concurrent_drain_breaches_floor

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem natPredToDao : ∀ n, natToDao (DaoliKernelV2Export.nat_pred n) = Nat.pred (natToDao n)
  | .zero => Eq.refl Nat.zero
  | .succ _ => Eq.refl _

theorem natPredFromDao : ∀ n, natFromDao (Nat.pred n) = DaoliKernelV2Export.nat_pred (natFromDao n)
  | Nat.zero => Eq.refl _
  | Nat.succ _ => Eq.refl _

theorem natSubToDao (a : DaoliKernelV2Export.Nat) : ∀ b,
    natToDao (DaoliKernelV2Export.nat_sub a b) = Nat.sub (natToDao a) (natToDao b)
  | .zero => Eq.refl _
  | .succ b => eqTrans (natPredToDao _) (eqCongrArg Nat.pred (natSubToDao a b))

theorem natSubFromDao (a : Nat) : ∀ b,
    natFromDao (Nat.sub a b) = DaoliKernelV2Export.nat_sub (natFromDao a) (natFromDao b)
  | Nat.zero => Eq.refl _
  | Nat.succ b => eqTrans (natPredFromDao _) (eqCongrArg DaoliKernelV2Export.nat_pred (natSubFromDao a b))

theorem natAddZero : ∀ a, DaoliKernelV2Export.add a .zero = a
  | .zero => Eq.refl _
  | .succ a => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddZero a)

theorem natAddSucc : ∀ a b,
    DaoliKernelV2Export.add a (.succ b) = .succ (DaoliKernelV2Export.add a b)
  | .zero, _ => Eq.refl _
  | .succ a, b => eqCongrArg DaoliKernelV2Export.Nat.succ (natAddSucc a b)

theorem natAddToDao (a : DaoliKernelV2Export.Nat) : ∀ b,
    natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero => eqCongrArg natToDao (natAddZero a)
  | .succ b =>
    eqTrans (eqCongrArg natToDao (natAddSucc a b)) (eqCongrArg Nat.succ (natAddToDao a b))

theorem natAddFromDao (a : Nat) : ∀ b,
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | Nat.zero => eqSymm (natAddZero (natFromDao a))
  | Nat.succ b =>
    eqTrans (eqCongrArg DaoliKernelV2Export.Nat.succ (natAddFromDao a b))
      (eqSymm (natAddSucc (natFromDao a) (natFromDao b)))

theorem addLeToDao (a : DaoliKernelV2Export.Nat) :
    ∀ k, natToDao a ≤ natToDao (DaoliKernelV2Export.add a k)
  | .zero =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddZero a))) Nat.le.refl
  | .succ k =>
    eqSubst (p := fun x => natToDao a ≤ x)
      (eqSymm (eqCongrArg natToDao (natAddSucc a k))) (Nat.le.step (addLeToDao a k))

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    natToDao a ≤ natToDao b :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => natToDao a ≤ natToDao b)
    (fun k hk =>
      let hkEq : DaoliKernelV2Export.add a k = b :=
        DaoliKernelV2Export.Eq.rec (motive := fun x _ => DaoliKernelV2Export.add a k = x)
          (Eq.refl _) hk
      eqSubst (p := fun x => natToDao a ≤ x) (eqCongrArg natToDao hkEq) (addLeToDao a k))
    h

theorem leFromDao {a b : Nat} (h : a ≤ b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Nat.le.rec
    (motive := fun x _ =>
      DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
        (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
          (DaoliKernelV2Export.add (natFromDao a) k) (natFromDao x)))
    (DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ .zero
      (eqSubst (p := fun x => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat x (natFromDao a))
        (eqSymm (natAddZero (natFromDao a)))
        (DaoliKernelV2Export.Eq.refl _ (natFromDao a))))
    (fun {m} _ ih =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ =>
          DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
            (fun k => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) k) (.succ (natFromDao m))))
        (fun k hk =>
          let hkEq : DaoliKernelV2Export.add (natFromDao a) k = natFromDao m :=
            DaoliKernelV2Export.Eq.rec (motive := fun x _ => DaoliKernelV2Export.add (natFromDao a) k = x)
              (Eq.refl _) hk
          let hStep : DaoliKernelV2Export.add (natFromDao a) (.succ k) = .succ (natFromDao m) :=
            eqTrans (natAddSucc (natFromDao a) k) (eqCongrArg DaoliKernelV2Export.Nat.succ hkEq)
          DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (.succ k)
            (eqSubst (p := fun x => DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
              (DaoliKernelV2Export.add (natFromDao a) (.succ k)) x)
              hStep (DaoliKernelV2Export.Eq.refl _ _)))
        ih)
    h

theorem leIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.DLe a b ↔ natToDao a ≤ natToDao b :=
  ⟨leToDao, fun h =>
    let h1 := leFromDao h
    let h2 := eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao (natToDao b)))
      (natLeftInv a) h1
    eqSubst (p := fun y => DaoliKernelV2Export.DLe a y) (natLeftInv b) h2⟩

theorem ltIff (a b : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.nat_lt a b ↔ natToDao a < natToDao b :=
  leIff (.succ a) b

theorem poolStepToDao (supply d res : DaoliKernelV2Export.Nat) :
    natToDao (DaoliKernelV2Export.canon_d_pool_step supply d res) =
      Dao.Core.Dissipation.ReservePool.ReservePool.step (natToDao supply) (natToDao d) (natToDao res) :=
  eqTrans (natSubToDao (DaoliKernelV2Export.add res supply) d)
    (eqCongrArg (fun x => Nat.sub x (natToDao d)) (natAddToDao res supply))

theorem poolStepFromDao (supply d res : Nat) :
    natFromDao (Dao.Core.Dissipation.ReservePool.ReservePool.step supply d res) =
      DaoliKernelV2Export.canon_d_pool_step (natFromDao supply) (natFromDao d) (natFromDao res) :=
  eqTrans (natSubFromDao (Nat.add res supply) d)
    (eqCongrArg (fun x => DaoliKernelV2Export.nat_sub x (natFromDao d)) (natAddFromDao res supply))

theorem poolConcToDao (storage supply d1 d2 : DaoliKernelV2Export.Nat) :
    natToDao (DaoliKernelV2Export.canon_d_pool_concurrent_step storage supply d1 d2) =
      Dao.Core.Dissipation.ReservePool.ReservePool.step
        (natToDao supply) (Nat.add (natToDao d1) (natToDao d2)) (natToDao storage) :=
  eqTrans (poolStepToDao supply (DaoliKernelV2Export.add d1 d2) storage)
    (eqCongrArg (fun x => Dao.Core.Dissipation.ReservePool.ReservePool.step (natToDao supply) x (natToDao storage))
      (natAddToDao d1 d2))

theorem poolConcFromDao (storage supply d1 d2 : Nat) :
    natFromDao (Dao.Core.Dissipation.ReservePool.ReservePool.step supply (Nat.add d1 d2) storage) =
      DaoliKernelV2Export.canon_d_pool_concurrent_step
        (natFromDao storage) (natFromDao supply) (natFromDao d1) (natFromDao d2) :=
  eqTrans (poolStepFromDao supply (Nat.add d1 d2) storage)
    (eqCongrArg (fun x => DaoliKernelV2Export.canon_d_pool_step (natFromDao supply) x (natFromDao storage))
      (natAddFromDao d1 d2))

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.add, ``Nat.add, ``natAddToDao),
  (``DaoliKernelV2Export.nat_sub, ``Nat.sub, ``natSubToDao),
  (``DaoliKernelV2Export.DLe, ``Nat.le, ``leIff),
  (``DaoliKernelV2Export.nat_lt, ``LT.lt, ``ltIff),
  (``DaoliKernelV2Export.canon_d_pool_step,
   ``Dao.Core.Dissipation.ReservePool.ReservePool.step, ``poolStepToDao),
  (``DaoliKernelV2Export.canon_d_pool_concurrent_step,
   ``Dao.Core.Dissipation.ReservePool.ReservePool.concurrentStep, ``poolConcToDao)]

end ConcurrentDrainData

namespace ConcurrentDrainBridge

open WenBridges.General.CanonDissipation.ConcurrentDrainData
open WenCone.canon_d_concurrent_drain_breaches_floor

namespace WenEntry

def hFloorPos (floor : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.nat_lt .zero floor

def hSingle1 (storage floor supply d1 : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.DLe (DaoliKernelV2Export.add floor d1) (DaoliKernelV2Export.add storage supply)

def hSingle2 (storage floor supply d2 : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.DLe (DaoliKernelV2Export.add floor d2) (DaoliKernelV2Export.add storage supply)

def hConcExceeds (storage floor supply d1 d2 : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.nat_lt (DaoliKernelV2Export.add storage supply)
    (DaoliKernelV2Export.add floor (DaoliKernelV2Export.add d1 d2))

def conclusion (storage floor supply d1 d2 : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.DLe floor (DaoliKernelV2Export.canon_d_pool_step supply d1 storage))
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.DLe floor (DaoliKernelV2Export.canon_d_pool_step supply d2 storage))
      (DaoliKernelV2Export.nat_lt
        (DaoliKernelV2Export.canon_d_pool_concurrent_step storage supply d1 d2) floor))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2),
    WenEntry.conclusion storage floor supply d1 d2

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.canon_d_concurrent_drain_breaches_floor

namespace DaoEntry

def hFloorPos (pool : Dao.Core.Dissipation.ReservePool.ReservePool) : Prop :=
  0 < pool.floor

def hSingle₁ (pool : Dao.Core.Dissipation.ReservePool.ReservePool) (d₁ : Nat) : Prop :=
  pool.floor + d₁ ≤ pool.storage + pool.supply

def hSingle₂ (pool : Dao.Core.Dissipation.ReservePool.ReservePool) (d₂ : Nat) : Prop :=
  pool.floor + d₂ ≤ pool.storage + pool.supply

def hConcExceeds (pool : Dao.Core.Dissipation.ReservePool.ReservePool) (d₁ d₂ : Nat) : Prop :=
  pool.storage + pool.supply < pool.floor + (d₁ + d₂)

def conclusion (pool : Dao.Core.Dissipation.ReservePool.ReservePool) (d₁ d₂ : Nat) : Prop :=
  pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step pool.supply d₁ pool.storage ∧
  pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step pool.supply d₂ pool.storage ∧
  pool.concurrentStep d₁ d₂ < pool.floor

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ (pool : Dao.Core.Dissipation.ReservePool.ReservePool)
    (d₁ d₂ : Nat)
    (hFloorPos : DaoEntry.hFloorPos pool)
    (hSingle₁ : DaoEntry.hSingle₁ pool d₁)
    (hSingle₂ : DaoEntry.hSingle₂ pool d₂)
    (hConcExceeds : DaoEntry.hConcExceeds pool d₁ d₂),
    DaoEntry.conclusion pool d₁ d₂

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.Dissipation.ReservePool.concurrentDrainBreachesFloor

section Substitutions
set_option linter.unusedVariables false

def sigmaPool (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2) :
    Dao.Core.Dissipation.ReservePool.ReservePool :=
  { storage := natToDao storage, floor := natToDao floor, supply := natToDao supply, draw := 0 }

def sigmaD1 (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2) : Nat :=
  natToDao d1

def sigmaD2 (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2) : Nat :=
  natToDao d2

theorem hFloorPosGlue (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2) :
    DaoEntry.hFloorPos (sigmaPool storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds) :=
  leToDao hFloorPos

theorem hSingle1Glue (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2) :
    DaoEntry.hSingle₁
      (sigmaPool storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
      (sigmaD1 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds) :=
  let h1 := eqSubst (p := fun x => x ≤ natToDao (DaoliKernelV2Export.add storage supply))
    (natAddToDao floor d1) (leToDao hSingle1)
  eqSubst (p := fun y => Nat.add (natToDao floor) (natToDao d1) ≤ y)
    (natAddToDao storage supply) h1

theorem hSingle2Glue (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2) :
    DaoEntry.hSingle₂
      (sigmaPool storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
      (sigmaD2 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds) :=
  let h1 := eqSubst (p := fun x => x ≤ natToDao (DaoliKernelV2Export.add storage supply))
    (natAddToDao floor d2) (leToDao hSingle2)
  eqSubst (p := fun y => Nat.add (natToDao floor) (natToDao d2) ≤ y)
    (natAddToDao storage supply) h1

theorem hConcExceedsGlue (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2) :
    DaoEntry.hConcExceeds
      (sigmaPool storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
      (sigmaD1 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
      (sigmaD2 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds) :=
  let h1 := eqSubst (p := fun x => x < natToDao (DaoliKernelV2Export.add floor (DaoliKernelV2Export.add d1 d2)))
    (natAddToDao storage supply) (leToDao hConcExceeds)
  let hR : natToDao (DaoliKernelV2Export.add floor (DaoliKernelV2Export.add d1 d2)) =
      Nat.add (natToDao floor) (Nat.add (natToDao d1) (natToDao d2)) :=
    eqTrans (natAddToDao floor (DaoliKernelV2Export.add d1 d2))
      (eqCongrArg (Nat.add (natToDao floor)) (natAddToDao d1 d2))
  eqSubst (p := fun y => Nat.add (natToDao storage) (natToDao supply) < y) hR h1

theorem conclusionGlue (storage floor supply d1 d2 : DaoliKernelV2Export.Nat)
    (hFloorPos : WenEntry.hFloorPos floor)
    (hSingle1 : WenEntry.hSingle1 storage floor supply d1)
    (hSingle2 : WenEntry.hSingle2 storage floor supply d2)
    (hConcExceeds : WenEntry.hConcExceeds storage floor supply d1 d2)
    (hDao : DaoEntry.conclusion
      (sigmaPool storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
      (sigmaD1 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
      (sigmaD2 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)) :
    WenEntry.conclusion storage floor supply d1 d2 :=
  (andIff _ _).mpr
    ⟨(leIff _ _).mpr (eqSubst (p := fun y => natToDao floor ≤ y)
       (eqSymm (poolStepToDao supply d1 storage)) hDao.1),
     (andIff _ _).mpr
       ⟨(leIff _ _).mpr (eqSubst (p := fun y => natToDao floor ≤ y)
          (eqSymm (poolStepToDao supply d2 storage)) hDao.2.1),
        (ltIff _ _).mpr (eqSubst (p := fun x => x < natToDao floor)
          (eqSymm (poolConcToDao storage supply d1 d2)) hDao.2.2)⟩⟩

end Substitutions

theorem wenFromDao : WenStatement :=
  fun storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds =>
    conclusionGlue storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds
      (@Dao.Core.Dissipation.ReservePool.concurrentDrainBreachesFloor
        (sigmaPool storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
        (sigmaD1 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
        (sigmaD2 storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
        (hFloorPosGlue storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
        (hSingle1Glue storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
        (hSingle2Glue storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds)
        (hConcExceedsGlue storage floor supply d1 d2 hFloorPos hSingle1 hSingle2 hConcExceeds))

theorem daoFromWen : DaoStatement :=
  fun pool d₁ d₂ hFloorPos hSingle₁ hSingle₂ hConcExceeds =>
    let wPos : WenEntry.hFloorPos (natFromDao pool.floor) := leFromDao hFloorPos
    let wS1 : WenEntry.hSingle1 (natFromDao pool.storage) (natFromDao pool.floor)
        (natFromDao pool.supply) (natFromDao d₁) :=
      let h1 := eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao (Nat.add pool.storage pool.supply)))
        (natAddFromDao pool.floor d₁) (leFromDao hSingle₁)
      eqSubst (p := fun y => DaoliKernelV2Export.DLe (DaoliKernelV2Export.add (natFromDao pool.floor) (natFromDao d₁)) y)
        (natAddFromDao pool.storage pool.supply) h1
    let wS2 : WenEntry.hSingle2 (natFromDao pool.storage) (natFromDao pool.floor)
        (natFromDao pool.supply) (natFromDao d₂) :=
      let h1 := eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao (Nat.add pool.storage pool.supply)))
        (natAddFromDao pool.floor d₂) (leFromDao hSingle₂)
      eqSubst (p := fun y => DaoliKernelV2Export.DLe (DaoliKernelV2Export.add (natFromDao pool.floor) (natFromDao d₂)) y)
        (natAddFromDao pool.storage pool.supply) h1
    let wConc : WenEntry.hConcExceeds (natFromDao pool.storage) (natFromDao pool.floor)
        (natFromDao pool.supply) (natFromDao d₁) (natFromDao d₂) :=
      let h1 := eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x (natFromDao (Nat.add pool.floor (Nat.add d₁ d₂))))
        (natAddFromDao pool.storage pool.supply) (leFromDao hConcExceeds)
      let hR : natFromDao (Nat.add pool.floor (Nat.add d₁ d₂)) =
          DaoliKernelV2Export.add (natFromDao pool.floor)
            (DaoliKernelV2Export.add (natFromDao d₁) (natFromDao d₂)) :=
        eqTrans (natAddFromDao pool.floor (Nat.add d₁ d₂))
          (eqCongrArg (DaoliKernelV2Export.add (natFromDao pool.floor)) (natAddFromDao d₁ d₂))
      eqSubst (p := fun y => DaoliKernelV2Export.nat_lt
        (DaoliKernelV2Export.add (natFromDao pool.storage) (natFromDao pool.supply)) y) hR h1
    let wRes := (andIff _ _).mp
      (DaoliKernelV2Export.canon_d_concurrent_drain_breaches_floor
        (natFromDao pool.storage) (natFromDao pool.floor) (natFromDao pool.supply)
        (natFromDao d₁) (natFromDao d₂) wPos wS1 wS2 wConc)
    let wRest := (andIff _ _).mp wRes.2
    let hOut1 : pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step pool.supply d₁ pool.storage :=
      let a1 := eqSubst (p := fun y => natToDao (natFromDao pool.floor) ≤ y)
        (poolStepToDao (natFromDao pool.supply) (natFromDao d₁) (natFromDao pool.storage)) (leToDao wRes.1)
      let a2 := eqSubst (p := fun x => x ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        (natToDao (natFromDao pool.supply)) (natToDao (natFromDao d₁)) (natToDao (natFromDao pool.storage)))
        (natRightInv pool.floor) a1
      let a3 := eqSubst (p := fun x => pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        x (natToDao (natFromDao d₁)) (natToDao (natFromDao pool.storage)))
        (natRightInv pool.supply) a2
      let a4 := eqSubst (p := fun x => pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        pool.supply x (natToDao (natFromDao pool.storage)))
        (natRightInv d₁) a3
      eqSubst (p := fun x => pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        pool.supply d₁ x) (natRightInv pool.storage) a4
    let hOut2 : pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step pool.supply d₂ pool.storage :=
      let a1 := eqSubst (p := fun y => natToDao (natFromDao pool.floor) ≤ y)
        (poolStepToDao (natFromDao pool.supply) (natFromDao d₂) (natFromDao pool.storage)) (leToDao wRest.1)
      let a2 := eqSubst (p := fun x => x ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        (natToDao (natFromDao pool.supply)) (natToDao (natFromDao d₂)) (natToDao (natFromDao pool.storage)))
        (natRightInv pool.floor) a1
      let a3 := eqSubst (p := fun x => pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        x (natToDao (natFromDao d₂)) (natToDao (natFromDao pool.storage)))
        (natRightInv pool.supply) a2
      let a4 := eqSubst (p := fun x => pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        pool.supply x (natToDao (natFromDao pool.storage)))
        (natRightInv d₂) a3
      eqSubst (p := fun x => pool.floor ≤ Dao.Core.Dissipation.ReservePool.ReservePool.step
        pool.supply d₂ x) (natRightInv pool.storage) a4
    let hOut3 : pool.concurrentStep d₁ d₂ < pool.floor :=
      let a1 := eqSubst (p := fun x => x < natToDao (natFromDao pool.floor))
        (poolConcToDao (natFromDao pool.storage) (natFromDao pool.supply) (natFromDao d₁) (natFromDao d₂))
        (leToDao wRest.2)
      let a2 := eqSubst (p := fun y => Dao.Core.Dissipation.ReservePool.ReservePool.step
        (natToDao (natFromDao pool.supply)) (Nat.add (natToDao (natFromDao d₁)) (natToDao (natFromDao d₂)))
        (natToDao (natFromDao pool.storage)) < y)
        (natRightInv pool.floor) a1
      let a3 := eqSubst (p := fun x => Dao.Core.Dissipation.ReservePool.ReservePool.step
        x (Nat.add (natToDao (natFromDao d₁)) (natToDao (natFromDao d₂)))
        (natToDao (natFromDao pool.storage)) < pool.floor)
        (natRightInv pool.supply) a2
      let a4 := eqSubst (p := fun x => Dao.Core.Dissipation.ReservePool.ReservePool.step
        pool.supply (Nat.add x (natToDao (natFromDao d₂)))
        (natToDao (natFromDao pool.storage)) < pool.floor)
        (natRightInv d₁) a3
      let a5 := eqSubst (p := fun x => Dao.Core.Dissipation.ReservePool.ReservePool.step
        pool.supply (Nat.add d₁ x)
        (natToDao (natFromDao pool.storage)) < pool.floor)
        (natRightInv d₂) a4
      eqSubst (p := fun x => Dao.Core.Dissipation.ReservePool.ReservePool.step
        pool.supply (Nat.add d₁ d₂) x < pool.floor)
        (natRightInv pool.storage) a5
    ⟨hOut1, hOut2, hOut3⟩

def spec : Guard.Spec where
  id := "canon_d_concurrent_drain_breaches_floor"
  wenZh := "并池破底律"
  wenEn := "canon_d_concurrent_drain_breaches_floor"
  wenUnit := "DAO-DISSIPATION-CANON"
  wenFile := "wen/examples/general/canon/02_dissipation_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_d_concurrent_drain_breaches_floor
  daoThm := ``Dao.Core.Dissipation.ReservePool.concurrentDrainBreachesFloor
  daoFile := "formal/Dao/Core/Dissipation/ReservePool.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ConcurrentDrainData.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``ConcurrentDrainData.natToDao, ``ConcurrentDrainData.natFromDao,
    ``ConcurrentDrainData.natLeftInv, ``ConcurrentDrainData.natRightInv,
    ``ConcurrentDrainData.natPredToDao, ``ConcurrentDrainData.natPredFromDao,
    ``ConcurrentDrainData.natSubToDao, ``ConcurrentDrainData.natSubFromDao,
    ``ConcurrentDrainData.natAddZero, ``ConcurrentDrainData.natAddSucc,
    ``ConcurrentDrainData.natAddToDao, ``ConcurrentDrainData.natAddFromDao,
    ``ConcurrentDrainData.addLeToDao, ``ConcurrentDrainData.leToDao,
    ``ConcurrentDrainData.leFromDao,
    ``ConcurrentDrainData.poolStepToDao, ``ConcurrentDrainData.poolStepFromDao,
    ``ConcurrentDrainData.poolConcToDao, ``ConcurrentDrainData.poolConcFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/add/sub/le/lt bijection; Wen unpacked pool scalars packaged into Dao ReservePool (draw := 0 unused)"
  wenSide := [
    { sort := "carrier", index := 0, name := "storage" },
    { sort := "carrier", index := 1, name := "floor" },
    { sort := "carrier", index := 2, name := "supply" },
    { sort := "carrier", index := 3, name := "d1" },
    { sort := "carrier", index := 4, name := "d2" },
    { sort := "premise", index := 5, name := "hFloorPos", entry := ``WenEntry.hFloorPos },
    { sort := "premise", index := 6, name := "hSingle1", entry := ``WenEntry.hSingle1 },
    { sort := "premise", index := 7, name := "hSingle2", entry := ``WenEntry.hSingle2 },
    { sort := "premise", index := 8, name := "hConcExceeds", entry := ``WenEntry.hConcExceeds },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "pool", glue := ``sigmaPool },
    { sort := "carrier", index := 1, name := "d₁", glue := ``sigmaD1 },
    { sort := "carrier", index := 2, name := "d₂", glue := ``sigmaD2 },
    { sort := "premise", index := 3, name := "hFloorPos",
      entry := ``DaoEntry.hFloorPos, glue := ``hFloorPosGlue },
    { sort := "premise", index := 4, name := "hSingle₁",
      entry := ``DaoEntry.hSingle₁, glue := ``hSingle1Glue },
    { sort := "premise", index := 5, name := "hSingle₂",
      entry := ``DaoEntry.hSingle₂, glue := ``hSingle2Glue },
    { sort := "premise", index := 6, name := "hConcExceeds",
      entry := ``DaoEntry.hConcExceeds, glue := ``hConcExceedsGlue },
    { sort := "conclusion", index := 7, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonDissipation.ConcurrentDrainBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hFloorPosGlue
#print axioms hSingle1Glue
#print axioms hSingle2Glue
#print axioms hConcExceedsGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ConcurrentDrainBridge

/-! ## 6. `定增不永活律|canon_d_det_uniform_increment_not_viable` ↔ `StorageEscape.detUniformIncrementNotViable` -/

namespace DetUniformIncData

open WenCone.canon_d_det_uniform_increment_not_viable

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)

def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)

theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)

theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

noncomputable def scaleToDao {V : Type w} (M : DaoliKernelV2Export.OrderedScale V) :
    Dao.Core.Dissipation.OrderedScale.OrderedScale V :=
  match M with
  | .mk _ zero add le _unused leRefl leTrans zeroAdd addZero addLeAdd =>
    { zero := zero
      add := add
      le := le
      leRefl := leRefl
      leTrans := fun h1 h2 => leTrans _ _ _ h1 h2
      zeroAdd := fun a => (eqIff _ _).mp (zeroAdd a)
      addZero := fun a => (eqIff _ _).mp (addZero a)
      addLeAdd := fun h1 h2 => addLeAdd _ _ _ _ h1 h2 }

def scaleFromDao {V : Type w} (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V) :
    DaoliKernelV2Export.OrderedScale V :=
  DaoliKernelV2Export.OrderedScale.mk V M.zero M.add M.le M.zero
    M.leRefl
    (fun _ _ _ h1 h2 => M.leTrans h1 h2)
    (fun a => (eqIff _ _).mpr (M.zeroAdd a))
    (fun a => (eqIff _ _).mpr (M.addZero a))
    (fun _ _ _ _ h1 h2 => M.addLeAdd h1 h2)

theorem scaleAddToDao {V : Type w} (M : DaoliKernelV2Export.OrderedScale V) (a b : V) :
    DaoliKernelV2Export.scale_add V M a b = (scaleToDao M).add a b :=
  match M with
  | .mk _ _ _ _ _ _ _ _ _ _ => Eq.refl _

theorem scaleLeToDao {V : Type w} (M : DaoliKernelV2Export.OrderedScale V) (a b : V) :
    DaoliKernelV2Export.scale_le V M a b = (scaleToDao M).le a b :=
  match M with
  | .mk _ _ _ _ _ _ _ _ _ _ => Eq.refl _

theorem scaleAddFromDao {V : Type w} (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V) (a b : V) :
    M.add a b = DaoliKernelV2Export.scale_add V (scaleFromDao M) a b :=
  Eq.refl _

theorem scaleLeFromDao {V : Type w} (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V) (a b : V) :
    M.le a b = DaoliKernelV2Export.scale_le V (scaleFromDao M) a b :=
  Eq.refl _

theorem incrementLevelToDao {V : Type w} (M : DaoliKernelV2Export.OrderedScale V)
    (base d : V) : ∀ n : DaoliKernelV2Export.Nat,
    DaoliKernelV2Export.canon_d_increment_level V M base d n =
      Dao.Core.Dissipation.StorageEscape.incrementLevel (scaleToDao M) base d (natToDao n)
  | .zero => Eq.refl base
  | .succ n =>
    eqTrans
      (scaleAddToDao M (DaoliKernelV2Export.canon_d_increment_level V M base d n) d)
      (eqCongrArg (fun x => (scaleToDao M).add x d) (incrementLevelToDao M base d n))

theorem incrementLevelFromDao {V : Type w} (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V)
    (base d : V) : ∀ n : Nat,
    Dao.Core.Dissipation.StorageEscape.incrementLevel M base d n =
      DaoliKernelV2Export.canon_d_increment_level V (scaleFromDao M) base d (natFromDao n)
  | Nat.zero => Eq.refl base
  | Nat.succ n =>
    eqCongrArg (fun x => M.add x d) (incrementLevelFromDao M base d n)

theorem traceSnoc {S : Type u} {A : Type v} {P : Dao.Core.Kernel.Unfolding.Process S A}
    {s m t : S} {a : A} {as : List A}
    (hTr : Dao.Core.Kernel.Unfolding.Trace P s as m)
    (hStep : P.step m a t) :
    Dao.Core.Kernel.Unfolding.Trace P s (as ++ [a]) t :=
  Dao.Core.Kernel.Unfolding.Trace.rec
    (motive := fun x xs y _ => ∀ {z : S}, P.step y a z →
      Dao.Core.Kernel.Unfolding.Trace P x (xs ++ [a]) z)
    (fun _ _ hs => Dao.Core.Kernel.Unfolding.Trace.cons hs (Dao.Core.Kernel.Unfolding.Trace.nil _))
    (fun h1 _ ih _ hs => Dao.Core.Kernel.Unfolding.Trace.cons h1 (ih hs))
    hTr hStep

theorem wenReachNCons {S : Type u} (f : S → S) :
    ∀ (n : DaoliKernelV2Export.Nat) {s m t : S},
    m = f s →
    DaoliKernelV2Export.canon_d_ReachN S DaoliKernelV2Export.Unit
      (DaoliKernelV2Export.canon_d_det_process S f) n m t →
    DaoliKernelV2Export.canon_d_ReachN S DaoliKernelV2Export.Unit
      (DaoliKernelV2Export.canon_d_det_process S f) (.succ n) s t
  | .zero, s, _, t, hStep, hEq =>
    let hmEq : _ = t := (eqIff _ _).mp hEq
    DaoliKernelV2Export.Exists.intro S _ s
      ((andIff _ _).mpr
        ⟨(eqIff _ _).mpr (Eq.refl s),
         DaoliKernelV2Export.Exists.intro _ _ DaoliKernelV2Export.Unit.unit
           ((eqIff _ _).mpr (eqTrans (eqSymm hmEq) hStep))⟩)
  | .succ k, s, _, t, hStep, hRest =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ =>
        DaoliKernelV2Export.canon_d_ReachN S DaoliKernelV2Export.Unit
          (DaoliKernelV2Export.canon_d_det_process S f) (.succ (.succ k)) s t)
      (fun mid hPair =>
        let hp := (andIff _ _).mp hPair
        DaoliKernelV2Export.Exists.intro S _ mid
          ((andIff _ _).mpr
            ⟨wenReachNCons f k hStep hp.1, hp.2⟩))
      hRest

theorem daoReachToWen {S : Type u} (f : S → S) {s t : S}
    (h : Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s t) :
    DaoliKernelV2Export.canon_d_Reach S DaoliKernelV2Export.Unit
      (DaoliKernelV2Export.canon_d_det_process S f) s t :=
  Exists.rec
    (motive := fun _ =>
      DaoliKernelV2Export.canon_d_Reach S DaoliKernelV2Export.Unit
        (DaoliKernelV2Export.canon_d_det_process S f) s t)
    (fun _ hTr =>
      Dao.Core.Kernel.Unfolding.Trace.rec
        (motive := fun x _ y _ =>
          DaoliKernelV2Export.canon_d_Reach S DaoliKernelV2Export.Unit
            (DaoliKernelV2Export.canon_d_det_process S f) x y)
        (fun x =>
          DaoliKernelV2Export.Exists.intro _ _ .zero ((eqIff _ _).mpr (Eq.refl x)))
        (fun hStep _ ih =>
          DaoliKernelV2Export.Exists.rec
            (motive := fun _ =>
              DaoliKernelV2Export.canon_d_Reach S DaoliKernelV2Export.Unit
                (DaoliKernelV2Export.canon_d_det_process S f) _ _)
            (fun n hn =>
              DaoliKernelV2Export.Exists.intro _ _ (.succ n) (wenReachNCons f n hStep hn))
            ih)
        hTr)
    h

theorem wenReachNToDao {S : Type u} (f : S → S) :
    ∀ (n : DaoliKernelV2Export.Nat) {s t : S},
    DaoliKernelV2Export.canon_d_ReachN S DaoliKernelV2Export.Unit
      (DaoliKernelV2Export.canon_d_det_process S f) n s t →
    Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s t
  | .zero, s, _, hEq =>
    eqSubst (p := fun y => Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s y)
      ((eqIff _ _).mp hEq) ⟨[], Dao.Core.Kernel.Unfolding.Trace.nil s⟩
  | .succ k, s, t, hRest =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ =>
        Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s t)
      (fun (mid : S) (hPair : DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_d_ReachN S DaoliKernelV2Export.Unit
          (DaoliKernelV2Export.canon_d_det_process S f) k s mid)
        (DaoliKernelV2Export.Exists DaoliKernelV2Export.Unit
          (fun a => DaoliKernelV2Export.canon_d_det_process S f mid a t))) =>
        let hp := (andIff _ _).mp hPair
        Exists.rec
          (motive := fun _ =>
            Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s t)
          (fun as hTr =>
            DaoliKernelV2Export.Exists.rec
              (motive := fun _ =>
                Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s t)
              (fun _a hStep =>
                ⟨as ++ [()], traceSnoc hTr ((eqIff _ _).mp hStep)⟩)
              hp.2)
          (wenReachNToDao f k hp.1))
      hRest

theorem wenReachToDao {S : Type u} (f : S → S) {s t : S}
    (h : DaoliKernelV2Export.canon_d_Reach S DaoliKernelV2Export.Unit
      (DaoliKernelV2Export.canon_d_det_process S f) s t) :
    Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s t :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ =>
      Dao.Core.Kernel.Unfolding.Reach (Dao.Core.Kernel.Unfolding.detProcess f) s t)
    (fun n hn => wenReachNToDao f n hn)
    h

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.OrderedScale,
   ``Dao.Core.Dissipation.OrderedScale.OrderedScale, ``scaleAddToDao),
  (``DaoliKernelV2Export.canon_d_increment_level,
   ``Dao.Core.Dissipation.StorageEscape.incrementLevel, ``incrementLevelToDao),
  (``DaoliKernelV2Export.canon_d_Reach,
   ``Dao.Core.Kernel.Unfolding.Reach, ``wenReachToDao)]

end DetUniformIncData

namespace DetUniformIncBridge

open WenBridges.General.CanonDissipation.DetUniformIncData
open WenCone.canon_d_det_uniform_increment_not_viable

namespace WenEntry

def hGain {S : Type u} {V : Type w} (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (d : V) : Prop :=
  ∀ s : S, guard s →
    DaoliKernelV2Export.scale_le V M (DaoliKernelV2Export.scale_add V M (storage s) d) (storage (f s))

def hCap {S : Type u} {V : Type w} (M : DaoliKernelV2Export.OrderedScale V)
    (guard : S → Prop) (storage : S → V) (bound : V) : Prop :=
  ∀ s : S, guard s →
    DaoliKernelV2Export.scale_le V M (storage s) bound

def hCross {S : Type u} {V : Type w} (M : DaoliKernelV2Export.OrderedScale V)
    (storage : S → V) (s0 : S) (d bound : V) : Prop :=
  DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat
    (fun n => DaoliKernelV2Export.Not
      (DaoliKernelV2Export.scale_le V M
        (DaoliKernelV2Export.canon_d_increment_level V M (storage s0) d n) bound))

def conclusion {S : Type u} (f : S → S) (guard : S → Prop) (s0 : S) : Prop :=
  DaoliKernelV2Export.Not
    (DaoliKernelV2Export.canon_d_ViabilityKernel S DaoliKernelV2Export.Unit
      (DaoliKernelV2Export.canon_d_det_process S f) guard s0)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (S : Type w1) (V : Type w2)
    (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V)
    (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound),
    WenEntry.conclusion f guard s0

theorem wenStatementIsExport : WenStatement.{u, w} :=
  @DaoliKernelV2Export.canon_d_det_uniform_increment_not_viable

namespace DaoEntry

def gain {S : Type u} {V : Type w}
    (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (δ : V) : Prop :=
  ∀ s : S, guard s → M.le (M.add (storage s) δ) (storage (f s))

def cap {S : Type u} {V : Type w}
    (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V)
    (guard : S → Prop) (storage : S → V) (bound : V) : Prop :=
  ∀ s : S, guard s → M.le (storage s) bound

def cross {S : Type u} {V : Type w}
    (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V)
    (storage : S → V) (s₀ : S) (δ bound : V) : Prop :=
  ∃ n, ¬ M.le (Dao.Core.Dissipation.StorageEscape.incrementLevel M (storage s₀) δ n) bound

def conclusion {S : Type u} (f : S → S) (guard : S → Prop) (s₀ : S) : Prop :=
  ¬ Dao.Core.Kernel.Fixpoint.ViabilityKernel (Dao.Core.Kernel.Unfolding.detProcess f) guard s₀

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2} : Prop :=
  ∀ {S : Type w1} {V : Type w2}
    (M : Dao.Core.Dissipation.OrderedScale.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V)
    (s₀ : S) (δ bound : V)
    (gain : DaoEntry.gain M f guard storage δ)
    (cap : DaoEntry.cap M guard storage bound)
    (cross : DaoEntry.cross M storage s₀ δ bound),
    DaoEntry.conclusion f guard s₀

theorem daoStatementIsDao : DaoStatement.{u, w} :=
  @Dao.Core.Dissipation.StorageEscape.detUniformIncrementNotViable

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : Type u := S

def sigmaV (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : Type w := V

noncomputable def sigmaM (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) :
    Dao.Core.Dissipation.OrderedScale.OrderedScale V := scaleToDao M

def sigmaF (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : S → S := f

def sigmaGuard (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : S → Prop := guard

def sigmaStorage (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : S → V := storage

def sigmaS0 (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : S := s0

def sigmaDelta (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : V := d

def sigmaBound (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) : V := bound

theorem gainGlue (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) :
    DaoEntry.gain
      (sigmaM S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaF S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaGuard S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaStorage S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaDelta S V M f guard storage s0 d bound hGain hCap hCross) :=
  fun s hs =>
    let h1 : (scaleToDao M).le (DaoliKernelV2Export.scale_add V M (storage s) d) (storage (f s)) :=
      eqSubst (p := id) (scaleLeToDao M (DaoliKernelV2Export.scale_add V M (storage s) d) (storage (f s)))
        (hGain s hs)
    eqSubst (p := fun x => (scaleToDao M).le x (storage (f s)))
      (scaleAddToDao M (storage s) d) h1

theorem capGlue (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) :
    DaoEntry.cap
      (sigmaM S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaGuard S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaStorage S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaBound S V M f guard storage s0 d bound hGain hCap hCross) :=
  fun s hs =>
    eqSubst (p := id) (scaleLeToDao M (storage s) bound) (hCap s hs)

theorem crossGlue (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound) :
    DaoEntry.cross
      (sigmaM S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaStorage S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaS0 S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaDelta S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaBound S V M f guard storage s0 d bound hGain hCap hCross) :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ =>
      DaoEntry.cross (scaleToDao M) storage s0 d bound)
    (fun (n : DaoliKernelV2Export.Nat)
         (hn : DaoliKernelV2Export.Not
           (DaoliKernelV2Export.scale_le V M
             (DaoliKernelV2Export.canon_d_increment_level V M (storage s0) d n) bound)) =>
      Exists.intro (natToDao n) fun hLeDao =>
        let h1 : (scaleToDao M).le (DaoliKernelV2Export.canon_d_increment_level V M (storage s0) d n) bound :=
          eqSubst (p := fun x => (scaleToDao M).le x bound)
            (eqSymm (incrementLevelToDao M (storage s0) d n)) hLeDao
        let h2 : DaoliKernelV2Export.scale_le V M
            (DaoliKernelV2Export.canon_d_increment_level V M (storage s0) d n) bound :=
          eqSubst (p := id)
            (eqSymm (scaleLeToDao M (DaoliKernelV2Export.canon_d_increment_level V M (storage s0) d n) bound)) h1
        falseIff.mp (hn h2))
    hCross

theorem conclusionGlue (S : Type u) (V : Type w) (M : DaoliKernelV2Export.OrderedScale V)
    (f : S → S) (guard : S → Prop) (storage : S → V) (s0 : S) (d bound : V)
    (hGain : WenEntry.hGain M f guard storage d)
    (hCap : WenEntry.hCap M guard storage bound)
    (hCross : WenEntry.hCross M storage s0 d bound)
    (hDao : DaoEntry.conclusion
      (sigmaF S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaGuard S V M f guard storage s0 d bound hGain hCap hCross)
      (sigmaS0 S V M f guard storage s0 d bound hGain hCap hCross)) :
    WenEntry.conclusion f guard s0 :=
  fun hWen => falseIff.mpr (hDao (fun t hReach => hWen t (daoReachToWen f hReach)))

end Substitutions

theorem wenFromDao : WenStatement.{u, w} :=
  fun S V M f guard storage s0 d bound hGain hCap hCross =>
    conclusionGlue S V M f guard storage s0 d bound hGain hCap hCross
      (@Dao.Core.Dissipation.StorageEscape.detUniformIncrementNotViable
        (sigmaS S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaV S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaM S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaF S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaGuard S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaStorage S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaS0 S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaDelta S V M f guard storage s0 d bound hGain hCap hCross)
        (sigmaBound S V M f guard storage s0 d bound hGain hCap hCross)
        (gainGlue S V M f guard storage s0 d bound hGain hCap hCross)
        (capGlue S V M f guard storage s0 d bound hGain hCap hCross)
        (crossGlue S V M f guard storage s0 d bound hGain hCap hCross))

theorem daoFromWen : DaoStatement.{u, w} :=
  fun {S V} M f guard storage s₀ δ bound gain cap cross =>
    let wCross : WenEntry.hCross (scaleFromDao M) storage s₀ δ bound :=
      Exists.rec
        (motive := fun _ => WenEntry.hCross (scaleFromDao M) storage s₀ δ bound)
        (fun (n : Nat)
             (hn : ¬ M.le (Dao.Core.Dissipation.StorageEscape.incrementLevel M (storage s₀) δ n) bound) =>
          DaoliKernelV2Export.Exists.intro _ _ (natFromDao n) fun hLeWen =>
            let hLeDao : M.le (Dao.Core.Dissipation.StorageEscape.incrementLevel M (storage s₀) δ n) bound :=
              eqSubst (p := fun x => M.le x bound)
                (eqSymm (incrementLevelFromDao M (storage s₀) δ n)) hLeWen
            falseIff.mpr (hn hLeDao))
        cross
    let hWen := DaoliKernelV2Export.canon_d_det_uniform_increment_not_viable
      S V (scaleFromDao M) f guard storage s₀ δ bound gain cap wCross
    fun hDao => falseIff.mp (hWen (fun t hReach => hDao t (wenReachToDao f hReach)))

def spec : Guard.Spec where
  id := "canon_d_det_uniform_increment_not_viable"
  wenZh := "定增不永活律"
  wenEn := "canon_d_det_uniform_increment_not_viable"
  wenUnit := "DAO-DISSIPATION-CANON"
  wenFile := "wen/examples/general/canon/02_dissipation_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_d_det_uniform_increment_not_viable
  daoThm := ``Dao.Core.Dissipation.StorageEscape.detUniformIncrementNotViable
  daoFile := "formal/Dao/Core/Dissipation/StorageEscape.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := DetUniformIncData.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``DetUniformIncData.natToDao, ``DetUniformIncData.natFromDao,
    ``DetUniformIncData.natLeftInv, ``DetUniformIncData.natRightInv,
    ``DetUniformIncData.scaleToDao, ``DetUniformIncData.scaleFromDao,
    ``DetUniformIncData.scaleAddFromDao, ``DetUniformIncData.scaleLeToDao,
    ``DetUniformIncData.scaleLeFromDao,
    ``DetUniformIncData.incrementLevelFromDao,
    ``DetUniformIncData.traceSnoc, ``DetUniformIncData.wenReachNCons,
    ``DetUniformIncData.daoReachToWen, ``DetUniformIncData.wenReachNToDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive OrderedScale (extra unused carrier field filled with M.zero in scaleFromDao), incrementLevel, and ReachN↔Trace bijections (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "V" },
    { sort := "carrier", index := 2, name := "M" },
    { sort := "carrier", index := 3, name := "f" },
    { sort := "carrier", index := 4, name := "guard" },
    { sort := "carrier", index := 5, name := "storage" },
    { sort := "carrier", index := 6, name := "s0" },
    { sort := "carrier", index := 7, name := "d" },
    { sort := "carrier", index := 8, name := "bound" },
    { sort := "premise", index := 9, name := "hGain", entry := ``WenEntry.hGain },
    { sort := "premise", index := 10, name := "hCap", entry := ``WenEntry.hCap },
    { sort := "premise", index := 11, name := "hCross", entry := ``WenEntry.hCross },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 2, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 3, name := "f", glue := ``sigmaF },
    { sort := "carrier", index := 4, name := "guard", glue := ``sigmaGuard },
    { sort := "carrier", index := 5, name := "storage", glue := ``sigmaStorage },
    { sort := "carrier", index := 6, name := "s₀", glue := ``sigmaS0 },
    { sort := "carrier", index := 7, name := "δ", glue := ``sigmaDelta },
    { sort := "carrier", index := 8, name := "bound", glue := ``sigmaBound },
    { sort := "premise", index := 9, name := "gain",
      entry := ``DaoEntry.gain, glue := ``gainGlue },
    { sort := "premise", index := 10, name := "cap",
      entry := ``DaoEntry.cap, glue := ``capGlue },
    { sort := "premise", index := 11, name := "cross",
      entry := ``DaoEntry.cross, glue := ``crossGlue },
    { sort := "conclusion", index := 12, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonDissipation.DetUniformIncBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms gainGlue
#print axioms capGlue
#print axioms crossGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end DetUniformIncBridge

end WenBridges.General.CanonDissipation
