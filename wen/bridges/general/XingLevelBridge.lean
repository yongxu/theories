import WenBridges.General.Common

/-!
# General Bridges: `xing_dependent_and_noether_laws.gwen` ↔ `Dao.Core.WenSemantics.XingDependentMeta`

Four zero-axiom (`#[]`), bidirectionally transported bridges between the exported pure-`理`
`XingLevel` laws and their `Dao.Core.WenSemantics.XingDependentMeta` counterparts:
1. `限阶零右律|imax_zero_right` ↔ `Dao.Core.WenSemantics.XingDependentMeta.imaxZeroRight`
2. `限阶升右律|imax_succ_right` ↔ `Dao.Core.WenSemantics.XingDependentMeta.imaxSuccRight`
3. `阶代换保值律|inst_level_eval` ↔ `Dao.Core.WenSemantics.XingDependentMeta.instLevelEval`
4. `阶代换恒等律|inst_level_id` ↔ `Dao.Core.WenSemantics.XingDependentMeta.instLevelId`
-/

namespace WenBridges.General.XingLevelBridge

open WenBridges.General

/-! ## 1. `限阶零右律|imax_zero_right` ↔ `imaxZeroRight` -/

namespace ImaxZeroRightBridge

open WenBridges.General.ImaxZeroRight
open WenCone.imax_zero_right

namespace WenEntry

def conclusion (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a : DaoliKernelV2Export.XingLevel) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
    (DaoliKernelV2Export.eval_level v (.imax a .zero))
    .zero

end WenEntry

def WenStatement : Prop :=
  ∀ (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a : DaoliKernelV2Export.XingLevel),
    WenEntry.conclusion v a

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.imax_zero_right

namespace DaoEntry

def conclusion (a : Dao.Core.WenSemantics.XingDependentMeta.XingLevel) : Prop :=
  Dao.Core.WenSemantics.XingDependentMeta.LevelEq (.imax a .zero) .zero

end DaoEntry

def DaoStatement : Prop :=
  ∀ (a : Dao.Core.WenSemantics.XingDependentMeta.XingLevel),
    DaoEntry.conclusion a

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.WenSemantics.XingDependentMeta.imaxZeroRight

def sigmaA (_v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a : DaoliKernelV2Export.XingLevel) :
    Dao.Core.WenSemantics.XingDependentMeta.XingLevel :=
  xingLevelToDao a

theorem conclusionGlue (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a : DaoliKernelV2Export.XingLevel)
    (hDao : DaoEntry.conclusion (sigmaA v a)) :
    WenEntry.conclusion v a :=
  let hEqNat : Dao.Core.WenSemantics.XingDependentMeta.evalLevel
      (fun n => natToDao (v (natFromDao n))) (.imax (xingLevelToDao a) .zero) = 0 :=
    hDao (fun n => natToDao (v (natFromDao n)))
  let hToDao : natToDao (DaoliKernelV2Export.eval_level v (.imax a .zero)) = 0 :=
    eqTrans (evalLevelToDao v (.imax a .zero)) hEqNat
  let hWenEq : DaoliKernelV2Export.eval_level v (.imax a .zero) = .zero :=
    eqTrans (eqSymm (natLeftInv _)) (eqCongrArg natFromDao hToDao)
  (eqIff _ _).mpr hWenEq

theorem wenFromDao : WenStatement :=
  fun v a => conclusionGlue v a (Dao.Core.WenSemantics.XingDependentMeta.imaxZeroRight (sigmaA v a))

theorem daoFromWen : DaoStatement :=
  fun a val =>
    let hWen := (eqIff _ _).mp
      (DaoliKernelV2Export.imax_zero_right
        (fun n => natFromDao (val (natToDao n)))
        (xingLevelFromDao a))
    let hFrom : natFromDao (Dao.Core.WenSemantics.XingDependentMeta.evalLevel val (.imax a .zero)) = .zero :=
      eqTrans (evalLevelFromDao val (.imax a .zero)) hWen
    eqTrans (eqSymm (natRightInv _)) (eqCongrArg natToDao hFrom)

def spec : Guard.Spec where
  id := "imax_zero_right"
  wenZh := "限阶零右律"
  wenEn := "imax_zero_right"
  wenUnit := "DAO-XING-DEPENDENT-AND-NOETHER-LAWS"
  wenFile := "wen/examples/general/xing_dependent_and_noether_laws.gwen"
  wenThm := ``DaoliKernelV2Export.imax_zero_right
  daoThm := ``Dao.Core.WenSemantics.XingDependentMeta.imaxZeroRight
  daoFile := "formal/Dao/Core/WenSemantics/XingDependentMeta.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ImaxZeroRight.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2,
    ``ImaxZeroRight.natToDao, ``ImaxZeroRight.natFromDao,
    ``ImaxZeroRight.natLeftInv, ``ImaxZeroRight.natRightInv,
    ``ImaxZeroRight.natMaxToDao, ``ImaxZeroRight.natMaxFromDao,
    ``ImaxZeroRight.natImaxToDao, ``ImaxZeroRight.natImaxFromDao,
    ``ImaxZeroRight.xingLevelToDao, ``ImaxZeroRight.xingLevelFromDao,
    ``ImaxZeroRight.xingLevelLeftInv, ``ImaxZeroRight.xingLevelRightInv,
    ``ImaxZeroRight.evalLevelToDao, ``ImaxZeroRight.evalLevelFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/XingLevel bijections; Dao LevelEq quantifies over valuations val"
  wenSide := [
    { sort := "carrier", index := 0, name := "v" },
    { sort := "carrier", index := 1, name := "a" },
    { sort := "conclusion", index := 2, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "a", glue := ``sigmaA },
    { sort := "conclusion", index := 1, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.XingLevelBridge.ImaxZeroRightBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ImaxZeroRightBridge

/-! ## 2. `限阶升右律|imax_succ_right` ↔ `imaxSuccRight` -/

namespace ImaxSuccRightBridge

open WenBridges.General.ImaxSuccRight
open WenCone.imax_succ_right

namespace WenEntry

def conclusion (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a b : DaoliKernelV2Export.XingLevel) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
    (DaoliKernelV2Export.eval_level v (.imax a (.succ b)))
    (DaoliKernelV2Export.eval_level v (.max a (.succ b)))

end WenEntry

def WenStatement : Prop :=
  ∀ (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a b : DaoliKernelV2Export.XingLevel),
    WenEntry.conclusion v a b

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.imax_succ_right

namespace DaoEntry

def conclusion (a b : Dao.Core.WenSemantics.XingDependentMeta.XingLevel) : Prop :=
  Dao.Core.WenSemantics.XingDependentMeta.LevelEq (.imax a (.succ b)) (.max a (.succ b))

end DaoEntry

def DaoStatement : Prop :=
  ∀ (a b : Dao.Core.WenSemantics.XingDependentMeta.XingLevel),
    DaoEntry.conclusion a b

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.WenSemantics.XingDependentMeta.imaxSuccRight

def sigmaA (_v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a _b : DaoliKernelV2Export.XingLevel) :
    Dao.Core.WenSemantics.XingDependentMeta.XingLevel :=
  xingLevelToDao a

def sigmaB (_v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (_a b : DaoliKernelV2Export.XingLevel) :
    Dao.Core.WenSemantics.XingDependentMeta.XingLevel :=
  xingLevelToDao b

theorem conclusionGlue (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (a b : DaoliKernelV2Export.XingLevel)
    (hDao : DaoEntry.conclusion (sigmaA v a b) (sigmaB v a b)) :
    WenEntry.conclusion v a b :=
  let hDaoEq := hDao (fun n => natToDao (v (natFromDao n)))
  let hToDao := eqTrans (evalLevelToDao v (.imax a (.succ b)))
    (eqTrans hDaoEq (eqSymm (evalLevelToDao v (.max a (.succ b)))))
  let hWenEq := eqTrans (eqSymm (natLeftInv _))
    (eqTrans (eqCongrArg natFromDao hToDao) (natLeftInv _))
  (eqIff _ _).mpr hWenEq

theorem wenFromDao : WenStatement :=
  fun v a b => conclusionGlue v a b
    (Dao.Core.WenSemantics.XingDependentMeta.imaxSuccRight (sigmaA v a b) (sigmaB v a b))

theorem daoFromWen : DaoStatement :=
  fun a b val =>
    let hWen := (eqIff _ _).mp
      (DaoliKernelV2Export.imax_succ_right
        (fun n => natFromDao (val (natToDao n)))
        (xingLevelFromDao a) (xingLevelFromDao b))
    let hFrom := eqTrans (evalLevelFromDao val (.imax a (.succ b)))
      (eqTrans hWen (eqSymm (evalLevelFromDao val (.max a (.succ b)))))
    eqTrans (eqSymm (natRightInv _))
      (eqTrans (eqCongrArg natToDao hFrom) (natRightInv _))

def spec : Guard.Spec where
  id := "imax_succ_right"
  wenZh := "限阶升右律"
  wenEn := "imax_succ_right"
  wenUnit := "DAO-XING-DEPENDENT-AND-NOETHER-LAWS"
  wenFile := "wen/examples/general/xing_dependent_and_noether_laws.gwen"
  wenThm := ``DaoliKernelV2Export.imax_succ_right
  daoThm := ``Dao.Core.WenSemantics.XingDependentMeta.imaxSuccRight
  daoFile := "formal/Dao/Core/WenSemantics/XingDependentMeta.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ImaxSuccRight.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2,
    ``ImaxSuccRight.natToDao, ``ImaxSuccRight.natFromDao,
    ``ImaxSuccRight.natLeftInv, ``ImaxSuccRight.natRightInv,
    ``ImaxSuccRight.natMaxToDao, ``ImaxSuccRight.natMaxFromDao,
    ``ImaxSuccRight.natImaxToDao, ``ImaxSuccRight.natImaxFromDao,
    ``ImaxSuccRight.xingLevelToDao, ``ImaxSuccRight.xingLevelFromDao,
    ``ImaxSuccRight.xingLevelLeftInv, ``ImaxSuccRight.xingLevelRightInv,
    ``ImaxSuccRight.evalLevelToDao, ``ImaxSuccRight.evalLevelFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/XingLevel bijections; Dao LevelEq quantifies over valuations val"
  wenSide := [
    { sort := "carrier", index := 0, name := "v" },
    { sort := "carrier", index := 1, name := "a" },
    { sort := "carrier", index := 2, name := "b" },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "a", glue := ``sigmaA },
    { sort := "carrier", index := 1, name := "b", glue := ``sigmaB },
    { sort := "conclusion", index := 2, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.XingLevelBridge.ImaxSuccRightBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ImaxSuccRightBridge

/-! ## 3. `阶代换保值律|inst_level_eval` ↔ `instLevelEval` -/

namespace InstLevelEvalBridge

open WenBridges.General.InstLevelEval
open WenCone.inst_level_eval

namespace WenEntry

def conclusion (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (s : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel)
    (l : DaoliKernelV2Export.XingLevel) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.Nat
    (DaoliKernelV2Export.eval_level v (DaoliKernelV2Export.inst_level s l))
    (DaoliKernelV2Export.eval_level (fun i => DaoliKernelV2Export.eval_level v (s i)) l)

end WenEntry

def WenStatement : Prop :=
  ∀ (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (s : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel)
    (l : DaoliKernelV2Export.XingLevel),
    WenEntry.conclusion v s l

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.inst_level_eval

namespace DaoEntry

def conclusion (val : Nat → Nat)
    (sub : Nat → Dao.Core.WenSemantics.XingDependentMeta.XingLevel)
    (l : Dao.Core.WenSemantics.XingDependentMeta.XingLevel) : Prop :=
  Dao.Core.WenSemantics.XingDependentMeta.evalLevel val
    (Dao.Core.WenSemantics.XingDependentMeta.instLevel sub l) =
  Dao.Core.WenSemantics.XingDependentMeta.evalLevel
    (fun p => Dao.Core.WenSemantics.XingDependentMeta.evalLevel val (sub p)) l

end DaoEntry

def DaoStatement : Prop :=
  ∀ (val : Nat → Nat)
    (sub : Nat → Dao.Core.WenSemantics.XingDependentMeta.XingLevel)
    (l : Dao.Core.WenSemantics.XingDependentMeta.XingLevel),
    DaoEntry.conclusion val sub l

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.WenSemantics.XingDependentMeta.instLevelEval

def sigmaVal (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (_s : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel)
    (_l : DaoliKernelV2Export.XingLevel) : Nat → Nat :=
  fun n => natToDao (v (natFromDao n))

def sigmaSub (_v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (s : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel)
    (_l : DaoliKernelV2Export.XingLevel) :
    Nat → Dao.Core.WenSemantics.XingDependentMeta.XingLevel :=
  fun n => xingLevelToDao (s (natFromDao n))

def sigmaL (_v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (_s : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel)
    (l : DaoliKernelV2Export.XingLevel) :
    Dao.Core.WenSemantics.XingDependentMeta.XingLevel :=
  xingLevelToDao l

theorem conclusionGlue (v : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat)
    (s : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel)
    (l : DaoliKernelV2Export.XingLevel)
    (hDao : DaoEntry.conclusion (sigmaVal v s l) (sigmaSub v s l) (sigmaL v s l)) :
    WenEntry.conclusion v s l :=
  let hLhs := eqTrans (evalLevelToDao v (DaoliKernelV2Export.inst_level s l))
    (eqCongrArg (Dao.Core.WenSemantics.XingDependentMeta.evalLevel (sigmaVal v s l))
      (instLevelToDao s l))
  let hRhsInner : ∀ n,
      Dao.Core.WenSemantics.XingDependentMeta.evalLevel (sigmaVal v s l) (sigmaSub v s l n) =
      natToDao (DaoliKernelV2Export.eval_level v (s (natFromDao n))) :=
    fun n => eqSymm (evalLevelToDao v (s (natFromDao n)))
  let hRhs := eqTrans (evalLevelCongrDao hRhsInner (xingLevelToDao l))
    (eqSymm (evalLevelToDao (fun i => DaoliKernelV2Export.eval_level v (s i)) l))
  let hToDao := eqTrans hLhs (eqTrans hDao hRhs)
  let hWenEq := eqTrans (eqSymm (natLeftInv _))
    (eqTrans (eqCongrArg natFromDao hToDao) (natLeftInv _))
  (eqIff _ _).mpr hWenEq

theorem wenFromDao : WenStatement :=
  fun v s l => conclusionGlue v s l
    (Dao.Core.WenSemantics.XingDependentMeta.instLevelEval
      (sigmaVal v s l) (sigmaSub v s l) (sigmaL v s l))

theorem daoFromWen : DaoStatement :=
  fun val sub l =>
    let v' : DaoliKernelV2Export.Nat → DaoliKernelV2Export.Nat :=
      fun n => natFromDao (val (natToDao n))
    let s' : DaoliKernelV2Export.Nat → DaoliKernelV2Export.XingLevel :=
      fun n => xingLevelFromDao (sub (natToDao n))
    let hWen := (eqIff _ _).mp
      (DaoliKernelV2Export.inst_level_eval v' s' (xingLevelFromDao l))
    let hLhs := eqTrans
      (evalLevelFromDao val (Dao.Core.WenSemantics.XingDependentMeta.instLevel sub l))
      (eqCongrArg (DaoliKernelV2Export.eval_level v') (instLevelFromDao sub l))
    let hRhsInner : ∀ n,
        DaoliKernelV2Export.eval_level v' (s' n) =
        natFromDao (Dao.Core.WenSemantics.XingDependentMeta.evalLevel val (sub (natToDao n))) :=
      fun n => eqSymm (evalLevelFromDao val (sub (natToDao n)))
    let hRhs := eqTrans (evalLevelCongrWen hRhsInner (xingLevelFromDao l))
      (eqSymm (evalLevelFromDao
        (fun p => Dao.Core.WenSemantics.XingDependentMeta.evalLevel val (sub p)) l))
    let hFrom := eqTrans hLhs (eqTrans hWen hRhs)
    eqTrans (eqSymm (natRightInv _))
      (eqTrans (eqCongrArg natToDao hFrom) (natRightInv _))

def spec : Guard.Spec where
  id := "inst_level_eval"
  wenZh := "阶代换保值律"
  wenEn := "inst_level_eval"
  wenUnit := "DAO-XING-DEPENDENT-AND-NOETHER-LAWS"
  wenFile := "wen/examples/general/xing_dependent_and_noether_laws.gwen"
  wenThm := ``DaoliKernelV2Export.inst_level_eval
  daoThm := ``Dao.Core.WenSemantics.XingDependentMeta.instLevelEval
  daoFile := "formal/Dao/Core/WenSemantics/XingDependentMeta.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := InstLevelEval.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2,
    ``InstLevelEval.natToDao, ``InstLevelEval.natFromDao,
    ``InstLevelEval.natLeftInv, ``InstLevelEval.natRightInv,
    ``InstLevelEval.natMaxToDao, ``InstLevelEval.natMaxFromDao,
    ``InstLevelEval.natImaxToDao, ``InstLevelEval.natImaxFromDao,
    ``InstLevelEval.xingLevelToDao, ``InstLevelEval.xingLevelFromDao,
    ``InstLevelEval.xingLevelLeftInv, ``InstLevelEval.xingLevelRightInv,
    ``InstLevelEval.evalLevelToDao, ``InstLevelEval.evalLevelFromDao,
    ``InstLevelEval.evalLevelCongrDao, ``InstLevelEval.evalLevelCongrWen,
    ``InstLevelEval.instLevelToDao, ``InstLevelEval.instLevelFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/XingLevel bijections (no funext needed via evalLevelCongr)"
  wenSide := [
    { sort := "carrier", index := 0, name := "v" },
    { sort := "carrier", index := 1, name := "s" },
    { sort := "carrier", index := 2, name := "l" },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "val", glue := ``sigmaVal },
    { sort := "carrier", index := 1, name := "sub", glue := ``sigmaSub },
    { sort := "carrier", index := 2, name := "l", glue := ``sigmaL },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.XingLevelBridge.InstLevelEvalBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end InstLevelEvalBridge

/-! ## 4. `阶代换恒等律|inst_level_id` ↔ `instLevelId` -/

namespace InstLevelIdBridge

open WenBridges.General.InstLevelId
open WenCone.inst_level_id

namespace WenEntry

def conclusion (l : DaoliKernelV2Export.XingLevel) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.XingLevel
    (DaoliKernelV2Export.inst_level DaoliKernelV2Export.XingLevel.param l) l

end WenEntry

def WenStatement : Prop :=
  ∀ (l : DaoliKernelV2Export.XingLevel), WenEntry.conclusion l

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.inst_level_id

namespace DaoEntry

def conclusion (l : Dao.Core.WenSemantics.XingDependentMeta.XingLevel) : Prop :=
  Dao.Core.WenSemantics.XingDependentMeta.instLevel
    Dao.Core.WenSemantics.XingDependentMeta.XingLevel.param l = l

end DaoEntry

def DaoStatement : Prop :=
  ∀ (l : Dao.Core.WenSemantics.XingDependentMeta.XingLevel), DaoEntry.conclusion l

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.WenSemantics.XingDependentMeta.instLevelId

def sigmaL (l : DaoliKernelV2Export.XingLevel) :
    Dao.Core.WenSemantics.XingDependentMeta.XingLevel :=
  xingLevelToDao l

theorem conclusionGlue (l : DaoliKernelV2Export.XingLevel)
    (hDao : DaoEntry.conclusion (sigmaL l)) :
    WenEntry.conclusion l :=
  let hToDao := eqTrans (instLevelIdToDao l) hDao
  let hWenEq := eqTrans (eqSymm (xingLevelLeftInv _))
    (eqTrans (eqCongrArg xingLevelFromDao hToDao) (xingLevelLeftInv l))
  (eqIff _ _).mpr hWenEq

theorem wenFromDao : WenStatement :=
  fun l => conclusionGlue l (Dao.Core.WenSemantics.XingDependentMeta.instLevelId (sigmaL l))

theorem daoFromWen : DaoStatement :=
  fun l =>
    let hWen := (eqIff _ _).mp (DaoliKernelV2Export.inst_level_id (xingLevelFromDao l))
    let hFrom := eqTrans (instLevelIdFromDao l) hWen
    eqTrans (eqSymm (xingLevelRightInv _))
      (eqTrans (eqCongrArg xingLevelToDao hFrom) (xingLevelRightInv l))

def spec : Guard.Spec where
  id := "inst_level_id"
  wenZh := "阶代换恒等律"
  wenEn := "inst_level_id"
  wenUnit := "DAO-XING-DEPENDENT-AND-NOETHER-LAWS"
  wenFile := "wen/examples/general/xing_dependent_and_noether_laws.gwen"
  wenThm := ``DaoliKernelV2Export.inst_level_id
  daoThm := ``Dao.Core.WenSemantics.XingDependentMeta.instLevelId
  daoFile := "formal/Dao/Core/WenSemantics/XingDependentMeta.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := InstLevelId.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2,
    ``InstLevelId.natToDao, ``InstLevelId.natFromDao,
    ``InstLevelId.natLeftInv, ``InstLevelId.natRightInv,
    ``InstLevelId.xingLevelToDao, ``InstLevelId.xingLevelFromDao,
    ``InstLevelId.xingLevelLeftInv, ``InstLevelId.xingLevelRightInv,
    ``InstLevelId.instLevelIdToDao, ``InstLevelId.instLevelIdFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Nat/XingLevel bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "l" },
    { sort := "conclusion", index := 1, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "l", glue := ``sigmaL },
    { sort := "conclusion", index := 1, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.XingLevelBridge.InstLevelIdBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end InstLevelIdBridge

end WenBridges.General.XingLevelBridge
