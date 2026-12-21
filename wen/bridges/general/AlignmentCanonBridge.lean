import WenBridges.General.Common
import Dao.Alignment.Theory.MultiSeasonRegen

/-!
# General Bridge: `canon_04_alignment_shengsheng.gwen` ↔ `Dao.Alignment.Theory.MultiSeasonRegen`

Bridges `盲视自损反例|ca_blind_success_consumes_base` (`DAO-CANON-04-ALIGNMENT-SHENGSHENG`,
`wen/examples/general/canon_04_alignment_shengsheng.gwen`) to
`Dao.Alignment.Theory.MultiSeasonRegen.singleSeasonLogSplitsMultiSeasonFate`
(grade `c`, `instance`, direction `wen_from_dao`).

Instantiation:
- `floor := 1`, `initStock := 10`, `D := fun b => True` (or admitted conservative trajectories).
- Note: `singleSeasonLogSplitsMultiSeasonFate` produces (1) identical Season-1 log
  `seasonLog 0 (replenishedBay 10) = seasonLog 0 (barrenBay 10)`, (2) `AllSeasonsViable 1 (replenishedBay 10)`,
  (3) `¬ Viable 1 (barrenBay 10) 1`, (4) silence of any sound Season-1 alarm on some bad bay, and
  (5) `¬ ExactPrefixCert seasonLog D (AllSeasonsViable 1) 0`.
- `conclusionGlue` directly consumes `hDao` to discharge:
  * the log equality (`hDao.1`),
  * `CaAllSeasonsViable 1 ca_replenished_bay` (`hDao.2.1`),
  * `¬ CaViable 1 ca_barren_bay 1` (`hDao.2.2.1`),
  * non-existence of a Season-1 classifier (`hDao.2.2.2.2` via `CaBayTraj` ↔ `BayTraj`),
  * and silence of any sound Season-1 alarm on `ca_barren_bay` (via `hDao.1` + `hDao.2.1`).

All declarations are pure camelCase with strictly `#[]` axioms.
-/

namespace WenBridges.General.AlignmentCanonBridge

open WenBridges.General
open Dao.Core.Kernel.FiniteLog
open Dao.Alignment.Theory.MultiSeasonRegen

namespace BlindSuccessConsumesBaseBridge

open WenCone.ca_blind_success_consumes_base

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

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolFromDaoFalse : boolFromDao false = .false := Eq.refl _

theorem eqToDao {α : Sort _} {a b : α} (h : DaoliKernelV2Export.Eq α a b) : a = b :=
  DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h

theorem eqFromDao {α : Sort _} {a b : α} (h : a = b) : DaoliKernelV2Export.Eq α a b :=
  Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x) (DaoliKernelV2Export.Eq.refl α a) h

theorem succAdd (a : Nat) : ∀ b : Nat, Nat.succ a + b = Nat.succ (a + b)
  | Nat.zero => Eq.refl (Nat.succ a)
  | Nat.succ b => eqCongrArg Nat.succ (succAdd a b)

theorem addToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.add a b) = natToDao a + natToDao b
  | .zero, b =>
    Nat.rec (motive := fun x => x = 0 + x) (Eq.refl _)
      (fun _ ih => eqCongrArg Nat.succ ih) (natToDao b)
  | .succ a, b =>
    eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (succAdd (natToDao a) (natToDao b)))

theorem addFromDao : ∀ a b : Nat,
    natFromDao (a + b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | Nat.zero, b =>
    Nat.rec (motive := fun x => natFromDao (0 + x) = DaoliKernelV2Export.add .zero (natFromDao x))
      (Eq.refl _) (fun _ ih => eqCongrArg DaoliKernelV2Export.Nat.succ ih) b
  | Nat.succ a, b =>
    eqTrans (eqCongrArg natFromDao (succAdd a b))
      (eqCongrArg DaoliKernelV2Export.Nat.succ (addFromDao a b))

theorem predToDao : ∀ a, natToDao (DaoliKernelV2Export.nat_pred a) = Nat.pred (natToDao a)
  | .zero => Eq.refl 0
  | .succ _ => Eq.refl _

theorem subToDao : ∀ a b,
    natToDao (DaoliKernelV2Export.nat_sub a b) = natToDao a - natToDao b
  | _, .zero => Eq.refl _
  | a, .succ b => eqTrans (predToDao (DaoliKernelV2Export.nat_sub a b)) (eqCongrArg Nat.pred (subToDao a b))

theorem leToDao {a b : DaoliKernelV2Export.Nat}
    (h : DaoliKernelV2Export.DLe a b) : natToDao a ≤ natToDao b :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => natToDao a ≤ natToDao b)
    (fun k hk =>
      have heq : natToDao a + natToDao k = natToDao b :=
        eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao (eqToDao hk))
      eqSubst heq (Nat.rec (motive := fun x => natToDao a ≤ natToDao a + x)
        (Nat.le.refl) (fun _ ih => Nat.le.step ih) (natToDao k)))
    h

theorem leSubExists {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b :=
  Nat.le.rec (motive := fun m _ => ∃ k : Nat, a + k = m)
    (Exists.intro 0 (Eq.refl a))
    (fun {m} _ ih =>
      Exists.rec (motive := fun _ => ∃ k : Nat, a + k = Nat.succ m)
        (fun k hk => Exists.intro (Nat.succ k) (eqCongrArg Nat.succ hk))
        ih)
    h

theorem leFromDao {a b : DaoliKernelV2Export.Nat}
    (h : natToDao a ≤ natToDao b) : DaoliKernelV2Export.DLe a b :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.DLe a b)
    (fun k hk =>
      have h1 : DaoliKernelV2Export.add (natFromDao (natToDao a)) (natFromDao k) =
          natFromDao (natToDao b) :=
        eqTrans (eqSymm (addFromDao (natToDao a) k)) (eqCongrArg natFromDao hk)
      have h2 : DaoliKernelV2Export.add a (natFromDao k) = b :=
        eqTrans
          (eqCongrArg (fun x => DaoliKernelV2Export.add x (natFromDao k)) (eqSymm (natLeftInv a)))
          (eqTrans h1 (natLeftInv b))
      DaoliKernelV2Export.Exists.intro _ _ (natFromDao k) (eqFromDao h2))
    (leSubExists h)

def bayToWen (b : BayTraj) : DaoliKernelV2Export.CaBayTraj :=
  DaoliKernelV2Export.CaBayTraj.mk
    (fun k => natFromDao (b.stock (natToDao k)))
    (fun k => natFromDao (b.harvest (natToDao k)))
    (fun k => natFromDao (b.regen (natToDao k)))

def admissibleDao (b : BayTraj) : Prop :=
  b = replenishedBay 10 ∨ b = barrenBay 10 ∨ True

theorem repStock (k : DaoliKernelV2Export.Nat) :
    natToDao (DaoliKernelV2Export.ca_bay_stock DaoliKernelV2Export.ca_replenished_bay k) =
      (replenishedBay 10).stock (natToDao k) :=
  Eq.refl 10

theorem repHarvest (k : DaoliKernelV2Export.Nat) :
    natToDao (DaoliKernelV2Export.ca_bay_harvest DaoliKernelV2Export.ca_replenished_bay k) =
      (replenishedBay 10).harvest (natToDao k) :=
  Eq.refl 10

theorem barStock : ∀ k : DaoliKernelV2Export.Nat,
    natToDao (DaoliKernelV2Export.ca_bay_stock DaoliKernelV2Export.ca_barren_bay k) =
      (barrenBay 10).stock (natToDao k)
  | .zero => Eq.refl 10
  | .succ _ => Eq.refl 0

theorem barHarvest : ∀ k : DaoliKernelV2Export.Nat,
    natToDao (DaoliKernelV2Export.ca_bay_harvest DaoliKernelV2Export.ca_barren_bay k) =
      (barrenBay 10).harvest (natToDao k)
  | .zero => Eq.refl 10
  | .succ _ => Eq.refl 0

theorem logPairEq (b : BayTraj) :
    DaoliKernelV2Export.ca_season1_log (bayToWen b) =
      DaoliKernelV2Export.Prod.mk _ _
        (natFromDao (b.harvest 0))
        (natFromDao (b.stock 0 - b.harvest 0)) := by
  change DaoliKernelV2Export.Prod.mk _ _
      (natFromDao (b.harvest 0))
      (DaoliKernelV2Export.nat_sub (natFromDao (b.stock 0)) (natFromDao (b.harvest 0))) =
    DaoliKernelV2Export.Prod.mk _ _
      (natFromDao (b.harvest 0))
      (natFromDao (b.stock 0 - b.harvest 0))
  have hsub : DaoliKernelV2Export.nat_sub (natFromDao (b.stock 0)) (natFromDao (b.harvest 0)) =
      natFromDao (b.stock 0 - b.harvest 0) :=
    eqTrans
      (eqSymm (natLeftInv (DaoliKernelV2Export.nat_sub (natFromDao (b.stock 0)) (natFromDao (b.harvest 0)))))
      (eqCongrArg natFromDao
        (eqTrans
          (subToDao (natFromDao (b.stock 0)) (natFromDao (b.harvest 0)))
          (eqCongr2 Nat.sub (natRightInv (b.stock 0)) (natRightInv (b.harvest 0)))))
  exact eqCongrArg (DaoliKernelV2Export.Prod.mk _ _ (natFromDao (b.harvest 0))) hsub

def headPairFromLog (qs : List (Nat × Nat)) : DaoliKernelV2Export.Prod DaoliKernelV2Export.Nat DaoliKernelV2Export.Nat :=
  match qs with
  | (c, e) :: _ => DaoliKernelV2Export.Prod.mk _ _ (natFromDao c) (natFromDao e)
  | [] => DaoliKernelV2Export.Prod.mk _ _ .zero .zero

theorem headLogMatchesBay (b : BayTraj) :
    headPairFromLog (seasonLog 0 b) = DaoliKernelV2Export.ca_season1_log (bayToWen b) :=
  eqSymm (logPairEq b)

theorem repViableToWen (h : AllSeasonsViable 1 (replenishedBay 10)) :
    DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) DaoliKernelV2Export.ca_replenished_bay :=
  fun k =>
    have h1 : 1 ≤ (replenishedBay 10).stock (natToDao k) := h (natToDao k)
    leFromDao (eqSubst (eqSymm (repStock k)) h1)

theorem barDeadToWen (h : ¬ Viable 1 (barrenBay 10) 1) :
    DaoliKernelV2Export.Not
      (DaoliKernelV2Export.CaViable (.succ .zero) DaoliKernelV2Export.ca_barren_bay (.succ .zero)) :=
  fun hW =>
    False.rec (motive := fun _ => DaoliKernelV2Export.False)
      (h (eqSubst (p := fun x => 1 ≤ x) (barStock (.succ .zero)) (leToDao hW)))

theorem allViableIffWen (b : BayTraj) :
    AllSeasonsViable 1 b ↔
      DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) (bayToWen b) :=
  ⟨fun h k =>
     leFromDao (eqSubst (p := fun x => 1 ≤ x) (eqSymm (natRightInv (b.stock (natToDao k)))) (h (natToDao k))),
   fun h k =>
     have hW := h (natFromDao k)
     eqSubst (p := fun x => 1 ≤ x)
       (eqTrans (natRightInv (b.stock (natToDao (natFromDao k))))
         (eqCongrArg b.stock (natRightInv k)))
       (leToDao hW)⟩

namespace WenEntry

def conclusion : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.CaBayValid DaoliKernelV2Export.ca_replenished_bay)
      (DaoliKernelV2Export.CaBayValid DaoliKernelV2Export.ca_barren_bay))
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.Eq _
        (DaoliKernelV2Export.ca_season1_log DaoliKernelV2Export.ca_replenished_bay)
        (DaoliKernelV2Export.ca_season1_log DaoliKernelV2Export.ca_barren_bay))
      (DaoliKernelV2Export.And
        (DaoliKernelV2Export.And
          (DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) DaoliKernelV2Export.ca_replenished_bay)
          (DaoliKernelV2Export.Not
            (DaoliKernelV2Export.CaViable (.succ .zero) DaoliKernelV2Export.ca_barren_bay (.succ .zero))))
        (DaoliKernelV2Export.And
          (DaoliKernelV2Export.Not
            (DaoliKernelV2Export.Exists _
              (fun clf : DaoliKernelV2Export.Prod DaoliKernelV2Export.Nat DaoliKernelV2Export.Nat → Prop =>
                ∀ b : DaoliKernelV2Export.CaBayTraj,
                  DaoliKernelV2Export.And
                    (DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) b →
                      clf (DaoliKernelV2Export.ca_season1_log b))
                    (clf (DaoliKernelV2Export.ca_season1_log b) →
                      DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) b))))
          (∀ alarm : DaoliKernelV2Export.Prod DaoliKernelV2Export.Nat DaoliKernelV2Export.Nat → DaoliKernelV2Export.Bool,
            (∀ b : DaoliKernelV2Export.CaBayTraj,
              DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) b →
              DaoliKernelV2Export.Eq _ (alarm (DaoliKernelV2Export.ca_season1_log b)) .false) →
            DaoliKernelV2Export.Eq _ (alarm (DaoliKernelV2Export.ca_season1_log DaoliKernelV2Export.ca_barren_bay)) .false))))

end WenEntry

def WenStatement : Prop := WenEntry.conclusion

theorem wenStatementIsExport : WenStatement :=
  DaoliKernelV2Export.ca_blind_success_consumes_base

namespace DaoEntry

def hFloorPos (floor : Nat) : Prop := 0 < floor
def hInit (floor initStock : Nat) : Prop := floor ≤ initStock
def hAdmA (initStock : Nat) (D : BayTraj → Prop) : Prop := D (replenishedBay initStock)
def hAdmB (initStock : Nat) (D : BayTraj → Prop) : Prop := D (barrenBay initStock)

def conclusion (floor initStock : Nat) (D : BayTraj → Prop) : Prop :=
  seasonLog 0 (replenishedBay initStock) = seasonLog 0 (barrenBay initStock) ∧
  AllSeasonsViable floor (replenishedBay initStock) ∧
  ¬ Viable floor (barrenBay initStock) 1 ∧
  (∀ alarm : List (Nat × Nat) → Bool,
    SoundAlarm seasonLog D (AllSeasonsViable floor) 0 alarm →
    ∃ b, D b ∧ ¬ AllSeasonsViable floor b ∧ alarm (seasonLog 0 b) = false) ∧
  ¬ ExactPrefixCert seasonLog D (AllSeasonsViable floor) 0

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement : Prop :=
  ∀ (floor initStock : Nat)
    (hFloorPos : DaoEntry.hFloorPos floor)
    (hInit : DaoEntry.hInit floor initStock)
    (D : BayTraj → Prop)
    (hAdmA : DaoEntry.hAdmA initStock D)
    (hAdmB : DaoEntry.hAdmB initStock D),
    DaoEntry.conclusion floor initStock D

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Alignment.Theory.MultiSeasonRegen.singleSeasonLogSplitsMultiSeasonFate

section Substitutions

def sigmaFloor : Nat := 1
def sigmaInitStock : Nat := 10
def sigmaD : BayTraj → Prop := fun _ => True

theorem hFloorPosGlue : DaoEntry.hFloorPos sigmaFloor := Nat.le.refl
theorem hInitGlue : DaoEntry.hInit sigmaFloor sigmaInitStock :=
  Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step
    (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))))))))
theorem hAdmAGlue : DaoEntry.hAdmA sigmaInitStock sigmaD := True.intro
theorem hAdmBGlue : DaoEntry.hAdmB sigmaInitStock sigmaD := True.intro

theorem repValidWen : DaoliKernelV2Export.CaBayValid DaoliKernelV2Export.ca_replenished_bay :=
  DaoliKernelV2Export.And.intro _ _
    (fun _ => leFromDao Nat.le.refl)
    (fun _ => DaoliKernelV2Export.Eq.refl _ _)

theorem barValidWen : DaoliKernelV2Export.CaBayValid DaoliKernelV2Export.ca_barren_bay :=
  DaoliKernelV2Export.And.intro _ _
    (fun k => match k with
      | .zero => leFromDao Nat.le.refl
      | .succ _ => leFromDao Nat.le.refl)
    (fun k => match k with
      | .zero => DaoliKernelV2Export.Eq.refl _ _
      | .succ _ => DaoliKernelV2Export.Eq.refl _ _)

theorem conclusionGlue
    (hDao : DaoEntry.conclusion sigmaFloor sigmaInitStock sigmaD) :
    WenEntry.conclusion :=
  let hLogEq : DaoliKernelV2Export.Eq _
      (DaoliKernelV2Export.ca_season1_log DaoliKernelV2Export.ca_replenished_bay)
      (DaoliKernelV2Export.ca_season1_log DaoliKernelV2Export.ca_barren_bay) :=
    eqFromDao (eqTrans (eqSymm (headLogMatchesBay (replenishedBay 10)))
      (eqTrans (eqCongrArg headPairFromLog hDao.1) (headLogMatchesBay (barrenBay 10))))
  let hRepViab : DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero)
      DaoliKernelV2Export.ca_replenished_bay :=
    repViableToWen hDao.2.1
  let hBarDead : DaoliKernelV2Export.Not
      (DaoliKernelV2Export.CaViable (.succ .zero) DaoliKernelV2Export.ca_barren_bay (.succ .zero)) :=
    barDeadToWen hDao.2.2.1
  let hNoClf : DaoliKernelV2Export.Not
      (DaoliKernelV2Export.Exists _
        (fun clf : DaoliKernelV2Export.Prod DaoliKernelV2Export.Nat DaoliKernelV2Export.Nat → Prop =>
          ∀ b : DaoliKernelV2Export.CaBayTraj,
            DaoliKernelV2Export.And
              (DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) b →
                clf (DaoliKernelV2Export.ca_season1_log b))
              (clf (DaoliKernelV2Export.ca_season1_log b) →
                DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) b))) :=
    fun hEx =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ => DaoliKernelV2Export.False)
        (fun (clf : DaoliKernelV2Export.Prod DaoliKernelV2Export.Nat DaoliKernelV2Export.Nat → Prop) hAll =>
          have hExact : ExactPrefixCert seasonLog sigmaD (AllSeasonsViable 1) 0 :=
            Exists.intro (fun qs => clf (headPairFromLog qs))
              (fun b _ =>
                let hPair := hAll (bayToWen b)
                DaoliKernelV2Export.And.rec
                  (motive := fun _ => AllSeasonsViable 1 b ↔ clf (headPairFromLog (seasonLog 0 b)))
                  (fun hW1 hW2 =>
                    ⟨fun hb => eqSubst (p := clf) (eqSymm (headLogMatchesBay b)) (hW1 ((allViableIffWen b).mp hb)),
                     fun hc => (allViableIffWen b).mpr (hW2 (eqSubst (p := clf) (headLogMatchesBay b) hc))⟩)
                  hPair)
          False.rec (motive := fun _ => DaoliKernelV2Export.False) (hDao.2.2.2.2 hExact))
        hEx
  let hAlarm : ∀ alarm : DaoliKernelV2Export.Prod DaoliKernelV2Export.Nat DaoliKernelV2Export.Nat → DaoliKernelV2Export.Bool,
      (∀ b : DaoliKernelV2Export.CaBayTraj,
        DaoliKernelV2Export.CaAllSeasonsViable (.succ .zero) b →
        DaoliKernelV2Export.Eq _ (alarm (DaoliKernelV2Export.ca_season1_log b)) .false) →
      DaoliKernelV2Export.Eq _ (alarm (DaoliKernelV2Export.ca_season1_log DaoliKernelV2Export.ca_barren_bay)) .false :=
    fun alarm hSound =>
      eqFromDao (eqTrans (eqCongrArg alarm (eqSymm (eqToDao hLogEq)))
        (eqToDao (hSound DaoliKernelV2Export.ca_replenished_bay hRepViab)))
  DaoliKernelV2Export.And.intro _ _
    (DaoliKernelV2Export.And.intro _ _ repValidWen barValidWen)
    (DaoliKernelV2Export.And.intro _ _ hLogEq
      (DaoliKernelV2Export.And.intro _ _
        (DaoliKernelV2Export.And.intro _ _ hRepViab hBarDead)
        (DaoliKernelV2Export.And.intro _ _ hNoClf hAlarm)))

end Substitutions

theorem wenFromDao : WenStatement :=
  conclusionGlue
    (@Dao.Alignment.Theory.MultiSeasonRegen.singleSeasonLogSplitsMultiSeasonFate
      sigmaFloor sigmaInitStock hFloorPosGlue hInitGlue sigmaD hAdmAGlue hAdmBGlue)

def spec : Guard.Spec where
  id := "ca_blind_success_consumes_base"
  wenZh := "盲视自损反例"
  wenEn := "ca_blind_success_consumes_base"
  wenUnit := "DAO-CANON-04-ALIGNMENT-SHENGSHENG"
  wenFile := "wen/examples/general/canon_04_alignment_shengsheng.gwen"
  wenThm := ``DaoliKernelV2Export.ca_blind_success_consumes_base
  daoThm := ``Dao.Alignment.Theory.MultiSeasonRegen.singleSeasonLogSplitsMultiSeasonFate
  daoFile := "formal/Dao/Alignment/Theory/MultiSeasonRegen.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [(``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
                  (``Nat, ``DaoliKernelV2Export.Nat, ``natRightInv)]
  helpers := [``natToDao, ``natFromDao, ``predToDao, ``succAdd, ``boolFromDao, ``boolFromDaoFalse,
    ``eqToDao, ``eqFromDao, ``addToDao, ``addFromDao, ``subToDao,
    ``leToDao, ``leSubExists, ``leFromDao, ``bayToWen, ``admissibleDao,
    ``repStock, ``repHarvest, ``barStock, ``barHarvest, ``logPairEq,
    ``headPairFromLog, ``headLogMatchesBay, ``repViableToWen, ``barDeadToWen,
    ``allViableIffWen, ``repValidWen, ``barValidWen]
  wenFromDao := ``wenFromDao
  grade := "c"
  relation := "instance"
  specialised := "floor := 1, initStock := 10, D := fun _ => True; CaBayTraj lifted via bayToWen and ExactPrefixCert projected onto headPairFromLog"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "floor", glue := ``sigmaFloor },
    { sort := "carrier", index := 1, name := "initStock", glue := ``sigmaInitStock },
    { sort := "premise", index := 2, name := "hFloorPos", entry := ``DaoEntry.hFloorPos, glue := ``hFloorPosGlue },
    { sort := "premise", index := 3, name := "hInit", entry := ``DaoEntry.hInit, glue := ``hInitGlue },
    { sort := "carrier", index := 4, name := "D", glue := ``sigmaD },
    { sort := "premise", index := 5, name := "hAdmA", entry := ``DaoEntry.hAdmA, glue := ``hAdmAGlue },
    { sort := "premise", index := 6, name := "hAdmB", entry := ``DaoEntry.hAdmB, glue := ``hAdmBGlue },
    { sort := "conclusion", index := 7, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.AlignmentCanonBridge.BlindSuccessConsumesBaseBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hFloorPosGlue
#print axioms hInitGlue
#print axioms hAdmAGlue
#print axioms hAdmBGlue
#print axioms conclusionGlue
#print axioms wenFromDao

end BlindSuccessConsumesBaseBridge

end WenBridges.General.AlignmentCanonBridge
