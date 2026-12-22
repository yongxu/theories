import WenBridges.General.Common
import Dao.Core.WenSemantics.GradableScaleDrift

/-!
# General Bridge: `ideal_wen_scale_drift.gwen` ↔ `Dao.Core.WenSemantics.GradableScaleDrift`

Bridges two laws from `DAO-IDEAL-WEN-SCALE-DRIFT` (`wen/examples/general/ideal_wen_scale_drift.gwen`)
to `Dao.Core.WenSemantics.GradableScaleDrift` (grade `c`, `instance`, direction `wen_from_dao`):

1. `阈上顺律|iws_band_above_monotone` ↔ `GradableScaleDrift.bandAboveMonotoneCoherent`
2. `阈下逆律|iws_band_below_antitone` ↔ `GradableScaleDrift.bandBelowAntitone`

Endpoint convention reconciliation (explicitly preserved, zero silent collapse):
- `Dao.Core.WenSemantics.GradableScaleDrift` defines strict `BandAbove` (`high < x`) and strict
  `BandBelow` (`x < low`) with a closed gray zone `[low, high]`.
- `ideal_wen_scale_drift.gwen` defines closed `iws_band_above` (`high ≤ x`) and closed
  `iws_band_below` (`x ≤ low`) with an open gray zone `low < x < high`.
- On `localNatScale` (a local zero-axiom `OrderedScale Nat`), we bridge the exact integer shifts:
  * For `iws_band_above_monotone`: when `high = 0`, `0 ≤ y` is immediate (`leZero`); when
    `high = k + 1`, `k + 1 ≤ z ↔ BandAbove localNatScale ⟨0, k, leZero k⟩ z`,
    discharged directly by `bandAboveMonotoneCoherent`.
  * For `iws_band_below_antitone`: uniformly shift `b' = ⟨low + 1, low + 1, Nat.le.refl⟩`
    so `z ≤ low ↔ BandBelow localNatScale b' z` for every `low : Nat`, discharged directly by
    `bandBelowAntitone`.

All declarations are pure camelCase with strictly `#[]` axioms.
-/

namespace WenBridges.General.ScaleDriftBridge

open WenBridges.General
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.WenSemantics.GradableScaleDrift

universe u

/-! ## Shared zero-axiom helpers for `WenCone.iws_band_above_monotone` -/

namespace BandAboveMonotoneBridge

open WenCone.iws_band_above_monotone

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

theorem eqToDao {α : Sort _} {a b : α} (h : DaoliKernelV2Export.Eq α a b) : a = b :=
  DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h

theorem leZero (n : Nat) : Nat.le 0 n :=
  Nat.rec (motive := fun k => Nat.le 0 k) (Nat.le.refl) (fun _ ih => Nat.le.step ih) n

theorem leTrans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le.rec (motive := fun x _ => a ≤ x) h1 (fun _ ih => Nat.le.step ih) h2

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

theorem addFromDao : ∀ a b : Nat,
    natFromDao (a + b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | Nat.zero, b =>
    Nat.rec (motive := fun x => natFromDao (0 + x) = DaoliKernelV2Export.add .zero (natFromDao x))
      (Eq.refl _)
      (fun _ ih => eqCongrArg DaoliKernelV2Export.Nat.succ ih)
      b
  | Nat.succ a, b =>
    eqTrans
      (eqCongrArg natFromDao (succAdd a b))
      (eqCongrArg DaoliKernelV2Export.Nat.succ (addFromDao a b))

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
      DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
        (Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq _ _ x)
          (DaoliKernelV2Export.Eq.refl _ _) h2))
    (leSubExists h)

theorem succLeSucc {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b :=
  Nat.le.rec (motive := fun x _ => Nat.succ a ≤ Nat.succ x)
    (Nat.le.refl) (fun _ ih => Nat.le.step ih) h

theorem leOfSuccLeSucc {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  have step : ∀ {x y : Nat}, x ≤ y → Nat.pred x ≤ Nat.pred y := fun hxy =>
    Nat.le.rec (motive := fun z _ => Nat.pred _ ≤ Nat.pred z)
      (Nat.le.refl)
      (fun {m} _ ih =>
        match m with
        | Nat.zero => ih
        | Nat.succ _ => Nat.le.step ih)
      hxy
  step h

theorem notSuccLeZero (n : Nat) (h : Nat.succ n ≤ 0) : False :=
  Nat.le.rec (motive := fun x _ => x = 0 → False)
    (fun h0 => Nat.noConfusion h0)
    (fun _ _ hm => Nat.noConfusion hm)
    h (Eq.refl 0)

theorem notSuccLeSelf : ∀ n : Nat, ¬ (Nat.succ n ≤ n)
  | Nat.zero, h => notSuccLeZero 0 h
  | Nat.succ n, h => notSuccLeSelf n (leOfSuccLeSucc h)

theorem succInj {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b :=
  eqCongrArg Nat.pred h

theorem addZeroRight : ∀ a : Nat, a + 0 = a
  | Nat.zero => Eq.refl 0
  | Nat.succ a => eqCongrArg Nat.succ (addZeroRight a)

theorem addZeroLeft : ∀ a : Nat, 0 + a = a
  | Nat.zero => Eq.refl 0
  | Nat.succ a => eqCongrArg Nat.succ (addZeroLeft a)

theorem addLeAdd {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Exists.rec (motive := fun _ => a + c ≤ b + d)
    (fun k1 hk1 =>
      Exists.rec (motive := fun _ => a + c ≤ b + d)
        (fun k2 hk2 =>
          have hadd : ∀ x y : Nat, x ≤ x + y := fun x y =>
            Nat.rec (motive := fun t => x ≤ x + t) (Nat.le.refl) (fun _ ih => Nat.le.step ih) y
          have assoc : ∀ x y z : Nat, (x + y) + z = x + (y + z) := fun x y z =>
            Nat.rec (motive := fun t => (x + y) + t = x + (y + t))
              (Eq.refl _) (fun _ ih => eqCongrArg Nat.succ ih) z
          have comm : ∀ x y : Nat, x + y = y + x := fun x y =>
            Nat.rec (motive := fun t => x + t = t + x)
              (eqTrans (addZeroRight x) (eqSymm (addZeroLeft x)))
              (fun t ih => eqTrans (eqCongrArg Nat.succ ih) (eqSymm (succAdd t x))) y
          have heq : (a + c) + (k1 + k2) = b + d :=
            eqTrans (eqSymm (assoc (a + c) k1 k2))
              (eqTrans (eqCongrArg (fun w => w + k2)
                (eqTrans (assoc a c k1)
                  (eqTrans (eqCongrArg (fun w => a + w) (comm c k1))
                    (eqTrans (eqSymm (assoc a k1 c)) (eqCongrArg (fun w => w + c) hk1)))))
                (eqTrans (assoc b c k2) (eqCongrArg (fun w => b + w) hk2)))
          eqSubst (p := fun w => a + c ≤ w) heq (hadd (a + c) (k1 + k2)))
        (leSubExists h2))
    (leSubExists h1)

def localNatScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  leRefl := fun _ => Nat.le.refl
  leTrans := fun h1 h2 => leTrans h1 h2
  zeroAdd := addZeroLeft
  addZero := addZeroRight
  addLeAdd := addLeAdd

noncomputable def shiftedBand (b : DaoliKernelV2Export.IwsBand) : ThresholdBand Nat localNatScale :=
  let hi := match DaoliKernelV2Export.iws_high b with
    | .zero => 0
    | .succ k => natToDao k
  { low := 0
    high := hi
    valid := leZero hi }

theorem succLeToBandAbove (k x : Nat) (h : Nat.succ k ≤ x) :
    k ≤ x ∧ ¬ (x ≤ k) :=
  ⟨leTrans (Nat.le.step Nat.le.refl) h,
   fun hxk => notSuccLeSelf k (leTrans h hxk)⟩

theorem bandAboveToSuccLe {k x : Nat} (h : k ≤ x) (hn : ¬ (x ≤ k)) : Nat.succ k ≤ x :=
  Nat.le.rec (motive := fun m _ => ¬ (m ≤ k) → Nat.succ k ≤ m)
    (fun hnk => False.elim (hnk Nat.le.refl))
    (fun hkm _ _ => succLeSucc hkm)
    h hn

theorem bandAboveIffOfSucc {b : DaoliKernelV2Export.IwsBand} {k : DaoliKernelV2Export.Nat}
    (hk : DaoliKernelV2Export.iws_high b = .succ k) (x : DaoliKernelV2Export.Nat) :
    DaoliKernelV2Export.iws_band_above b x →
      BandAbove localNatScale (shiftedBand b) (natToDao x) := by
  intro hx
  have hle : Nat.succ (natToDao k) ≤ natToDao x :=
    eqSubst (p := fun z => z ≤ natToDao x) (eqCongrArg natToDao hk) (leToDao hx)
  have hhi : (shiftedBand b).high = natToDao k :=
    eqCongrArg (fun w => match w with | .zero => 0 | .succ j => natToDao j) hk
  exact eqSubst (p := fun z => z ≤ natToDao x ∧ ¬ (natToDao x ≤ z))
    (eqSymm hhi) (succLeToBandAbove (natToDao k) (natToDao x) hle)

theorem bandAboveBackOfSucc {b : DaoliKernelV2Export.IwsBand} {k : DaoliKernelV2Export.Nat}
    (hk : DaoliKernelV2Export.iws_high b = .succ k) (y : DaoliKernelV2Export.Nat)
    (hAbove : BandAbove localNatScale (shiftedBand b) (natToDao y)) :
    DaoliKernelV2Export.iws_band_above b y := by
  have hhi : (shiftedBand b).high = natToDao k :=
    eqCongrArg (fun w => match w with | .zero => 0 | .succ j => natToDao j) hk
  have hA : natToDao k ≤ natToDao y ∧ ¬ (natToDao y ≤ natToDao k) :=
    eqSubst (p := fun z => z ≤ natToDao y ∧ ¬ (natToDao y ≤ z)) hhi hAbove
  have hle : Nat.succ (natToDao k) ≤ natToDao y := bandAboveToSuccLe hA.1 hA.2
  have hle' : natToDao (DaoliKernelV2Export.iws_high b) ≤ natToDao y :=
    eqSubst (p := fun z => z ≤ natToDao y) (eqCongrArg natToDao (eqSymm hk)) hle
  exact leFromDao hle'

namespace WenEntry

def hxy (x y : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.DLe x y

def hx (b : DaoliKernelV2Export.IwsBand) (x : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.iws_band_above b x

def conclusion (b : DaoliKernelV2Export.IwsBand) (y : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.iws_band_above b y

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hx : WenEntry.hx b x),
    WenEntry.conclusion b y

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.iws_band_above_monotone

namespace DaoEntry

def conclusion {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M) : Prop :=
  MonotoneCoherent M (BandAbove M b)

end DaoEntry

def DaoStatement.{w} : Prop :=
  ∀ {V : Type w} (M : OrderedScale V) (b : ThresholdBand V M),
    DaoEntry.conclusion.{w} M b

theorem daoStatementIsDao.{w} : DaoStatement.{w} :=
  @Dao.Core.WenSemantics.GradableScaleDrift.bandAboveMonotoneCoherent.{w}

section Substitutions
set_option linter.unusedVariables false

def sigmaV (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hx : WenEntry.hx b x) : Type 0 := Nat

def sigmaM (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hx : WenEntry.hx b x) : OrderedScale Nat := localNatScale

noncomputable def sigmaB (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hx : WenEntry.hx b x) : ThresholdBand Nat localNatScale :=
  shiftedBand b

theorem conclusionGlue (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hx : WenEntry.hx b x)
    (hDao : DaoEntry.conclusion.{0}
      (sigmaM b x y hxy hx)
      (sigmaB b x y hxy hx)) :
    WenEntry.conclusion b y :=
  match hHi : DaoliKernelV2Export.iws_high b with
  | .zero =>
    have hle : natToDao (DaoliKernelV2Export.iws_high b) ≤ natToDao y :=
      eqSubst (p := fun z => z ≤ natToDao y) (eqCongrArg natToDao (eqSymm hHi)) (leZero (natToDao y))
    leFromDao hle
  | .succ k =>
    bandAboveBackOfSucc hHi y
      (hDao (natToDao x) (natToDao y) (leToDao hxy) (bandAboveIffOfSucc hHi x hx))

end Substitutions

theorem wenFromDao : WenStatement :=
  fun b x y hxy hx =>
    conclusionGlue b x y hxy hx
      (@Dao.Core.WenSemantics.GradableScaleDrift.bandAboveMonotoneCoherent.{0}
        (sigmaV b x y hxy hx)
        (sigmaM b x y hxy hx)
        (sigmaB b x y hxy hx))

def spec : Guard.Spec where
  id := "iws_band_above_monotone"
  wenZh := "阈上顺律"
  wenEn := "iws_band_above_monotone"
  wenUnit := "DAO-IDEAL-WEN-SCALE-DRIFT"
  wenFile := "wen/examples/general/ideal_wen_scale_drift.gwen"
  wenThm := ``DaoliKernelV2Export.iws_band_above_monotone
  daoThm := ``Dao.Core.WenSemantics.GradableScaleDrift.bandAboveMonotoneCoherent
  daoFile := "formal/Dao/Core/WenSemantics/GradableScaleDrift.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [(``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
                  (``Nat, ``DaoliKernelV2Export.Nat, ``natRightInv)]
  helpers := [``natToDao, ``natFromDao, ``succAdd, ``addToDao, ``addFromDao, ``eqToDao,
    ``leZero, ``leTrans, ``leToDao, ``leSubExists, ``leFromDao, ``succLeSucc,
    ``leOfSuccLeSucc, ``notSuccLeSelf, ``succInj, ``addZeroRight, ``addZeroLeft,
    ``addLeAdd, ``localNatScale, ``shiftedBand, ``succLeToBandAbove,
    ``bandAboveToSuccLe, ``bandAboveIffOfSucc, ``bandAboveBackOfSucc]
  wenFromDao := ``wenFromDao
  grade := "c"
  relation := "instance"
  specialised := "V := Nat, M := localNatScale (zero-axiom OrderedScale on Nat), closed high ≤ x bridged to strict BandAbove (high - 1 < x) via shiftedBand (with high = 0 handled by leZero)"
  wenSide := [
    { sort := "carrier", index := 0, name := "b" },
    { sort := "carrier", index := 1, name := "x" },
    { sort := "carrier", index := 2, name := "y" },
    { sort := "premise", index := 3, name := "hxy", entry := ``WenEntry.hxy },
    { sort := "premise", index := 4, name := "hx", entry := ``WenEntry.hx },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 1, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 2, name := "b", glue := ``sigmaB },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ScaleDriftBridge.BandAboveMonotoneBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end BandAboveMonotoneBridge

/-! ## Bridge 2: `阈下逆律|iws_band_below_antitone` ↔ `GradableScaleDrift.bandBelowAntitone` -/

namespace BandBelowAntitoneBridge

open WenCone.iws_band_below_antitone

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

theorem eqToDao {α : Sort _} {a b : α} (h : DaoliKernelV2Export.Eq α a b) : a = b :=
  DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h

theorem leTrans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le.rec (motive := fun x _ => a ≤ x) h1 (fun _ ih => Nat.le.step ih) h2

theorem succLeSucc {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b :=
  Nat.le.rec (motive := fun x _ => Nat.succ a ≤ Nat.succ x)
    (Nat.le.refl) (fun _ ih => Nat.le.step ih) h

theorem leOfSuccLeSucc {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  have step : ∀ {x y : Nat}, x ≤ y → Nat.pred x ≤ Nat.pred y := fun hxy =>
    Nat.le.rec (motive := fun z _ => Nat.pred _ ≤ Nat.pred z)
      (Nat.le.refl)
      (fun {m} _ ih =>
        match m with
        | Nat.zero => ih
        | Nat.succ _ => Nat.le.step ih)
      hxy
  step h

theorem notSuccLeZero (n : Nat) (h : Nat.succ n ≤ 0) : False :=
  Nat.le.rec (motive := fun x _ => x = 0 → False)
    (fun h0 => Nat.noConfusion h0)
    (fun _ _ hm => Nat.noConfusion hm)
    h (Eq.refl 0)

theorem notSuccLeSelf : ∀ n : Nat, ¬ (Nat.succ n ≤ n)
  | Nat.zero, h => notSuccLeZero 0 h
  | Nat.succ n, h => notSuccLeSelf n (leOfSuccLeSucc h)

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
      DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
        (Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq _ _ x)
          (DaoliKernelV2Export.Eq.refl _ _) h2))
    (leSubExists h)

theorem succInj {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b :=
  eqCongrArg Nat.pred h

theorem addZeroRight : ∀ a : Nat, a + 0 = a
  | Nat.zero => Eq.refl 0
  | Nat.succ a => eqCongrArg Nat.succ (addZeroRight a)

theorem addZeroLeft : ∀ a : Nat, 0 + a = a
  | Nat.zero => Eq.refl 0
  | Nat.succ a => eqCongrArg Nat.succ (addZeroLeft a)

theorem addLeAdd {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Exists.rec (motive := fun _ => a + c ≤ b + d)
    (fun k1 hk1 =>
      Exists.rec (motive := fun _ => a + c ≤ b + d)
        (fun k2 hk2 =>
          have hadd : ∀ x y : Nat, x ≤ x + y := fun x y =>
            Nat.rec (motive := fun t => x ≤ x + t) (Nat.le.refl) (fun _ ih => Nat.le.step ih) y
          have assoc : ∀ x y z : Nat, (x + y) + z = x + (y + z) := fun x y z =>
            Nat.rec (motive := fun t => (x + y) + t = x + (y + t))
              (Eq.refl _) (fun _ ih => eqCongrArg Nat.succ ih) z
          have comm : ∀ x y : Nat, x + y = y + x := fun x y =>
            Nat.rec (motive := fun t => x + t = t + x)
              (eqTrans (addZeroRight x) (eqSymm (addZeroLeft x)))
              (fun t ih => eqTrans (eqCongrArg Nat.succ ih) (eqSymm (succAdd t x))) y
          have heq : (a + c) + (k1 + k2) = b + d :=
            eqTrans (eqSymm (assoc (a + c) k1 k2))
              (eqTrans (eqCongrArg (fun w => w + k2)
                (eqTrans (assoc a c k1)
                  (eqTrans (eqCongrArg (fun w => a + w) (comm c k1))
                    (eqTrans (eqSymm (assoc a k1 c)) (eqCongrArg (fun w => w + c) hk1)))))
                (eqTrans (assoc b c k2) (eqCongrArg (fun w => b + w) hk2)))
          eqSubst (p := fun w => a + c ≤ w) heq (hadd (a + c) (k1 + k2)))
        (leSubExists h2))
    (leSubExists h1)

def localNatScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  leRefl := fun _ => Nat.le.refl
  leTrans := fun h1 h2 => leTrans h1 h2
  zeroAdd := addZeroLeft
  addZero := addZeroRight
  addLeAdd := addLeAdd

noncomputable def shiftedBelowBand (b : DaoliKernelV2Export.IwsBand) : ThresholdBand Nat localNatScale :=
  { low := Nat.succ (natToDao (DaoliKernelV2Export.iws_low b))
    high := Nat.succ (natToDao (DaoliKernelV2Export.iws_low b))
    valid := Nat.le.refl }

theorem leToBandBelow (lo z : Nat) (h : z ≤ lo) :
    z ≤ Nat.succ lo ∧ ¬ (Nat.succ lo ≤ z) :=
  ⟨Nat.le.step h, fun hsz => notSuccLeSelf lo (leTrans hsz h)⟩

theorem bandBelowToLe {lo z : Nat} (h : z ≤ Nat.succ lo) (hn : ¬ (Nat.succ lo ≤ z)) : z ≤ lo :=
  have aux : ∀ {m : Nat}, z ≤ m → (∀ k : Nat, m = Nat.succ k → ¬ (Nat.succ k ≤ z) → z ≤ k) :=
    fun hzm =>
      Nat.le.rec (motive := fun m _ => ∀ k : Nat, m = Nat.succ k → ¬ (Nat.succ k ≤ z) → z ≤ k)
        (fun _ heq hnk => False.elim (hnk (eqSubst (p := fun w => w ≤ z) heq Nat.le.refl)))
        (fun hzm' _ _ heq _ =>
          eqSubst (p := fun w => z ≤ w) (succInj heq) hzm')
        hzm
  aux h lo (Eq.refl _) hn

namespace WenEntry

def hxy (x y : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.DLe x y

def hy (b : DaoliKernelV2Export.IwsBand) (y : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.iws_band_below b y

def conclusion (b : DaoliKernelV2Export.IwsBand) (x : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.iws_band_below b x

end WenEntry

set_option linter.unusedVariables false in
def WenStatement : Prop :=
  ∀ (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hy : WenEntry.hy b y),
    WenEntry.conclusion b x

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.iws_band_below_antitone

namespace DaoEntry

def conclusion {V : Type u} (M : OrderedScale V) (b : ThresholdBand V M) : Prop :=
  AntitoneCoherent M (BandBelow M b)

end DaoEntry

def DaoStatement.{w} : Prop :=
  ∀ {V : Type w} (M : OrderedScale V) (b : ThresholdBand V M),
    DaoEntry.conclusion.{w} M b

theorem daoStatementIsDao.{w} : DaoStatement.{w} :=
  @Dao.Core.WenSemantics.GradableScaleDrift.bandBelowAntitone.{w}

section Substitutions
set_option linter.unusedVariables false

def sigmaV (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hy : WenEntry.hy b y) : Type 0 := Nat

def sigmaM (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hy : WenEntry.hy b y) : OrderedScale Nat := localNatScale

noncomputable def sigmaB (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hy : WenEntry.hy b y) : ThresholdBand Nat localNatScale :=
  shiftedBelowBand b

theorem conclusionGlue (b : DaoliKernelV2Export.IwsBand) (x y : DaoliKernelV2Export.Nat)
    (hxy : WenEntry.hxy x y) (hy : WenEntry.hy b y)
    (hDao : DaoEntry.conclusion.{0}
      (sigmaM b x y hxy hy)
      (sigmaB b x y hxy hy)) :
    WenEntry.conclusion b x :=
  let hBelowY : BandBelow localNatScale (shiftedBelowBand b) (natToDao y) :=
    leToBandBelow (natToDao (DaoliKernelV2Export.iws_low b)) (natToDao y) (leToDao hy)
  let hBelowX : BandBelow localNatScale (shiftedBelowBand b) (natToDao x) :=
    hDao (natToDao x) (natToDao y) (leToDao hxy) hBelowY
  leFromDao (bandBelowToLe hBelowX.1 hBelowX.2)

end Substitutions

theorem wenFromDao : WenStatement :=
  fun b x y hxy hy =>
    conclusionGlue b x y hxy hy
      (@Dao.Core.WenSemantics.GradableScaleDrift.bandBelowAntitone.{0}
        (sigmaV b x y hxy hy)
        (sigmaM b x y hxy hy)
        (sigmaB b x y hxy hy))

def spec : Guard.Spec where
  id := "iws_band_below_antitone"
  wenZh := "阈下逆律"
  wenEn := "iws_band_below_antitone"
  wenUnit := "DAO-IDEAL-WEN-SCALE-DRIFT"
  wenFile := "wen/examples/general/ideal_wen_scale_drift.gwen"
  wenThm := ``DaoliKernelV2Export.iws_band_below_antitone
  daoThm := ``Dao.Core.WenSemantics.GradableScaleDrift.bandBelowAntitone
  daoFile := "formal/Dao/Core/WenSemantics/GradableScaleDrift.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [(``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
                  (``Nat, ``DaoliKernelV2Export.Nat, ``natRightInv)]
  helpers := [``natToDao, ``natFromDao, ``succAdd, ``addToDao, ``addFromDao, ``eqToDao,
    ``leTrans, ``succLeSucc, ``leOfSuccLeSucc, ``notSuccLeSelf, ``succInj,
    ``addZeroRight, ``addZeroLeft, ``addLeAdd, ``localNatScale,
    ``leToDao, ``leSubExists, ``leFromDao, ``shiftedBelowBand,
    ``leToBandBelow, ``bandBelowToLe]
  wenFromDao := ``wenFromDao
  grade := "c"
  relation := "instance"
  specialised := "V := Nat, M := localNatScale (zero-axiom OrderedScale on Nat), uniform shift closed (x ≤ low) ↔ strict BandBelow (x < low + 1) via shiftedBelowBand"
  wenSide := [
    { sort := "carrier", index := 0, name := "b" },
    { sort := "carrier", index := 1, name := "x" },
    { sort := "carrier", index := 2, name := "y" },
    { sort := "premise", index := 3, name := "hxy", entry := ``WenEntry.hxy },
    { sort := "premise", index := 4, name := "hy", entry := ``WenEntry.hy },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 1, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 2, name := "b", glue := ``sigmaB },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ScaleDriftBridge.BandBelowAntitoneBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end BandBelowAntitoneBridge

end WenBridges.General.ScaleDriftBridge
