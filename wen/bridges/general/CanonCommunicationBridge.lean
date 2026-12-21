import WenBridges.General.Common
import Dao.Core.Communication.LocalDependence
import Dao.Core.Communication.SerialStream
import Dao.Core.Communication.OperatorGenesis
import Dao.Core.Communication.AdaptiveSerialSync

/-!
# General Bridges: `04_communication_canon.gwen` ↔ `Dao.Core.Communication.*`

Seven zero-axiom (`#[]`), bidirectionally transported bridges between the exported pure-`理`
communication canon (`wen/examples/general/canon/04_communication_canon.gwen`) and the Dao
theorems under `formal/Dao/Core/Communication/`:

1. `单点充分律|canon_c_one_change_iff` ↔ `Dao.Core.Communication.LocalDependence.oneChangeIff`
2. `二值必区分律|canon_c_sufficient_iff` ↔ `Dao.Core.Communication.LocalDependence.sufficientIff`
3. `裸流等价律|canon_c_bare_stream_iff_key_indep` ↔ `Dao.Core.Communication.SerialStream.bareStreamExactIffKeyIndep`
4. `齐同合位律|canon_c_synced_iff_joint_reset` ↔ `Dao.Core.Communication.SerialStream.syncedIffJointReset`
5. `词察全同律|canon_c_same_iff_all_word_obs_eq` ↔ `Dao.Core.Communication.OperatorGenesis.sameIffAllWordObsEq`
6. `异词造探律|canon_c_probe_of_distinguishing_word` ↔ `Dao.Core.Communication.OperatorGenesis.probeOfDistinguishingWord`
7. `适同合位律|canon_c_adaptive_sync_iff_joint_reset` ↔ `Dao.Core.Communication.AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset`

All data bridges live inside `WenBridges.General.CanonCommunication.*` and are proved strictly
from constructors and recursors (`#[]`, no `propext`, `funext`, `Classical`, or `simp`).
-/

namespace WenBridges.General.CanonCommunication

open WenBridges.General

universe u v a b c d w x z

/-! ## Helper zero-axiom combinators local to this bridge file -/

theorem notIffOfIff {p q : Prop} (h : p ↔ q) : (¬ p) ↔ (¬ q) :=
  ⟨fun hnp hq => hnp (h.mpr hq), fun hnq hp => hnq (h.mp hp)⟩

theorem trueNeFalse : True → False → False := fun _ hf => hf

theorem boolTrueNeFalse : (true = false) → False :=
  fun h => Bool.noConfusion h

theorem boolFalseNeTrue : (false = true) → False :=
  fun h => Bool.noConfusion h

/-! ## 1. `单点充分律|canon_c_one_change_iff` ↔ `LocalDependence.oneChangeIff` -/

namespace OneChangeIffBridge

open WenCone.canon_c_one_change_iff

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp),
   fun h hp => falseIff.mpr (h hp)⟩

theorem eqIff {α : Sort u} (x y : α) : DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => DaoliKernelV2Export.Eq α x z)
     (DaoliKernelV2Export.Eq.refl α x) h⟩

theorem andIff (p q : Prop) : DaoliKernelV2Export.And p q ↔ (p ∧ q) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => p ∧ q) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And p q)
     (fun x y => DaoliKernelV2Export.And.intro p q x y) h⟩

theorem orIff (p q : Prop) : DaoliKernelV2Export.Or p q ↔ (p ∨ q) :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => p ∨ q)
     (fun x => Or.inl x) (fun y => Or.inr y) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or p q)
     (fun x => DaoliKernelV2Export.Or.inl p q x)
     (fun y => DaoliKernelV2Export.Or.inr p q y) h⟩

def decToDao {p : Prop} : DaoliKernelV2Export.Decidable p → Decidable p
  | .isFalse _ hn => .isFalse (fun hp => falseIff.mp (hn hp))
  | .isTrue _ hp => .isTrue hp

def decFromDao {p : Prop} : Decidable p → DaoliKernelV2Export.Decidable p
  | .isFalse hn => .isFalse p (fun hp => falseIff.mpr (hn hp))
  | .isTrue hp => .isTrue p hp

theorem decLeftInv {p : Prop} : ∀ d : DaoliKernelV2Export.Decidable p,
    decFromDao (decToDao d) = d
  | .isFalse _ _ => Eq.refl _
  | .isTrue _ _ => Eq.refl _

def decEqToDao {α : Type u}
    (dec : ∀ x y : α, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq α x y)) :
    DecidableEq α :=
  fun x y =>
    match dec x y with
    | .isFalse _ hn => .isFalse (fun he => falseIff.mp (hn ((eqIff x y).mpr he)))
    | .isTrue _ he => .isTrue ((eqIff x y).mp he)

def decEqFromDao {α : Type u} (dec : DecidableEq α) :
    ∀ x y : α, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq α x y) :=
  fun x y =>
    match dec x y with
    | .isFalse hn => .isFalse _ (fun he => falseIff.mpr (hn ((eqIff x y).mp he)))
    | .isTrue he => .isTrue _ ((eqIff x y).mpr he)

def listToDao {α : Type u} : DaoliKernelV2Export.canon_c_list α → List α
  | .canon_c_nil _ => []
  | .canon_c_cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_c_list α
  | [] => .canon_c_nil α
  | hd :: tl => .canon_c_cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.canon_c_list α,
    listFromDao (listToDao l) = l
  | .canon_c_nil _ => Eq.refl _
  | .canon_c_cons _ hd tl => eqCongrArg (DaoliKernelV2Export.canon_c_list.canon_c_cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α,
    listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem memToDao {α : Type u} : ∀ (l : DaoliKernelV2Export.canon_c_list α) (el : α),
    DaoliKernelV2Export.canon_c_mem α l el → el ∈ listToDao l
  | .canon_c_nil _, _, h => False.rec _ (falseIff.mp h)
  | .canon_c_cons _ hd tl, el, h =>
    DaoliKernelV2Export.Or.rec
      (motive := fun _ => el ∈ hd :: listToDao tl)
      (fun he => eqSubst (eqSymm ((eqIff el hd).mp he)) (List.Mem.head _))
      (fun hr => List.Mem.tail hd (memToDao tl el hr))
      h

theorem memFromDao {α : Type u} {el : α} {l : List α} (h : el ∈ l) :
    DaoliKernelV2Export.canon_c_mem α (listFromDao l) el :=
  List.Mem.rec
    (motive := fun l0 _ => DaoliKernelV2Export.canon_c_mem α (listFromDao l0) el)
    (fun _as => DaoliKernelV2Export.Or.inl _ _ ((eqIff el el).mpr (Eq.refl el)))
    (fun _b _as _h ih => DaoliKernelV2Export.Or.inr _ _ ih)
    h

theorem memToDaoIff {α : Type u} (l : DaoliKernelV2Export.canon_c_list α) (el : α) :
    DaoliKernelV2Export.canon_c_mem α l el ↔ el ∈ listToDao l :=
  ⟨memToDao l el, fun h =>
    eqSubst (p := fun z => DaoliKernelV2Export.canon_c_mem α z el) (listLeftInv l) (memFromDao h)⟩

theorem memFromDaoIff {α : Type u} (l : List α) (el : α) :
    DaoliKernelV2Export.canon_c_mem α (listFromDao l) el ↔ el ∈ l :=
  ⟨fun h => eqSubst (p := fun z => el ∈ z) (listRightInv l) (memToDao (listFromDao l) el h), memFromDao⟩

theorem localIff {I : Type u} {J : Type v} {V : Type a} {W : Type b}
    (field : (I → V) → J → W) :
    DaoliKernelV2Export.canon_c_local I J V W field ↔
      Dao.Core.Communication.LocalDependence.Local field :=
  ⟨fun h j =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => ∃ l : List I, ∀ x y, (∀ i, i ∈ l → x i = y i) → field x j = field y j)
      (fun l hl => Exists.intro (listToDao l) fun x y hxy =>
        (eqIff _ _).mp (hl x y fun i hi =>
          (eqIff _ _).mpr (hxy i ((memToDaoIff l i).mp hi))))
      (h j),
   fun h j =>
    Exists.rec
      (motive := fun _ => DaoliKernelV2Export.Exists _ fun l =>
        ∀ x y, (∀ i, DaoliKernelV2Export.canon_c_mem I l i →
          DaoliKernelV2Export.Eq V (x i) (y i)) →
          DaoliKernelV2Export.Eq W (field x j) (field y j))
      (fun l hl => DaoliKernelV2Export.Exists.intro _ _ (listFromDao l) fun x y hxy =>
        (eqIff _ _).mpr (hl x y fun i hi =>
          (eqIff _ _).mp (hxy i ((memFromDaoIff l i).mpr hi))))
      (h j)⟩

theorem returnsIff {I : Type u} {J : Type v} {V : Type a} {W : Type b}
    (field : (I → V) → J → W) (tgt : J → W) (x : I → V) :
    DaoliKernelV2Export.canon_c_returns I J V W field tgt x ↔
      Dao.Core.Communication.LocalDependence.Returns field tgt x :=
  ⟨fun h j => (eqIff _ _).mp (h j), fun h j => (eqIff _ _).mpr (h j)⟩

theorem sufficientIffPred {I : Type u} {J : Type v} {V : Type a} {W : Type b} {Q : I → Type d}
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W) :
    DaoliKernelV2Export.canon_c_sufficient I J V W Q msg field tgt ↔
      Dao.Core.Communication.LocalDependence.Sufficient msg field tgt :=
  ⟨fun h x y hMsg =>
    let hp := (andIff _ _).mp (h x y fun i => (eqIff _ _).mpr (hMsg i))
    ⟨fun hx => (returnsIff field tgt y).mp (hp.1 ((returnsIff field tgt x).mpr hx)),
     fun hy => (returnsIff field tgt x).mp (hp.2 ((returnsIff field tgt y).mpr hy))⟩,
   fun h x y hMsg =>
    let hp := h x y fun i => (eqIff _ _).mp (hMsg i)
    (andIff _ _).mpr
      ⟨fun hx => (returnsIff field tgt y).mpr (hp.mp ((returnsIff field tgt x).mp hx)),
       fun hy => (returnsIff field tgt x).mpr (hp.mpr ((returnsIff field tgt y).mp hy))⟩⟩

theorem oneChangeRhsIff {I : Type u} {J : Type v} {V : Type a} {W : Type b} {Q : I → Type d}
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W) :
    (∀ (i : I) (x y : I → V),
      (∀ k : I, DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq I k i) →
        DaoliKernelV2Export.Eq V (x k) (y k)) →
      DaoliKernelV2Export.Eq (Q i) (msg i (x i)) (msg i (y i)) →
      DaoliKernelV2Export.canon_c_returns I J V W field tgt x →
      DaoliKernelV2Export.canon_c_returns I J V W field tgt y) ↔
    (∀ (i : I) (x y : I → V),
      (∀ k : I, k ≠ i → x k = y k) →
      msg i (x i) = msg i (y i) →
      Dao.Core.Communication.LocalDependence.Returns field tgt x →
      Dao.Core.Communication.LocalDependence.Returns field tgt y) :=
  ⟨fun h i x y hOff hEqI hOk =>
    (returnsIff field tgt y).mp (h i x y
      (fun k hkn => (eqIff _ _).mpr (hOff k fun hki => falseIff.mp (hkn ((eqIff k i).mpr hki))))
      ((eqIff _ _).mpr hEqI)
      ((returnsIff field tgt x).mpr hOk)),
   fun h i x y hOff hEqI hOk =>
    (returnsIff field tgt y).mpr (h i x y
      (fun k hkn => (eqIff _ _).mp (hOff k fun hki => falseIff.mpr (hkn ((eqIff k i).mp hki))))
      ((eqIff _ _).mp hEqI)
      ((returnsIff field tgt x).mp hOk))⟩

namespace WenEntry

def hLoc (I : Type u) (J : Type v) (V : Type a) (W : Type b)
    (field : (I → V) → J → W) : Prop :=
  DaoliKernelV2Export.canon_c_local I J V W field

def conclusion (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_c_sufficient I J V W Q msg field tgt →
      ∀ (i : I) (x y : I → V),
        (∀ k : I, DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq I k i) →
          DaoliKernelV2Export.Eq V (x k) (y k)) →
        DaoliKernelV2Export.Eq (Q i) (msg i (x i)) (msg i (y i)) →
        DaoliKernelV2Export.canon_c_returns I J V W field tgt x →
        DaoliKernelV2Export.canon_c_returns I J V W field tgt y)
    ((∀ (i : I) (x y : I → V),
      (∀ k : I, DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq I k i) →
        DaoliKernelV2Export.Eq V (x k) (y k)) →
      DaoliKernelV2Export.Eq (Q i) (msg i (x i)) (msg i (y i)) →
      DaoliKernelV2Export.canon_c_returns I J V W field tgt x →
      DaoliKernelV2Export.canon_c_returns I J V W field tgt y) →
      DaoliKernelV2Export.canon_c_sufficient I J V W Q msg field tgt)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ (I : Type w1) (J : Type w2) (V : Type w3) (W : Type w4) (Q : I → Type w5)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field),
    WenEntry.conclusion I J V W Q msg field tgt

theorem wenStatementIsExport : WenStatement.{u, v, a, b, d} :=
  @DaoliKernelV2Export.canon_c_one_change_iff

namespace DaoEntry

def h (I : Type u) (J : Type v) (V : Type a) (W : Type b)
    (F : (I → V) → J → W) : Prop :=
  Dao.Core.Communication.LocalDependence.Local F

def conclusion (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (target : J → W) (msg : ∀ i, V → Q i) (F : (I → V) → J → W) : Prop :=
  Dao.Core.Communication.LocalDependence.Sufficient msg F target ↔
    ∀ (i : I) (x y : I → V),
      (∀ k : I, k ≠ i → x k = y k) →
      msg i (x i) = msg i (y i) →
      Dao.Core.Communication.LocalDependence.Returns F target x →
      Dao.Core.Communication.LocalDependence.Returns F target y

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ {I : Type w1} {J : Type w2} {V : Type w3} {W : Type w4} {Q : I → Type w5}
    {target : J → W} [DecidableEq I] (msg : ∀ i, V → Q i) {F : (I → V) → J → W}
    (h : DaoEntry.h I J V W F),
    DaoEntry.conclusion I J V W Q target msg F

theorem daoStatementIsDao : DaoStatement.{u, v, a, b, d} :=
  @Dao.Core.Communication.LocalDependence.oneChangeIff

section Substitutions
set_option linter.unusedVariables false

def sigmaI (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : Type u := I

def sigmaJ (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : Type v := J

def sigmaV (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : Type a := V

def sigmaW (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : Type b := W

def sigmaQ (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : I → Type d := Q

def sigmaTarget (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : J → W := tgt

def sigmaDecI (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : DecidableEq I := decEqToDao decI

def sigmaMsg (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : ∀ i, V → Q i := msg

def sigmaF (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) : (I → V) → J → W := field

theorem hGlue (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field) :
    DaoEntry.h
      (sigmaI I J V W Q decI msg field tgt hLoc)
      (sigmaJ I J V W Q decI msg field tgt hLoc)
      (sigmaV I J V W Q decI msg field tgt hLoc)
      (sigmaW I J V W Q decI msg field tgt hLoc)
      (sigmaF I J V W Q decI msg field tgt hLoc) :=
  (localIff field).mp hLoc

theorem conclusionGlue (I : Type u) (J : Type v) (V : Type a) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (msg : ∀ i, V → Q i) (field : (I → V) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J V W field)
    (hDao : DaoEntry.conclusion
      (sigmaI I J V W Q decI msg field tgt hLoc)
      (sigmaJ I J V W Q decI msg field tgt hLoc)
      (sigmaV I J V W Q decI msg field tgt hLoc)
      (sigmaW I J V W Q decI msg field tgt hLoc)
      (sigmaQ I J V W Q decI msg field tgt hLoc)
      (sigmaTarget I J V W Q decI msg field tgt hLoc)
      (sigmaMsg I J V W Q decI msg field tgt hLoc)
      (sigmaF I J V W Q decI msg field tgt hLoc)) :
    WenEntry.conclusion I J V W Q msg field tgt :=
  let hSuf := sufficientIffPred msg field tgt
  let hRhs := oneChangeRhsIff msg field tgt
  (andIff _ _).mpr
    ⟨fun hW => hRhs.mpr (hDao.mp (hSuf.mp hW)),
     fun hW => hSuf.mpr (hDao.mpr (hRhs.mp hW))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, a, b, d} :=
  fun I J V W Q decI msg field tgt hLoc =>
    conclusionGlue I J V W Q decI msg field tgt hLoc
      (@Dao.Core.Communication.LocalDependence.oneChangeIff
        (sigmaI I J V W Q decI msg field tgt hLoc)
        (sigmaJ I J V W Q decI msg field tgt hLoc)
        (sigmaV I J V W Q decI msg field tgt hLoc)
        (sigmaW I J V W Q decI msg field tgt hLoc)
        (sigmaQ I J V W Q decI msg field tgt hLoc)
        (sigmaTarget I J V W Q decI msg field tgt hLoc)
        (sigmaDecI I J V W Q decI msg field tgt hLoc)
        (sigmaMsg I J V W Q decI msg field tgt hLoc)
        (sigmaF I J V W Q decI msg field tgt hLoc)
        (hGlue I J V W Q decI msg field tgt hLoc))

theorem daoFromWen : DaoStatement.{u, v, a, b, d} :=
  fun {I J V W Q target} instI msg {F} h =>
    let hWen := (andIff _ _).mp
      (@DaoliKernelV2Export.canon_c_one_change_iff
        I J V W Q (decEqFromDao instI) msg F target ((localIff F).mpr h))
    let hSuf := sufficientIffPred msg F target
    let hRhs := oneChangeRhsIff msg F target
    ⟨fun hD => hRhs.mp (hWen.1 (hSuf.mpr hD)),
     fun hD => hSuf.mp (hWen.2 (hRhs.mpr hD))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff),
  (``DaoliKernelV2Export.Decidable, ``Decidable, ``decLeftInv),
  (``DaoliKernelV2Export.canon_c_list, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.canon_c_mem, ``List.Mem, ``memToDaoIff),
  (``DaoliKernelV2Export.canon_c_local, ``Dao.Core.Communication.LocalDependence.Local, ``localIff),
  (``DaoliKernelV2Export.canon_c_returns, ``Dao.Core.Communication.LocalDependence.Returns, ``returnsIff),
  (``DaoliKernelV2Export.canon_c_sufficient, ``Dao.Core.Communication.LocalDependence.Sufficient, ``sufficientIffPred)]

def spec : Guard.Spec where
  id := "canon_c_one_change_iff"
  wenZh := "单点充分律"
  wenEn := "canon_c_one_change_iff"
  wenUnit := "DAO-CANON-COMMUNICATION"
  wenFile := "wen/examples/general/canon/04_communication_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_c_one_change_iff
  daoThm := ``Dao.Core.Communication.LocalDependence.oneChangeIff
  daoFile := "formal/Dao/Core/Communication/LocalDependence.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqSymm, ``eqSubst, ``eqCongrArg, ``decEqToDao, ``decEqFromDao,
    ``listToDao, ``listFromDao, ``listRightInv, ``memToDao, ``memFromDao, ``memFromDaoIff,
    ``oneChangeRhsIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "per-cone logic, DecidableEq, and List/Mem data bridges connecting Wen canon_c_one_change_iff and Dao LocalDependence.oneChangeIff (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "I" },
    { sort := "carrier", index := 1, name := "J" },
    { sort := "carrier", index := 2, name := "V" },
    { sort := "carrier", index := 3, name := "W" },
    { sort := "carrier", index := 4, name := "Q" },
    { sort := "carrier", index := 5, name := "decI" },
    { sort := "carrier", index := 6, name := "msg" },
    { sort := "carrier", index := 7, name := "field" },
    { sort := "carrier", index := 8, name := "tgt" },
    { sort := "premise", index := 9, name := "hLoc", entry := ``WenEntry.hLoc },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "I", glue := ``sigmaI },
    { sort := "carrier", index := 1, name := "J", glue := ``sigmaJ },
    { sort := "carrier", index := 2, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 3, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 4, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 5, name := "target", glue := ``sigmaTarget },
    { sort := "carrier", index := 6, name := "inst._@.Dao.Core.Communication.LocalDependence.4198858747._hygCtx._hyg.14", glue := ``sigmaDecI },
    { sort := "carrier", index := 7, name := "msg", glue := ``sigmaMsg },
    { sort := "carrier", index := 8, name := "F", glue := ``sigmaF },
    { sort := "premise", index := 9, name := "h", entry := ``DaoEntry.h, glue := ``hGlue },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonCommunication.OneChangeIffBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end OneChangeIffBridge

/-! ## 2. `二值必区分律|canon_c_sufficient_iff` ↔ `LocalDependence.sufficientIff` -/

namespace SufficientIffBridge

open WenCone.canon_c_sufficient_iff

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem eqIff {α : Sort u} (x y : α) : DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => DaoliKernelV2Export.Eq α x z)
     (DaoliKernelV2Export.Eq.refl α x) h⟩

theorem andIff (p q : Prop) : DaoliKernelV2Export.And p q ↔ (p ∧ q) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => p ∧ q) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And p q)
     (fun x y => DaoliKernelV2Export.And.intro p q x y) h⟩

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ bv : DaoliKernelV2Export.Bool, boolFromDao (boolToDao bv) = bv
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ bv : Bool, boolToDao (boolFromDao bv) = bv
  | true => Eq.refl true
  | false => Eq.refl false

theorem boolToDaoInj {x y : DaoliKernelV2Export.Bool}
    (h : boolToDao x = boolToDao y) : x = y :=
  eqTrans (eqSymm (boolLeftInv x)) (eqTrans (eqCongrArg boolFromDao h) (boolLeftInv y))

theorem boolFromDaoInj {x y : Bool}
    (h : boolFromDao x = boolFromDao y) : x = y :=
  eqTrans (eqSymm (boolRightInv x)) (eqTrans (eqCongrArg boolToDao h) (boolRightInv y))

def decEqToDao {α : Type u}
    (dec : ∀ x y : α, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq α x y)) :
    DecidableEq α :=
  fun x y =>
    match dec x y with
    | .isFalse _ hn => .isFalse (fun he => falseIff.mp (hn ((eqIff x y).mpr he)))
    | .isTrue _ he => .isTrue ((eqIff x y).mp he)

def decEqFromDao {α : Type u} (dec : DecidableEq α) :
    ∀ x y : α, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq α x y) :=
  fun x y =>
    match dec x y with
    | .isFalse hn => .isFalse _ (fun he => falseIff.mpr (hn ((eqIff x y).mp he)))
    | .isTrue he => .isTrue _ ((eqIff x y).mpr he)

def listToDao {α : Type u} : DaoliKernelV2Export.canon_c_list α → List α
  | .canon_c_nil _ => []
  | .canon_c_cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_c_list α
  | [] => .canon_c_nil α
  | hd :: tl => .canon_c_cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.canon_c_list α,
    listFromDao (listToDao l) = l
  | .canon_c_nil _ => Eq.refl _
  | .canon_c_cons _ hd tl => eqCongrArg (DaoliKernelV2Export.canon_c_list.canon_c_cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α,
    listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem memToDao {α : Type u} : ∀ (l : DaoliKernelV2Export.canon_c_list α) (el : α),
    DaoliKernelV2Export.canon_c_mem α l el → el ∈ listToDao l
  | .canon_c_nil _, _, h => False.rec _ (falseIff.mp h)
  | .canon_c_cons _ hd tl, el, h =>
    DaoliKernelV2Export.Or.rec
      (motive := fun _ => el ∈ hd :: listToDao tl)
      (fun he => eqSubst (eqSymm ((eqIff el hd).mp he)) (List.Mem.head _))
      (fun hr => List.Mem.tail hd (memToDao tl el hr))
      h

theorem memFromDao {α : Type u} {el : α} {l : List α} (h : el ∈ l) :
    DaoliKernelV2Export.canon_c_mem α (listFromDao l) el :=
  List.Mem.rec
    (motive := fun l0 _ => DaoliKernelV2Export.canon_c_mem α (listFromDao l0) el)
    (fun _as => DaoliKernelV2Export.Or.inl _ _ ((eqIff el el).mpr (Eq.refl el)))
    (fun _b _as _h ih => DaoliKernelV2Export.Or.inr _ _ ih)
    h

theorem memToDaoIff {α : Type u} (l : DaoliKernelV2Export.canon_c_list α) (el : α) :
    DaoliKernelV2Export.canon_c_mem α l el ↔ el ∈ listToDao l :=
  ⟨memToDao l el, fun h =>
    eqSubst (p := fun z => DaoliKernelV2Export.canon_c_mem α z el) (listLeftInv l) (memFromDao h)⟩

theorem memFromDaoIff {α : Type u} (l : List α) (el : α) :
    DaoliKernelV2Export.canon_c_mem α (listFromDao l) el ↔ el ∈ l :=
  ⟨fun h => eqSubst (p := fun z => el ∈ z) (listRightInv l) (memToDao (listFromDao l) el h), memFromDao⟩

def liftFieldToDao {I : Type u} {J : Type v} {W : Type b}
    (field : (I → DaoliKernelV2Export.Bool) → J → W) : (I → Bool) → J → W :=
  fun x => field (fun i => boolFromDao (x i))

def liftFieldFromDao {I : Type u} {J : Type v} {W : Type b}
    (F : (I → Bool) → J → W) : (I → DaoliKernelV2Export.Bool) → J → W :=
  fun x => F (fun i => boolToDao (x i))

def liftMsgToDao {I : Type u} {Q : I → Type d}
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i) : ∀ i, Bool → Q i :=
  fun i bv => msg i (boolFromDao bv)

def liftMsgFromDao {I : Type u} {Q : I → Type d}
    (msg : ∀ i, Bool → Q i) : ∀ i, DaoliKernelV2Export.Bool → Q i :=
  fun i bv => msg i (boolToDao bv)

theorem localToDao {I : Type u} {J : Type v} {W : Type b}
    {field : (I → DaoliKernelV2Export.Bool) → J → W}
    (hLoc : DaoliKernelV2Export.canon_c_local I J DaoliKernelV2Export.Bool W field) :
    Dao.Core.Communication.LocalDependence.Local (liftFieldToDao field) :=
  fun j =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => ∃ l : List I, ∀ x y, (∀ i, i ∈ l → x i = y i) →
        liftFieldToDao field x j = liftFieldToDao field y j)
      (fun l hl => Exists.intro (listToDao l) fun x y hxy =>
        (eqIff _ _).mp (hl (fun i => boolFromDao (x i)) (fun i => boolFromDao (y i)) fun i hi =>
          (eqIff _ _).mpr (eqCongrArg boolFromDao (hxy i ((memToDaoIff l i).mp hi)))))
      (hLoc j)

theorem localFromDao {I : Type u} {J : Type v} {W : Type b}
    {F : (I → Bool) → J → W}
    (hLoc : Dao.Core.Communication.LocalDependence.Local F) :
    DaoliKernelV2Export.canon_c_local I J DaoliKernelV2Export.Bool W (liftFieldFromDao F) :=
  fun j =>
    Exists.rec
      (motive := fun _ => DaoliKernelV2Export.Exists _ fun l =>
        ∀ x y, (∀ i, DaoliKernelV2Export.canon_c_mem I l i →
          DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (x i) (y i)) →
          DaoliKernelV2Export.Eq W (liftFieldFromDao F x j) (liftFieldFromDao F y j))
      (fun l hl => DaoliKernelV2Export.Exists.intro _ _ (listFromDao l) fun x y hxy =>
        (eqIff _ _).mpr (hl (fun i => boolToDao (x i)) (fun i => boolToDao (y i)) fun i hi =>
          eqCongrArg boolToDao ((eqIff _ _).mp (hxy i ((memFromDaoIff l i).mpr hi)))))
      (hLoc j)

theorem fieldRoundTripWen {I : Type u} {J : Type v} {W : Type b}
    {field : (I → DaoliKernelV2Export.Bool) → J → W}
    (hLoc : DaoliKernelV2Export.canon_c_local I J DaoliKernelV2Export.Bool W field)
    (x : I → DaoliKernelV2Export.Bool) (j : J) :
    liftFieldToDao field (fun i => boolToDao (x i)) j = field x j :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => liftFieldToDao field (fun i => boolToDao (x i)) j = field x j)
    (fun _l hl => (eqIff _ _).mp (hl (fun i => boolFromDao (boolToDao (x i))) x fun i _ =>
      (eqIff _ _).mpr (boolLeftInv (x i))))
    (hLoc j)

theorem fieldRoundTripDao {I : Type u} {J : Type v} {W : Type b}
    {F : (I → Bool) → J → W}
    (hLoc : Dao.Core.Communication.LocalDependence.Local F)
    (x : I → Bool) (j : J) :
    liftFieldFromDao F (fun i => boolFromDao (x i)) j = F x j :=
  Exists.rec
    (motive := fun _ => liftFieldFromDao F (fun i => boolFromDao (x i)) j = F x j)
    (fun _l hl => hl (fun i => boolToDao (boolFromDao (x i))) x fun i _ => boolRightInv (x i))
    (hLoc j)

theorem returnsRoundTripWen {I : Type u} {J : Type v} {W : Type b}
    {field : (I → DaoliKernelV2Export.Bool) → J → W} {tgt : J → W}
    (hLoc : DaoliKernelV2Export.canon_c_local I J DaoliKernelV2Export.Bool W field)
    (x : I → DaoliKernelV2Export.Bool) :
    Dao.Core.Communication.LocalDependence.Returns (liftFieldToDao field) tgt (fun i => boolToDao (x i)) ↔
      DaoliKernelV2Export.canon_c_returns I J DaoliKernelV2Export.Bool W field tgt x :=
  ⟨fun h j => (eqIff _ _).mpr (eqTrans (eqSymm (fieldRoundTripWen hLoc x j)) (h j)),
   fun h j => eqTrans (fieldRoundTripWen hLoc x j) ((eqIff _ _).mp (h j))⟩

theorem returnsRoundTripDao {I : Type u} {J : Type v} {W : Type b}
    {F : (I → Bool) → J → W} {target : J → W}
    (hLoc : Dao.Core.Communication.LocalDependence.Local F)
    (x : I → Bool) :
    DaoliKernelV2Export.canon_c_returns I J DaoliKernelV2Export.Bool W (liftFieldFromDao F) target
        (fun i => boolFromDao (x i)) ↔
      Dao.Core.Communication.LocalDependence.Returns F target x :=
  ⟨fun h j => eqTrans (eqSymm (fieldRoundTripDao hLoc x j)) ((eqIff _ _).mp (h j)),
   fun h j => (eqIff _ _).mpr (eqTrans (fieldRoundTripDao hLoc x j) (h j))⟩

theorem sufficientToDaoIff {I : Type u} {J : Type v} {W : Type b} {Q : I → Type d}
    {field : (I → DaoliKernelV2Export.Bool) → J → W} {tgt : J → W}
    (hLoc : DaoliKernelV2Export.canon_c_local I J DaoliKernelV2Export.Bool W field)
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i) :
    DaoliKernelV2Export.canon_c_sufficient I J DaoliKernelV2Export.Bool W Q msg field tgt ↔
      Dao.Core.Communication.LocalDependence.Sufficient (liftMsgToDao msg) (liftFieldToDao field) tgt :=
  ⟨fun h x y hMsg =>
    let xw := fun i => boolFromDao (x i)
    let yw := fun i => boolFromDao (y i)
    let hp := (andIff _ _).mp (h xw yw fun i => (eqIff _ _).mpr (hMsg i))
    ⟨fun hx => fun j => (eqIff _ _).mp (hp.1 (fun j' => (eqIff _ _).mpr (hx j')) j),
     fun hy => fun j => (eqIff _ _).mp (hp.2 (fun j' => (eqIff _ _).mpr (hy j')) j)⟩,
   fun h x y hMsg =>
    let xd := fun i => boolToDao (x i)
    let yd := fun i => boolToDao (y i)
    let hp := h xd yd fun i =>
      eqTrans (eqCongrArg (msg i) (boolLeftInv (x i)))
        (eqTrans ((eqIff _ _).mp (hMsg i))
          (eqSymm (eqCongrArg (msg i) (boolLeftInv (y i)))))
    (andIff _ _).mpr
      ⟨fun hx => (returnsRoundTripWen hLoc y).mp (hp.mp ((returnsRoundTripWen hLoc x).mpr hx)),
       fun hy => (returnsRoundTripWen hLoc x).mp (hp.mpr ((returnsRoundTripWen hLoc y).mpr hy))⟩⟩

theorem sufficientFromDaoIff {I : Type u} {J : Type v} {W : Type b} {Q : I → Type d}
    {F : (I → Bool) → J → W} {target : J → W}
    (hLoc : Dao.Core.Communication.LocalDependence.Local F)
    (msg : ∀ i, Bool → Q i) :
    DaoliKernelV2Export.canon_c_sufficient I J DaoliKernelV2Export.Bool W Q
        (liftMsgFromDao msg) (liftFieldFromDao F) target ↔
      Dao.Core.Communication.LocalDependence.Sufficient msg F target :=
  ⟨fun h x y hMsg =>
    let xw := fun i => boolFromDao (x i)
    let yw := fun i => boolFromDao (y i)
    let hp := (andIff _ _).mp (h xw yw fun i => (eqIff _ _).mpr (
      eqTrans (eqCongrArg (msg i) (boolRightInv (x i)))
        (eqTrans (hMsg i) (eqSymm (eqCongrArg (msg i) (boolRightInv (y i)))))))
    ⟨fun hx => (returnsRoundTripDao hLoc y).mp (hp.1 ((returnsRoundTripDao hLoc x).mpr hx)),
     fun hy => (returnsRoundTripDao hLoc x).mp (hp.2 ((returnsRoundTripDao hLoc y).mpr hy))⟩,
   fun h x y hMsg =>
    let xd := fun i => boolToDao (x i)
    let yd := fun i => boolToDao (y i)
    let hp := h xd yd fun i => (eqIff _ _).mp (hMsg i)
    (andIff _ _).mpr
      ⟨fun hx => fun j => (eqIff _ _).mpr (hp.mp (fun j' => (eqIff _ _).mp (hx j')) j),
       fun hy => fun j => (eqIff _ _).mpr (hp.mpr (fun j' => (eqIff _ _).mp (hy j')) j)⟩⟩

theorem neededToDaoIff {I : Type u} {J : Type v} {W : Type b}
    {field : (I → DaoliKernelV2Export.Bool) → J → W} {tgt : J → W}
    (hLoc : DaoliKernelV2Export.canon_c_local I J DaoliKernelV2Export.Bool W field) (i : I) :
    DaoliKernelV2Export.canon_c_needed I J W field tgt i ↔
      Dao.Core.Communication.LocalDependence.Needed (liftFieldToDao field) tgt i :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed (liftFieldToDao field) tgt i)
      (fun x hx =>
        DaoliKernelV2Export.Exists.rec
          (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed (liftFieldToDao field) tgt i)
          (fun y hy =>
            DaoliKernelV2Export.And.rec
              (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed (liftFieldToDao field) tgt i)
              (fun hOff hTail =>
                DaoliKernelV2Export.And.rec
                  (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed (liftFieldToDao field) tgt i)
                  (fun hOk hFail =>
                    Exists.intro (fun k => boolToDao (x k))
                      (Exists.intro (fun k => boolToDao (y k))
                        ⟨fun k hkn => eqCongrArg boolToDao ((eqIff _ _).mp (hOff k fun hki =>
                            falseIff.mpr (hkn ((eqIff k i).mp hki)))),
                         (returnsRoundTripWen hLoc x).mpr hOk,
                         DaoliKernelV2Export.Exists.rec
                           (motive := fun _ => ∃ j, liftFieldToDao field (fun k => boolToDao (y k)) j ≠ tgt j)
                           (fun j hBad => Exists.intro j fun he =>
                             falseIff.mp (hBad ((eqIff _ _).mpr (eqTrans (eqSymm (fieldRoundTripWen hLoc y j)) he))))
                           hFail⟩))
                  hTail)
              hy)
          hx)
      h,
   fun h =>
    Exists.rec
      (motive := fun _ => DaoliKernelV2Export.canon_c_needed I J W field tgt i)
      (fun x hx =>
        Exists.rec
          (motive := fun _ => DaoliKernelV2Export.canon_c_needed I J W field tgt i)
          (fun y ⟨hOff, hOk, hFail⟩ =>
            DaoliKernelV2Export.Exists.intro _ _ (fun k => boolFromDao (x k))
              (DaoliKernelV2Export.Exists.intro _ _ (fun k => boolFromDao (y k))
                ((andIff _ _).mpr
                  ⟨fun k hkn => (eqIff _ _).mpr (eqCongrArg boolFromDao (hOff k fun hki =>
                      falseIff.mp (hkn ((eqIff k i).mpr hki)))),
                   (andIff _ _).mpr
                     ⟨fun j => (eqIff _ _).mpr (hOk j),
                      Exists.rec
                        (motive := fun _ => DaoliKernelV2Export.Exists J fun j =>
                          DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq W
                            (liftFieldToDao field y j) (tgt j)))
                        (fun j hBad => DaoliKernelV2Export.Exists.intro J _ j fun he =>
                          falseIff.mpr (hBad ((eqIff _ _).mp he)))
                        hFail⟩⟩)))
          hx)
      h⟩

theorem neededFromDaoIff {I : Type u} {J : Type v} {W : Type b}
    {F : (I → Bool) → J → W} {target : J → W}
    (hLoc : Dao.Core.Communication.LocalDependence.Local F) (i : I) :
    DaoliKernelV2Export.canon_c_needed I J W (liftFieldFromDao F) target i ↔
      Dao.Core.Communication.LocalDependence.Needed F target i :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed F target i)
      (fun x hx =>
        DaoliKernelV2Export.Exists.rec
          (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed F target i)
          (fun y hy =>
            DaoliKernelV2Export.And.rec
              (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed F target i)
              (fun hOff hTail =>
                DaoliKernelV2Export.And.rec
                  (motive := fun _ => Dao.Core.Communication.LocalDependence.Needed F target i)
                  (fun hOk hFail =>
                    Exists.intro (fun k => boolToDao (x k))
                      (Exists.intro (fun k => boolToDao (y k))
                        ⟨fun k hkn => eqCongrArg boolToDao ((eqIff _ _).mp (hOff k fun hki =>
                            falseIff.mpr (hkn ((eqIff k i).mp hki)))),
                         fun j => (eqIff _ _).mp (hOk j),
                         DaoliKernelV2Export.Exists.rec
                           (motive := fun _ => ∃ j, F (fun k => boolToDao (y k)) j ≠ target j)
                           (fun j hBad => Exists.intro j fun he =>
                             falseIff.mp (hBad ((eqIff _ _).mpr he)))
                           hFail⟩))
                  hTail)
              hy)
          hx)
      h,
   fun h =>
    Exists.rec
      (motive := fun _ => DaoliKernelV2Export.canon_c_needed I J W (liftFieldFromDao F) target i)
      (fun x hx =>
        Exists.rec
          (motive := fun _ => DaoliKernelV2Export.canon_c_needed I J W (liftFieldFromDao F) target i)
          (fun y ⟨hOff, hOk, hFail⟩ =>
            DaoliKernelV2Export.Exists.intro _ _ (fun k => boolFromDao (x k))
              (DaoliKernelV2Export.Exists.intro _ _ (fun k => boolFromDao (y k))
                ((andIff _ _).mpr
                  ⟨fun k hkn => (eqIff _ _).mpr (eqCongrArg boolFromDao (hOff k fun hki =>
                      falseIff.mp (hkn ((eqIff k i).mpr hki)))),
                   (andIff _ _).mpr
                     ⟨(returnsRoundTripDao hLoc x).mpr hOk,
                      Exists.rec
                        (motive := fun _ => DaoliKernelV2Export.Exists J fun j =>
                          DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq W
                            (liftFieldFromDao F (fun k => boolFromDao (y k)) j) (target j)))
                        (fun j hBad => DaoliKernelV2Export.Exists.intro J _ j fun he =>
                          falseIff.mpr (hBad (eqTrans (eqSymm (fieldRoundTripDao hLoc y j)) ((eqIff _ _).mp he))))
                        hFail⟩⟩)))
          hx)
      h⟩

namespace WenEntry

def hLoc (I : Type u) (J : Type v) (W : Type b)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) : Prop :=
  DaoliKernelV2Export.canon_c_local I J DaoliKernelV2Export.Bool W field

def conclusion (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_c_sufficient I J DaoliKernelV2Export.Bool W Q msg field tgt →
      ∀ i : I, DaoliKernelV2Export.canon_c_needed I J W field tgt i →
        DaoliKernelV2Export.Not
          (DaoliKernelV2Export.Eq (Q i) (msg i .false) (msg i .true)))
    ((∀ i : I, DaoliKernelV2Export.canon_c_needed I J W field tgt i →
        DaoliKernelV2Export.Not
          (DaoliKernelV2Export.Eq (Q i) (msg i .false) (msg i .true))) →
      DaoliKernelV2Export.canon_c_sufficient I J DaoliKernelV2Export.Bool W Q msg field tgt)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4} : Prop :=
  ∀ (I : Type w1) (J : Type w2) (W : Type w3) (Q : I → Type w4)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field),
    WenEntry.conclusion I J W Q msg field tgt

theorem wenStatementIsExport : WenStatement.{u, v, b, d} :=
  @DaoliKernelV2Export.canon_c_sufficient_iff

namespace DaoEntry

def h (I : Type u) (J : Type v) (W : Type b) (F : (I → Bool) → J → W) : Prop :=
  Dao.Core.Communication.LocalDependence.Local F

def conclusion (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (target : J → W) (msg : ∀ i, Bool → Q i) (F : (I → Bool) → J → W) : Prop :=
  Dao.Core.Communication.LocalDependence.Sufficient msg F target ↔
    ∀ i : I, Dao.Core.Communication.LocalDependence.Needed F target i →
      msg i false ≠ msg i true

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3, w4} : Prop :=
  ∀ {I : Type w1} {J : Type w2} {W : Type w3} {Q : I → Type w4}
    {target : J → W} [DecidableEq I] [DecidableEq W]
    (msg : ∀ i, Bool → Q i) {F : (I → Bool) → J → W}
    (h : DaoEntry.h I J W F),
    DaoEntry.conclusion I J W Q target msg F

theorem daoStatementIsDao : DaoStatement.{u, v, b, d} :=
  @Dao.Core.Communication.LocalDependence.sufficientIff

section Substitutions
set_option linter.unusedVariables false

def sigmaI (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : Type u := I

def sigmaJ (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : Type v := J

def sigmaW (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : Type b := W

def sigmaQ (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : I → Type d := Q

def sigmaTarget (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : J → W := tgt

def sigmaDecI (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : DecidableEq I := decEqToDao decI

def sigmaDecW (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : DecidableEq W := decEqToDao decW

def sigmaMsg (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : ∀ i, Bool → Q i := liftMsgToDao msg

def sigmaF (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) : (I → Bool) → J → W := liftFieldToDao field

theorem hGlue (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field) :
    DaoEntry.h
      (sigmaI I J W Q decI decW msg field tgt hLoc)
      (sigmaJ I J W Q decI decW msg field tgt hLoc)
      (sigmaW I J W Q decI decW msg field tgt hLoc)
      (sigmaF I J W Q decI decW msg field tgt hLoc) :=
  localToDao hLoc

theorem conclusionGlue (I : Type u) (J : Type v) (W : Type b) (Q : I → Type d)
    (decI : ∀ i1 i2 : I, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq I i1 i2))
    (decW : ∀ w1 w2 : W, DaoliKernelV2Export.Decidable (DaoliKernelV2Export.Eq W w1 w2))
    (msg : ∀ i, DaoliKernelV2Export.Bool → Q i)
    (field : (I → DaoliKernelV2Export.Bool) → J → W) (tgt : J → W)
    (hLoc : WenEntry.hLoc I J W field)
    (hDao : DaoEntry.conclusion
      (sigmaI I J W Q decI decW msg field tgt hLoc)
      (sigmaJ I J W Q decI decW msg field tgt hLoc)
      (sigmaW I J W Q decI decW msg field tgt hLoc)
      (sigmaQ I J W Q decI decW msg field tgt hLoc)
      (sigmaTarget I J W Q decI decW msg field tgt hLoc)
      (sigmaMsg I J W Q decI decW msg field tgt hLoc)
      (sigmaF I J W Q decI decW msg field tgt hLoc)) :
    WenEntry.conclusion I J W Q msg field tgt :=
  let hSuf := sufficientToDaoIff hLoc msg
  (andIff _ _).mpr
    ⟨fun hW i hNeed he =>
      falseIff.mpr (hDao.mp (hSuf.mp hW) i ((neededToDaoIff hLoc i).mp hNeed) ((eqIff _ _).mp he)),
     fun hW =>
      hSuf.mpr (hDao.mpr fun i hNeed he =>
        falseIff.mp (hW i ((neededToDaoIff hLoc i).mpr hNeed) ((eqIff _ _).mpr he)))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, b, d} :=
  fun I J W Q decI decW msg field tgt hLoc =>
    conclusionGlue I J W Q decI decW msg field tgt hLoc
      (@Dao.Core.Communication.LocalDependence.sufficientIff
        (sigmaI I J W Q decI decW msg field tgt hLoc)
        (sigmaJ I J W Q decI decW msg field tgt hLoc)
        (sigmaW I J W Q decI decW msg field tgt hLoc)
        (sigmaQ I J W Q decI decW msg field tgt hLoc)
        (sigmaTarget I J W Q decI decW msg field tgt hLoc)
        (sigmaDecI I J W Q decI decW msg field tgt hLoc)
        (sigmaDecW I J W Q decI decW msg field tgt hLoc)
        (sigmaMsg I J W Q decI decW msg field tgt hLoc)
        (sigmaF I J W Q decI decW msg field tgt hLoc)
        (hGlue I J W Q decI decW msg field tgt hLoc))

theorem daoFromWen : DaoStatement.{u, v, b, d} :=
  fun {I J W Q target} instI instW msg {F} h =>
    let hWen := (andIff _ _).mp
      (@DaoliKernelV2Export.canon_c_sufficient_iff
        I J W Q (decEqFromDao instI) (decEqFromDao instW)
        (liftMsgFromDao msg) (liftFieldFromDao F) target (localFromDao h))
    let hSuf := sufficientFromDaoIff h msg
    ⟨fun hD i hNeed he =>
      falseIff.mp (hWen.1 (hSuf.mpr hD) i ((neededFromDaoIff h i).mpr hNeed) ((eqIff _ _).mpr he)),
     fun hD =>
      hSuf.mp (hWen.2 fun i hNeed he =>
        falseIff.mpr (hD i ((neededFromDaoIff h i).mp hNeed) ((eqIff _ _).mp he)))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.canon_c_list, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.canon_c_mem, ``List.Mem, ``memToDaoIff),
  (``DaoliKernelV2Export.canon_c_local, ``Dao.Core.Communication.LocalDependence.Local, ``localToDao),
  (``DaoliKernelV2Export.canon_c_returns, ``Dao.Core.Communication.LocalDependence.Returns, ``returnsRoundTripWen),
  (``DaoliKernelV2Export.canon_c_sufficient, ``Dao.Core.Communication.LocalDependence.Sufficient, ``sufficientToDaoIff),
  (``DaoliKernelV2Export.canon_c_needed, ``Dao.Core.Communication.LocalDependence.Needed, ``neededToDaoIff)]

def spec : Guard.Spec where
  id := "canon_c_sufficient_iff"
  wenZh := "二值必区分律"
  wenEn := "canon_c_sufficient_iff"
  wenUnit := "DAO-CANON-COMMUNICATION"
  wenFile := "wen/examples/general/canon/04_communication_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_c_sufficient_iff
  daoThm := ``Dao.Core.Communication.LocalDependence.sufficientIff
  daoFile := "formal/Dao/Core/Communication/LocalDependence.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqSubst, ``eqCongrArg,
    ``boolToDao, ``boolFromDao, ``boolRightInv, ``decEqToDao, ``decEqFromDao,
    ``listToDao, ``listFromDao, ``listRightInv, ``memToDao, ``memFromDao, ``memFromDaoIff,
    ``liftFieldToDao, ``liftFieldFromDao, ``liftMsgToDao, ``liftMsgFromDao,
    ``localFromDao, ``fieldRoundTripWen, ``fieldRoundTripDao, ``returnsRoundTripDao,
    ``sufficientFromDaoIff, ``neededFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "per-cone Bool/DecidableEq/List/Mem bridges; pointwise Local round-trip avoids funext (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "I" },
    { sort := "carrier", index := 1, name := "J" },
    { sort := "carrier", index := 2, name := "W" },
    { sort := "carrier", index := 3, name := "Q" },
    { sort := "carrier", index := 4, name := "decI" },
    { sort := "carrier", index := 5, name := "decW" },
    { sort := "carrier", index := 6, name := "msg" },
    { sort := "carrier", index := 7, name := "field" },
    { sort := "carrier", index := 8, name := "tgt" },
    { sort := "premise", index := 9, name := "hLoc", entry := ``WenEntry.hLoc },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "I", glue := ``sigmaI },
    { sort := "carrier", index := 1, name := "J", glue := ``sigmaJ },
    { sort := "carrier", index := 2, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 3, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 4, name := "target", glue := ``sigmaTarget },
    { sort := "carrier", index := 5, name := "inst._@.Dao.Core.Communication.LocalDependence.2899935112._hygCtx._hyg.14", glue := ``sigmaDecI },
    { sort := "carrier", index := 6, name := "inst._@.Dao.Core.Communication.LocalDependence.2899935112._hygCtx._hyg.17", glue := ``sigmaDecW },
    { sort := "carrier", index := 7, name := "msg", glue := ``sigmaMsg },
    { sort := "carrier", index := 8, name := "F", glue := ``sigmaF },
    { sort := "premise", index := 9, name := "h", entry := ``DaoEntry.h, glue := ``hGlue },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonCommunication.SufficientIffBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end SufficientIffBridge

/-! ## 3. `裸流等价律|canon_c_bare_stream_iff_key_indep` ↔ `SerialStream.bareStreamExactIffKeyIndep` -/

namespace BareStreamIffKeyIndepBridge

open WenCone.canon_c_bare_stream_iff_key_indep

theorem eqIff {α : Sort u} (x y : α) : DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => DaoliKernelV2Export.Eq α x z)
     (DaoliKernelV2Export.Eq.refl α x) h⟩

theorem andIff (p q : Prop) : DaoliKernelV2Export.And p q ↔ (p ∧ q) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => p ∧ q) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And p q)
     (fun x y => DaoliKernelV2Export.And.intro p q x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def listToDao {α : Type u} : DaoliKernelV2Export.canon_c_list α → List α
  | .canon_c_nil _ => []
  | .canon_c_cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_c_list α
  | [] => .canon_c_nil α
  | hd :: tl => .canon_c_cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.canon_c_list α,
    listFromDao (listToDao l) = l
  | .canon_c_nil _ => Eq.refl _
  | .canon_c_cons _ hd tl => eqCongrArg (DaoliKernelV2Export.canon_c_list.canon_c_cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α,
    listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem foldlToDao {S : Type v} {W : Type w} (step : S → W → S) :
    ∀ (ws : DaoliKernelV2Export.canon_c_list W) (st : S),
      DaoliKernelV2Export.canon_c_foldl S W step st ws = (listToDao ws).foldl step st
  | .canon_c_nil _, _ => Eq.refl _
  | .canon_c_cons _ tok rest, st => foldlToDao step rest (step st tok)

theorem foldlFromDao {S : Type v} {W : Type w} (step : S → W → S) :
    ∀ (ws : List W) (st : S),
      DaoliKernelV2Export.canon_c_foldl S W step st (listFromDao ws) = ws.foldl step st
  | [], _ => Eq.refl _
  | tok :: rest, st => foldlFromDao step rest (step st tok)

theorem bareExistsIff {K : Type u} {S : Type v} {W : Type w} (step : K → S → W → S) :
    DaoliKernelV2Export.Exists (S → W → S) (fun bare =>
      ∀ (k : K) (st : S) (ws : DaoliKernelV2Export.canon_c_list W),
        DaoliKernelV2Export.Eq S
          (DaoliKernelV2Export.canon_c_foldl S W bare st ws)
          (DaoliKernelV2Export.canon_c_run_under K S W step k st ws)) ↔
    (∃ bare : S → W → S, ∀ (k : K) (st : S) (ws : List W),
      ws.foldl bare st = Dao.Core.Communication.SerialStream.runUnder step k st ws) :=
  ⟨fun h =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => _)
      (fun bare hB => Exists.intro bare fun k st ws =>
        let he := (eqIff _ _).mp (hB k st (listFromDao ws))
        eqTrans (eqSymm (foldlFromDao bare ws st))
          (eqTrans he (foldlFromDao (step k) ws st)))
      h,
   fun h =>
    Exists.rec
      (motive := fun _ => _)
      (fun bare hB => DaoliKernelV2Export.Exists.intro _ _ bare fun k st ws =>
        (eqIff _ _).mpr
          (eqTrans (foldlToDao bare ws st)
            (eqTrans (hB k st (listToDao ws))
              (eqSymm (foldlToDao (step k) ws st)))))
      h⟩

namespace WenEntry

set_option linter.unusedVariables false in
def conclusion (K : Type u) (S : Type v) (W : Type w) (k0 : K) (step : K → S → W → S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.Exists.{imax (v + 1) (max (w + 1) (v + 1))} (S → W → S) (fun bare =>
      ∀ (k : K) (st : S) (ws : DaoliKernelV2Export.canon_c_list W),
        DaoliKernelV2Export.Eq S
          (DaoliKernelV2Export.canon_c_foldl S W bare st ws)
          (DaoliKernelV2Export.canon_c_run_under K S W step k st ws)) →
      ∀ (k1 k2 : K) (st : S) (tok : W),
        DaoliKernelV2Export.Eq S (step k1 st tok) (step k2 st tok))
    ((∀ (k1 k2 : K) (st : S) (tok : W),
        DaoliKernelV2Export.Eq S (step k1 st tok) (step k2 st tok)) →
      DaoliKernelV2Export.Exists.{imax (v + 1) (max (w + 1) (v + 1))} (S → W → S) (fun bare =>
        ∀ (k : K) (st : S) (ws : DaoliKernelV2Export.canon_c_list W),
          DaoliKernelV2Export.Eq S
            (DaoliKernelV2Export.canon_c_foldl S W bare st ws)
            (DaoliKernelV2Export.canon_c_run_under K S W step k st ws)))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (K : Type w1) (S : Type w2) (W : Type w3) (k0 : K) (step : K → S → W → S),
    WenEntry.conclusion K S W k0 step

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.canon_c_bare_stream_iff_key_indep

namespace DaoEntry

set_option linter.unusedVariables false in
def conclusion (K : Type u) (S : Type v) (W : Type w) (k₀ : K) (step : K → S → W → S) : Prop :=
  (∃ bare : S → W → S, ∀ (k : K) (s : S) (ws : List W),
    ws.foldl bare s = Dao.Core.Communication.SerialStream.runUnder step k s ws) ↔
  ∀ (k₁ k₂ : K) (s : S) (w : W), step k₁ s w = step k₂ s w

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {K : Type w1} {S : Type w2} {W : Type w3} (k₀ : K) (step : K → S → W → S),
    DaoEntry.conclusion K S W k₀ step

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Communication.SerialStream.bareStreamExactIffKeyIndep

section Substitutions
set_option linter.unusedVariables false

def sigmaK (K : Type u) (S : Type v) (W : Type w) (k0 : K) (step : K → S → W → S) : Type u := K
def sigmaS (K : Type u) (S : Type v) (W : Type w) (k0 : K) (step : K → S → W → S) : Type v := S
def sigmaW (K : Type u) (S : Type v) (W : Type w) (k0 : K) (step : K → S → W → S) : Type w := W
def sigmaK0 (K : Type u) (S : Type v) (W : Type w) (k0 : K) (step : K → S → W → S) : K := k0
def sigmaStep (K : Type u) (S : Type v) (W : Type w) (k0 : K) (step : K → S → W → S) : K → S → W → S := step

theorem conclusionGlue (K : Type u) (S : Type v) (W : Type w) (k0 : K) (step : K → S → W → S)
    (hDao : DaoEntry.conclusion
      (sigmaK K S W k0 step) (sigmaS K S W k0 step) (sigmaW K S W k0 step)
      (sigmaK0 K S W k0 step) (sigmaStep K S W k0 step)) :
    WenEntry.conclusion K S W k0 step :=
  let hEx := bareExistsIff step
  (andIff _ _).mpr
    ⟨fun hW k1 k2 st tok => (eqIff _ _).mpr (hDao.mp (hEx.mp hW) k1 k2 st tok),
     fun hW => hEx.mpr (hDao.mpr fun k1 k2 st tok => (eqIff _ _).mp (hW k1 k2 st tok))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun K S W k0 step =>
    conclusionGlue K S W k0 step
      (@Dao.Core.Communication.SerialStream.bareStreamExactIffKeyIndep
        (sigmaK K S W k0 step) (sigmaS K S W k0 step) (sigmaW K S W k0 step)
        (sigmaK0 K S W k0 step) (sigmaStep K S W k0 step))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {K S W} k₀ step =>
    let hWen := (andIff _ _).mp
      (@DaoliKernelV2Export.canon_c_bare_stream_iff_key_indep K S W k₀ step)
    let hEx := bareExistsIff step
    ⟨fun hD k1 k2 s w => (eqIff _ _).mp (hWen.1 (hEx.mpr hD) k1 k2 s w),
     fun hD => hEx.mp (hWen.2 fun k1 k2 s w => (eqIff _ _).mpr (hD k1 k2 s w))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.canon_c_list, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.canon_c_foldl, ``List.foldl, ``foldlToDao)]

def spec : Guard.Spec where
  id := "canon_c_bare_stream_iff_key_indep"
  wenZh := "裸流等价律"
  wenEn := "canon_c_bare_stream_iff_key_indep"
  wenUnit := "DAO-CANON-COMMUNICATION"
  wenFile := "wen/examples/general/canon/04_communication_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_c_bare_stream_iff_key_indep
  daoThm := ``Dao.Core.Communication.SerialStream.bareStreamExactIffKeyIndep
  daoFile := "formal/Dao/Core/Communication/SerialStream.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``listToDao, ``listFromDao,
    ``listRightInv, ``foldlFromDao, ``bareExistsIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "per-cone List/foldl homomorphism between Wen canon_c_bare_stream_iff_key_indep and Dao SerialStream.bareStreamExactIffKeyIndep (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "K" },
    { sort := "carrier", index := 1, name := "S" },
    { sort := "carrier", index := 2, name := "W" },
    { sort := "carrier", index := 3, name := "k0" },
    { sort := "carrier", index := 4, name := "step" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "K", glue := ``sigmaK },
    { sort := "carrier", index := 1, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 2, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 3, name := "k₀", glue := ``sigmaK0 },
    { sort := "carrier", index := 4, name := "step", glue := ``sigmaStep },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonCommunication.BareStreamIffKeyIndepBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end BareStreamIffKeyIndepBridge

/-! ## 4. `齐同合位律|canon_c_synced_iff_joint_reset` ↔ `SerialStream.syncedIffJointReset` -/

namespace SyncedIffJointResetBridge

open WenCone.canon_c_synced_iff_joint_reset

theorem eqIff {α : Sort u} (x y : α) : DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => DaoliKernelV2Export.Eq α x z)
     (DaoliKernelV2Export.Eq.refl α x) h⟩

theorem andIff (p q : Prop) : DaoliKernelV2Export.And p q ↔ (p ∧ q) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => p ∧ q) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And p q)
     (fun x y => DaoliKernelV2Export.And.intro p q x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def listToDao {α : Type u} : DaoliKernelV2Export.canon_c_list α → List α
  | .canon_c_nil _ => []
  | .canon_c_cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_c_list α
  | [] => .canon_c_nil α
  | hd :: tl => .canon_c_cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.canon_c_list α,
    listFromDao (listToDao l) = l
  | .canon_c_nil _ => Eq.refl _
  | .canon_c_cons _ hd tl => eqCongrArg (DaoliKernelV2Export.canon_c_list.canon_c_cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α,
    listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem foldlToDao {S : Type u} {W : Type w} (step : S → W → S) :
    ∀ (ws : DaoliKernelV2Export.canon_c_list W) (st : S),
      DaoliKernelV2Export.canon_c_foldl S W step st ws = (listToDao ws).foldl step st
  | .canon_c_nil _, _ => Eq.refl _
  | .canon_c_cons _ tok rest, st => foldlToDao step rest (step st tok)

theorem foldlFromDao {S : Type u} {W : Type w} (step : S → W → S) :
    ∀ (ws : List W) (st : S),
      DaoliKernelV2Export.canon_c_foldl S W step st (listFromDao ws) = ws.foldl step st
  | [], _ => Eq.refl _
  | tok :: rest, st => foldlFromDao step rest (step st tok)

theorem resetsOnToDaoIff {S : Type u} {W : Type w} {Z : Type z}
    (step : S → W → S) (q : S → Z) (ws : DaoliKernelV2Export.canon_c_list W) (zv : Z) :
    DaoliKernelV2Export.canon_c_resets_on S W Z step q ws zv ↔
      Dao.Core.Communication.SerialStream.ResetsOn step q (listToDao ws) zv :=
  ⟨fun h st => eqTrans (eqCongrArg q (eqSymm (foldlToDao step ws st))) ((eqIff _ _).mp (h st)),
   fun h st => (eqIff _ _).mpr (eqTrans (eqCongrArg q (foldlToDao step ws st)) (h st))⟩

theorem resetsOnFromDaoIff {S : Type u} {W : Type w} {Z : Type z}
    (step : S → W → S) (q : S → Z) (ws : List W) (zv : Z) :
    DaoliKernelV2Export.canon_c_resets_on S W Z step q (listFromDao ws) zv ↔
      Dao.Core.Communication.SerialStream.ResetsOn step q ws zv :=
  ⟨fun h st => eqTrans (eqCongrArg q (eqSymm (foldlFromDao step ws st))) ((eqIff _ _).mp (h st)),
   fun h st => (eqIff _ _).mpr (eqTrans (eqCongrArg q (foldlFromDao step ws st)) (h st))⟩

theorem syncedToDaoIff {S1 : Type u} {S2 : Type v} {W : Type w} {Z : Type z}
    (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) :
    DaoliKernelV2Export.canon_c_synced S1 S2 W Z step1 step2 q1 q2 ws ↔
      Dao.Core.Communication.SerialStream.Synced step1 step2 q1 q2 (listToDao ws) :=
  ⟨fun h s1 s2 =>
    eqTrans (eqCongrArg q1 (eqSymm (foldlToDao step1 ws s1)))
      (eqTrans ((eqIff _ _).mp (h s1 s2))
        (eqCongrArg q2 (foldlToDao step2 ws s2))),
   fun h s1 s2 =>
    (eqIff _ _).mpr
      (eqTrans (eqCongrArg q1 (foldlToDao step1 ws s1))
        (eqTrans (h s1 s2)
          (eqCongrArg q2 (eqSymm (foldlToDao step2 ws s2)))))⟩

theorem syncedFromDaoIff {S1 : Type u} {S2 : Type v} {W : Type w} {Z : Type z}
    (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : List W) :
    DaoliKernelV2Export.canon_c_synced S1 S2 W Z step1 step2 q1 q2 (listFromDao ws) ↔
      Dao.Core.Communication.SerialStream.Synced step1 step2 q1 q2 ws :=
  ⟨fun h s1 s2 =>
    eqTrans (eqCongrArg q1 (eqSymm (foldlFromDao step1 ws s1)))
      (eqTrans ((eqIff _ _).mp (h s1 s2))
        (eqCongrArg q2 (foldlFromDao step2 ws s2))),
   fun h s1 s2 =>
    (eqIff _ _).mpr
      (eqTrans (eqCongrArg q1 (foldlFromDao step1 ws s1))
        (eqTrans (h s1 s2)
          (eqCongrArg q2 (eqSymm (foldlFromDao step2 ws s2)))))⟩

namespace WenEntry

def conclusion (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_c_synced S1 S2 W Z step1 step2 q1 q2 ws →
      DaoliKernelV2Export.Exists Z fun zv =>
        DaoliKernelV2Export.And
          (DaoliKernelV2Export.canon_c_resets_on S1 W Z step1 q1 ws zv)
          (DaoliKernelV2Export.canon_c_resets_on S2 W Z step2 q2 ws zv))
    ((DaoliKernelV2Export.Exists Z fun zv =>
        DaoliKernelV2Export.And
          (DaoliKernelV2Export.canon_c_resets_on S1 W Z step1 q1 ws zv)
          (DaoliKernelV2Export.canon_c_resets_on S2 W Z step2 q2 ws zv)) →
      DaoliKernelV2Export.canon_c_synced S1 S2 W Z step1 step2 q1 q2 ws)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4} : Prop :=
  ∀ (S1 : Type w1) (S2 : Type w2) (W : Type w3) (Z : Type w4)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W),
    WenEntry.conclusion S1 S2 W Z step1 step2 q1 q2 ws

theorem wenStatementIsExport : WenStatement.{u, v, w, z} :=
  @DaoliKernelV2Export.canon_c_synced_iff_joint_reset

namespace DaoEntry

def conclusion (S₁ : Type u) (S₂ : Type v) (W : Type w) (Z : Type z)
    (step₁ : S₁ → W → S₁) (step₂ : S₂ → W → S₂)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W) : Prop :=
  Dao.Core.Communication.SerialStream.Synced step₁ step₂ q₁ q₂ ws ↔
    ∃ zv : Z,
      Dao.Core.Communication.SerialStream.ResetsOn step₁ q₁ ws zv ∧
      Dao.Core.Communication.SerialStream.ResetsOn step₂ q₂ ws zv

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3, w4} : Prop :=
  ∀ {S₁ : Type w1} {S₂ : Type w2} {W : Type w3} {Z : Type w4}
    (s₁₀ : S₁) (s₂₀ : S₂) (step₁ : S₁ → W → S₁) (step₂ : S₂ → W → S₂)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z) (ws : List W),
    DaoEntry.conclusion S₁ S₂ W Z step₁ step₂ q₁ q₂ ws

theorem daoStatementIsDao : DaoStatement.{u, v, w, z} :=
  @Dao.Core.Communication.SerialStream.syncedIffJointReset

section Substitutions
set_option linter.unusedVariables false

def sigmaS1 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : Type u := S1
def sigmaS2 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : Type v := S2
def sigmaW (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : Type w := W
def sigmaZ (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : Type z := Z
def sigmaS10 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : S1 := s10
def sigmaS20 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : S2 := s20
def sigmaStep1 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : S1 → W → S1 := step1
def sigmaStep2 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : S2 → W → S2 := step2
def sigmaQ1 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : S1 → Z := q1
def sigmaQ2 (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : S2 → Z := q2
def sigmaWs (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W) : List W := listToDao ws

theorem conclusionGlue (S1 : Type u) (S2 : Type v) (W : Type w) (Z : Type z)
    (s10 : S1) (s20 : S2) (step1 : S1 → W → S1) (step2 : S2 → W → S2)
    (q1 : S1 → Z) (q2 : S2 → Z) (ws : DaoliKernelV2Export.canon_c_list W)
    (hDao : DaoEntry.conclusion
      (sigmaS1 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaS2 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaW S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaZ S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaStep1 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaStep2 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaQ1 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaQ2 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
      (sigmaWs S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)) :
    WenEntry.conclusion S1 S2 W Z step1 step2 q1 q2 ws :=
  let hS := syncedToDaoIff step1 step2 q1 q2 ws
  (andIff _ _).mpr
    ⟨fun hW =>
      Exists.rec
        (motive := fun _ => _)
        (fun zv ⟨h1, h2⟩ => DaoliKernelV2Export.Exists.intro Z _ zv
          ((andIff _ _).mpr
            ⟨(resetsOnToDaoIff step1 q1 ws zv).mpr h1,
             (resetsOnToDaoIff step2 q2 ws zv).mpr h2⟩))
        (hDao.mp (hS.mp hW)),
     fun hW =>
      hS.mpr (hDao.mpr
        (DaoliKernelV2Export.Exists.rec
          (motive := fun _ => _)
          (fun zv hPair =>
            let hp := (andIff _ _).mp hPair
            Exists.intro zv
              ⟨(resetsOnToDaoIff step1 q1 ws zv).mp hp.1,
               (resetsOnToDaoIff step2 q2 ws zv).mp hp.2⟩)
          hW))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, z} :=
  fun S1 S2 W Z s10 s20 step1 step2 q1 q2 ws =>
    conclusionGlue S1 S2 W Z s10 s20 step1 step2 q1 q2 ws
      (@Dao.Core.Communication.SerialStream.syncedIffJointReset
        (sigmaS1 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaS2 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaW S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaZ S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaS10 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaS20 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaStep1 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaStep2 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaQ1 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaQ2 S1 S2 W Z s10 s20 step1 step2 q1 q2 ws)
        (sigmaWs S1 S2 W Z s10 s20 step1 step2 q1 q2 ws))

theorem daoFromWen : DaoStatement.{u, v, w, z} :=
  fun {S₁ S₂ W Z} s₁₀ s₂₀ step₁ step₂ q₁ q₂ ws =>
    let hWen := (andIff _ _).mp
      (@DaoliKernelV2Export.canon_c_synced_iff_joint_reset
        S₁ S₂ W Z s₁₀ s₂₀ step₁ step₂ q₁ q₂ (listFromDao ws))
    let hS := syncedFromDaoIff step₁ step₂ q₁ q₂ ws
    ⟨fun hD =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ => _)
        (fun zv hPair =>
          let hp := (andIff _ _).mp hPair
          Exists.intro zv
            ⟨(resetsOnFromDaoIff step₁ q₁ ws zv).mp hp.1,
             (resetsOnFromDaoIff step₂ q₂ ws zv).mp hp.2⟩)
        (hWen.1 (hS.mpr hD)),
     fun hD =>
      hS.mp (hWen.2
        (Exists.rec
          (motive := fun _ => _)
          (fun zv ⟨h1, h2⟩ => DaoliKernelV2Export.Exists.intro Z _ zv
            ((andIff _ _).mpr
              ⟨(resetsOnFromDaoIff step₁ q₁ ws zv).mpr h1,
               (resetsOnFromDaoIff step₂ q₂ ws zv).mpr h2⟩))
          hD))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.canon_c_list, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.canon_c_foldl, ``List.foldl, ``foldlToDao),
  (``DaoliKernelV2Export.canon_c_resets_on, ``Dao.Core.Communication.SerialStream.ResetsOn, ``resetsOnToDaoIff),
  (``DaoliKernelV2Export.canon_c_synced, ``Dao.Core.Communication.SerialStream.Synced, ``syncedToDaoIff)]

def spec : Guard.Spec where
  id := "canon_c_synced_iff_joint_reset"
  wenZh := "齐同合位律"
  wenEn := "canon_c_synced_iff_joint_reset"
  wenUnit := "DAO-CANON-COMMUNICATION"
  wenFile := "wen/examples/general/canon/04_communication_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_c_synced_iff_joint_reset
  daoThm := ``Dao.Core.Communication.SerialStream.syncedIffJointReset
  daoFile := "formal/Dao/Core/Communication/SerialStream.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``listToDao, ``listFromDao,
    ``listRightInv, ``foldlFromDao, ``resetsOnFromDaoIff, ``syncedFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "per-cone List/foldl/ResetsOn/Synced bridges between Wen canon_c_synced_iff_joint_reset and Dao SerialStream.syncedIffJointReset (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S1" },
    { sort := "carrier", index := 1, name := "S2" },
    { sort := "carrier", index := 2, name := "W" },
    { sort := "carrier", index := 3, name := "Z" },
    { sort := "carrier", index := 4, name := "s10" },
    { sort := "carrier", index := 5, name := "s20" },
    { sort := "carrier", index := 6, name := "step1" },
    { sort := "carrier", index := 7, name := "step2" },
    { sort := "carrier", index := 8, name := "q1" },
    { sort := "carrier", index := 9, name := "q2" },
    { sort := "carrier", index := 10, name := "ws" },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S₁", glue := ``sigmaS1 },
    { sort := "carrier", index := 1, name := "S₂", glue := ``sigmaS2 },
    { sort := "carrier", index := 2, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 3, name := "Z", glue := ``sigmaZ },
    { sort := "carrier", index := 4, name := "s₁₀", glue := ``sigmaS10 },
    { sort := "carrier", index := 5, name := "s₂₀", glue := ``sigmaS20 },
    { sort := "carrier", index := 6, name := "step₁", glue := ``sigmaStep1 },
    { sort := "carrier", index := 7, name := "step₂", glue := ``sigmaStep2 },
    { sort := "carrier", index := 8, name := "q₁", glue := ``sigmaQ1 },
    { sort := "carrier", index := 9, name := "q₂", glue := ``sigmaQ2 },
    { sort := "carrier", index := 10, name := "ws", glue := ``sigmaWs },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonCommunication.SyncedIffJointResetBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end SyncedIffJointResetBridge

/-! ## 5. `词察全同律|canon_c_same_iff_all_word_obs_eq` ↔ `OperatorGenesis.sameIffAllWordObsEq` -/

namespace SameIffAllWordObsEqBridge

open WenCone.canon_c_same_iff_all_word_obs_eq

theorem eqIff {α : Sort u} (x y : α) : DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => DaoliKernelV2Export.Eq α x z)
     (DaoliKernelV2Export.Eq.refl α x) h⟩

theorem andIff (p q : Prop) : DaoliKernelV2Export.And p q ↔ (p ∧ q) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => p ∧ q) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And p q)
     (fun x y => DaoliKernelV2Export.And.intro p q x y) h⟩

def listToDao {α : Type u} : DaoliKernelV2Export.canon_c_list α → List α
  | .canon_c_nil _ => []
  | .canon_c_cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_c_list α
  | [] => .canon_c_nil α
  | hd :: tl => .canon_c_cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.canon_c_list α,
    listFromDao (listToDao l) = l
  | .canon_c_nil _ => Eq.refl _
  | .canon_c_cons _ hd tl => eqCongrArg (DaoliKernelV2Export.canon_c_list.canon_c_cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α,
    listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

theorem foldlToDao {S : Type u} {A : Type v} (step : S → A → S) :
    ∀ (ws : DaoliKernelV2Export.canon_c_list A) (st : S),
      DaoliKernelV2Export.canon_c_foldl S A step st ws = (listToDao ws).foldl step st
  | .canon_c_nil _, _ => Eq.refl _
  | .canon_c_cons _ a rest, st => foldlToDao step rest (step st a)

theorem foldlFromDao {S : Type u} {A : Type v} (step : S → A → S) :
    ∀ (ws : List A) (st : S),
      DaoliKernelV2Export.canon_c_foldl S A step st (listFromDao ws) = ws.foldl step st
  | [], _ => Eq.refl _
  | a :: rest, st => foldlFromDao step rest (step st a)

theorem wordObsToDao {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (ws : DaoliKernelV2Export.canon_c_list A) (st : S) :
    DaoliKernelV2Export.canon_c_word_obs S A O step obs ws st =
      Dao.Core.Communication.OperatorGenesis.wordObs step obs (listToDao ws) st :=
  eqCongrArg obs (foldlToDao step ws st)

theorem wordObsFromDao {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (ws : List A) (st : S) :
    DaoliKernelV2Export.canon_c_word_obs S A O step obs (listFromDao ws) st =
      Dao.Core.Communication.OperatorGenesis.wordObs step obs ws st :=
  eqCongrArg obs (foldlFromDao step ws st)

theorem sameIff {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (s1 s2 : S) :
    DaoliKernelV2Export.canon_c_cont_same S A O step
        (DaoliKernelV2Export.canon_c_obs_ask S O obs) s1 s2 ↔
      Dao.Core.Kernel.Continuation.Same step
        (Dao.Core.Communication.OperatorGenesis.obsAsk obs) s1 s2 :=
  ⟨fun h ⟨ws, ov⟩ =>
    let hp := (andIff _ _).mp (h (listFromDao ws) ov)
    ⟨fun h1 => (eqIff _ _).mp (hp.1 ((eqIff _ _).mpr (eqTrans (wordObsFromDao step obs ws s1) h1)))
       |> fun h2 => eqTrans (eqSymm (wordObsFromDao step obs ws s2)) h2,
     fun h2 => (eqIff _ _).mp (hp.2 ((eqIff _ _).mpr (eqTrans (wordObsFromDao step obs ws s2) h2)))
       |> fun h1 => eqTrans (eqSymm (wordObsFromDao step obs ws s1)) h1⟩,
   fun h ws ov =>
    let hp := h (listToDao ws, ov)
    (andIff _ _).mpr
      ⟨fun h1 => (eqIff _ _).mpr
        (eqTrans (wordObsToDao step obs ws s2)
          (hp.mp (eqTrans (eqSymm (wordObsToDao step obs ws s1)) ((eqIff _ _).mp h1)))),
       fun h2 => (eqIff _ _).mpr
        (eqTrans (wordObsToDao step obs ws s1)
          (hp.mpr (eqTrans (eqSymm (wordObsToDao step obs ws s2)) ((eqIff _ _).mp h2))))⟩⟩

theorem allWordObsIff {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (s1 s2 : S) :
    (∀ ws : DaoliKernelV2Export.canon_c_list A,
      DaoliKernelV2Export.Eq O
        (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s1)
        (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s2)) ↔
    (∀ ws : List A,
      Dao.Core.Communication.OperatorGenesis.wordObs step obs ws s1 =
        Dao.Core.Communication.OperatorGenesis.wordObs step obs ws s2) :=
  ⟨fun h ws =>
    eqTrans (eqSymm (wordObsFromDao step obs ws s1))
      (eqTrans ((eqIff _ _).mp (h (listFromDao ws)))
        (wordObsFromDao step obs ws s2)),
   fun h ws =>
    (eqIff _ _).mpr
      (eqTrans (wordObsToDao step obs ws s1)
        (eqTrans (h (listToDao ws))
          (eqSymm (wordObsToDao step obs ws s2))))⟩

namespace WenEntry

def conclusion (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (s1 s2 : S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_c_cont_same S A O step
        (DaoliKernelV2Export.canon_c_obs_ask S O obs) s1 s2 →
      ∀ ws : DaoliKernelV2Export.canon_c_list A,
        DaoliKernelV2Export.Eq O
          (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s1)
          (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s2))
    ((∀ ws : DaoliKernelV2Export.canon_c_list A,
        DaoliKernelV2Export.Eq O
          (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s1)
          (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s2)) →
      DaoliKernelV2Export.canon_c_cont_same S A O step
        (DaoliKernelV2Export.canon_c_obs_ask S O obs) s1 s2)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (A : Type w2) (O : Type w3)
    (step : S → A → S) (obs : S → O) (s1 s2 : S),
    WenEntry.conclusion S A O step obs s1 s2

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.canon_c_same_iff_all_word_obs_eq

namespace DaoEntry

def conclusion (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (s₁ s₂ : S) : Prop :=
  Dao.Core.Kernel.Continuation.Same step
      (Dao.Core.Communication.OperatorGenesis.obsAsk obs) s₁ s₂ ↔
    ∀ w : List A,
      Dao.Core.Communication.OperatorGenesis.wordObs step obs w s₁ =
        Dao.Core.Communication.OperatorGenesis.wordObs step obs w s₂

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {S : Type w1} {A : Type w2} {O : Type w3}
    (step : S → A → S) (obs : S → O) (s₁ s₂ : S),
    DaoEntry.conclusion S A O step obs s₁ s₂

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Communication.OperatorGenesis.sameIffAllWordObsEq

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (A : Type v) (O : Type w) (step : S → A → S) (obs : S → O) (s1 s2 : S) : Type u := S
def sigmaA (S : Type u) (A : Type v) (O : Type w) (step : S → A → S) (obs : S → O) (s1 s2 : S) : Type v := A
def sigmaO (S : Type u) (A : Type v) (O : Type w) (step : S → A → S) (obs : S → O) (s1 s2 : S) : Type w := O
def sigmaStep (S : Type u) (A : Type v) (O : Type w) (step : S → A → S) (obs : S → O) (s1 s2 : S) : S → A → S := step
def sigmaObs (S : Type u) (A : Type v) (O : Type w) (step : S → A → S) (obs : S → O) (s1 s2 : S) : S → O := obs
def sigmaS1 (S : Type u) (A : Type v) (O : Type w) (step : S → A → S) (obs : S → O) (s1 s2 : S) : S := s1
def sigmaS2 (S : Type u) (A : Type v) (O : Type w) (step : S → A → S) (obs : S → O) (s1 s2 : S) : S := s2

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (s1 s2 : S)
    (hDao : DaoEntry.conclusion
      (sigmaS S A O step obs s1 s2) (sigmaA S A O step obs s1 s2)
      (sigmaO S A O step obs s1 s2) (sigmaStep S A O step obs s1 s2)
      (sigmaObs S A O step obs s1 s2) (sigmaS1 S A O step obs s1 s2)
      (sigmaS2 S A O step obs s1 s2)) :
    WenEntry.conclusion S A O step obs s1 s2 :=
  let hS := sameIff step obs s1 s2
  let hA := allWordObsIff step obs s1 s2
  (andIff _ _).mpr
    ⟨fun hW => hA.mpr (hDao.mp (hS.mp hW)),
     fun hW => hS.mpr (hDao.mpr (hA.mp hW))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O step obs s1 s2 =>
    conclusionGlue S A O step obs s1 s2
      (@Dao.Core.Communication.OperatorGenesis.sameIffAllWordObsEq
        (sigmaS S A O step obs s1 s2) (sigmaA S A O step obs s1 s2)
        (sigmaO S A O step obs s1 s2) (sigmaStep S A O step obs s1 s2)
        (sigmaObs S A O step obs s1 s2) (sigmaS1 S A O step obs s1 s2)
        (sigmaS2 S A O step obs s1 s2))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S A O} step obs s₁ s₂ =>
    let hWen := (andIff _ _).mp
      (@DaoliKernelV2Export.canon_c_same_iff_all_word_obs_eq S A O step obs s₁ s₂)
    let hS := sameIff step obs s₁ s₂
    let hA := allWordObsIff step obs s₁ s₂
    ⟨fun hD => hA.mp (hWen.1 (hS.mpr hD)),
     fun hD => hS.mp (hWen.2 (hA.mpr hD))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.canon_c_list, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.canon_c_foldl, ``List.foldl, ``foldlToDao),
  (``DaoliKernelV2Export.canon_c_word_obs, ``Dao.Core.Communication.OperatorGenesis.wordObs, ``wordObsToDao),
  (``DaoliKernelV2Export.canon_c_cont_same, ``Dao.Core.Kernel.Continuation.Same, ``sameIff)]

def spec : Guard.Spec where
  id := "canon_c_same_iff_all_word_obs_eq"
  wenZh := "词察全同律"
  wenEn := "canon_c_same_iff_all_word_obs_eq"
  wenUnit := "DAO-CANON-COMMUNICATION"
  wenFile := "wen/examples/general/canon/04_communication_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_c_same_iff_all_word_obs_eq
  daoThm := ``Dao.Core.Communication.OperatorGenesis.sameIffAllWordObsEq
  daoFile := "formal/Dao/Core/Communication/OperatorGenesis.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``listToDao, ``listFromDao,
    ``listRightInv, ``foldlFromDao, ``wordObsFromDao, ``allWordObsIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "per-cone List/foldl/wordObs/Continuation.Same bridges between Wen canon_c_same_iff_all_word_obs_eq and Dao OperatorGenesis.sameIffAllWordObsEq (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "step" },
    { sort := "carrier", index := 4, name := "obs" },
    { sort := "carrier", index := 5, name := "s1" },
    { sort := "carrier", index := 6, name := "s2" },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 2, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 3, name := "step", glue := ``sigmaStep },
    { sort := "carrier", index := 4, name := "obs", glue := ``sigmaObs },
    { sort := "carrier", index := 5, name := "s₁", glue := ``sigmaS1 },
    { sort := "carrier", index := 6, name := "s₂", glue := ``sigmaS2 },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonCommunication.SameIffAllWordObsEqBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end SameIffAllWordObsEqBridge

/-! ## 6. `异词造探律|canon_c_probe_of_distinguishing_word` ↔ `OperatorGenesis.probeOfDistinguishingWord` -/

namespace ProbeOfDistinguishingWordBridge

open WenCone.canon_c_probe_of_distinguishing_word

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem eqIff {α : Sort u} (x y : α) : DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => DaoliKernelV2Export.Eq α x z)
     (DaoliKernelV2Export.Eq.refl α x) h⟩

theorem andIff (p q : Prop) : DaoliKernelV2Export.And p q ↔ (p ∧ q) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => p ∧ q) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And p q)
     (fun x y => DaoliKernelV2Export.And.intro p q x y) h⟩

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ bv : DaoliKernelV2Export.Bool, boolFromDao (boolToDao bv) = bv
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ bv : Bool, boolToDao (boolFromDao bv) = bv
  | true => Eq.refl true
  | false => Eq.refl false

def listToDao {α : Type u} : DaoliKernelV2Export.canon_c_list α → List α
  | .canon_c_nil _ => []
  | .canon_c_cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_c_list α
  | [] => .canon_c_nil α
  | hd :: tl => .canon_c_cons α hd (listFromDao tl)

theorem foldlToDao {S : Type u} {A : Type v} (step : S → A → S) :
    ∀ (ws : DaoliKernelV2Export.canon_c_list A) (st : S),
      DaoliKernelV2Export.canon_c_foldl S A step st ws = (listToDao ws).foldl step st
  | .canon_c_nil _, _ => Eq.refl _
  | .canon_c_cons _ a rest, st => foldlToDao step rest (step st a)

theorem foldlFromDao {S : Type u} {A : Type v} (step : S → A → S) :
    ∀ (ws : List A) (st : S),
      DaoliKernelV2Export.canon_c_foldl S A step st (listFromDao ws) = ws.foldl step st
  | [], _ => Eq.refl _
  | a :: rest, st => foldlFromDao step rest (step st a)

theorem wordObsToDao {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (ws : DaoliKernelV2Export.canon_c_list A) (st : S) :
    DaoliKernelV2Export.canon_c_word_obs S A O step obs ws st =
      Dao.Core.Communication.OperatorGenesis.wordObs step obs (listToDao ws) st :=
  eqCongrArg obs (foldlToDao step ws st)

theorem wordObsFromDao {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (ws : List A) (st : S) :
    DaoliKernelV2Export.canon_c_word_obs S A O step obs (listFromDao ws) st =
      Dao.Core.Communication.OperatorGenesis.wordObs step obs ws st :=
  eqCongrArg obs (foldlFromDao step ws st)

theorem sameIff {S : Type u} {A : Type v} {O : Type w}
    (step : S → A → S) (obs : S → O) (s1 s2 : S) :
    DaoliKernelV2Export.canon_c_cont_same S A O step
        (DaoliKernelV2Export.canon_c_obs_ask S O obs) s1 s2 ↔
      Dao.Core.Kernel.Continuation.Same step
        (Dao.Core.Communication.OperatorGenesis.obsAsk obs) s1 s2 :=
  ⟨fun h ⟨ws, ov⟩ =>
    let hp := (andIff _ _).mp (h (listFromDao ws) ov)
    ⟨fun h1 => eqTrans (eqSymm (wordObsFromDao step obs ws s2))
        ((eqIff _ _).mp (hp.1 ((eqIff _ _).mpr (eqTrans (wordObsFromDao step obs ws s1) h1)))),
     fun h2 => eqTrans (eqSymm (wordObsFromDao step obs ws s1))
        ((eqIff _ _).mp (hp.2 ((eqIff _ _).mpr (eqTrans (wordObsFromDao step obs ws s2) h2))))⟩,
   fun h ws ov =>
    let hp := h (listToDao ws, ov)
    (andIff _ _).mpr
      ⟨fun h1 => (eqIff _ _).mpr
        (eqTrans (wordObsToDao step obs ws s2)
          (hp.mp (eqTrans (eqSymm (wordObsToDao step obs ws s1)) ((eqIff _ _).mp h1)))),
       fun h2 => (eqIff _ _).mpr
        (eqTrans (wordObsToDao step obs ws s1)
          (hp.mpr (eqTrans (eqSymm (wordObsToDao step obs ws s2)) ((eqIff _ _).mp h2))))⟩⟩

namespace WenEntry

def hEqO (O : Type w) (eqO : O → O → DaoliKernelV2Export.Bool) : Prop :=
  ∀ x y : O, DaoliKernelV2Export.And
    (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (eqO x y) .true →
      DaoliKernelV2Export.Eq O x y)
    (DaoliKernelV2Export.Eq O x y →
      DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (eqO x y) .true)

def hNe (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (s1 s2 : S)
    (ws : DaoliKernelV2Export.canon_c_list A) : Prop :=
  DaoliKernelV2Export.Not
    (DaoliKernelV2Export.Eq O
      (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s1)
      (DaoliKernelV2Export.canon_c_word_obs S A O step obs ws s2))

def conclusion (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (s1 s2 : S)
    (ws : DaoliKernelV2Export.canon_c_list A) : Prop :=
  DaoliKernelV2Export.Exists (O → DaoliKernelV2Export.Bool) fun rd =>
    DaoliKernelV2Export.And
      (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool
        (DaoliKernelV2Export.canon_c_word_probe S A O step obs ws rd s1) .true)
      (DaoliKernelV2Export.And
        (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool
          (DaoliKernelV2Export.canon_c_word_probe S A O step obs ws rd s2) .false)
        (DaoliKernelV2Export.Not
          (DaoliKernelV2Export.canon_c_cont_same S A O step
            (DaoliKernelV2Export.canon_c_obs_ask S O obs) s1 s2)))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (A : Type w2) (O : Type w3)
    (step : S → A → S) (obs : S → O)
    (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO)
    (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws),
    WenEntry.conclusion S A O step obs s1 s2 ws

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.canon_c_probe_of_distinguishing_word

namespace DaoEntry

def hEqO (O : Type w) (eqO : O → O → Bool) : Prop :=
  ∀ x y : O, eqO x y = true ↔ x = y

def hNe (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (s₁ s₂ : S) (w : List A) : Prop :=
  Dao.Core.Communication.OperatorGenesis.wordObs step obs w s₁ ≠
    Dao.Core.Communication.OperatorGenesis.wordObs step obs w s₂

def conclusion (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (s₁ s₂ : S) (w : List A) : Prop :=
  ∃ p : O → Bool,
    Dao.Core.Communication.OperatorGenesis.wordProbe step obs w p s₁ = true ∧
    Dao.Core.Communication.OperatorGenesis.wordProbe step obs w p s₂ = false ∧
    ¬ Dao.Core.Kernel.Continuation.Same step
        (Dao.Core.Communication.OperatorGenesis.obsAsk obs) s₁ s₂

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {S : Type w1} {A : Type w2} {O : Type w3}
    (step : S → A → S) (obs : S → O) (eqO : O → O → Bool)
    (hEqO : DaoEntry.hEqO O eqO)
    {s₁ s₂ : S} {w : List A}
    (hNe : DaoEntry.hNe S A O step obs s₁ s₂ w),
    DaoEntry.conclusion S A O step obs s₁ s₂ w

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Communication.OperatorGenesis.probeOfDistinguishingWord

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : Type u := S
def sigmaA (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : Type v := A
def sigmaO (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : Type w := O
def sigmaStep (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : S → A → S := step
def sigmaObs (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : S → O := obs
def sigmaEqO (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : O → O → Bool :=
  fun x y => boolToDao (eqO x y)
def sigmaS1 (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : S := s1
def sigmaS2 (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : S := s2
def sigmaW (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) : List A := listToDao ws

theorem hEqOGlue (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) :
    DaoEntry.hEqO
      (sigmaO S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaEqO S A O step obs eqO hEqO s1 s2 ws hNe) :=
  fun x y =>
    let hp := (andIff _ _).mp (hEqO x y)
    ⟨fun h =>
      let hw : eqO x y = .true := eqTrans (eqSymm (boolLeftInv (eqO x y))) (eqCongrArg boolFromDao h)
      (eqIff x y).mp (hp.1 ((eqIff _ _).mpr hw)),
     fun h =>
      eqCongrArg boolToDao ((eqIff _ _).mp (hp.2 ((eqIff x y).mpr h)))⟩

theorem hNeGlue (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws) :
    DaoEntry.hNe
      (sigmaS S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaA S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaO S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaStep S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaObs S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaS1 S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaS2 S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaW S A O step obs eqO hEqO s1 s2 ws hNe) :=
  fun he =>
    falseIff.mp (hNe ((eqIff _ _).mpr
      (eqTrans (wordObsToDao step obs ws s1)
        (eqTrans he (eqSymm (wordObsToDao step obs ws s2))))))

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w)
    (step : S → A → S) (obs : S → O) (eqO : O → O → DaoliKernelV2Export.Bool)
    (hEqO : WenEntry.hEqO O eqO) (s1 s2 : S) (ws : DaoliKernelV2Export.canon_c_list A)
    (hNe : WenEntry.hNe S A O step obs s1 s2 ws)
    (hDao : DaoEntry.conclusion
      (sigmaS S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaA S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaO S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaStep S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaObs S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaS1 S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaS2 S A O step obs eqO hEqO s1 s2 ws hNe)
      (sigmaW S A O step obs eqO hEqO s1 s2 ws hNe)) :
    WenEntry.conclusion S A O step obs s1 s2 ws :=
  Exists.rec
    (motive := fun _ => WenEntry.conclusion S A O step obs s1 s2 ws)
    (fun p ⟨h1, h2, hNotSame⟩ =>
      let rd := fun ov => boolFromDao (p ov)
      DaoliKernelV2Export.Exists.intro _ _ rd
        ((andIff _ _).mpr
          ⟨(eqIff _ _).mpr
            (eqCongrArg boolFromDao (eqTrans (eqCongrArg p (wordObsToDao step obs ws s1)) h1)),
           (andIff _ _).mpr
             ⟨(eqIff _ _).mpr
               (eqCongrArg boolFromDao (eqTrans (eqCongrArg p (wordObsToDao step obs ws s2)) h2)),
              fun hSame => falseIff.mpr (hNotSame ((sameIff step obs s1 s2).mp hSame))⟩⟩))
    hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O step obs eqO hEqO s1 s2 ws hNe =>
    conclusionGlue S A O step obs eqO hEqO s1 s2 ws hNe
      (@Dao.Core.Communication.OperatorGenesis.probeOfDistinguishingWord
        (sigmaS S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaA S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaO S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaStep S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaObs S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaEqO S A O step obs eqO hEqO s1 s2 ws hNe)
        (hEqOGlue S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaS1 S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaS2 S A O step obs eqO hEqO s1 s2 ws hNe)
        (sigmaW S A O step obs eqO hEqO s1 s2 ws hNe)
        (hNeGlue S A O step obs eqO hEqO s1 s2 ws hNe))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S A O} step obs eqO hEqO {s₁ s₂ w} hNe =>
    let eqOW := fun x y => boolFromDao (eqO x y)
    let hEqOW : WenEntry.hEqO O eqOW := fun x y =>
      (andIff _ _).mpr
        ⟨fun h =>
          let hd : eqO x y = true :=
            eqTrans (eqSymm (boolRightInv (eqO x y))) (eqCongrArg boolToDao ((eqIff _ _).mp h))
          (eqIff x y).mpr ((hEqO x y).mp hd),
         fun h =>
          (eqIff _ _).mpr (eqCongrArg boolFromDao ((hEqO x y).mpr ((eqIff x y).mp h)))⟩
    let hNeW : WenEntry.hNe S A O step obs s₁ s₂ (listFromDao w) := fun he =>
      falseIff.mpr (hNe (eqTrans (eqSymm (wordObsFromDao step obs w s₁))
        (eqTrans ((eqIff _ _).mp he) (wordObsFromDao step obs w s₂))))
    let hWen := @DaoliKernelV2Export.canon_c_probe_of_distinguishing_word
      S A O step obs eqOW hEqOW s₁ s₂ (listFromDao w) hNeW
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => DaoEntry.conclusion S A O step obs s₁ s₂ w)
      (fun rd hTri =>
        DaoliKernelV2Export.And.rec
          (motive := fun _ => DaoEntry.conclusion S A O step obs s₁ s₂ w)
          (fun h1 hTail =>
            DaoliKernelV2Export.And.rec
              (motive := fun _ => DaoEntry.conclusion S A O step obs s₁ s₂ w)
              (fun h2 hNotSame =>
                let p := fun ov => boolToDao (rd ov)
                Exists.intro p
                  ⟨eqTrans (eqCongrArg p (eqSymm (wordObsFromDao step obs w s₁)))
                     (eqCongrArg boolToDao ((eqIff _ _).mp h1)),
                   eqTrans (eqCongrArg p (eqSymm (wordObsFromDao step obs w s₂)))
                     (eqCongrArg boolToDao ((eqIff _ _).mp h2)),
                   fun hSame => falseIff.mp (hNotSame ((sameIff step obs s₁ s₂).mpr hSame))⟩)
              hTail)
          hTri)
      hWen

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.canon_c_word_obs, ``Dao.Core.Communication.OperatorGenesis.wordObs, ``wordObsToDao),
  (``DaoliKernelV2Export.canon_c_cont_same, ``Dao.Core.Kernel.Continuation.Same, ``sameIff)]

def spec : Guard.Spec where
  id := "canon_c_probe_of_distinguishing_word"
  wenZh := "异词造探律"
  wenEn := "canon_c_probe_of_distinguishing_word"
  wenUnit := "DAO-CANON-COMMUNICATION"
  wenFile := "wen/examples/general/canon/04_communication_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_c_probe_of_distinguishing_word
  daoThm := ``Dao.Core.Communication.OperatorGenesis.probeOfDistinguishingWord
  daoFile := "formal/Dao/Core/Communication/OperatorGenesis.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``boolToDao, ``boolFromDao, ``boolRightInv,
    ``listToDao, ``listFromDao, ``foldlToDao, ``foldlFromDao, ``wordObsFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "per-cone Bool/List/foldl/wordObs/Continuation.Same bridges between Wen canon_c_probe_of_distinguishing_word and Dao OperatorGenesis.probeOfDistinguishingWord (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "step" },
    { sort := "carrier", index := 4, name := "obs" },
    { sort := "carrier", index := 5, name := "eqO" },
    { sort := "premise", index := 6, name := "hEqO", entry := ``WenEntry.hEqO },
    { sort := "carrier", index := 7, name := "s1" },
    { sort := "carrier", index := 8, name := "s2" },
    { sort := "carrier", index := 9, name := "ws" },
    { sort := "premise", index := 10, name := "hNe", entry := ``WenEntry.hNe },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 2, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 3, name := "step", glue := ``sigmaStep },
    { sort := "carrier", index := 4, name := "obs", glue := ``sigmaObs },
    { sort := "carrier", index := 5, name := "eqO", glue := ``sigmaEqO },
    { sort := "premise", index := 6, name := "hEqO", entry := ``DaoEntry.hEqO, glue := ``hEqOGlue },
    { sort := "carrier", index := 7, name := "s₁", glue := ``sigmaS1 },
    { sort := "carrier", index := 8, name := "s₂", glue := ``sigmaS2 },
    { sort := "carrier", index := 9, name := "w", glue := ``sigmaW },
    { sort := "premise", index := 10, name := "hNe", entry := ``DaoEntry.hNe, glue := ``hNeGlue },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonCommunication.ProbeOfDistinguishingWordBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hEqOGlue
#print axioms hNeGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ProbeOfDistinguishingWordBridge

/-! ## 7. `适同合位律|canon_c_adaptive_sync_iff_joint_reset` ↔ `AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset` -/

namespace AdaptiveSyncIffJointResetBridge

open WenCone.canon_c_adaptive_sync_iff_joint_reset

theorem eqIff {α : Sort u} (x y : α) : DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => DaoliKernelV2Export.Eq α x z)
     (DaoliKernelV2Export.Eq.refl α x) h⟩

theorem andIff (p q : Prop) : DaoliKernelV2Export.And p q ↔ (p ∧ q) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => p ∧ q) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And p q)
     (fun x y => DaoliKernelV2Export.And.intro p q x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def listToDao {α : Type u} : DaoliKernelV2Export.canon_c_list α → List α
  | .canon_c_nil _ => []
  | .canon_c_cons _ hd tl => hd :: listToDao tl

def listFromDao {α : Type u} : List α → DaoliKernelV2Export.canon_c_list α
  | [] => .canon_c_nil α
  | hd :: tl => .canon_c_cons α hd (listFromDao tl)

theorem listLeftInv {α : Type u} : ∀ l : DaoliKernelV2Export.canon_c_list α,
    listFromDao (listToDao l) = l
  | .canon_c_nil _ => Eq.refl _
  | .canon_c_cons _ hd tl => eqCongrArg (DaoliKernelV2Export.canon_c_list.canon_c_cons α hd) (listLeftInv tl)

theorem listRightInv {α : Type u} : ∀ l : List α,
    listToDao (listFromDao l) = l
  | [] => Eq.refl []
  | hd :: tl => eqCongrArg (List.cons hd) (listRightInv tl)

def treeToDao {W : Type w} {O : Type x} :
    DaoliKernelV2Export.canon_c_dialogue_tree W O →
      Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O
  | .canon_c_dt_leaf _ _ => .leaf
  | .canon_c_dt_send _ _ tok nxt => .send tok (fun ov => treeToDao (nxt ov))

def treeFromDao {W : Type w} {O : Type x} :
    Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O →
      DaoliKernelV2Export.canon_c_dialogue_tree W O
  | .leaf => .canon_c_dt_leaf W O
  | .send tok nxt => .canon_c_dt_send W O tok (fun ov => treeFromDao (nxt ov))

def chToDao {S : Type u} {W : Type w} {O : Type x}
    (ch : DaoliKernelV2Export.canon_c_peer_channel S W O) :
    Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O where
  move := { step := DaoliKernelV2Export.canon_c_ch_move S W O ch }
  report := DaoliKernelV2Export.canon_c_ch_report S W O ch

def chFromDao {S : Type u} {W : Type w} {O : Type x}
    (ch : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O) :
    DaoliKernelV2Export.canon_c_peer_channel S W O :=
  DaoliKernelV2Export.Prod.mk _ _ ch.move.step ch.report

theorem allBranchesToDaoIff {S : Type u} {W : Type w} {O : Type x}
    (ch : DaoliKernelV2Export.canon_c_peer_channel S W O) (grd : S → Prop) :
    ∀ (tr : DaoliKernelV2Export.canon_c_dialogue_tree W O) (st : S),
      DaoliKernelV2Export.canon_c_all_branches_safe S W O ch grd tr st ↔
        Dao.Core.Communication.AdaptiveSerialSync.AllBranchesSafeAndEnabled
          (chToDao ch) grd st (treeToDao tr)
  | .canon_c_dt_leaf _ _, _ => iffRefl _
  | .canon_c_dt_send _ _ _tok nxt, _st =>
    ⟨fun h =>
      let h1 := (andIff _ _).mp h
      let h2 := (andIff _ _).mp h1.2
      ⟨h1.1,
       (existsIff _).mp h2.1,
       fun mid hMv =>
         let h3 := (andIff _ _).mp (h2.2 mid hMv)
         ⟨(existsIff _).mp h3.1,
          fun ov hRp => (allBranchesToDaoIff ch grd (nxt ov) mid).mp (h3.2 ov hRp)⟩⟩,
     fun ⟨hG, hEn, hNext⟩ =>
      (andIff _ _).mpr
        ⟨hG,
         (andIff _ _).mpr
           ⟨(existsIff _).mpr hEn,
            fun mid hMv =>
              let ⟨hExO, hCont⟩ := hNext mid hMv
              (andIff _ _).mpr
                ⟨(existsIff _).mpr hExO,
                 fun ov hRp => (allBranchesToDaoIff ch grd (nxt ov) mid).mpr (hCont ov hRp)⟩⟩⟩⟩

theorem allBranchesFromDaoIff {S : Type u} {W : Type w} {O : Type x}
    (ch : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O) (grd : S → Prop) :
    ∀ (tr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O) (st : S),
      DaoliKernelV2Export.canon_c_all_branches_safe S W O (chFromDao ch) grd (treeFromDao tr) st ↔
        Dao.Core.Communication.AdaptiveSerialSync.AllBranchesSafeAndEnabled ch grd st tr
  | .leaf, _ => iffRefl _
  | .send _tok nxt, _st =>
    ⟨fun h =>
      let h1 := (andIff _ _).mp h
      let h2 := (andIff _ _).mp h1.2
      ⟨h1.1,
       (existsIff _).mp h2.1,
       fun mid hMv =>
         let h3 := (andIff _ _).mp (h2.2 mid hMv)
         ⟨(existsIff _).mp h3.1,
          fun ov hRp => (allBranchesFromDaoIff ch grd (nxt ov) mid).mp (h3.2 ov hRp)⟩⟩,
     fun ⟨hG, hEn, hNext⟩ =>
      (andIff _ _).mpr
        ⟨hG,
         (andIff _ _).mpr
           ⟨(existsIff _).mpr hEn,
            fun mid hMv =>
              let ⟨hExO, hCont⟩ := hNext mid hMv
              (andIff _ _).mpr
                ⟨(existsIff _).mpr hExO,
                 fun ov hRp => (allBranchesFromDaoIff ch grd (nxt ov) mid).mpr (hCont ov hRp)⟩⟩⟩⟩

theorem wenTraceToDao {S : Type u} {W : Type w} {O : Type x}
    {ch : DaoliKernelV2Export.canon_c_peer_channel S W O}
    {st : S} {tr : DaoliKernelV2Export.canon_c_dialogue_tree W O}
    {os : DaoliKernelV2Export.canon_c_list O} {fin : S}
    (hTr : DaoliKernelV2Export.canon_c_dialogue_trace S W O ch st tr os fin) :
    Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace
      (chToDao ch) st (treeToDao tr) (listToDao os) fin :=
  DaoliKernelV2Export.canon_c_dialogue_trace.rec
    (motive := fun s0 tr0 os0 f0 _ =>
      Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace
        (chToDao ch) s0 (treeToDao tr0) (listToDao os0) f0)
    (fun s0 => .leaf s0)
    (fun _s0 _m0 _f0 _tok _nxt _ov _os hMv hRp _hRest ih =>
      .send hMv hRp ih)
    hTr

theorem daoTraceToWen {S : Type u} {W : Type w} {O : Type x}
    {ch : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O}
    {st : S} {tr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O}
    {os : List O} {fin : S}
    (hTr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch st tr os fin) :
    DaoliKernelV2Export.canon_c_dialogue_trace S W O (chFromDao ch) st
      (treeFromDao tr) (listFromDao os) fin :=
  Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace.rec
    (motive := fun s0 tr0 os0 f0 _ =>
      DaoliKernelV2Export.canon_c_dialogue_trace S W O (chFromDao ch) s0
        (treeFromDao tr0) (listFromDao os0) f0)
    (fun s0 => .canon_c_dtr_leaf S W O (chFromDao ch) s0)
    (fun hMv hRp _hRest ih =>
      .canon_c_dtr_send S W O (chFromDao ch) _ _ _ _ _ _ _ hMv hRp ih)
    hTr

theorem daoTraceLeafInv {S : Type u} {W : Type w} {O : Type x}
    {ch : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O}
    {st fin : S} {os : List O}
    (hTr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch st .leaf os fin) :
    os = [] ∧ st = fin :=
  let isLeaf : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O → Prop :=
    fun | .leaf => True | .send _ _ => False
  Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace.rec
    (motive := fun s0 tr0 os0 f0 _ =>
      ∀ (_ht : tr0 = Dao.Core.Communication.AdaptiveSerialSync.DialogueTree.leaf),
        os0 = [] ∧ s0 = f0)
    (fun _s0 _ => ⟨Eq.refl [], Eq.refl _⟩)
    (fun _hMv _hRp _hRest _ih ht =>
      False.rec _ (eqSubst (p := isLeaf) (eqSymm ht) True.intro))
    hTr (Eq.refl Dao.Core.Communication.AdaptiveSerialSync.DialogueTree.leaf)

theorem daoTraceSendInv {S : Type u} {W : Type w} {O : Type x}
    {ch : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O}
    {st fin : S} {tok : W}
    {nxt : O → Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O} {os : List O}
    (hTr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch st (.send tok nxt) os fin) :
    ∃ ov os' mid, os = ov :: os' ∧ ch.move.step st tok mid ∧ ch.report st tok mid ov ∧
      Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch mid (nxt ov) os' fin :=
  let pred (s0 : S) (tr0 : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O)
      (os0 : List O) (f0 : S) : Prop :=
    Dao.Core.Communication.AdaptiveSerialSync.DialogueTree.rec
      (motive := fun _ => Prop)
      True
      (fun w n _ =>
        ∃ ov os' mid, os0 = ov :: os' ∧ ch.move.step s0 w mid ∧ ch.report s0 w mid ov ∧
          Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch mid (n ov) os' f0)
      tr0
  Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace.rec
    (motive := fun s0 tr0 os0 f0 _ => pred s0 tr0 os0 f0)
    (fun _ => True.intro)
    (fun hMv hRp hRest _ih =>
      Exists.intro _ (Exists.intro _ (Exists.intro _ ⟨Eq.refl _, hMv, hRp, hRest⟩)))
    hTr

theorem wenTraceLeafInv {S : Type u} {W : Type w} {O : Type x}
    {ch : DaoliKernelV2Export.canon_c_peer_channel S W O}
    {st fin : S} {os : DaoliKernelV2Export.canon_c_list O}
    (hTr : DaoliKernelV2Export.canon_c_dialogue_trace S W O ch st
      (.canon_c_dt_leaf W O) os fin) :
    os = .canon_c_nil O ∧ st = fin :=
  let pred (s0 : S) (tr0 : DaoliKernelV2Export.canon_c_dialogue_tree W O)
      (os0 : DaoliKernelV2Export.canon_c_list O) (f0 : S) : Prop :=
    DaoliKernelV2Export.canon_c_dialogue_tree.rec
      (motive := fun _ => Prop)
      (os0 = .canon_c_nil O ∧ s0 = f0)
      (fun _ _ _ => True)
      tr0
  DaoliKernelV2Export.canon_c_dialogue_trace.rec
    (motive := fun s0 tr0 os0 f0 _ => pred s0 tr0 os0 f0)
    (fun _ => ⟨Eq.refl _, Eq.refl _⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    hTr

theorem wenTraceSendInv {S : Type u} {W : Type w} {O : Type x}
    {ch : DaoliKernelV2Export.canon_c_peer_channel S W O}
    {st fin : S} {tok : W}
    {nxt : O → DaoliKernelV2Export.canon_c_dialogue_tree W O}
    {os : DaoliKernelV2Export.canon_c_list O}
    (hTr : DaoliKernelV2Export.canon_c_dialogue_trace S W O ch st
      (.canon_c_dt_send W O tok nxt) os fin) :
    ∃ ov os' mid, os = .canon_c_cons O ov os' ∧
      DaoliKernelV2Export.canon_c_ch_move S W O ch st tok mid ∧
      DaoliKernelV2Export.canon_c_ch_report S W O ch st tok mid ov ∧
      DaoliKernelV2Export.canon_c_dialogue_trace S W O ch mid (nxt ov) os' fin :=
  let pred (s0 : S) (tr0 : DaoliKernelV2Export.canon_c_dialogue_tree W O)
      (os0 : DaoliKernelV2Export.canon_c_list O) (f0 : S) : Prop :=
    DaoliKernelV2Export.canon_c_dialogue_tree.rec
      (motive := fun _ => Prop)
      True
      (fun w n _ =>
        ∃ ov os' mid, os0 = .canon_c_cons O ov os' ∧
          DaoliKernelV2Export.canon_c_ch_move S W O ch s0 w mid ∧
          DaoliKernelV2Export.canon_c_ch_report S W O ch s0 w mid ov ∧
          DaoliKernelV2Export.canon_c_dialogue_trace S W O ch mid (n ov) os' f0)
      tr0
  DaoliKernelV2Export.canon_c_dialogue_trace.rec
    (motive := fun s0 tr0 os0 f0 _ => pred s0 tr0 os0 f0)
    (fun _ => True.intro)
    (fun _ _ _ _ _ _ _ hMv hRp hRest _ih =>
      Exists.intro _ (Exists.intro _ (Exists.intro _ ⟨Eq.refl _, hMv, hRp, hRest⟩)))
    hTr

theorem daoTraceOnToDaoToWen {S : Type u} {W : Type w} {O : Type x}
    {ch : DaoliKernelV2Export.canon_c_peer_channel S W O} :
    ∀ (tr : DaoliKernelV2Export.canon_c_dialogue_tree W O) {st fin : S} {os : List O},
      Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace (chToDao ch) st (treeToDao tr) os fin →
      DaoliKernelV2Export.canon_c_dialogue_trace S W O ch st tr (listFromDao os) fin
  | .canon_c_dt_leaf _ _, st, fin, _os, hTr =>
    let ⟨hOs, hEq⟩ := daoTraceLeafInv hTr
    eqSubst (p := fun os0 =>
      DaoliKernelV2Export.canon_c_dialogue_trace S W O ch st
        (.canon_c_dt_leaf W O) (listFromDao os0) fin) (eqSymm hOs)
      (eqSubst (p := fun f0 =>
        DaoliKernelV2Export.canon_c_dialogue_trace S W O ch st
          (.canon_c_dt_leaf W O) (listFromDao []) f0) hEq
        (.canon_c_dtr_leaf S W O ch st))
  | .canon_c_dt_send _ _ tok nxt, st, fin, _os, hTr =>
    Exists.rec (motive := fun _ => _)
      (fun ov h1 => Exists.rec (motive := fun _ => _)
        (fun os' h2 => Exists.rec (motive := fun _ => _)
          (fun mid ⟨hOs, hMv, hRp, hRest⟩ =>
            let hSub := daoTraceOnToDaoToWen (nxt ov) hRest
            eqSubst (p := fun os0 =>
              DaoliKernelV2Export.canon_c_dialogue_trace S W O ch st
                (.canon_c_dt_send W O tok nxt) (listFromDao os0) fin) (eqSymm hOs)
              (.canon_c_dtr_send S W O ch st mid fin tok nxt ov (listFromDao os') hMv hRp hSub))
          h2)
        h1)
      (daoTraceSendInv hTr)

theorem wenTraceOnFromDaoToDao {S : Type u} {W : Type w} {O : Type x}
    {ch : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O} :
    ∀ (tr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O) {st fin : S}
      {os : DaoliKernelV2Export.canon_c_list O},
      DaoliKernelV2Export.canon_c_dialogue_trace S W O (chFromDao ch) st (treeFromDao tr) os fin →
      Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch st tr (listToDao os) fin
  | .leaf, st, fin, _os, hTr =>
    let ⟨hOs, hEq⟩ := wenTraceLeafInv hTr
    eqSubst (p := fun os0 =>
      Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch st .leaf (listToDao os0) fin)
      (eqSymm hOs)
      (eqSubst (p := fun f0 =>
        Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch st .leaf [] f0) hEq
        (.leaf st))
  | .send tok nxt, st, fin, _os, hTr =>
    Exists.rec (motive := fun _ => _)
      (fun ov h1 => Exists.rec (motive := fun _ => _)
        (fun _os' h2 => Exists.rec (motive := fun _ => _)
          (fun _mid ⟨hOs, hMv, hRp, hRest⟩ =>
            let hSub := wenTraceOnFromDaoToDao (nxt ov) hRest
            eqSubst (p := fun os0 =>
              Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace ch st
                (.send tok nxt) (listToDao os0) fin) (eqSymm hOs)
              (.send hMv hRp hSub))
          h2)
        h1)
      (wenTraceSendInv hTr)

theorem resetsToDaoIff {S : Type u} {W : Type w} {O : Type x} {Z : Type z}
    (ch : DaoliKernelV2Export.canon_c_peer_channel S W O)
    (ad grd : S → Prop) (q : S → Z)
    (tr : DaoliKernelV2Export.canon_c_dialogue_tree W O) (zv : Z) :
    DaoliKernelV2Export.canon_c_adaptive_resets S W O Z ch ad grd q tr zv ↔
      Dao.Core.Communication.AdaptiveSerialSync.AdaptiveNonVacResetsOn
        (chToDao ch) ad grd q (treeToDao tr) zv :=
  ⟨fun h =>
    let hp := (andIff _ _).mp h
    ⟨(existsIff _).mp hp.1, fun st hs =>
      let hst := (andIff _ _).mp (hp.2 st hs)
      ⟨(allBranchesToDaoIff ch grd tr st).mp hst.1, fun os fin hTr =>
        (eqIff _ _).mp (hst.2 (listFromDao os) fin (daoTraceOnToDaoToWen tr hTr))⟩⟩,
   fun ⟨hInh, hAll⟩ =>
    (andIff _ _).mpr
      ⟨(existsIff _).mpr hInh, fun st hs =>
        let ⟨hSafe, hRead⟩ := hAll st hs
        (andIff _ _).mpr
          ⟨(allBranchesToDaoIff ch grd tr st).mpr hSafe, fun os fin hTr =>
            (eqIff _ _).mpr (hRead (listToDao os) fin (wenTraceToDao hTr))⟩⟩⟩

theorem resetsFromDaoIff {S : Type u} {W : Type w} {O : Type x} {Z : Type z}
    (ch : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S W O)
    (ad grd : S → Prop) (q : S → Z)
    (tr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O) (zv : Z) :
    DaoliKernelV2Export.canon_c_adaptive_resets S W O Z (chFromDao ch) ad grd q (treeFromDao tr) zv ↔
      Dao.Core.Communication.AdaptiveSerialSync.AdaptiveNonVacResetsOn ch ad grd q tr zv :=
  ⟨fun h =>
    let hp := (andIff _ _).mp h
    ⟨(existsIff _).mp hp.1, fun st hs =>
      let hst := (andIff _ _).mp (hp.2 st hs)
      ⟨(allBranchesFromDaoIff ch grd tr st).mp hst.1, fun os fin hTr =>
        (eqIff _ _).mp (hst.2 (listFromDao os) fin (daoTraceToWen hTr))⟩⟩,
   fun ⟨hInh, hAll⟩ =>
    (andIff _ _).mpr
      ⟨(existsIff _).mpr hInh, fun st hs =>
        let ⟨hSafe, hRead⟩ := hAll st hs
        (andIff _ _).mpr
          ⟨(allBranchesFromDaoIff ch grd tr st).mpr hSafe, fun os fin hTr =>
            (eqIff _ _).mpr (hRead (listToDao os) fin (wenTraceOnFromDaoToDao tr hTr))⟩⟩⟩

theorem syncedToDaoIff {S1 : Type u} {S2 : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tr : DaoliKernelV2Export.canon_c_dialogue_tree W O) :
    DaoliKernelV2Export.canon_c_adaptive_synced S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tr ↔
      Dao.Core.Communication.AdaptiveSerialSync.AdaptiveSyncedOn
        (chToDao ch1) (chToDao ch2) ad1 ad2 grd1 grd2 q1 q2 (treeToDao tr) :=
  ⟨fun h =>
    let h1 := (andIff _ _).mp h
    let h2 := (andIff _ _).mp h1.2
    let h3 := (andIff _ _).mp h2.2
    let h4 := (andIff _ _).mp h3.2
    ⟨(existsIff _).mp h1.1,
     (existsIff _).mp h2.1,
     fun s1 hs1 => (allBranchesToDaoIff ch1 grd1 tr s1).mp (h3.1 s1 hs1),
     fun s2 hs2 => (allBranchesToDaoIff ch2 grd2 tr s2).mp (h4.1 s2 hs2),
     fun s1 os1 t1 s2 os2 t2 hs1 hTr1 hs2 hTr2 =>
       (eqIff _ _).mp (h4.2 s1 (listFromDao os1) t1 s2 (listFromDao os2) t2
         hs1 (daoTraceOnToDaoToWen tr hTr1) hs2 (daoTraceOnToDaoToWen tr hTr2))⟩,
   fun ⟨hInh1, hInh2, hP1, hP2, hEq⟩ =>
    (andIff _ _).mpr
      ⟨(existsIff _).mpr hInh1,
       (andIff _ _).mpr
         ⟨(existsIff _).mpr hInh2,
          (andIff _ _).mpr
            ⟨fun s1 hs1 => (allBranchesToDaoIff ch1 grd1 tr s1).mpr (hP1 s1 hs1),
             (andIff _ _).mpr
               ⟨fun s2 hs2 => (allBranchesToDaoIff ch2 grd2 tr s2).mpr (hP2 s2 hs2),
                fun s1 os1 t1 s2 os2 t2 hs1 hTr1 hs2 hTr2 =>
                  (eqIff _ _).mpr (hEq s1 (listToDao os1) t1 s2 (listToDao os2) t2
                    hs1 (wenTraceToDao hTr1) hs2 (wenTraceToDao hTr2))⟩⟩⟩⟩⟩

theorem syncedFromDaoIff {S1 : Type u} {S2 : Type v} {W : Type w} {O : Type x} {Z : Type z}
    (ch1 : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S1 W O)
    (ch2 : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tr : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O) :
    DaoliKernelV2Export.canon_c_adaptive_synced S1 S2 W O Z
        (chFromDao ch1) (chFromDao ch2) ad1 ad2 grd1 grd2 q1 q2 (treeFromDao tr) ↔
      Dao.Core.Communication.AdaptiveSerialSync.AdaptiveSyncedOn
        ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tr :=
  ⟨fun h =>
    let h1 := (andIff _ _).mp h
    let h2 := (andIff _ _).mp h1.2
    let h3 := (andIff _ _).mp h2.2
    let h4 := (andIff _ _).mp h3.2
    ⟨(existsIff _).mp h1.1,
     (existsIff _).mp h2.1,
     fun s1 hs1 => (allBranchesFromDaoIff ch1 grd1 tr s1).mp (h3.1 s1 hs1),
     fun s2 hs2 => (allBranchesFromDaoIff ch2 grd2 tr s2).mp (h4.1 s2 hs2),
     fun s1 os1 t1 s2 os2 t2 hs1 hTr1 hs2 hTr2 =>
       (eqIff _ _).mp (h4.2 s1 (listFromDao os1) t1 s2 (listFromDao os2) t2
         hs1 (daoTraceToWen hTr1) hs2 (daoTraceToWen hTr2))⟩,
   fun ⟨hInh1, hInh2, hP1, hP2, hEq⟩ =>
    (andIff _ _).mpr
      ⟨(existsIff _).mpr hInh1,
       (andIff _ _).mpr
         ⟨(existsIff _).mpr hInh2,
          (andIff _ _).mpr
            ⟨fun s1 hs1 => (allBranchesFromDaoIff ch1 grd1 tr s1).mpr (hP1 s1 hs1),
             (andIff _ _).mpr
               ⟨fun s2 hs2 => (allBranchesFromDaoIff ch2 grd2 tr s2).mpr (hP2 s2 hs2),
                fun s1 os1 t1 s2 os2 t2 hs1 hTr1 hs2 hTr2 =>
                  (eqIff _ _).mpr (hEq s1 (listToDao os1) t1 s2 (listToDao os2) t2
                    hs1 (wenTraceOnFromDaoToDao tr hTr1) hs2 (wenTraceOnFromDaoToDao tr hTr2))⟩⟩⟩⟩⟩

namespace WenEntry

def conclusion (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_c_adaptive_synced S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree →
      DaoliKernelV2Export.Exists Z fun zv =>
        DaoliKernelV2Export.And
          (DaoliKernelV2Export.canon_c_adaptive_resets S1 W O Z ch1 ad1 grd1 q1 tree zv)
          (DaoliKernelV2Export.canon_c_adaptive_resets S2 W O Z ch2 ad2 grd2 q2 tree zv))
    ((DaoliKernelV2Export.Exists Z fun zv =>
        DaoliKernelV2Export.And
          (DaoliKernelV2Export.canon_c_adaptive_resets S1 W O Z ch1 ad1 grd1 q1 tree zv)
          (DaoliKernelV2Export.canon_c_adaptive_resets S2 W O Z ch2 ad2 grd2 q2 tree zv)) →
      DaoliKernelV2Export.canon_c_adaptive_synced S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ (S1 : Type w1) (S2 : Type w2) (W : Type w3) (O : Type w4) (Z : Type w5)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O),
    WenEntry.conclusion S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree

theorem wenStatementIsExport : WenStatement.{u, v, w, x, z} :=
  @DaoliKernelV2Export.canon_c_adaptive_sync_iff_joint_reset

namespace DaoEntry

def conclusion (S₁ : Type u) (S₂ : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch₁ : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S₁ W O)
    (ch₂ : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S₂ W O)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop) (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z)
    (tree : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O) : Prop :=
  Dao.Core.Communication.AdaptiveSerialSync.AdaptiveSyncedOn ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree ↔
    ∃ zv : Z,
      Dao.Core.Communication.AdaptiveSerialSync.AdaptiveNonVacResetsOn ch₁ Ad₁ guard₁ q₁ tree zv ∧
      Dao.Core.Communication.AdaptiveSerialSync.AdaptiveNonVacResetsOn ch₂ Ad₂ guard₂ q₂ tree zv

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3, w4, w5} : Prop :=
  ∀ {S₁ : Type w1} {S₂ : Type w2} {W : Type w3} {O : Type w4} {Z : Type w5}
    (ch₁ : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S₁ W O)
    (ch₂ : Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S₂ W O)
    (Ad₁ : S₁ → Prop) (Ad₂ : S₂ → Prop) (guard₁ : S₁ → Prop) (guard₂ : S₂ → Prop)
    (q₁ : S₁ → Z) (q₂ : S₂ → Z)
    (tree : Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O),
    DaoEntry.conclusion S₁ S₂ W O Z ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, z} :=
  @Dao.Core.Communication.AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset

section Substitutions
set_option linter.unusedVariables false

def sigmaS1 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : Type u := S1
def sigmaS2 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : Type v := S2
def sigmaW (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : Type w := W
def sigmaO (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : Type x := O
def sigmaZ (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : Type z := Z
def sigmaCh1 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) :
    Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S1 W O := chToDao ch1
def sigmaCh2 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) :
    Dao.Core.Communication.AdaptiveSerialSync.PeerChannel S2 W O := chToDao ch2
def sigmaAd1 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : S1 → Prop := ad1
def sigmaAd2 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : S2 → Prop := ad2
def sigmaGrd1 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : S1 → Prop := grd1
def sigmaGrd2 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : S2 → Prop := grd2
def sigmaQ1 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : S1 → Z := q1
def sigmaQ2 (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) : S2 → Z := q2
def sigmaTree (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O) :
    Dao.Core.Communication.AdaptiveSerialSync.DialogueTree W O := treeToDao tree

theorem conclusionGlue (S1 : Type u) (S2 : Type v) (W : Type w) (O : Type x) (Z : Type z)
    (ch1 : DaoliKernelV2Export.canon_c_peer_channel S1 W O)
    (ch2 : DaoliKernelV2Export.canon_c_peer_channel S2 W O)
    (ad1 : S1 → Prop) (ad2 : S2 → Prop) (grd1 : S1 → Prop) (grd2 : S2 → Prop)
    (q1 : S1 → Z) (q2 : S2 → Z) (tree : DaoliKernelV2Export.canon_c_dialogue_tree W O)
    (hDao : DaoEntry.conclusion
      (sigmaS1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaS2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaW S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaO S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaZ S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaCh1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaCh2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaAd1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaAd2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaGrd1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaGrd2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaQ1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaQ2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
      (sigmaTree S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)) :
    WenEntry.conclusion S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree :=
  let hS := syncedToDaoIff ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree
  (andIff _ _).mpr
    ⟨fun hW =>
      Exists.rec
        (motive := fun _ => _)
        (fun zv ⟨h1, h2⟩ => DaoliKernelV2Export.Exists.intro Z _ zv
          ((andIff _ _).mpr
            ⟨(resetsToDaoIff ch1 ad1 grd1 q1 tree zv).mpr h1,
             (resetsToDaoIff ch2 ad2 grd2 q2 tree zv).mpr h2⟩))
        (hDao.mp (hS.mp hW)),
     fun hW =>
      hS.mpr (hDao.mpr
        (DaoliKernelV2Export.Exists.rec
          (motive := fun _ => _)
          (fun zv hPair =>
            let hp := (andIff _ _).mp hPair
            Exists.intro zv
              ⟨(resetsToDaoIff ch1 ad1 grd1 q1 tree zv).mp hp.1,
               (resetsToDaoIff ch2 ad2 grd2 q2 tree zv).mp hp.2⟩)
          hW))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x, z} :=
  fun S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree =>
    conclusionGlue S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree
      (@Dao.Core.Communication.AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset
        (sigmaS1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaS2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaW S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaO S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaZ S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaCh1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaCh2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaAd1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaAd2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaGrd1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaGrd2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaQ1 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaQ2 S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree)
        (sigmaTree S1 S2 W O Z ch1 ch2 ad1 ad2 grd1 grd2 q1 q2 tree))

theorem daoFromWen : DaoStatement.{u, v, w, x, z} :=
  fun {S₁ S₂ W O Z} ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree =>
    let hWen := (andIff _ _).mp
      (@DaoliKernelV2Export.canon_c_adaptive_sync_iff_joint_reset
        S₁ S₂ W O Z (chFromDao ch₁) (chFromDao ch₂) Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ (treeFromDao tree))
    let hS := syncedFromDaoIff ch₁ ch₂ Ad₁ Ad₂ guard₁ guard₂ q₁ q₂ tree
    ⟨fun hD =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ => _)
        (fun zv hPair =>
          let hp := (andIff _ _).mp hPair
          Exists.intro zv
            ⟨(resetsFromDaoIff ch₁ Ad₁ guard₁ q₁ tree zv).mp hp.1,
             (resetsFromDaoIff ch₂ Ad₂ guard₂ q₂ tree zv).mp hp.2⟩)
        (hWen.1 (hS.mpr hD)),
     fun hD =>
      hS.mp (hWen.2
        (Exists.rec
          (motive := fun _ => _)
          (fun zv ⟨h1, h2⟩ => DaoliKernelV2Export.Exists.intro Z _ zv
            ((andIff _ _).mpr
              ⟨(resetsFromDaoIff ch₁ Ad₁ guard₁ q₁ tree zv).mpr h1,
               (resetsFromDaoIff ch₂ Ad₂ guard₂ q₂ tree zv).mpr h2⟩))
          hD))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.canon_c_list, ``List, ``listLeftInv),
  (``DaoliKernelV2Export.canon_c_all_branches_safe, ``Dao.Core.Communication.AdaptiveSerialSync.AllBranchesSafeAndEnabled, ``allBranchesToDaoIff),
  (``DaoliKernelV2Export.canon_c_dialogue_trace, ``Dao.Core.Communication.AdaptiveSerialSync.DialogueTrace, ``wenTraceToDao),
  (``DaoliKernelV2Export.canon_c_adaptive_resets, ``Dao.Core.Communication.AdaptiveSerialSync.AdaptiveNonVacResetsOn, ``resetsToDaoIff),
  (``DaoliKernelV2Export.canon_c_adaptive_synced, ``Dao.Core.Communication.AdaptiveSerialSync.AdaptiveSyncedOn, ``syncedToDaoIff)]

def spec : Guard.Spec where
  id := "canon_c_adaptive_sync_iff_joint_reset"
  wenZh := "适同合位律"
  wenEn := "canon_c_adaptive_sync_iff_joint_reset"
  wenUnit := "DAO-CANON-COMMUNICATION"
  wenFile := "wen/examples/general/canon/04_communication_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_c_adaptive_sync_iff_joint_reset
  daoThm := ``Dao.Core.Communication.AdaptiveSerialSync.adaptiveSyncIffJointNonVacReset
  daoFile := "formal/Dao/Core/Communication/AdaptiveSerialSync.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqSymm, ``eqSubst, ``eqCongrArg, ``iffRefl,
    ``listToDao, ``listFromDao, ``listRightInv,
    ``treeToDao, ``treeFromDao, ``chToDao, ``chFromDao,
    ``allBranchesFromDaoIff, ``daoTraceToWen,
    ``daoTraceLeafInv, ``daoTraceSendInv, ``wenTraceLeafInv, ``wenTraceSendInv,
    ``daoTraceOnToDaoToWen, ``wenTraceOnFromDaoToDao,
    ``resetsFromDaoIff, ``syncedFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "per-cone DialogueTree/PeerChannel/AllBranchesSafe/DialogueTrace/AdaptiveNonVacResetsOn/AdaptiveSyncedOn bridges; direct recursive trace/branch equivalence avoids funext (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S1" },
    { sort := "carrier", index := 1, name := "S2" },
    { sort := "carrier", index := 2, name := "W" },
    { sort := "carrier", index := 3, name := "O" },
    { sort := "carrier", index := 4, name := "Z" },
    { sort := "carrier", index := 5, name := "ch1" },
    { sort := "carrier", index := 6, name := "ch2" },
    { sort := "carrier", index := 7, name := "ad1" },
    { sort := "carrier", index := 8, name := "ad2" },
    { sort := "carrier", index := 9, name := "grd1" },
    { sort := "carrier", index := 10, name := "grd2" },
    { sort := "carrier", index := 11, name := "q1" },
    { sort := "carrier", index := 12, name := "q2" },
    { sort := "carrier", index := 13, name := "tree" },
    { sort := "conclusion", index := 14, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S₁", glue := ``sigmaS1 },
    { sort := "carrier", index := 1, name := "S₂", glue := ``sigmaS2 },
    { sort := "carrier", index := 2, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 3, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 4, name := "Z", glue := ``sigmaZ },
    { sort := "carrier", index := 5, name := "ch₁", glue := ``sigmaCh1 },
    { sort := "carrier", index := 6, name := "ch₂", glue := ``sigmaCh2 },
    { sort := "carrier", index := 7, name := "Ad₁", glue := ``sigmaAd1 },
    { sort := "carrier", index := 8, name := "Ad₂", glue := ``sigmaAd2 },
    { sort := "carrier", index := 9, name := "guard₁", glue := ``sigmaGrd1 },
    { sort := "carrier", index := 10, name := "guard₂", glue := ``sigmaGrd2 },
    { sort := "carrier", index := 11, name := "q₁", glue := ``sigmaQ1 },
    { sort := "carrier", index := 12, name := "q₂", glue := ``sigmaQ2 },
    { sort := "carrier", index := 13, name := "tree", glue := ``sigmaTree },
    { sort := "conclusion", index := 14, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonCommunication.AdaptiveSyncIffJointResetBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end AdaptiveSyncIffJointResetBridge

end WenBridges.General.CanonCommunication
