import WenBridges.Common
import Dao.Core.Kernel.Observation

/-!
余地至低 and `Dao.Core.Kernel.Observation.leastOfRoom`. Translate both lists and the allocation pointwise.
Eligibility carries a Wen witness and the order compares all matching representatives.
-/

namespace WenBridges.LeastOfRoom

open WenBridges Dao.Core.Kernel.Observation

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.least_of_room.DaoliKernelV2Export renaming
  And → WAnd, DLe → WDLe, Eq → WEq,
  Exceeds → WExceeds, Exists → WExists, False → WFalse,
  Frontier → WFrontier, Least → WLeast, List → WList,
  Nat → WNat, Or → WOr, Rising → WRising,
  Room → WRoom, add → WAdd, and_left → WAndLeft,
  and_right → WAndRight, list_mem → WListMem

private theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

private theorem falseIff : WFalse ↔ False :=
  ⟨fun h => WFalse.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WFalse) h⟩

private theorem existsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WExists α p ↔ ∃ x, q x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ => WExists.intro α p x ((e x).mpr hx)⟩

private theorem pairIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd a b ↔ c ∧ d :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ∧ d) (fun x y => ⟨ac.mp x, bd.mp y⟩) h,
   fun h => WAnd.intro _ _ (ac.mpr h.1) (bd.mpr h.2)⟩

private def toNat (n : WNat) : Nat :=
  WNat.rec (motive := fun _ => Nat) 0 (fun _ acc => Nat.succ acc) n

private def fromNat (n : Nat) : WNat :=
  Nat.rec (motive := fun _ => WNat) WNat.zero (fun _ acc => WNat.succ acc) n

private theorem timeBack (n : WNat) : fromNat (toNat n) = n :=
  WNat.rec (motive := fun n => fromNat (toNat n) = n) rfl
    (fun n ih => Eq.rec (motive := fun x _ => WNat.succ (fromNat (toNat n)) = WNat.succ x) rfl ih) n

open _root_.WenBridges.AllocationReading (mapEq reverseEq joinEq succAdd leOffset)
private theorem natForward (n : Nat) : toNat (fromNat n) = n :=
  Nat.rec (motive := fun n => toNat (fromNat n) = n) rfl (fun _ h => mapEq Nat.succ h) n

private theorem natInject {m n : WNat} (h : toNat m = toNat n) : m = n :=
  joinEq (reverseEq (timeBack m)) (joinEq (mapEq fromNat h) (timeBack n))

private theorem addRead (a k : WNat) : toNat (WAdd a k) = toNat a + toNat k :=
  WNat.rec (motive := fun a => toNat (WAdd a k) = toNat a + toNat k)
    (Nat.rec (motive := fun z => z = 0 + z) rfl (fun _ h => mapEq Nat.succ h) (toNat k))
    (fun a h => joinEq (mapEq Nat.succ h) (reverseEq (succAdd (toNat a) (toNat k)))) a

theorem leRead (a b : WNat) : WDLe a b ↔ toNat a ≤ toNat b := by
  constructor
  · intro h
    refine WExists.rec (motive := fun _ => toNat a ≤ toNat b) ?_ h
    intro k e
    apply (leOffset _ _).mp
    exact ⟨toNat k, joinEq (reverseEq (addRead a k)) (mapEq toNat ((eqIff _ _).mp e))⟩
  · intro h
    obtain ⟨k, hk⟩ := (leOffset _ _).mpr h
    apply WExists.intro _ _ (fromNat k)
    apply (eqIff _ _).mpr
    apply natInject
    exact joinEq (addRead a (fromNat k)) (joinEq (mapEq (fun z => toNat a + z) (natForward k)) hk)

private def wordTo {A : Type v} (xs : WList A) : List A :=
  WList.rec (motive := fun _ => List A) [] (fun a _ rest => a :: rest) xs

private def wordFrom {A : Type v} (xs : List A) : WList A :=
  List.rec (motive := fun _ => WList A) (WList.nil A) (fun a _ rest => WList.cons A a rest) xs

private theorem wordBack {A : Type v} (xs : WList A) : wordFrom (wordTo xs) = xs :=
  WList.rec (motive := fun xs => wordFrom (wordTo xs) = xs) rfl
    (fun a rest ih => Eq.rec (motive := fun z _ =>
      WList.cons A a (wordFrom (wordTo rest)) = WList.cons A a z) rfl ih) xs


theorem memRead {C : Type u} (c : C) (xs : WList C) : WListMem C c xs ↔ c ∈ wordTo xs := by
  constructor
  · induction xs with
    | nil => exact fun h => False.elim (falseIff.mp h)
    | cons a rest ih =>
      exact fun h => WOr.rec (motive := fun _ => c ∈ a :: wordTo rest)
        (fun e => Eq.rec (motive := fun z _ => c ∈ z :: wordTo rest) (.head _) ((eqIff _ _).mp e))
        (fun mem => .tail _ (ih mem)) h
  · intro h
    have back {ys : List C} (m : c ∈ ys) : WListMem C c (wordFrom ys) := by
      induction m with
      | head => exact WOr.inl _ _ (WEq.refl C c)
      | tail _ _ ih => exact WOr.inr _ _ ih
    exact Eq.rec (motive := fun z _ => WListMem C c z) (back h) (wordBack xs)

/-- Two allocations agree at every condition. The image of an eligibility predicate keeps
the original allocation together with this pointwise witness. -/
def Matches {C : Type u} (w : C → WNat) (d : C → Nat) : Prop := ∀ c, toNat (w c) = d c

def imagePred {C : Type u} (p : (C → WNat) → Prop) (d : C → Nat) : Prop :=
  AllocationReading.imagePred Matches p d

def imageOrder {C : Type u} (r : (C → WNat) → (C → WNat) → Prop) (a b : C → Nat) : Prop :=
  AllocationReading.imageOrder Matches r a b

private theorem compareAt {a b : WNat} {x y : Nat} (ax : toNat a = x) (byy : toNat b = y) :
    WDLe a b ↔ x ≤ y :=
  Eq.rec (motive := fun z _ => WDLe a b ↔ x ≤ z)
    (Eq.rec (motive := fun z _ => WDLe a b ↔ z ≤ toNat b) (leRead a b) ax) byy

theorem exceedsIff {C : Type u} (ds : WList C) {i j : C → WNat} {a b : C → Nat}
    (ia : Matches i a) (jb : Matches j b) : WExceeds C ds i j ↔ Exceeds (wordTo ds) a b :=
  pairIff (forallCongr fun c => impCongr (memRead c ds) (compareAt (jb c) (ia c)))
    (existsIff fun c => pairIff (memRead c ds) (compareAt (a := WNat.succ (j c)) (mapEq Nat.succ (jb c)) (ia c)))

private theorem imageRoom {C : Type u} (ds rest : WList C) (p : (C → WNat) → Prop)
    (room : WRoom C ds rest p) : Room (wordTo ds) (wordTo rest) (imagePred p) := by
  intro a b ha hb c mc lt
  obtain ⟨i, pi, ia⟩ := ha
  obtain ⟨j, pj, jb⟩ := hb
  have win := room i j pi pj c ((memRead c rest).mpr mc) ((compareAt (a := WNat.succ (j c)) (mapEq Nat.succ (jb c)) (ia c)).mpr lt)
  obtain ⟨k, pk, ek⟩ := (existsIff (fun k => pairIff (iffRefl (p k)) (iffRefl (WExceeds C ds k i)))).mp win
  exact ⟨fun c => toNat (k c), ⟨k, pk, fun _ => rfl⟩, (exceedsIff ds (fun _ => rfl) ia).mp ek⟩

private theorem imageRising {C : Type u} (ds : WList C) (r : (C → WNat) → (C → WNat) → Prop)
    (h : WRising C ds r) : Rising (wordTo ds) (imageOrder r) :=
  fun _ _ ex i j ia jb => h j i ((exceedsIff ds ia jb).mpr ex)

private theorem imageFrontier {C : Type u} (p : (C → WNat) → Prop) (r : (C → WNat) → (C → WNat) → Prop)
    {i : C → WNat} (opt : WFrontier (C → WNat) p r i) {a : C → Nat} (ia : Matches i a) :
    Frontier (imagePred p) (imageOrder r) a := by
  obtain ⟨pi, top⟩ := (pairIff (iffRefl _) (iffRefl _)).mp opt
  refine ⟨⟨i, pi, ia⟩, ?_⟩
  rintro b ⟨j, pj, jb⟩ higher
  exact falseIff.mp (top j pj (higher j i jb ia))

namespace WenEntry

def rising (C : Type u) (ds : WList C) (better : (C → WNat) → (C → WNat) → Prop) : Prop :=
  WRising C ds better

def room (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop) : Prop :=
  WRoom C ds rest eligible

def optimum (C : Type u) (eligible : (C → WNat) → Prop) (better : (C → WNat) → (C → WNat) → Prop)
    (o : C → WNat) : Prop :=
  WFrontier (C → WNat) eligible better o

def conclusion (C : Type u) (rest : WList C) (eligible : (C → WNat) → Prop) (o : C → WNat) : Prop :=
  WLeast C rest eligible o

end WenEntry

def WenStatement.{i} : Prop :=
  ∀ (C : Type i) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o),
    WenEntry.conclusion C rest eligible o

theorem wenStatementIsExport : WenStatement.{u} :=
  @WenCone.least_of_room.DaoliKernelV2Export.least_of_room

namespace DaoEntry

def rising (C : Type u) (ds : List C) (better : (C → Nat) → (C → Nat) → Prop) : Prop :=
  Rising ds better

def room (C : Type u) (ds : List C) (rest : List C) (eligible : (C → Nat) → Prop) : Prop :=
  Room ds rest eligible

def optimum (C : Type u) (eligible : (C → Nat) → Prop) (better : (C → Nat) → (C → Nat) → Prop)
    (o : C → Nat) : Prop :=
  Frontier eligible better o

def conclusion (C : Type u) (rest : List C) (eligible : (C → Nat) → Prop) (o : C → Nat) : Prop :=
  Least rest eligible o

end DaoEntry

def DaoStatement.{i} : Prop :=
  ∀ (C : Type i) (ds : List C) (rest : List C) (eligible : (C → Nat) → Prop)
    (better : (C → Nat) → (C → Nat) → Prop) (rising : DaoEntry.rising C ds better)
    (room : DaoEntry.room C ds rest eligible) (o : C → Nat)
    (optimum : DaoEntry.optimum C eligible better o),
    DaoEntry.conclusion C rest eligible o

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Observation.leastOfRoom

/-! The substitutions and glue take the full Wen telescope. -/

def σC (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : Type u := C

def σds (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : List C := wordTo ds

def σrest (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : List C := wordTo rest

def σeligible (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : (C → Nat) → Prop := imagePred eligible

def σbetter (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : (C → Nat) → (C → Nat) → Prop := imageOrder better

def σo (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : C → Nat := fun c => toNat (o c)

theorem risingGlue (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : DaoEntry.rising C (wordTo ds) (imageOrder better) :=
  imageRising ds better rising

theorem roomGlue (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : DaoEntry.room C (wordTo ds) (wordTo rest) (imagePred eligible) :=
  imageRoom ds rest eligible room

theorem optimumGlue (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o) : DaoEntry.optimum C (imagePred eligible) (imageOrder better) (fun c => toNat (o c)) :=
  imageFrontier eligible better optimum (fun _ => rfl)

theorem conclusionGlue (C : Type u) (ds : WList C) (rest : WList C) (eligible : (C → WNat) → Prop)
    (better : (C → WNat) → (C → WNat) → Prop) (rising : WenEntry.rising C ds better)
    (room : WenEntry.room C ds rest eligible) (o : C → WNat)
    (optimum : WenEntry.optimum C eligible better o)
    (h : DaoEntry.conclusion C (wordTo rest) (imagePred eligible) (fun c => toNat (o c))) :
    WenEntry.conclusion C rest eligible o := fun c mc j pj => (leRead _ _).mpr (h c ((memRead c rest).mp mc)
    (fun x => toNat (j x)) ⟨j, pj, fun _ => rfl⟩)

theorem wenFromDao : WenStatement.{u} :=
  fun C ds rest eligible better rising room o optimum => conclusionGlue C ds rest eligible better rising room o optimum
    (@Dao.Core.Kernel.Observation.leastOfRoom (σC C ds rest eligible better rising room o optimum)
    (σds C ds rest eligible better rising room o optimum)
    (σrest C ds rest eligible better rising room o optimum)
    (σeligible C ds rest eligible better rising room o optimum)
    (σbetter C ds rest eligible better rising room o optimum)
    (risingGlue C ds rest eligible better rising room o optimum)
    (roomGlue C ds rest eligible better rising room o optimum)
    (σo C ds rest eligible better rising room o optimum)
    (optimumGlue C ds rest eligible better rising room o optimum))

open WenBridges.Guard in
def spec : Spec where
  id := "least_of_room"
  wenZh := "余地至低"
  wenEn := "least_of_room"
  wenUnit := "C5-ATTN-COMP"
  wenFile := "wen/wen-native/03_c3_compression_and_iso.wenz"
  wenCoreFile := "wen/wen-core/03_c3_compression_and_iso.wenc"
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenThm := ``WenCone.least_of_room.DaoliKernelV2Export.least_of_room
  daoThm := ``Dao.Core.Kernel.Observation.leastOfRoom
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``WAndLeft
  wenAndRight := ``WAndRight
  grade := "c"
  relation := "instance"
  specialised := "Translate both lists and the allocation pointwise. Eligibility carries a Wen witness and the order compares all matching representatives."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "C" },
    { sort := "carrier", index := 1, name := "ds" },
    { sort := "carrier", index := 2, name := "rest" },
    { sort := "carrier", index := 3, name := "eligible" },
    { sort := "carrier", index := 4, name := "better" },
    { sort := "premise", index := 5, name := "rising", entry := ``WenEntry.rising },
    { sort := "premise", index := 6, name := "room", entry := ``WenEntry.room },
    { sort := "carrier", index := 7, name := "o" },
    { sort := "premise", index := 8, name := "optimum", entry := ``WenEntry.optimum },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "C", glue := ``σC },
    { sort := "carrier", index := 1, name := "ds", glue := ``σds },
    { sort := "carrier", index := 2, name := "rest", glue := ``σrest },
    { sort := "carrier", index := 3, name := "eligible", glue := ``σeligible },
    { sort := "carrier", index := 4, name := "better", glue := ``σbetter },
    { sort := "premise", index := 5, name := "rising", entry := ``DaoEntry.rising, glue := ``risingGlue },
    { sort := "premise", index := 6, name := "room", entry := ``DaoEntry.room, glue := ``roomGlue },
    { sort := "carrier", index := 7, name := "o", glue := ``σo },
    { sort := "premise", index := 8, name := "optimum", entry := ``DaoEntry.optimum, glue := ``optimumGlue },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WDLe, ``LE.le, ``leRead),
    (``WListMem, ``List.Mem, ``memRead),
    (``WExceeds, ``Exceeds, ``exceedsIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.LeastOfRoom

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.LeastOfRoom
