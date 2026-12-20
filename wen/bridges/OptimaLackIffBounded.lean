import WenBridges.Common
import Dao.Core.Kernel.Observation

/-!
优缺判 and `Dao.Core.Kernel.Observation.optimaLackIffBounded`. Predicates on allocations keep their
original witness through pointwise conversion. Room, rising orders and optimality transport in
both directions over these witnesses.
-/

namespace WenBridges.OptimaLackIffBounded

open WenBridges Dao.Core.Kernel.Observation

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.optima_lack_iff_bounded.DaoliKernelV2Export renaming
  And → WAnd, DLe → WDLe, Eq → WEq,
  Exceeds → WExceeds, Exists → WExists, False → WFalse,
  Frontier → WFrontier, List → WList, Nat → WNat,
  Not → WNot, Or → WOr, Rising → WRising,
  Room → WRoom, add → WAdd, and_left → WAndLeft,
  and_right → WAndRight, list_mem → WListMem, nat_lt → WNatLt

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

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

private def preimagePred {C : Type u} (p : (C → Nat) → Prop) (i : C → WNat) : Prop :=
  AllocationReading.imagePred (fun a i => Matches i a) p i

private def preimageOrder {C : Type u} (r : (C → Nat) → (C → Nat) → Prop)
    (i j : C → WNat) : Prop := AllocationReading.imageOrder (fun a i => Matches i a) r i j

private theorem preimageRoom {C : Type u} (ds rest : WList C) (p : (C → Nat) → Prop)
    (room : Room (wordTo ds) (wordTo rest) p) : WRoom C ds rest (preimagePred p) := by
  rintro i j ⟨a, pa, ia⟩ ⟨b, pb, jb⟩ c mc lt
  obtain ⟨z, pz, ez⟩ := room a b pa pb c ((memRead c rest).mp mc)
    ((compareAt (a := WNat.succ (j c)) (mapEq Nat.succ (jb c)) (ia c)).mp lt)
  let k := fun c => fromNat (z c)
  have kz : Matches k z := fun c => natForward (z c)
  exact WExists.intro _ _ k (WAnd.intro _ _ ⟨z, pz, kz⟩ ((exceedsIff ds kz ia).mpr ez))

private theorem preimageRising {C : Type u} (ds : WList C) (r : (C → Nat) → (C → Nat) → Prop)
    (h : Rising (wordTo ds) r) : WRising C ds (preimageOrder r) :=
  fun _ _ ex a b ia jb => h b a ((exceedsIff ds ia jb).mp ex)

private theorem preimageFrontier {C : Type u} (p : (C → Nat) → Prop) (r : (C → Nat) → (C → Nat) → Prop)
    {a : C → Nat} (opt : Frontier p r a) {i : C → WNat} (ia : Matches i a) :
    WFrontier (C → WNat) (preimagePred p) (preimageOrder r) i :=
  WAnd.intro _ _ ⟨a, opt.1, ia⟩ (fun _ ⟨b, pb, jb⟩ higher =>
    falseIff.mpr (opt.2 b pb (higher b a jb ia)))
def wenLack (C : Type u) (ds : WList C) (rest : WList C) (c : C) (B : WNat)
    (acceptable : (C → WNat) → Prop) : Prop :=
  ∀ el : (C → WNat) → Prop, WRoom C ds rest el →
    WExists (C → WNat) (fun o => WAnd (el o) (WNatLt (o c) B)) →
    ∀ better, WRising C ds better → ∀ o, WFrontier (C → WNat) el better o → WNot (acceptable o)
def daoLack (C : Type u) (ds : List C) (rest : List C) (c : C) (B : Nat) (acceptable : (C → Nat) → Prop) : Prop :=
  ∀ el : (C → Nat) → Prop, Room ds rest el → (∃ o, el o ∧ o c < B) →
    ∀ better, Rising ds better → ∀ o, Frontier el better o → ¬ acceptable o

private theorem lackIff {C : Type u} (ds rest : WList C) (c : C) (B : WNat)
    (acc : (C → WNat) → Prop) : wenLack C ds rest c B acc ↔
      daoLack C (wordTo ds) (wordTo rest) c (toNat B) (imagePred acc) := by
  constructor
  · intro lack p room low r rising a top accept
    obtain ⟨i, ai, ia⟩ := accept
    obtain ⟨b, pb, below⟩ := low
    let j := fun x => fromNat (b x)
    have jb : Matches j b := fun x => natForward (b x)
    have wlow : WExists (C → WNat) (fun o => WAnd (preimagePred p o) (WNatLt (o c) B)) :=
      WExists.intro _ _ j (WAnd.intro _ _ ⟨b, pb, jb⟩
        ((compareAt (a := WNat.succ (j c)) (b := B) (mapEq Nat.succ (jb c)) rfl).mpr below))
    exact falseIff.mp (lack (preimagePred p) (preimageRoom ds rest p room) wlow
      (preimageOrder r) (preimageRising ds r rising) i (preimageFrontier p r top ia) ai)
  · intro lack p room low r rising i top accept
    obtain ⟨j, pj, below⟩ := (existsIff (fun k =>
      pairIff (iffRefl (p k)) (leRead (WNat.succ (k c)) B))).mp low
    have dlow : ∃ b, imagePred p b ∧ b c < toNat B :=
      ⟨fun x => toNat (j x), ⟨j, pj, fun _ => rfl⟩, below⟩
    exact falseIff.mpr (lack (imagePred p) (imageRoom ds rest p room) dlow
      (imageOrder r) (imageRising ds r rising) (fun x => toNat (i x))
      (imageFrontier p r top (fun _ => rfl)) ⟨i, accept, fun _ => rfl⟩)

namespace WenEntry

def mem (C : Type u) (rest : WList C) (c : C) : Prop :=
  WListMem C c rest

def conclusion (C : Type u) (ds : WList C) (rest : WList C) (c : C) (B : WNat)
    (acceptable : (C → WNat) → Prop) : Prop :=
  (wenLack C ds rest c B acceptable) ⇔ᵂ
    (∀ o, acceptable o → WDLe B (o c))

end WenEntry

def WenStatement.{i} : Prop :=
  ∀ (C : Type i) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop),
    WenEntry.conclusion C ds rest c B acceptable

theorem wenStatementIsExport : WenStatement.{u} :=
  @WenCone.optima_lack_iff_bounded.DaoliKernelV2Export.optima_lack_iff_bounded

namespace DaoEntry

def mem (C : Type u) (rest : List C) (c : C) : Prop :=
  c ∈ rest

def conclusion (C : Type u) (ds : List C) (rest : List C) (c : C) (B : Nat)
    (acceptable : (C → Nat) → Prop) : Prop :=
  daoLack C ds rest c B acceptable ↔ ∀ o, acceptable o → B ≤ o c

end DaoEntry

def DaoStatement.{i} : Prop :=
  ∀ (C : Type i) (ds : List C) (rest : List C) (c : C) (mem : DaoEntry.mem C rest c) (B : Nat)
    (acceptable : (C → Nat) → Prop),
    DaoEntry.conclusion C ds rest c B acceptable

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Observation.optimaLackIffBounded

/-! The substitutions and glue take the full Wen telescope. -/

def σC (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop) : Type u := C

def σds (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop) : List C := wordTo ds

def σrest (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop) : List C := wordTo rest

def σc (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop) : C := c

def σB (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop) : Nat := toNat B

def σacceptable (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop) : (C → Nat) → Prop := imagePred acceptable

theorem memGlue (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop) : DaoEntry.mem C (wordTo rest) c :=
  (memRead c rest).mp mem

theorem conclusionGlue (C : Type u) (ds : WList C) (rest : WList C) (c : C) (mem : WenEntry.mem C rest c) (B : WNat)
    (acceptable : (C → WNat) → Prop)
    (h : DaoEntry.conclusion C (wordTo ds) (wordTo rest) c (toNat B) (imagePred acceptable)) :
    WenEntry.conclusion C ds rest c B acceptable := by
  let lack := lackIff ds rest c B acceptable
  exact WAnd.intro _ _
    (fun left i hi => (leRead B (i c)).mpr (h.mp (lack.mp left) (fun x => toNat (i x)) ⟨i, hi, fun _ => rfl⟩))
    (fun bound => lack.mpr (h.mpr (fun a ⟨i, hi, ia⟩ =>
      (compareAt (a := B) rfl (ia c)).mp (bound i hi))))

theorem wenFromDao : WenStatement.{u} :=
  fun C ds rest c mem B acceptable => conclusionGlue C ds rest c mem B acceptable
    (@Dao.Core.Kernel.Observation.optimaLackIffBounded (σC C ds rest c mem B acceptable) (σds C ds rest c mem B acceptable)
    (σrest C ds rest c mem B acceptable) (σc C ds rest c mem B acceptable)
    (memGlue C ds rest c mem B acceptable) (σB C ds rest c mem B acceptable)
    (σacceptable C ds rest c mem B acceptable))

open WenBridges.Guard in
def spec : Spec where
  id := "optima_lack_iff_bounded"
  wenZh := "优缺判"
  wenEn := "optima_lack_iff_bounded"
  wenUnit := "C5-ATTN-COMP"
  wenFile := "wen/wen-native/03_c3_compression_and_iso.wenz"
  wenCoreFile := "wen/wen-core/03_c3_compression_and_iso.wenc"
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenThm := ``WenCone.optima_lack_iff_bounded.DaoliKernelV2Export.optima_lack_iff_bounded
  daoThm := ``Dao.Core.Kernel.Observation.optimaLackIffBounded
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
  specialised := "Predicates on allocations keep their original witness through pointwise conversion. Room, rising orders and optimality transport in both directions over these witnesses."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "C" },
    { sort := "carrier", index := 1, name := "ds" },
    { sort := "carrier", index := 2, name := "rest" },
    { sort := "carrier", index := 3, name := "c" },
    { sort := "premise", index := 4, name := "mem", entry := ``WenEntry.mem },
    { sort := "carrier", index := 5, name := "B" },
    { sort := "carrier", index := 6, name := "acceptable" },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "C", glue := ``σC },
    { sort := "carrier", index := 1, name := "ds", glue := ``σds },
    { sort := "carrier", index := 2, name := "rest", glue := ``σrest },
    { sort := "carrier", index := 3, name := "c", glue := ``σc },
    { sort := "premise", index := 4, name := "mem", entry := ``DaoEntry.mem, glue := ``memGlue },
    { sort := "carrier", index := 5, name := "B", glue := ``σB },
    { sort := "carrier", index := 6, name := "acceptable", glue := ``σacceptable },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WDLe, ``LE.le, ``leRead),
    (``WListMem, ``List.Mem, ``memRead),
    (``WExceeds, ``Exceeds, ``exceedsIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.OptimaLackIffBounded

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.OptimaLackIffBounded
